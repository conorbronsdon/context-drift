#!/usr/bin/env python3
"""ssot-check — single-source-of-truth drift auditor.

Deterministic, stdlib-only CLI. Reads a `.ssot.yaml` manifest that names one
canonical location per fact and every place the value is hand-copied, extracts
each value via a one-capture-group regex, and reports copies that have drifted.

Subcommands:
  check      (default) verify every copy matches its canonical value
  validate   structural check of the manifest against the documented schema
  discover   heuristic proposal mode — scan prose for drift-prone facts
  explain    show one fact's canonical value and all copies
  fix        rewrite drifted local copies from the canonical value
  fleet      check several repos, one combined report and exit code
  pointers   check that every pointer marker's target exists
  owners     before an edit: which facts a file owns, which it only copies

Exit codes (check): 0 in sync, 1 drift/staleness found, 2 config/manifest error.

No third-party dependencies. The manifest is parsed by a small YAML-subset
parser (see parse_manifest); the supported subset is documented in README.md.
"""

import argparse
import difflib
import fnmatch
import json
import os
import re
import subprocess
import sys
from datetime import date, datetime
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import PurePosixPath, PureWindowsPath

__version__ = "0.4.0"

VALID_TYPES = {"string", "integer", "currency", "semver", "date"}
VALID_ROUNDING = {"floor-10", "floor-100", "floor-1000", "floor-1000-as-K"}
VALID_RELATIONS = {"equal", "floor"}
FLOOR_TYPES = {"integer", "currency"}

# The keys the manifest accepts at each level, as in schema/ssot.schema.json
# (every object there sets additionalProperties: false). A misspelled key is
# otherwise silently ignored, which turns off what it was meant to enable.
MANIFEST_KEYS = {"facts", "guard_skip_marker", "ignore_paths", "repos",
                 "budgets", "vendored"}
REPO_KEYS = {"path"}
FACT_KEYS = {"name", "type", "monotonic", "note", "freshness", "canonical",
             "copies", "guard"}
FRESHNESS_KEYS = {"owner", "max_age_days"}
LOCATOR_KEYS = {"file", "pattern", "json", "repo"}
COPY_KEYS = LOCATOR_KEYS | {"rounding", "relation", "max_gap_pct", "note"}
GUARD_KEYS = {"anchors", "superseded", "restated", "also_current", "paths",
              "exempt"}
CURRENCY_SYMBOLS = "$€£¥"

# File extensions discover scans (prose only — code/data are out of scope here).
DISCOVER_EXTS = {".md", ".html", ".htm", ".txt", ".rst"}
# Directories never worth scanning.
DISCOVER_SKIP_DIRS = {".git", "node_modules", "vendor", ".venv", "venv",
                      "__pycache__", "dist", "build", ".mypy_cache"}


# --------------------------------------------------------------------------- #
# Errors
# --------------------------------------------------------------------------- #
class ManifestError(Exception):
    """Raised for a malformed manifest. Carries an optional 1-based line no."""

    def __init__(self, message, lineno=None):
        self.lineno = lineno
        self.message = message
        super().__init__(f"line {lineno}: {message}" if lineno else message)


# --------------------------------------------------------------------------- #
# YAML-subset parser
#
# Supported subset (documented in README):
#   - block mappings  (key: value)
#   - block sequences (- item), items may be scalars or mappings
#   - nested blocks must be indented MORE than their key (strictly greater)
#   - scalars: bare, single-quoted ('' escapes a quote), double-quoted
#   - folded (>) and literal (|) block scalars
#   - full-line and trailing (# ...) comments, quote-aware
# Not supported: anchors/aliases, flow collections ({}, []), multi-doc (---),
# explicit tags, same-line-as-key sequences, complex keys.
# --------------------------------------------------------------------------- #
class LineDict(dict):
    """A dict that remembers the source line number of each key."""

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.lines = {}


def _strip_comment(line):
    """Remove a trailing `# ...` comment, respecting quoted strings.

    A `#` only starts a comment when it is at line start or preceded by
    whitespace and not inside quotes. Leading indentation is preserved.
    A quote only opens a quoted scalar where one can start: at the start of
    the line, or after whitespace that follows a key's ':' or a '- '. An
    apostrophe inside a plain value ("it's") is plain text. Inside double
    quotes a backslash escapes the next character; inside single quotes
    '' is an escaped quote.
    """
    out = []
    quote = None
    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if quote:
            out.append(ch)
            if quote == '"' and ch == "\\" and i + 1 < n:
                out.append(line[i + 1])
                i += 1
            elif ch == quote:
                if quote == "'" and line[i + 1:i + 2] == "'":
                    out.append("'")
                    i += 1
                else:
                    quote = None
        elif ch in "'\"" and _starts_scalar("".join(out)):
            quote = ch
            out.append(ch)
        elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
            break
        else:
            out.append(ch)
        i += 1
    return "".join(out).rstrip()


def _reject_flow(scalar, lineno):
    """Reject unquoted values that real YAML would read as something other
    than text: flow collections (`{a: 1}`, `[a, b]`), anchors and aliases,
    tags, and a sequence started on its key's line. Reading them as strings
    would silently change their meaning, so stop with a clear error."""
    s = scalar.strip()
    if (s.startswith("{") and s.endswith("}")) or \
            (s.startswith("[") and s.endswith("]")):
        kind = "mapping {...}" if s[0] == "{" else "list [...]"
        how = ("write one 'key: value' per line, indented under the key"
               if s[0] == "{" else "write one '- item' per line, indented "
               "under the key")
        raise ManifestError(f"flow-style {kind} is not supported: {how}. "
                            "To keep it as text (a regex, say), put it in "
                            "single quotes", lineno)
    quote_hint = "; put it in single quotes to keep it as text"
    if s[:1] in ("&", "*"):
        raise ManifestError("anchors and aliases (&name, *name) are not "
                            "supported" + quote_hint + " (a glob that starts "
                            "with '*', such as '*.lock', needs quotes)",
                            lineno)
    if s[:1] == "!":
        raise ManifestError("explicit tags (!tag) are not supported" +
                            quote_hint, lineno)
    if s == "-" or s.startswith("- "):
        raise ManifestError("a sequence item cannot start on its key's line: "
                            "put each '- item' on its own line, indented "
                            "under the key" + quote_hint, lineno)


def _scalar(text, lineno):
    """A value on a key or sequence line: `[]` and `{}` are the empty list
    and mapping, as in YAML; other flow collections are rejected."""
    s = text.strip()
    if s == "[]":
        return []
    if s == "{}":
        return LineDict()
    _reject_flow(s, lineno)
    return _unquote(s)


def _starts_scalar(prefix):
    """True when a quote after `prefix` would begin a scalar."""
    head = prefix.rstrip(" \t")
    if head.strip() == "":
        return True
    return head != prefix and head[-1] in ":-"


def _unquote(scalar):
    s = scalar.strip()
    if len(s) >= 2 and s[0] == s[-1] == "'":
        return s[1:-1].replace("''", "'")
    if len(s) >= 2 and s[0] == s[-1] == '"':
        return s[1:-1].replace('\\"', '"').replace("\\\\", "\\")
    return s


class _Parser:
    def __init__(self, text):
        # Keep raw physical lines; sequence parsing rewrites dashes in place.
        self.raw = text.split("\n")
        self.n = len(self.raw)
        self.pos = 0

    def _skip_blanks(self):
        while self.pos < self.n:
            if _strip_comment(self.raw[self.pos]).strip() == "":
                self.pos += 1
            else:
                return

    def _cur(self):
        """Return (lineno, indent, content) for the current significant line."""
        self._skip_blanks()
        if self.pos >= self.n:
            return None
        s = _strip_comment(self.raw[self.pos])
        indent = len(s) - len(s.lstrip(" "))
        if "\t" in s[:len(s) - len(s.lstrip(" \t"))]:
            raise ManifestError("tab in indentation (use spaces)", self.pos + 1)
        return (self.pos + 1, indent, s.strip())

    def parse(self):
        node = self.parse_node(0)
        self._skip_blanks()
        if self.pos < self.n:
            lineno = self.pos + 1
            raise ManifestError("unexpected content after top-level block",
                                lineno)
        return node

    def parse_node(self, min_indent):
        cur = self._cur()
        if cur is None:
            return None
        _, indent, content = cur
        if indent < min_indent:
            return None
        if content == "-" or content.startswith("- "):
            return self.parse_seq(indent)
        return self.parse_map(indent)

    def parse_map(self, indent):
        d = LineDict()
        while True:
            cur = self._cur()
            if cur is None:
                break
            lineno, ind, content = cur
            if ind < indent:
                break
            if ind > indent:
                raise ManifestError("unexpected indentation", lineno)
            if content.startswith("- "):
                raise ManifestError("sequence item where a mapping key was "
                                    "expected", lineno)
            m = re.match(r"^([^:\s][^:]*?):(?:\s+(.*))?$", content)
            if not m:
                raise ManifestError(f"expected 'key: value', got {content!r}",
                                    lineno)
            key = m.group(1).strip()
            valpart = (m.group(2) or "").strip()
            if key in d:
                raise ManifestError(f"duplicate key {key!r}", lineno)
            self.pos += 1  # consume the key line
            d.lines[key] = lineno
            if valpart in (">", "|", ">-", "|-", ">+", "|+"):
                d[key] = self.parse_block_scalar(indent, valpart[0])
            elif valpart == "":
                nxt = self._cur()
                if nxt and nxt[1] > indent:
                    d[key] = self.parse_node(indent + 1)
                else:
                    d[key] = None
            else:
                d[key] = _scalar(valpart, lineno)
        return d

    def parse_seq(self, indent):
        items = []
        while True:
            cur = self._cur()
            if cur is None:
                break
            lineno, ind, content = cur
            if ind < indent or not (content == "-" or content.startswith("- ")):
                break
            if ind > indent:
                raise ManifestError("unexpected indentation in sequence",
                                    lineno)
            after = content[1:].strip()
            if after == "":
                self.pos += 1
                nxt = self._cur()
                if nxt and nxt[1] > indent:
                    items.append(self.parse_node(indent + 1))
                else:
                    items.append(None)
            elif re.match(r"^[\w.\-]+:(\s|$)", after):
                # Inline mapping start: blank out the dash and reparse the line
                # as a mapping whose first key sits just past the dash.
                line = self.raw[self.pos]
                dash_col = len(line) - len(line.lstrip(" "))
                self.raw[self.pos] = line[:dash_col] + " " + line[dash_col + 1:]
                map_indent = len(self.raw[self.pos]) - \
                    len(self.raw[self.pos].lstrip(" "))
                items.append(self.parse_map(map_indent))
            else:
                self.pos += 1
                items.append(_scalar(after, lineno))
        return items

    def parse_block_scalar(self, key_indent, style):
        """Collect lines indented past key_indent. `>` folds, `|` keeps breaks."""
        lines = []
        block_indent = None
        while self.pos < self.n:
            raw = self.raw[self.pos]
            if raw.strip() == "":
                lines.append("")
                self.pos += 1
                continue
            ind = len(raw) - len(raw.lstrip(" "))
            if ind <= key_indent:
                break
            if block_indent is None:
                block_indent = ind
            lines.append(raw[block_indent:])
            self.pos += 1
        while lines and lines[-1] == "":
            lines.pop()
        if style == "|":
            return "\n".join(lines)
        # folded: blank lines become breaks, runs of text join with a space
        out, buf = [], []
        for ln in lines:
            if ln == "":
                if buf:
                    out.append(" ".join(buf))
                    buf = []
                out.append("")
            else:
                buf.append(ln.strip())
        if buf:
            out.append(" ".join(buf))
        return " ".join(p for p in out if p != "").strip()


def parse_manifest(text):
    """Parse manifest text into nested LineDict/list/str. Raises ManifestError."""
    # A UTF-8 byte order mark (written by some Windows editors) would
    # otherwise become part of the first key.
    if text.startswith("\ufeff"):
        text = text[1:]
    parser = _Parser(text)
    result = parser.parse()
    if result is None:
        raise ManifestError("empty manifest")
    if not isinstance(result, dict):
        raise ManifestError("top level must be a mapping with a 'facts:' key")
    return result


def load_manifest(path):
    if not os.path.isfile(path):
        raise ManifestError(f"manifest not found: {path}")
    try:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
    except UnicodeDecodeError as exc:
        raise ManifestError(f"manifest is not valid UTF-8: {exc.reason} "
                            f"at byte {exc.start}") from None
    except OSError as exc:
        raise ManifestError(f"cannot read manifest: {exc.strerror or exc}") \
            from None
    return parse_manifest(text)


# --------------------------------------------------------------------------- #
# Schema validation (stdlib re-implementation of schema/ssot.schema.json)
# --------------------------------------------------------------------------- #
def _non_string_values(manifest, line_of):
    """Report a mapping or list where the manifest requires a string."""
    errors = []

    def need_str(node, key, where):
        value = node.get(key)
        if isinstance(value, (dict, list)):
            ln = line_of(node, key)
            msg = f"{where}.{key}: must be a string, not a nested block"
            errors.append(f"line {ln}: {msg}" if ln else msg)

    ignore = manifest.get("ignore_paths")
    if isinstance(ignore, list) and not all(
            isinstance(g, str) for g in ignore):
        ln = line_of(manifest, "ignore_paths")
        msg = "ignore_paths: every entry must be a glob string"
        errors.append(f"line {ln}: {msg}" if ln else msg)

    need_str(manifest, "guard_skip_marker", "manifest")
    repos = manifest.get("repos")
    if isinstance(repos, dict):
        for rname, rdef in repos.items():
            if isinstance(rdef, dict):
                need_str(rdef, "path", f"repos.{rname}")

    for section, fields in (
            ("budgets", ("name", "note", "combine", "part", "level")),
            ("vendored", ("name", "note", "local_section", "sha256"))):
        rows = manifest.get(section)
        for i, row in enumerate(rows if isinstance(rows, list) else []):
            if not isinstance(row, dict):
                continue
            where = f"{section}[{i}]"
            for key in fields:
                need_str(row, key, where)
            up = row.get("upstream")
            if section == "vendored" and isinstance(up, dict):
                for key in ("file", "repo", "sha256"):
                    need_str(up, key, where + ".upstream")

    facts = manifest.get("facts")
    for i, fact in enumerate(facts if isinstance(facts, list) else []):
        if not isinstance(fact, dict):
            continue
        where = f"facts[{i}]"
        need_str(fact, "name", where)
        need_str(fact, "type", where)
        locators = [("canonical", fact.get("canonical"))]
        copies = fact.get("copies")
        locators += [(f"copies[{j}]", cp) for j, cp in
                     enumerate(copies if isinstance(copies, list) else [])]
        for label, loc in locators:
            if isinstance(loc, dict):
                for key in ("file", "pattern", "rounding", "repo", "json",
                            "relation"):
                    need_str(loc, key, f"{where}.{label}")
    return errors


def _unknown_keys(manifest, line_of):
    """Report keys the schema does not define, naming the closest valid key."""
    errors = []

    def check(node, allowed, where):
        if not isinstance(node, dict):
            return
        for key in node:
            if key in allowed:
                continue
            close = difflib.get_close_matches(str(key), sorted(allowed), n=1)
            hint = f" (did you mean {close[0]!r}?)" if close else ""
            ln = line_of(node, key)
            msg = (f"{where}: unknown key {key!r}{hint}; allowed: "
                   f"{', '.join(sorted(allowed))}")
            errors.append(f"line {ln}: {msg}" if ln else msg)

    check(manifest, MANIFEST_KEYS, "manifest")
    repos = manifest.get("repos")
    if isinstance(repos, dict):
        for rname, rdef in repos.items():
            check(rdef, REPO_KEYS, f"repos.{rname}")
    facts = manifest.get("facts")
    for i, fact in enumerate(facts if isinstance(facts, list) else []):
        if not isinstance(fact, dict):
            continue
        name = fact.get("name") if isinstance(fact.get("name"), str) and \
            fact.get("name") else f"facts[{i}]"
        check(fact, FACT_KEYS, name)
        check(fact.get("freshness"), FRESHNESS_KEYS, f"{name}.freshness")
        check(fact.get("canonical"), LOCATOR_KEYS, f"{name}.canonical")
        check(fact.get("guard"), GUARD_KEYS, f"{name}.guard")
        copies = fact.get("copies")
        for j, cp in enumerate(copies if isinstance(copies, list) else []):
            check(cp, COPY_KEYS, f"{name}.copies[{j}]")
    return errors


def validate_manifest(manifest):
    """Return a list of human-readable error strings ([] means valid)."""
    errors = []

    def line_of(d, key):
        return getattr(d, "lines", {}).get(key)

    def err(msg, node=None, key=None):
        ln = line_of(node, key) if node is not None and key is not None else None
        errors.append(f"line {ln}: {msg}" if ln else msg)

    if not isinstance(manifest, dict):
        return ["top level must be a mapping"]

    # The checks below (and check itself) treat these values as strings; a
    # nested block in their place would raise TypeError instead of failing
    # validation with exit 2.
    shape_errors = _non_string_values(manifest, line_of)
    if shape_errors:
        return shape_errors

    errors.extend(_unknown_keys(manifest, line_of))

    ignore = manifest.get("ignore_paths")
    if ignore is not None and not isinstance(ignore, list):
        err("ignore_paths must be a list of glob strings", manifest,
            "ignore_paths")

    marker = manifest.get("guard_skip_marker")
    if marker is not None:
        try:
            re.compile(str(marker))
        except re.error as exc:
            err(f"guard_skip_marker: invalid regex ({exc})", manifest,
                "guard_skip_marker")

    repos = manifest.get("repos")
    repo_names = set()
    if repos is not None:
        if not isinstance(repos, dict):
            err("repos must be a mapping of repo name to {path}", manifest,
                "repos")
        else:
            for rname, rdef in repos.items():
                if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", rname):
                    err(f"repos: name {rname!r} must be letters, digits, "
                        "'.', '_' or '-'", repos, rname)
                if rdef is not None and not isinstance(rdef, dict):
                    err(f"repos.{rname}: must be a mapping (e.g. "
                        "{path: ../name}) or empty", repos, rname)
                repo_names.add(rname)

    if manifest.get("budgets") is not None:
        errors.extend(validate_budgets(manifest["budgets"]))
    if manifest.get("vendored") is not None:
        errors.extend(validate_vendored(manifest["vendored"], repo_names))
    other_checks = bool(manifest.get("budgets") or manifest.get("vendored"))

    facts = manifest.get("facts")
    if facts is None:
        if not other_checks and ("budgets" in manifest or "vendored" in manifest):
            err("empty manifest — supply at least one fact, budget or vendored file")
        elif not other_checks:
            err("missing required key 'facts' (or 'budgets' / 'vendored')",
                manifest, "facts")
        return errors
    if not isinstance(facts, list):
        err("'facts' must be a list", manifest, "facts")
        return errors
    if not facts and not other_checks:
        err("'facts' is empty — nothing to check", manifest, "facts")

    seen_names = {}
    for i, fact in enumerate(facts):
        where = f"facts[{i}]"
        if not isinstance(fact, dict):
            errors.append(f"{where}: each fact must be a mapping")
            continue
        name = fact.get("name")
        if not name:
            err(f"{where}: missing 'name'", fact, "name")
            name = where
        else:
            if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", name):
                err(f"{where}: name {name!r} should be kebab-case", fact, "name")
            if name in seen_names:
                err(f"duplicate fact name {name!r} (first at line "
                    f"{seen_names[name]})", fact, "name")
            seen_names[name] = line_of(fact, "name")

        ftype = fact.get("type", "string")
        if ftype not in VALID_TYPES:
            err(f"{name}: type {ftype!r} not one of {sorted(VALID_TYPES)}",
                fact, "type")

        mono = fact.get("monotonic")
        if mono is not None and str(mono).lower() not in ("true", "false"):
            err(f"{name}: monotonic must be true/false", fact, "monotonic")

        fresh = fact.get("freshness")
        if fresh is not None:
            if not isinstance(fresh, dict):
                err(f"{name}: freshness must be a mapping {{owner, max_age_days}}",
                    fact, "freshness")
            else:
                if not fresh.get("owner"):
                    err(f"{name}: freshness.owner is required", fresh, "owner")
                mad = fresh.get("max_age_days")
                if mad is None or not re.fullmatch(r"\d+", str(mad)):
                    err(f"{name}: freshness.max_age_days must be an integer",
                        fresh, "max_age_days")

        canon = fact.get("canonical")
        if not isinstance(canon, dict):
            err(f"{name}: missing 'canonical' mapping", fact, "canonical")
        else:
            _check_locator(canon, f"{name}.canonical", errors, line_of,
                           repo_names)

        guard = fact.get("guard")
        if guard is not None:
            _check_guard(guard, name, errors, line_of)

        copies = fact.get("copies")
        if copies is None and guard is None:
            err(f"{name}: missing 'copies' list (or a 'guard' block)", fact,
                "copies")
        elif copies is None:
            pass  # a guarded fact with no copies: pointer-only
        elif not isinstance(copies, list):
            err(f"{name}: 'copies' must be a list", fact, "copies")
        elif not copies and guard is None:
            err(f"{name}: 'copies' is empty — a fact with no copies cannot "
                "drift; remove it, add copies, or add a 'guard'", fact,
                "copies")
        else:
            for j, cp in enumerate(copies):
                if not isinstance(cp, dict):
                    errors.append(f"{name}.copies[{j}]: must be a mapping")
                    continue
                _check_locator(cp, f"{name}.copies[{j}]", errors, line_of,
                               repo_names)
                rnd = cp.get("rounding")
                if rnd is not None and rnd not in VALID_ROUNDING:
                    err(f"{name}.copies[{j}]: rounding {rnd!r} not one of "
                        f"{sorted(VALID_ROUNDING)}", cp, "rounding")
                rel = cp.get("relation")
                if rel is not None and rel not in VALID_RELATIONS:
                    err(f"{name}.copies[{j}]: relation {rel!r} not one of "
                        f"{sorted(VALID_RELATIONS)}", cp, "relation")
                if rel == "floor":
                    if ftype not in FLOOR_TYPES:
                        err(f"{name}.copies[{j}]: relation floor needs type "
                            f"integer or currency (fact is {ftype!r})", cp,
                            "relation")
                    if rnd is not None:
                        err(f"{name}.copies[{j}]: relation floor and "
                            "rounding cannot be combined; a floor already "
                            "allows a lower value", cp, "rounding")
                gap = cp.get("max_gap_pct")
                if gap is not None:
                    if rel != "floor":
                        err(f"{name}.copies[{j}]: max_gap_pct needs "
                            "relation: floor", cp, "max_gap_pct")
                    elif not re.fullmatch(r"\d+(?:\.\d*)?|\.\d+",
                                          str(gap)) or \
                            not 0 < Decimal(str(gap)) < 100:
                        err(f"{name}.copies[{j}]: max_gap_pct must be a "
                            "number between 0 and 100", cp, "max_gap_pct")
    return errors


def _check_guard(guard, name, errors, line_of):
    """Validate a fact's `guard` block (superseded / restated scans)."""
    def err(msg, node, key):
        ln = line_of(node, key)
        errors.append(f"line {ln}: {msg}" if ln else msg)

    if not isinstance(guard, dict):
        errors.append(f"{name}.guard: must be a mapping")
        return
    anchors = guard.get("anchors")
    if not isinstance(anchors, list) or not anchors or \
            not all(isinstance(a, str) and a.strip() for a in anchors):
        err(f"{name}.guard: 'anchors' must be a non-empty list of words — "
            "a value is only reported on a line that also names the fact",
            guard, "anchors")
    for key in ("superseded", "also_current", "paths", "exempt"):
        val = guard.get(key)
        if val is not None and (not isinstance(val, list) or
                                not all(isinstance(v, str) for v in val)):
            err(f"{name}.guard.{key}: must be a list of strings", guard, key)
    restated = guard.get("restated")
    if restated is not None and str(restated).lower() not in ("true",
                                                              "false"):
        err(f"{name}.guard.restated: must be true/false", guard, "restated")
    restated_on = str(restated).lower() == "true"
    if not guard.get("superseded") and not restated_on:
        err(f"{name}.guard: nothing to scan for — give 'superseded' values, "
            "'restated: true', or both", guard, "superseded")
    if guard.get("also_current") and not restated_on:
        err(f"{name}.guard.also_current: only used with 'restated: true'",
            guard, "also_current")


def _is_absolute_any_os(path):
    """True if a manifest path is absolute or drive-anchored on ANY OS.

    Manifest paths are portable input, so this must not depend on the host:
    os.path.isabs('/x') is False on Windows from Python 3.13, and
    os.path.isabs('C:/x') is False on POSIX. 'C:x' (drive-relative) and
    '\\\\server\\share' are rejected too.
    """
    return (PurePosixPath(path).is_absolute() or
            bool(PureWindowsPath(path).anchor))


def _check_locator(loc, where, errors, line_of, repo_names=()):
    """Validate a {file, pattern[, repo]} block."""
    def err(msg, key):
        ln = line_of(loc, key)
        errors.append(f"line {ln}: {msg}" if ln else msg)

    repo = loc.get("repo")
    if repo is not None:
        if repo not in repo_names:
            err(f"{where}: repo {repo!r} is not declared under top-level "
                "'repos'", "repo")
        f = str(loc.get("file") or "")
        if _is_absolute_any_os(f) or ".." in f.replace("\\", "/").split("/"):
            err(f"{where}: with 'repo', 'file' must be a path inside that "
                "repo (no absolute path, no '..')", "file")
        elif any(ch in f for ch in "*?["):
            err(f"{where}: globs are not supported in another repo", "file")

    if not loc.get("file"):
        err(f"{where}: missing 'file'", "file")
    jpath = loc.get("json")
    pat = loc.get("pattern")
    if jpath is not None and pat is not None:
        err(f"{where}: give 'pattern' or 'json', not both", "json")
        return
    if jpath is not None:
        try:
            parse_json_path(jpath)
        except ValueError as exc:
            err(f"{where}: {exc}", "json")
        return
    if not pat:
        err(f"{where}: missing 'pattern' (or 'json')", "pattern")
        return
    try:
        compiled = re.compile(pat)
    except re.error as exc:
        err(f"{where}: invalid regex ({exc})", "pattern")
        return
    if compiled.groups != 1:
        err(f"{where}: pattern must have exactly one capture group "
            f"(found {compiled.groups}) — wrap the value in parentheses",
            "pattern")


# --------------------------------------------------------------------------- #
# Value normalization & comparison
# --------------------------------------------------------------------------- #
_DATE_FORMATS = (
    "%Y-%m-%d", "%Y/%m/%d", "%m/%d/%Y", "%d/%m/%Y",
    "%B %d, %Y", "%b %d, %Y", "%B %d %Y", "%b %d %Y",
    "%d %B %Y", "%d %b %Y", "%Y.%m.%d",
)


def _strip_trailing_plus(value):
    v = value.strip()
    return v[:-1].strip() if v.endswith("+") else v


def _decimal_text(number):
    """Exact plain digits, independent of the decimal arithmetic context."""
    if not number:
        return "0"
    text = format(number, "f")
    return text.rstrip("0").rstrip(".") if "." in text else text


def normalize_value(value, ftype):
    """Normalize a captured string for comparison. Raises ValueError if the
    value cannot be interpreted under the declared type."""
    v = _strip_trailing_plus(value)
    if ftype == "string":
        return v
    if ftype == "integer":
        n = re.sub(r"[,_\s]", "", v)
        if not re.fullmatch(r"-?\d+", n):
            raise ValueError(f"not an integer: {value!r}")
        return str(int(n))
    if ftype == "currency":
        n = v.lstrip(CURRENCY_SYMBOLS).strip()
        n = re.sub(r"[,_\s]", "", n)
        if not re.fullmatch(r"-?\d+(?:\.\d+)?", n):
            raise ValueError(f"not a currency amount: {value!r}")
        return _decimal_text(Decimal(n))
    if ftype == "semver":
        s = v.lstrip("vV")
        # Pre-release and build parts ("-rc.1", "+build.5") need a dotted core,
        # so a date such as 2026-07-13 is not read as a version.
        ids = r"[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*"
        if not re.fullmatch(r"\d+(?:\.\d+)*(?:\.[0-9xX*]+)?|"
                            rf"\d+(?:\.\d+)+(?:-{ids})?(?:\+{ids})?", s):
            raise ValueError(f"not a semver: {value!r}")
        return s
    if ftype == "date":
        for fmt in _DATE_FORMATS:
            try:
                return datetime.strptime(v, fmt).strftime("%Y-%m-%d")
            except ValueError:
                continue
        raise ValueError(f"unrecognized date format: {value!r}")
    raise ValueError(f"unknown type: {ftype!r}")


def _as_int(value):
    n = re.sub(r"[,_\s]", "", _strip_trailing_plus(value).lstrip(CURRENCY_SYMBOLS))
    if not re.fullmatch(r"-?\d+", n):
        raise ValueError(f"not an integer for rounding: {value!r}")
    return int(n)


def values_match(canonical, copy, ftype="string", rounding=None):
    """Return (matched: bool, detail: str). detail describes an unparseable
    side when matched is False for a reason other than a plain mismatch."""
    if rounding:
        try:
            ci, co = _as_int(canonical), _as_int(copy)
        except ValueError as exc:
            return False, str(exc)
        if rounding == "floor-10":
            return ci - ci % 10 == co, ""
        if rounding == "floor-100":
            return ci - ci % 100 == co, ""
        if rounding == "floor-1000":
            return ci - ci % 1000 == co, ""
        if rounding == "floor-1000-as-K":
            return ci // 1000 == co, ""
        return False, f"unknown rounding {rounding!r}"
    try:
        cn = normalize_value(canonical, ftype)
        co = normalize_value(copy, ftype)
    except ValueError as exc:
        return False, str(exc)
    return cn == co, ""


_MAGNITUDE = {"k": 1_000, "m": 1_000_000, "b": 1_000_000_000}


def _floor_number(value):
    """Parse a floor's number: separators, a currency symbol, a trailing '+'
    and a K/M/B magnitude suffix ('13.4K+' -> 13400). Floors are written for
    readers, so the suffix is allowed here and nowhere else."""
    v = _strip_trailing_plus(value).lstrip(CURRENCY_SYMBOLS).strip()
    v = re.sub(r"[,_\s]", "", v)
    m = re.fullmatch(r"(-?\d+(?:\.\d+)?)([kKmMbB]?)", v)
    if not m:
        raise ValueError(f"not a number: {value!r}")
    n = Fraction(Decimal(m.group(1))) * _MAGNITUDE.get(m.group(2).lower(), 1)
    if n < 0:
        raise ValueError(f"floor values must be zero or positive, got "
                         f"{value!r}")
    return n


def compare_floor(canonical, copy, max_gap_pct=None):
    """Check a floor copy ('80+ episodes') against the exact canonical.

    A floor may never exceed the canonical (overstated), and, when
    max_gap_pct is set, may not trail it by more than that percentage
    (lagging). Returns (ok, direction, detail).
    """
    try:
        cn, co = _floor_number(canonical), _floor_number(copy)
    except ValueError as exc:
        return False, None, str(exc)
    if co > cn:
        return False, "overstated", (f"floor {copy.strip()!r} is above the "
                                     f"canonical {canonical.strip()!r}")
    # Both values are >= 0 here. With a zero canonical the only floor that
    # is not above it is 0, which has no gap, so the gap check needs cn > 0.
    if max_gap_pct is not None and cn > 0:
        gap = (cn - co) / cn * 100
        limit = Fraction(Decimal(str(max_gap_pct)))
        if gap > limit:
            display = f"{float(gap):.1f}"
            if Fraction(display) <= limit:
                display = f"more than {max_gap_pct}"
            return False, "floor_lagging", (
                f"floor {copy.strip()!r} is {display}% below the canonical "
                f"{canonical.strip()!r} (allowed {max_gap_pct}%)")
    return True, None, ""


# --------------------------------------------------------------------------- #
# JSON locators. `json: a.b.0.c` reads a scalar; a final `#` segment reads the
# length of the list or object it follows (`episodes.#`).
# --------------------------------------------------------------------------- #
def parse_json_path(path):
    """Split a json path into segments. Raises ValueError when malformed."""
    if not isinstance(path, str) or not path.strip():
        raise ValueError("json path is empty")
    segs = path.split(".")
    for i, seg in enumerate(segs):
        if not seg:
            raise ValueError(f"empty segment in json path {path!r}")
        if seg == "#" and i != len(segs) - 1:
            raise ValueError(f"'#' (length) must be the last segment in "
                             f"{path!r}")
        if seg != "#" and "#" in seg:
            raise ValueError(f"'#' must be its own segment in {path!r}")
    if segs == ["#"]:
        raise ValueError(f"'#' (length) needs a list or object before it, "
                         f"e.g. 'episodes.#', not {path!r}")
    return segs


def _json_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def _json_decimal(text):
    number = Decimal(text)
    # Do not expand an arbitrarily large exponent to a string of zeroes.
    if not number.is_finite() or abs(number.adjusted()) > 10000:
        raise ValueError("invalid or out-of-range number")
    return number


def _json_scalar(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, (float, Decimal)):
        return _decimal_text(Decimal(str(value)))
    if isinstance(value, str):
        return value
    return None


def extract_json(content, path):
    """Return (value, line, error). The line is approximate: where the last
    named key first appears."""
    try:
        # json.loads rejects a leading UTF-8 byte order mark, which some
        # Windows tools write. Dropping it keeps line numbers unchanged.
        node = json.loads(content[1:] if content.startswith("\ufeff")
                          else content, parse_float=_json_decimal,
                          parse_constant=_json_decimal,
                          object_pairs_hook=_json_object)
    except (ValueError, InvalidOperation, RecursionError) as exc:
        return None, None, f"not valid JSON ({exc.__class__.__name__})"
    segs = parse_json_path(path)
    walked = []
    for seg in segs:
        if seg == "#":
            if not isinstance(node, (list, dict)):
                return None, None, f"'{'.'.join(walked)}' has no length"
            node = len(node)
            break
        if isinstance(node, dict) and seg in node:
            node = node[seg]
        elif isinstance(node, list) and re.fullmatch(r"\d+", seg):
            try:
                node = node[int(seg)]
            except (IndexError, ValueError):
                return None, None, f"json path not found: {path} (at {seg!r})"
        else:
            return None, None, f"json path not found: {path} (at {seg!r})"
        walked.append(seg)
    value = _json_scalar(node)
    if value is None:
        return None, None, f"json path {path} is a list or object, not a " \
                           "value (end it with '#' for its length)"
    line = None
    keys = [w for w in walked if not w.isdigit()]
    if keys:
        m = re.search(r'"' + re.escape(keys[-1]) + r'"\s*:', content)
        if m:
            line = content.count("\n", 0, m.start()) + 1
    return value, line, None


def extract_locator(content, loc):
    """Return (value, line, match_count, error) for a pattern or json
    locator. value is None when nothing was extracted."""
    if loc.get("json") is not None:
        value, line, error = extract_json(content, loc["json"])
        return value, line, (1 if value is not None else 0), error
    value, line, count = extract(content, loc["pattern"])
    return value, line, count, None


# --------------------------------------------------------------------------- #
# Capture-group extraction
# --------------------------------------------------------------------------- #
def _extract_details(content, pattern):
    """Return the first captured value, its location, and the match count."""
    compiled = re.compile(pattern)
    matches = list(compiled.finditer(content))
    if not matches:
        return None, None, 0, None, None
    first = matches[0]
    start, end = first.span(1)
    lineno = content.count("\n", 0, start) + 1
    return first.group(1), lineno, len(matches), start, end


def extract(content, pattern):
    """Return (value, lineno, match_count). value/lineno are None if no match.

    Uses the FIRST match; match_count > 1 signals an ambiguous pattern.
    Patterns are matched against the whole file content (not line by line).
    The line identifies the captured value, which may be below the beginning
    of a multiline match.
    """
    value, line, count, _, _ = _extract_details(content, pattern)
    return value, line, count


# --------------------------------------------------------------------------- #
# Path handling
# --------------------------------------------------------------------------- #
def _resolve(root, relpath):
    return os.path.normpath(os.path.join(root, relpath))


def is_cross_repo(root, relpath):
    """True when the path escapes the repo root (sibling clone or absolute)."""
    if os.path.isabs(relpath):
        return True
    target = os.path.abspath(_resolve(root, relpath))
    root_abs = os.path.abspath(root)
    return os.path.commonpath([target, root_abs]) != root_abs


def _matches_any_glob(relpath, globs):
    rp = relpath.replace(os.sep, "/")
    for g in globs or []:
        if fnmatch.fnmatch(rp, g) or fnmatch.fnmatch(os.path.basename(rp), g):
            return True
    return False


def _inside(path, root):
    try:
        return os.path.commonpath([path, root]) == root
    except ValueError:  # different Windows drives
        return False


def _expand_copy_files(root, relpath, ignore_paths, escaped=None):
    """Expand a possibly-globbed copy path into concrete relative paths.

    A glob that matches no checkable file yields the glob itself, so the
    copy is reported as a missing file (stale entry) instead of vanishing
    from the check and letting the fact pass as in sync.

    A match that a symlink resolves outside the repo root is never returned;
    it is appended to `escaped` (when given) so `check` can report it.
    """
    if any(ch in relpath for ch in "*?[") and not is_cross_repo(root, relpath):
        import glob as _glob
        hits = sorted(_glob.glob(_resolve(root, relpath), recursive=True))
        real_root = os.path.realpath(root)
        rels, outside = [], []
        for h in hits:
            if not os.path.isfile(h):
                continue
            rel = os.path.relpath(h, root).replace(os.sep, "/")
            if _matches_any_glob(rel, ignore_paths):
                continue
            if _inside(os.path.realpath(h), real_root):
                rels.append(rel)
            else:
                outside.append(rel)
        if escaped is not None:
            escaped.extend(outside)
        return rels or ([] if outside else [relpath])
    return [relpath]


def _read_file(path):
    try:
        with open(path, encoding="utf-8") as fh:
            return fh.read()
    except (OSError, UnicodeDecodeError):
        return None


# --------------------------------------------------------------------------- #
# Cross-repo sibling access. Never edits a sibling; `--fetch` updates its
# remote-tracking refs and nothing else.
# --------------------------------------------------------------------------- #
# A sibling repo's local config is not trusted. These settings make git run
# commands; every git call turns them off. Filter and diff drivers are named
# per repo, so _git blanks whichever ones the repo's config defines.
_GIT_SAFE_CONFIG = (
    "core.fsmonitor=false",
    f"core.hooksPath={os.devnull}",
    "gc.auto=0",
    "maintenance.auto=false",
    "log.showSignature=false",
    "protocol.ext.allow=never",
)
_GIT_DRIVER_KEYS = {
    "filter": ("clean", "smudge", "process"),
    "diff": ("textconv", "command"),
}


def _git_env():
    return dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_TERMINAL_PROMPT="0")


def _git_drivers(cwd):
    """(section, name) of every filter and diff driver the repo's config
    defines. Reading config runs nothing."""
    try:
        out = subprocess.run(
            ["git", "config", "-z", "--name-only", "--get-regexp",
             r"^(filter|diff)\."],
            cwd=cwd, capture_output=True, text=True, timeout=30,
            env=_git_env())
        # -z: a driver name may contain whitespace.
        names = out.stdout.split("\0") if out.returncode == 0 else []
    except (OSError, subprocess.SubprocessError):
        names = []
    drivers = set()
    for name in names:
        section, _, rest = name.partition(".")
        driver = rest.rpartition(".")[0]
        if section in _GIT_DRIVER_KEYS and driver:
            drivers.add((section, driver))
    return drivers


def _git_safe_args(cwd):
    """`-c` overrides that stop the repo's config from running commands."""
    args = []
    for item in _GIT_SAFE_CONFIG:
        args += ["-c", item]
    for section, driver in sorted(_git_drivers(cwd)):
        for key in _GIT_DRIVER_KEYS[section]:
            args += ["-c", f"{section}.{driver}.{key}="]
        if section == "filter":
            args += ["-c", f"filter.{driver}.required=false"]
    return args


def _git(args, cwd):
    try:
        # surrogateescape: `-z` output carries raw, possibly non-UTF-8 paths.
        out = subprocess.run(["git"] + _git_safe_args(cwd) + args, cwd=cwd,
                             capture_output=True, text=True, timeout=30,
                             encoding="utf-8", errors="surrogateescape",
                             env=_git_env())
    except (OSError, subprocess.SubprocessError):
        return None
    if out.returncode != 0:
        return None
    return out.stdout


def _sibling_repo_root(path):
    d = path if os.path.isdir(path) else os.path.dirname(path)
    top = _git(["rev-parse", "--show-toplevel"], d)
    return top.strip() if top else None


def _remote_tracking_ref(repo_root):
    """Name of the sibling's remote-tracking ref, or None if it has none.

    Tries the checked-out branch's upstream first, then `origin/HEAD`. Don't
    assume the latter exists: `git clone` writes refs/remotes/origin/HEAD, but
    `git remote add` + `git fetch` does not, and hardcoding it made a repo with
    a perfectly good origin/main look unverifiable.
    """
    head = _git(["symbolic-ref", "--quiet", "--short", "HEAD"], repo_root)
    if head:
        up = _git(["rev-parse", "--abbrev-ref",
                   f"{head.strip()}@{{upstream}}"], repo_root)
        if up and up.strip():
            return up.strip()
    origin_head = _git(["symbolic-ref", "--quiet",
                        "refs/remotes/origin/HEAD"], repo_root)
    if origin_head and origin_head.strip():
        return origin_head.strip().split("refs/remotes/")[-1]
    return None


def _only_filtered_changes(entries, repo_root):
    """True when every `status -z` entry is an unstaged change to a file
    that goes through one of the repo's clean filters. With those filters
    off (see `_git_safe_args`), such a file can look modified when it is not
    (git-lfs, say), so the change is unconfirmed."""
    if any(not e.startswith(" M ") for e in entries):
        return False
    drivers = {d for sec, d in _git_drivers(repo_root) if sec == "filter"}
    if not drivers:
        return False
    paths = [e[3:] for e in entries]
    out = _git(["check-attr", "-z", "filter", "--"] + paths, repo_root)
    if out is None:
        return False
    fields = out.split("\0")
    values = fields[2::3][:len(paths)]
    return len(values) == len(paths) and all(v in drivers for v in values)


def _working_tree_source(repo_root):
    """Describe the exact sibling checkout used for a local cross-repo read.

    Cross-repo checks deliberately read the working tree unless ``--fetch`` is
    requested. Make that choice auditable: a parked feature branch or dirty
    checkout must never be presented as an unlabeled statement about the repo.
    """
    branch_out = _git(["symbolic-ref", "--quiet", "--short", "HEAD"],
                      repo_root)
    branch = branch_out.strip() if branch_out and branch_out.strip() \
        else "detached HEAD"
    sha_out = _git(["rev-parse", "--short", "HEAD"], repo_root)
    sha = sha_out.strip() if sha_out and sha_out.strip() else "unknown SHA"

    warnings = []
    origin_head = _git(["symbolic-ref", "--quiet",
                        "refs/remotes/origin/HEAD"], repo_root)
    if origin_head and origin_head.strip():
        default_ref = origin_head.strip().split("refs/remotes/")[-1]
        default_branch = default_ref.split("/", 1)[-1]
        if branch != default_branch:
            warnings.append(f"non-default branch; default is {default_ref}")

    # --no-optional-locks: plain `status` refreshes stale stat data and
    # rewrites .git/index (taking index.lock); a label must not write.
    status = _git(["--no-optional-locks", "status", "--porcelain", "-z",
                   "--no-renames", "--untracked-files=normal"], repo_root)
    entries = [e for e in (status or "").split("\0") if e]
    if entries:
        if _only_filtered_changes(entries, repo_root):
            warnings.append("possibly dirty working tree (the repo's git "
                            "filters were not run)")
        else:
            warnings.append("dirty working tree")

    warning = f"; WARNING: {'; '.join(warnings)}" if warnings else ""
    return f"local {branch} ({sha}{warning})"


def _remote_snapshot(repo_root):
    """Fetch once and pin all reads in this manifest to the same commit."""
    # A failed fetch (offline, auth, no remote) leaves whatever was already on
    # disk. Track it so a stale mirror can't be labelled as freshly fetched.
    fetched = _git(["fetch", "--quiet"], repo_root) is not None
    ref = _remote_tracking_ref(repo_root)
    if not ref:
        return None, "unverified (sibling has no remote-tracking ref)"
    revision = _git(["rev-parse", "--verify", "--quiet", ref + "^{commit}"],
                    repo_root)
    if not revision or not revision.strip():
        return None, f"unverified ({ref} not present locally)"
    commit = revision.strip()
    tip = _git(["log", "-1", "--format=%cs", commit], repo_root)
    asof = f" @ {tip.strip()}" if tip and tip.strip() else ""
    stale = "" if fetched else " (fetch failed; local mirror may be stale)"
    return commit, f"remote {ref}{asof} ({commit[:12]}){stale}"


class _SiblingReader:
    """Scope Git metadata to one manifest check. No cross-run cache.

    Working-tree reads remain live. With --fetch, update only tracking refs
    and FETCH_HEAD, then read blobs by immutable SHA even if the branch moves.
    """

    def __init__(self, fetch):
        self.fetch = fetch
        self.roots = {}
        self.snapshots = {}

    def read(self, abspath):
        directory = abspath if os.path.isdir(abspath) else os.path.dirname(abspath)
        if directory not in self.roots:
            self.roots[directory] = _sibling_repo_root(abspath)
        root = self.roots[directory]
        if not root:
            return _read_file(abspath), "local (not a git repo)"
        if root not in self.snapshots:
            self.snapshots[root] = (_remote_snapshot(root) if self.fetch else
                                    (None, _working_tree_source(root)))
        commit, source = self.snapshots[root]
        if not self.fetch:
            return _read_file(abspath), source
        if commit is None:
            return None, source
        rel = os.path.relpath(abspath, root).replace(os.sep, "/")
        content = _git(["show", f"{commit}:{rel}"], root)
        if content is None:
            return None, f"unverified (could not read {rel} from {source})"
        # Git path metadata supports surrogate escapes. File text, like a
        # local _read_file read, must be valid UTF-8 before hashing.
        try:
            content.encode("utf-8")
        except UnicodeEncodeError:
            return None, f"unverified (invalid UTF-8 in {rel} from {source})"
        return content, source


# --------------------------------------------------------------------------- #
# Freshness
# --------------------------------------------------------------------------- #
def _git_last_edit(abspath):
    d = os.path.dirname(abspath) or "."
    out = _git(["log", "-1", "--format=%cs", "--", abspath], d)
    if not out or not out.strip():
        return None
    try:
        return datetime.strptime(out.strip(), "%Y-%m-%d").date()
    except ValueError:
        return None


def check_freshness(abspath, fresh, today=None):
    """Return a dict describing freshness, or None to skip (not in git)."""
    today = today or date.today()
    last = _git_last_edit(abspath)
    if last is None:
        return {"skipped": True,
                "note": "no git history for canonical file (skipped)"}
    age = (today - last).days
    max_age = int(fresh["max_age_days"])
    return {
        "skipped": False,
        "owner": fresh.get("owner"),
        "last_edit": last.isoformat(),
        "age_days": age,
        "max_age_days": max_age,
        "stale": age > max_age,
    }


# --------------------------------------------------------------------------- #
# Named repos. A locator may say `repo: NAME` instead of a `../NAME` path, so
# a manifest does not hardcode one machine's folder layout. Each name resolves
# per run, first match wins:
#   1. --repo NAME=PATH            explicit; used even if missing (no fallback)
#   2. $SSOT_REPO_<NAME>           explicit; used even if missing (no fallback)
#   3. $SSOT_REPOS_DIR/NAME        if that directory exists
#   4. the manifest's repos.NAME.path (default ../NAME), relative to the root
# Explicit choices never fall through: a typo in an override must not quietly
# read a different checkout. A repo found nowhere is reported REPO NOT FOUND,
# with every place that was tried.
# --------------------------------------------------------------------------- #
def _repo_env_var(name):
    return "SSOT_REPO_" + re.sub(r"[^A-Za-z0-9]", "_", name).upper()


def resolve_repos(root, manifest, overrides=None, env=None):
    """Return {name: {"path": abs-or-None, "via": str, "looked": [paths]}}."""
    env = os.environ if env is None else env
    overrides = overrides or {}
    out = {}
    for name, rdef in (manifest.get("repos") or {}).items():
        rdef = rdef if isinstance(rdef, dict) else {}
        default = rdef.get("path") or f"../{name}"
        default_abs = os.path.abspath(
            default if os.path.isabs(default) else _resolve(root, default))
        explicit = None
        if name in overrides:
            explicit = (overrides[name], f"--repo {name}=")
        elif env.get(_repo_env_var(name)):
            explicit = (env[_repo_env_var(name)], f"${_repo_env_var(name)}")
        if explicit:
            path = os.path.abspath(os.path.expanduser(explicit[0]))
            ok = os.path.isdir(path)
            out[name] = {"path": path if ok else None, "via": explicit[1],
                         "looked": [path]}
            continue
        looked = []
        found = None
        via = None
        base = env.get("SSOT_REPOS_DIR")
        if base:
            cand = os.path.abspath(os.path.join(os.path.expanduser(base),
                                                name))
            looked.append(cand)
            if os.path.isdir(cand):
                found, via = cand, "$SSOT_REPOS_DIR"
        if not found:
            looked.append(default_abs)
            if os.path.isdir(default_abs):
                found, via = default_abs, "manifest default"
        out[name] = {"path": found, "via": via, "looked": looked}
    return out


def _rel_under_root(root, abspath):
    """Root-relative '/' path of a resolved file inside root, else None."""
    if not abspath:
        return None
    try:
        rel = os.path.relpath(os.path.realpath(abspath),
                              os.path.realpath(root))
    except ValueError:  # another Windows drive
        return None
    if rel == os.pardir or rel.startswith(os.pardir + os.sep) or \
            os.path.isabs(rel):
        return None
    return rel.replace(os.sep, "/")


def _locate(root, loc_file, repo, repos):
    """Resolve a locator. Returns (abspath, display, cross, error)."""
    if repo:
        info = (repos or {}).get(repo)
        display = f"{repo}:{loc_file}"
        if not info or not info.get("path"):
            looked = ", ".join(info["looked"]) if info else "(undeclared)"
            return None, display, True, f"repo {repo!r} not found " \
                                         f"(looked in: {looked})"
        return (os.path.normpath(os.path.join(info["path"], loc_file)),
                display, True, None)
    abspath = (os.path.abspath(loc_file) if os.path.isabs(loc_file)
               else _resolve(root, loc_file))
    return abspath, loc_file, is_cross_repo(root, loc_file), None


# --------------------------------------------------------------------------- #
# Guards. A `guard` block scans this repo's prose for a fact's value on the
# same line as one of its anchor words:
#   STALE VALUE  a `superseded` value is still asserted somewhere
#   RESTATED     (restated: true) the current value — the canonical's value or
#                an `also_current` spelling — appears outside the canonical
#                and the declared copies. The fix is a pointer to the owner,
#                or, if the copy is legitimate, declaring it under `copies`.
# Without `restated`, a guard only polices superseded values ("mirror" use: the
# copies may agree freely, but an old value left behind by a partial update is
# caught). Guards scan the local repo only; other repos run their own manifest.
# --------------------------------------------------------------------------- #
GUARD_DEFAULT_PATHS = ["**/*.md", "**/*.markdown", "**/*.txt", "**/*.rst"]


def value_regex(value):
    """Match a value without matching inside a longer number.

    '77K' must not match '177K'; '9/19' must not match '19/19'. A leading '$'
    must not block a match, and a trailing '.' or ',' ends a sentence rather
    than continuing the number — only '.<digit>' or ',<digit>' does. A value
    that starts or ends with a letter ('11K') must not match inside a longer
    word either ('11Kbps').
    """
    lead = r"(?<![\d,/.])"
    trail = r"(?![\d/]|[,.]\d)"
    if value[:1].isalpha():
        lead = r"(?<![\d,/.A-Za-z])"
    if value[-1:].isalpha():
        trail = r"(?![\d/A-Za-z]|[,.]\d)"
    return re.compile(lead + re.escape(value) + trail, re.IGNORECASE)


def _anchor_regexes(anchors):
    # Whole words only: a bare substring test let 'UI' match 'rebuilt'.
    return [re.compile(r"\b" + re.escape(a) + r"\b", re.IGNORECASE)
            for a in anchors]


def _path_glob(rel, pattern):
    """Glob match for guard scope. A trailing '/' means a directory prefix;
    '**/x' also matches 'x' at the root. As in fnmatch, '*' crosses '/'."""
    rel = rel.replace(os.sep, "/")
    if pattern.endswith("/"):
        return rel.startswith(pattern)
    if fnmatch.fnmatch(rel, pattern):
        return True
    return pattern.startswith("**/") and fnmatch.fnmatch(rel, pattern[3:])


def _repo_files(root):
    """Tracked files when root is in a git work tree, else a filtered walk.

    Run from a subdirectory of a work tree (a manifest that is not at the
    repo top, or --root pointing inside one), `git ls-files` lists only the
    tracked files under it, relative to it, so ignored build output is still
    skipped. A root with nothing tracked (an untracked or ignored folder inside
    another repo) falls back to the walk rather than scanning nothing.
    """
    out = _git(["ls-files", "-z"], root)
    top = _git(["rev-parse", "--show-toplevel"], root)
    if out is not None and top:
        tracked = [p for p in out.split("\0") if p]
        if tracked or \
                os.path.realpath(top.strip()) == os.path.realpath(root):
            return tracked
    files = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in DISCOVER_SKIP_DIRS]
        for fn in filenames:
            full = os.path.join(dirpath, fn)
            files.append(os.path.relpath(full, root).replace(os.sep, "/"))
    return sorted(files)


def scan_guard(root, fact, guard, current_values, allowed, ignore_paths,
               skip_marker=None, manifest_rel=None, files=None,
               canonical_rel=None):
    """Return a list of guard findings for one fact.

    The canonical file is skipped entirely: its value is policed by its own
    pattern, and an owner often records history ("raised from 1,152").
    """
    anchors = _anchor_regexes(guard.get("anchors") or [])
    superseded = [(v, value_regex(v)) for v in guard.get("superseded") or []]
    restated_on = str(guard.get("restated", "")).lower() == "true"
    current = [(v, value_regex(v)) for v in current_values] \
        if restated_on else []
    paths = guard.get("paths") or GUARD_DEFAULT_PATHS
    exempt = guard.get("exempt") or []
    marker = re.compile(skip_marker, re.MULTILINE) if skip_marker else None
    findings = []
    for rel in (files if files is not None else _repo_files(root)):
        if rel == manifest_rel or rel == canonical_rel:
            continue
        if not any(_path_glob(rel, p) for p in paths):
            continue
        if any(_path_glob(rel, g) for g in list(ignore_paths) + exempt):
            continue
        text = _read_file(_resolve(root, rel))
        if text is None:
            continue
        if marker and marker.search(text):
            continue
        check_restated = current and rel not in allowed
        for lineno, line in enumerate(text.splitlines(), 1):
            if not any(a.search(line) for a in anchors):
                continue
            for value, rx in superseded:
                if rx.search(line):
                    findings.append({"kind": "stale_value", "file": rel,
                                     "line": lineno, "value": value,
                                     "text": line.strip()[:160]})
                    break
            if check_restated:
                for value, rx in current:
                    if rx.search(line):
                        findings.append({"kind": "restated", "file": rel,
                                         "line": lineno, "value": value,
                                         "text": line.strip()[:160]})
                        break
    return findings


# --------------------------------------------------------------------------- #
# check
# --------------------------------------------------------------------------- #
def check(root, manifest, fetch=False, today=None, repo_overrides=None,
          env=None, manifest_path=None, strict=False):
    """Run a full check. Returns a result dict (also drives --json)."""
    ignore_paths = manifest.get("ignore_paths") or []
    repos = resolve_repos(root, manifest, repo_overrides, env)
    siblings = _SiblingReader(fetch)
    skip_marker = manifest.get("guard_skip_marker")
    manifest_rel = None
    if manifest_path:
        try:
            manifest_rel = os.path.relpath(os.path.abspath(manifest_path),
                                           os.path.abspath(root)).replace(
                                               os.sep, "/")
        except ValueError:
            # Different Windows drives: the manifest cannot be inside root,
            # so it is never among the files a guard scans.
            manifest_rel = None
    files_cache = []
    fact_results = []
    counts = {"in_sync": 0, "drifted": 0, "canonical_moved": 0,
              "stale_entry": 0, "unverified": 0, "warnings": 0,
              "freshness_stale": 0, "repo_missing": 0, "stale_value": 0,
              "restated": 0}

    def run_guard(fact, fr, cval, allowed, canonical_rel):
        guard = fact.get("guard")
        if not guard:
            return
        if not files_cache:
            files_cache.append(_repo_files(root))
        current = []
        if cval is not None:
            current.append(cval.strip())
        current += [v for v in guard.get("also_current") or []
                    if v not in current]
        found = scan_guard(root, fact, guard, current, allowed, ignore_paths,
                           skip_marker, manifest_rel, files_cache[0],
                           canonical_rel)
        fr["guard"] = {"findings": found,
                       "restated": str(guard.get("restated", "")).lower()
                       == "true"}
        for f in found:
            counts[f["kind"]] += 1
        if found and fr["status"] == "in_sync":
            fr["status"] = found[0]["kind"]

    for fact in manifest.get("facts") or []:
        name = fact["name"]
        ftype = fact.get("type", "string")
        monotonic = str(fact.get("monotonic", "")).lower() == "true"
        canon = fact["canonical"]
        cfile = canon["file"]
        cabs, cdisplay, cross_canon, rerr = _locate(root, cfile,
                                                    canon.get("repo"), repos)
        fr = {"name": name, "type": ftype, "copies": [],
              "canonical": {"file": cdisplay}}

        # Files a guard may find the current value in without it being a
        # stray restatement: the canonical itself and every declared copy.
        # Membership is by resolved location, so a named repo checked out
        # under the root is recognised too.
        canonical_rel = _rel_under_root(root, cabs)
        allowed = set()
        if canonical_rel:
            allowed.add(canonical_rel)

        if rerr:
            fr["status"] = "repo_missing"
            fr["canonical"]["error"] = rerr
            counts["repo_missing"] += 1
            run_guard(fact, fr, None, allowed, canonical_rel)
            fact_results.append(fr)
            continue
        if cross_canon:
            ccontent, csrc = siblings.read(cabs)
        else:
            ccontent, csrc = _read_file(cabs), "local"
        fr["canonical"]["source"] = csrc

        if ccontent is None:
            fr["status"] = "canonical_moved"
            fr["canonical"]["error"] = "file missing or unreadable"
            counts["canonical_moved"] += 1
            run_guard(fact, fr, None, allowed, canonical_rel)
            fact_results.append(fr)
            continue

        cval, cline, cmulti, cerr = extract_locator(ccontent, canon)
        if cval is None:
            fr["status"] = "canonical_moved"
            fr["canonical"]["error"] = cerr or "pattern did not match"
            counts["canonical_moved"] += 1
            run_guard(fact, fr, None, allowed, canonical_rel)
            fact_results.append(fr)
            continue

        fr["canonical"].update({"value": cval, "line": cline})
        if cmulti > 1:
            fr["canonical"]["warning"] = f"pattern matched {cmulti}x; used first"
            counts["warnings"] += 1

        # Freshness (advisory + drives exit 1 when stale).
        if fact.get("freshness") and not cross_canon:
            frsh = check_freshness(cabs, fact["freshness"], today=today)
            fr["freshness"] = frsh
            if frsh and frsh.get("stale"):
                counts["freshness_stale"] += 1

        fact_status = "in_sync"
        for index, cp in enumerate(fact.get("copies") or []):
            escaped = []
            concretes = ([cp["file"]] if cp.get("repo") else
                         _expand_copy_files(root, cp["file"], ignore_paths,
                                            escaped))
            for rel in escaped:
                fr["copies"].append({
                    "file": rel, "cross_repo": False, "status": "stale_entry",
                    "note": "glob match is a symlink that resolves outside "
                            "the repo; not read"})
                counts["stale_entry"] += 1
                if fact_status == "in_sync":
                    fact_status = "stale_entry"
            for concrete in concretes:
                copy_rel = _rel_under_root(
                    root, _locate(root, concrete, cp.get("repo"), repos)[0])
                if copy_rel:
                    allowed.add(copy_rel)
                res = _check_one_copy(root, concrete, cp, cval, ftype,
                                      monotonic, siblings, repos)
                # Preserve the declaration across glob expansion. One document
                # can carry several copies of the same fact with different rules.
                res["locator_index"] = index
                fr["copies"].append(res)
                if res.get("warning"):
                    counts["warnings"] += 1
                st = res["status"]
                counts[st] = counts.get(st, 0) + 1
                if st != "in_sync":
                    if st == "drifted" and fact_status == "in_sync":
                        fact_status = "drifted"
                    elif st in ("canonical_moved",):
                        pass
                    elif fact_status == "in_sync":
                        fact_status = st
        if fr.get("freshness", {}).get("stale") and fact_status == "in_sync":
            fact_status = "freshness_stale"
        fr["status"] = fact_status
        run_guard(fact, fr, cval, allowed, canonical_rel)
        fact_results.append(fr)

    problems = (counts["drifted"] + counts["canonical_moved"] +
                counts["stale_entry"] + counts["unverified"] +
                counts["freshness_stale"] + counts["repo_missing"] +
                counts["stale_value"] + counts["restated"])
    # An ambiguous locator (a pattern matching more than once) reads its first
    # match, so a later matching line can take it over silently. Strict mode
    # makes that a failure instead of a note.
    if strict:
        problems += counts["warnings"]
    exit_code = 1 if problems else 0
    extra = {}
    if manifest.get("vendored"):
        extra["vendored"] = check_vendored(root, manifest, fetch=fetch,
                                           repo_overrides=repo_overrides,
                                           env=env, siblings=siblings)
    if manifest.get("budgets"):
        extra["budgets"] = check_budgets(root, manifest["budgets"],
                                         ignore_paths)
    vendor = extra.get("vendored", {}).get("summary", {})
    budget = extra.get("budgets", {}).get("summary", {})
    vendor_problems = sum(vendor.get(k, 0) for k in
                          ("stale", "edited", "missing", "unverified"))
    budget_problems = budget.get("over", 0) + budget.get("unreadable", 0)
    for sub in extra.values():
        exit_code = max(exit_code, sub["exit_code"])
    return {
        **extra,
        "version": __version__,
        "generated": (today or date.today()).isoformat(),
        "root": os.path.abspath(root),
        "repos": {n: {"path": r["path"], "via": r["via"],
                      "looked": r["looked"]} for n, r in repos.items()},
        "facts": fact_results,
        "summary": {
            "facts_checked": len(fact_results),
            **counts,
            "fact_problems": problems,
            "vendor_problems": vendor_problems,
            "budget_problems": budget_problems,
            "problems": problems + vendor_problems + budget_problems,
        },
        "strict": bool(strict),
        "exit_code": exit_code,
    }


def _check_one_copy(root, relpath, cp, cval, ftype, monotonic, siblings,
                    repos=None):
    cabs, display, cross, rerr = _locate(root, relpath, cp.get("repo"),
                                         repos)
    res = {"file": display, "cross_repo": cross}
    if rerr:
        res["status"] = "repo_missing"
        res["note"] = rerr
        return res
    if cross:
        content, src = siblings.read(cabs)
        res["source"] = src
        if content is None:
            res["status"] = "unverified"
            res["note"] = src
            return res
    else:
        content = _read_file(cabs)
        res["source"] = "local"
        if content is None:
            res["status"] = "stale_entry"
            res["note"] = "copy file missing or unreadable"
            return res
    return _compare_copy(res, content, cp, cval, ftype, monotonic)


def _compare_copy(res, content, cp, cval, ftype, monotonic):
    """Fill `res` with the verdict on one copy whose text has been read."""
    val, line, multi, xerr = extract_locator(content, cp)
    if val is None:
        res["status"] = "stale_entry"
        res["note"] = xerr or \
            "pattern did not match (copy reworded or removed)"
        return res
    res.update({"value": val, "line": line})
    if multi > 1:
        res["warning"] = f"pattern matched {multi}x; used first"

    if cp.get("relation") == "floor":
        ok, direction, detail = compare_floor(cval, val,
                                              cp.get("max_gap_pct"))
        res["relation"] = "floor"
        if ok:
            res["status"] = "in_sync"
        else:
            res["status"] = "drifted"
            res["canonical_value"] = cval
            if direction:
                res["direction"] = direction
            if detail:
                res["note"] = detail
        return res

    rounding = cp.get("rounding")
    matched, detail = values_match(cval, val, ftype, rounding)
    if matched:
        res["status"] = "in_sync"
    else:
        res["status"] = "drifted"
        res["canonical_value"] = cval
        if detail:
            res["note"] = detail
        if monotonic and not rounding:
            try:
                if _as_int(val) > _as_int(cval):
                    res["direction"] = "canonical_suspect"
            except ValueError:
                pass
    return res


# --------------------------------------------------------------------------- #
# explain
# --------------------------------------------------------------------------- #
def explain(root, manifest, name, fetch=False, repo_overrides=None,
            env=None, manifest_path=None):
    for fact in manifest.get("facts") or []:
        if fact["name"] == name:
            single = dict(manifest)
            single_fact = dict(fact)
            single["facts"] = [single_fact]
            return check(root, single, fetch=fetch,
                         repo_overrides=repo_overrides, env=env,
                         manifest_path=manifest_path)
    return None


# --------------------------------------------------------------------------- #
# discover
# --------------------------------------------------------------------------- #
UNIT_NOUNS = (
    "episodes", "episode", "subscribers", "subscriber", "downloads", "download",
    "users", "user", "stars", "star", "customers", "customer", "listeners",
    "listener", "followers", "follower", "views", "view", "members", "member",
    "developers", "developer", "companies", "teams", "team", "readers",
    "reader", "installs", "install", "contributors", "contributor",
    "repositories", "repos", "commits", "requests", "queries", "sessions",
    "integrations", "integration", "seats", "seat", "organizations",
    "organizations", "projects", "project", "deployments", "deployment",
)
_UNIT_RE = "|".join(sorted(set(UNIT_NOUNS), key=len, reverse=True))

# Counted values carry their own unit noun in the match, so the unit is
# read from the capture — never from a wide context window (which would
# misattribute a nearby unrelated noun).
# Both are linear on long runs (#25). `(?<![\d,])` starts a count only at the
# head of a digit/comma run, so "1,1,1,..." is not retried from every digit;
# `\s*(?:[:=]\s*)?` replaces `\s*[:=]?\s*`, which split a whitespace run
# between two quantifiers and backtracked through it quadratically.
_COUNTED_AFTER = re.compile(
    r"(?<![\d,])\b(\d[\d,]{1,})\s?\+?\s*(" + _UNIT_RE + r")\b", re.I)
_COUNTED_BEFORE = re.compile(
    r"\b(" + _UNIT_RE + r")\b\s*(?:[:=]\s*)?(\d[\d,]{1,})\+?", re.I)

# Generic value-bearing patterns. Unit is not reliably inferable; left None.
# Version is restricted to x.y.z style to avoid catching "99.9" from a percent.
_GENERIC_PATTERNS = [
    (re.compile(r"\$\s?(\d[\d,]*(?:\.\d+)?)\s?[kKmM]?\b"), "currency"),
    (re.compile(r"\b(\d+(?:\.\d+)?)\s?%"), "percentage"),
    (re.compile(r"\bv?(\d+\.\d+\.\d+(?:\.[0-9xX]+)?)\b"), "version"),
]
_AGING_RE = re.compile(
    r"\b(?:as of|currently|to date|over|more than|at least|total of|now)\b"
    r"[^.\n]{0,60}?(\d[\d,]*(?:\.\d+)?)",
    re.I)


def _is_loopback_example(content, match):
    """Do not propose the conventional localhost address as a copied version.

    Four-component versions remain valid candidates. Even this address-shaped
    value remains discoverable when prefixed with v or explicitly labelled as
    a version, release or build immediately before the value on the same line.
    This heuristic affects discovery only; manifest checks still compare it.
    """
    if match.group(1) != "127.0.0.1" or match.group(0).startswith("v"):
        return False
    line_start = content.rfind("\n", 0, match.start()) + 1
    prefix = content[line_start:match.start()]
    return not re.search(r"(?<![a-z0-9])(?:version|release|build)[\s*_`'\":=]*$",
                         prefix, re.I)


def _norm_number(raw):
    return re.sub(r"[,\s]", "", raw).rstrip("+")


def _context(text, start, end, width=60):
    a = max(0, start - width)
    b = min(len(text), end + width)
    snippet = text[a:b].replace("\n", " ")
    return re.sub(r"\s+", " ", snippet).strip()


def _iter_prose_files(root, ignore_paths):
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in DISCOVER_SKIP_DIRS]
        for fn in filenames:
            ext = os.path.splitext(fn)[1].lower()
            if ext not in DISCOVER_EXTS:
                continue
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            if _matches_any_glob(rel, ignore_paths):
                continue
            yield rel, full


def discover(root, ignore_paths=None):
    """Scan prose files and propose drift-prone facts. Returns a structured
    proposal dict. Never writes anything."""
    ignore_paths = ignore_paths or []
    occurrences = []  # each: dict(value, raw, kind, file, line, context, unit)
    for rel, full in _iter_prose_files(root, ignore_paths):
        content = _read_file(full)
        if content is None:
            continue
        def add(value, raw, kind, m, unit, capture=1):
            start, end = m.span(capture)
            line = content.count("\n", 0, start) + 1
            line_start = content.rfind("\n", 0, start) + 1
            occurrences.append({
                "value": value, "raw": raw, "kind": kind, "file": rel,
                "line": line, "context": _context(content, m.start(), m.end()),
                "unit": unit, "_start": start, "_end": end,
                "_col": start - line_start + 1,
                "_end_column": end - line_start + 1,
            })

        for regex, kind in _GENERIC_PATTERNS:
            for m in regex.finditer(content):
                raw = m.group(1)
                if kind == "version":
                    if _is_loopback_example(content, m):
                        continue
                    value = raw
                elif kind == "percentage":
                    value = raw + "%"
                else:  # currency
                    value = _norm_number(raw)
                add(value, raw, kind, m, None)
        for m in _COUNTED_AFTER.finditer(content):
            value = _norm_number(m.group(1))
            if len(re.sub(r"\D", "", value)) < 2:
                continue
            add(value, m.group(1), "counted", m, m.group(2).lower().rstrip("s"))
        for m in _COUNTED_BEFORE.finditer(content):
            value = _norm_number(m.group(2))
            if len(re.sub(r"\D", "", value)) < 2:
                continue
            add(value, m.group(2), "counted", m,
                m.group(1).lower().rstrip("s"), capture=2)
        for m in _AGING_RE.finditer(content):
            value = _norm_number(m.group(1))
            if len(re.sub(r"\D", "", value)) < 2:
                continue
            add(value, m.group(1), "aging", m, None)

    proposals, drift, discarded = _cluster(occurrences)
    return {"root": os.path.abspath(root), "proposals": proposals,
            "drift": drift, "discarded": discarded,
            "files_scanned": len({o["file"] for o in occurrences})}


def _manifest_occurrences(root, manifest):
    """Return the concrete local occurrences already curated in a manifest.

    Discovery is heuristic, but coverage is not: a candidate is covered only
    when its physical value capture falls inside the value capture of a
    locator that the manifest actually extracts from the same file.

    Coverage is first-match-per-locator, because `extract` is: when a manifest
    pattern matches a file more than once, only the first match's capture counts
    as covered. A later repetition of the same value is reported as a genuine
    untracked occurrence — `check` reports the same file as an ambiguous
    pattern. Cross-repo locators are skipped; discovery only scans `root`.
    """
    tracked = []
    ignore_paths = manifest.get("ignore_paths") or []
    for fact in manifest.get("facts") or []:
        ftype = fact.get("type", "string")
        locators = [(fact["canonical"]["file"], fact["canonical"])]
        for cp in fact.get("copies") or []:
            if cp.get("repo"):
                continue
            for concrete in _expand_copy_files(root, cp["file"], ignore_paths):
                locators.append((concrete, cp))

        for relpath, locator in locators:
            if locator.get("repo") or locator.get("json") is not None or \
                    is_cross_repo(root, relpath):
                continue
            content = _read_file(_resolve(root, relpath))
            if content is None:
                continue
            value, line, _, start, end = _extract_details(
                content, locator["pattern"])
            if value is None:
                continue
            try:
                normalized = normalize_value(value, ftype)
            except ValueError:
                continue
            tracked.append({
                "fact": fact["name"],
                "file": os.path.normpath(relpath).replace(os.sep, "/"),
                "line": line,
                "value": normalized,
                "type": ftype,
                "start": start,
                "end": end,
            })
    return tracked


def _occurrence_identity(occurrence):
    """Identify a discovery occurrence without conflating same-line values."""
    return (occurrence["file"], occurrence["_start"], occurrence["_end"])


def _span_contains(container, contained):
    """Return whether one half-open capture span fully contains another."""
    outer_start, outer_end = container
    inner_start, inner_end = contained
    return outer_start <= inner_start and inner_end <= outer_end


def add_manifest_coverage(root, result, manifest):
    """Mark discovered occurrences that an existing manifest already covers."""
    tracked = _manifest_occurrences(root, manifest)
    by_file = {}
    for item in tracked:
        by_file.setdefault(item["file"], []).append(item)

    # _cluster shares occurrence dicts between proposals and drift. Resolve
    # each physical capture once, then copy the answer everywhere that shared
    # occurrence appears. Capture spans distinguish repeated values on one
    # line and survive discovery's intentionally lossy display normalization.
    resolved = {}
    for group in result["proposals"] + result["drift"]:
        for occurrence in group["occurrences"]:
            identity = _occurrence_identity(occurrence)
            if identity not in resolved:
                facts = []
                candidates = by_file.get(occurrence["file"], [])
                for candidate in candidates:
                    if "_start" in occurrence and _span_contains(
                            (candidate["start"], candidate["end"]),
                            (occurrence["_start"], occurrence["_end"])):
                        facts.append(candidate["fact"])
                resolved[identity] = facts
            occurrence["covered_by"] = list(resolved[identity])

    result["manifest_facts"] = len(manifest.get("facts") or [])
    result["manifest_locators"] = len(tracked)
    return result


def filter_uncovered_discovery(result):
    """Keep only candidate occurrences not represented in the manifest.

    `proposals` and `drift` are filtered. `files_scanned` and `discarded`
    are carried through from the full scan unchanged: they describe what was
    read, not what the manifest covers.
    """
    filtered = dict(result)
    filtered["proposals"] = []
    filtered["drift"] = []

    for key in ("proposals", "drift"):
        for group in result[key]:
            occurrences = []
            occurrence_keys = set()
            for occurrence in group["occurrences"]:
                if occurrence.get("covered_by"):
                    continue
                identity = _occurrence_identity(occurrence)
                if identity in occurrence_keys:
                    continue
                occurrence_keys.add(identity)
                occurrences.append(occurrence)
            if not occurrences:
                continue
            item = dict(group)
            item["occurrences"] = occurrences
            item["files"] = sorted({o["file"] for o in occurrences})
            filtered[key].append(item)

    filtered["uncovered_occurrences"] = len({
        _occurrence_identity(o)
        for key in ("proposals", "drift")
        for group in filtered[key]
        for o in group["occurrences"]
    })
    return filtered


def _cluster(occurrences):
    # Value appearing in >= 2 distinct files -> proposed fact (likely a copy).
    by_value = {}
    for o in occurrences:
        by_value.setdefault(o["value"], []).append(o)

    proposals, discarded = [], []
    for value, occs in sorted(by_value.items()):
        files = sorted({o["file"] for o in occs})
        if len(files) >= 2:
            unit = next((o["unit"] for o in occs if o["unit"]), None)
            name = _suggest_name(unit, occs[0]["kind"], value)
            proposals.append({
                "name": name, "value": value, "kind": occs[0]["kind"],
                "unit": unit, "files": files,
                "canonical_guess": files[0],
                "reason": "appears verbatim in %d files; confirm canonical"
                          % len(files),
                "occurrences": occs,
            })
        else:
            discarded.append({
                "value": value, "reason": "single file — nothing to drift",
                "file": files[0],
            })

    # Same unit noun with DIFFERENT values across files -> live-drift candidate.
    drift = []
    by_unit = {}
    for o in occurrences:
        if o["unit"] and o["kind"] == "counted":
            by_unit.setdefault(o["unit"], []).append(o)
    for unit, occs in sorted(by_unit.items()):
        values = {o["value"] for o in occs}
        files = {o["file"] for o in occs}
        if len(values) > 1 and len(files) > 1:
            drift.append({
                "unit": unit,
                "values": sorted(values),
                "occurrences": sorted(
                    occs, key=lambda o: (o["file"], o["line"])),
            })
    return proposals, drift, discarded


def _suggest_name(unit, kind, value):
    if unit:
        return re.sub(r"[^a-z0-9]+", "-", unit.lower()).strip("-") + "-count"
    if kind == "currency":
        return "price-" + re.sub(r"\D", "", value)[:6]
    if kind == "percentage":
        return "pct-" + re.sub(r"\D", "", value)[:4]
    if kind == "version":
        return "version-" + re.sub(r"[^0-9]", "", value)[:4]
    return "fact-" + re.sub(r"\D", "", value)[:6]


# --------------------------------------------------------------------------- #
# pointers. A pointer replaces a copied value with a reference to its owner:
#   ⏳ <what>: `<file>`          or          ⏳ <what>: [label](<file>)
# `pointers` finds every pointer marker in the repo's prose and checks that
# its target exists. A target resolves, first match wins, from the repo root,
# then the pointing file's directory, then another repo: `~/repo/path`,
# `repo:path`, or `repo/path` whose first segment is a repo found the same way
# `check` finds named repos. Fragments (`#heading`) and `:line` suffixes are
# stripped and not checked.
#
#   MISSING          the target does not exist anywhere it could resolve
#   REPO NOT FOUND   the target names another repo that is not checked out
#   MALFORMED        a marker with no target; fails only with --strict
#
# Markers inside inline code or fenced blocks are documentation about the
# convention, not pointers, and are skipped, as are placeholder targets
# (`<owner>`) and URLs.
# --------------------------------------------------------------------------- #
POINTER_MARKER = "⏳"
_PTR_TARGET = (r"(?:`(?P<code>[^`\n]+)`|\[[^\]\n]*\]\((?P<link>[^)\s]+)\)"
               r"|(?P<url>https?://[^\s)]+))")
_PTR_REPO = r"(?:(?P<repo>[A-Za-z0-9][A-Za-z0-9._-]*)[ \t]+)?"
# What may follow the marker. Each form puts the target straight after the
# marker, the colon, or an opening parenthesis; "⏳ Open: the `x` branch" is
# not a pointer, and neither is "⏳ pointer." with no target at all.
_PTR_FORMS = [
    # ⏳ `file`   (a bare target, common in table cells)
    re.compile(r"^[ \t]*[*_]*[ \t]*" + _PTR_TARGET),
    # ⏳ <what>: `file`   ⏳ **<what>:** `file`   ⏳ <what>: repo `file`
    re.compile(r"^(?P<what>[^:`\n]*?):[*_]*[ \t]*" + _PTR_REPO + _PTR_TARGET),
    # ⏳ <what> (`file`)
    re.compile(r"^(?P<what>[^:`(\n]*?)\([ \t]*" + _PTR_TARGET),
]


def _match_pointer(text):
    for form in _PTR_FORMS:
        m = form.match(text)
        if m:
            target = m.group("code") or m.group("link") or m.group("url")
            repo = m.groupdict().get("repo")
            return target, repo
    return None


_FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")


class _MarkdownFence:
    """Skip delimiters and contents of fenced examples within one file."""

    def __init__(self):
        self.opener = None

    def skip(self, line):
        match = _FENCE.match(line)
        if not match:
            return self.opener is not None
        marker = match.group(1)
        rest = line[match.end():]
        if self.opener is not None:
            if marker.startswith(self.opener) and not rest.strip():
                self.opener = None
        elif marker.startswith("`") and "`" in rest:
            # Backtick fence info strings cannot contain backticks.
            return False
        else:
            self.opener = marker
        return True


def _code_spans(line):
    """Return [(start, end)] of inline code spans on one line."""
    spans, i = [], 0
    while True:
        a = line.find("`", i)
        if a < 0:
            return spans
        run = len(line[a:]) - len(line[a:].lstrip("`"))
        b = line.find("`" * run, a + run)
        if b < 0:
            return spans
        spans.append((a, b + run))
        i = b + run


def _clean_target(raw):
    t = raw.strip()
    if " " in t:
        t = t.split(" ", 1)[0]
    t = t.split("#", 1)[0]
    t = re.sub(r":\d+(?:-\d+)?$", "", t)
    return t.rstrip(".,;")


def find_pointers(text, marker=POINTER_MARKER):
    """Yield (line, raw_target_or_None, repo_hint_or_None) per marker."""
    lines = text.split("\n")
    fence = _MarkdownFence()
    for i, line in enumerate(lines):
        if fence.skip(line):
            continue
        spans = _code_spans(line)
        start = 0
        while True:
            pos = line.find(marker, start)
            if pos < 0:
                break
            start = pos + len(marker)
            if any(a <= pos < b for a, b in spans):
                continue
            nxt = line.find(marker, start)
            rest = line[start:nxt] if nxt >= 0 else line[start:]
            found = _match_pointer(rest)
            if not found and nxt < 0 and i + 1 < len(lines) and \
                    not _FENCE.match(lines[i + 1]) and \
                    marker not in lines[i + 1]:
                # A pointer wrapped onto the next line, anywhere in it.
                found = _match_pointer(rest.rstrip() + " " +
                                       lines[i + 1].strip())
            if not found:
                yield i + 1, None, None
                continue
            yield i + 1, found[0], found[1]


def _pointer_repo(name, root, repos_cache, manifest, overrides, env):
    if name not in repos_cache:
        declared = dict(manifest.get("repos") or {}) if manifest else {}
        synthetic = {"repos": {name: declared.get(name)}}
        repos_cache[name] = resolve_repos(root, synthetic, overrides,
                                          env)[name]
    return repos_cache[name]


def resolve_pointer(root, rel, target, manifest=None, overrides=None,
                    env=None, repos_cache=None, repo_hint=None):
    """Return (status, resolved_path_or_note).

    repo_hint is a repo name written just before the target, as in
    "cot-production `path`": the target is looked up in that repo. A hint
    that is neither declared in the manifest's repos nor found on disk is
    ordinary prose ("Open: the `branch`"), so the line is not a pointer.
    """
    repos_cache = {} if repos_cache is None else repos_cache
    t = target.replace("\\", "/")
    if repo_hint and not t.startswith("~/"):
        info = _pointer_repo(repo_hint, root, repos_cache, manifest,
                             overrides, env)
        declared = repo_hint in ((manifest or {}).get("repos") or {}) or \
            repo_hint in (overrides or {})
        if not info.get("path") and not declared:
            return "malformed", (f"{repo_hint!r} before the target is not a "
                                 "known repo; the target must follow the "
                                 "colon")
        if not info.get("path"):
            return "repo_missing", f"repo {repo_hint!r} not found (looked " \
                                   f"in: {', '.join(info['looked'])})"
        if os.path.exists(os.path.join(info["path"], t.lstrip("/"))):
            return "ok", f"{repo_hint}:{t.lstrip('/')}"
        return "missing", f"not found in repo {repo_hint!r} ({info['path']})"
    candidates = []
    repo_ref = None
    if t.startswith("~/"):
        name, _, sub = t[2:].partition("/")
        repo_ref = (name, sub)
    elif re.match(r"^[A-Za-z0-9][A-Za-z0-9._-]*:[^/\\]", t) and \
            not re.match(r"^[A-Za-z]:", t):
        name, _, sub = t.partition(":")
        repo_ref = (name, sub)
    else:
        candidates.append(_resolve(root, t.lstrip("/")))
        candidates.append(_resolve(os.path.join(root, os.path.dirname(rel)),
                                   t))
    for c in candidates:
        if os.path.exists(c):
            return "ok", os.path.relpath(c, root).replace(os.sep, "/")
    if repo_ref is None and "/" in t:
        # `repo/path`: try the first segment as another repo.
        name, _, sub = t.partition("/")
        info = _pointer_repo(name, root, repos_cache, manifest, overrides,
                             env)
        if info.get("path") and os.path.exists(os.path.join(info["path"],
                                                            sub)):
            return "ok", f"{name}:{sub}"
        return "missing", "not found from the repo root or the file's " \
                          "directory"
    if repo_ref is None:
        return "missing", "not found from the repo root or the file's " \
                          "directory"
    name, sub = repo_ref
    info = _pointer_repo(name, root, repos_cache, manifest, overrides, env)
    if not info.get("path"):
        return "repo_missing", f"repo {name!r} not found (looked in: " \
                               f"{', '.join(info['looked'])})"
    if os.path.exists(os.path.join(info["path"], sub)):
        return "ok", f"{name}:{sub}"
    return "missing", f"not found in repo {name!r} ({info['path']})"


def check_pointers(root, manifest=None, paths=None, ignore=None,
                   marker=POINTER_MARKER, overrides=None, env=None,
                   skip_marker=None):
    paths = paths or GUARD_DEFAULT_PATHS
    ignore = list(ignore or []) + list((manifest or {}).get("ignore_paths")
                                       or [])
    skip_marker = skip_marker or (manifest or {}).get("guard_skip_marker")
    skip = re.compile(skip_marker, re.MULTILINE) if skip_marker else None
    repos_cache = {}
    results = []
    counts = {"ok": 0, "missing": 0, "repo_missing": 0, "malformed": 0,
              "skipped": 0}
    files = 0
    for rel in _repo_files(root):
        if not any(_path_glob(rel, p) for p in paths):
            continue
        if any(_path_glob(rel, g) for g in ignore):
            continue
        text = _read_file(_resolve(root, rel))
        if text is None or marker not in text:
            continue
        if skip and skip.search(text):
            continue
        files += 1
        for line, raw, hint in find_pointers(text, marker):
            entry = {"file": rel, "line": line, "target": raw}
            if raw is None:
                entry["status"] = "malformed"
                entry["note"] = (f"not '{marker} <what>: `file`' (or "
                                 "[label](file)); the target must follow "
                                 "the colon")
            else:
                target = _clean_target(raw)
                if not target or "<" in raw or ">" in raw or \
                        "://" in target or target.startswith("mailto:"):
                    entry["status"] = "skipped"
                else:
                    if hint:
                        entry["repo"] = hint
                    status, note = resolve_pointer(
                        root, rel, target, manifest, overrides, env,
                        repos_cache, hint)
                    entry["status"] = status
                    entry["resolved" if status == "ok" else "note"] = note
            counts[entry["status"]] += 1
            results.append(entry)
    return {"version": __version__, "root": os.path.abspath(root),
            "marker": marker, "files_with_pointers": files,
            "pointers": results, "summary": counts}


def render_pointers(result, strict=False):
    s = result["summary"]
    total = sum(v for k, v in s.items())
    _print(f"SSOT POINTERS — {total} {result['marker']} markers in "
           f"{result['files_with_pointers']} files")
    _print("")
    for status, title in (("missing", "MISSING"),
                          ("repo_missing", "REPO NOT FOUND"),
                          ("malformed", "MALFORMED" +
                           ("" if strict else " (advisory; --strict fails)"))):
        rows = [p for p in result["pointers"] if p["status"] == status]
        if not rows:
            continue
        _print(f"{title} ({len(rows)}):")
        for p in rows:
            tgt = f" -> {p['target']}" if p.get("target") else ""
            _print(f"  - {p['file']}:{p['line']}{tgt}: {p.get('note')}")
        _print("")
    _print(f"{s['ok']} resolve, {s['missing']} missing, "
           f"{s['repo_missing']} repo not found, {s['malformed']} malformed, "
           f"{s['skipped']} skipped (placeholders, URLs).")


def pointers_exit_code(result, strict=False):
    s = result["summary"]
    bad = s["missing"] + s["repo_missing"] + (s["malformed"] if strict else 0)
    return 1 if bad else 0


# --------------------------------------------------------------------------- #
# Context budgets. Agent runtimes load some instruction files only up to a
# limit and drop the rest. `budget` simulates each limit and names the sections
# past the cut: instructions that never reach the agent.
#
# Built-in presets, each quoted from the runtime's docs (checked 2026-12-05;
# override or extend them with a manifest `budgets:` list):
#   claude-memory      code.claude.com/docs/en/memory: "the first 200 lines or
#                      25KB of MEMORY.md, whichever comes first, load at
#                      session start". 25KB is read as 25,000 bytes, the
#                      stricter reading.
#   claude-ondemand    same page: a subdirectory CLAUDE.md / CLAUDE.local.md,
#                      a subdirectory's .claude/rules/ file, or a path-scoped
#                      rule over "40,000 characters" (200K context window)
#                      means "Claude receives only the start of it".
#   claude-md          same page: "target under 200 lines per CLAUDE.md file"
#                      (advisory: a warning).
#   codex-agents       learn.chatgpt.com/docs/agent-configuration/agents-md:
#                      one file per directory (AGENTS.override.md, then
#                      AGENTS.md), root down, "joining them with blank lines";
#                      Codex "stops adding files once the combined size
#                      reaches" project_doc_max_bytes (32 KiB by default).
#                      The global ~/.codex file also counts in a real session;
#                      it is outside the repo, so it is not included here.
#   skill-md           code.claude.com/docs/en/skills: "Keep SKILL.md under
#                      500 lines" (advisory: a warning).
#   skill-description  same page: "the combined description and when_to_use
#                      text is truncated at 1,536 characters in the skill
#                      listing", the text Claude uses to decide when to use
#                      the skill.
# --------------------------------------------------------------------------- #
BUDGET_PRESETS = {
    "claude-memory": {"file": "**/MEMORY.md", "max_lines": 200,
                      "max_bytes": 25000, "level": "error",
                      "note": "Claude Code auto memory: first 200 lines or "
                              "25KB load; the rest is dropped"},
    "claude-ondemand": {"file": ["**/CLAUDE.md", "**/CLAUDE.local.md",
                                 "**/.claude/rules/*.md"],
                        "max_chars": 40000, "level": "error",
                        "select": "claude-ondemand",
                        "note": "Claude Code loads only the first 40,000 "
                                "characters of an on-demand instruction file "
                                "(200K context window)"},
    "claude-md": {"file": "**/CLAUDE.md", "max_lines": 200, "level": "warn",
                  "note": "Claude Code recommends under 200 lines per "
                          "CLAUDE.md"},
    "codex-agents": {"file": ["**/AGENTS.md", "**/AGENTS.override.md"],
                     "max_bytes": 32768, "combine": "codex", "level": "error",
                     "note": "Codex stops adding AGENTS.md files at "
                             "project_doc_max_bytes (32 KiB default)"},
    "skill-md": {"file": "**/SKILL.md", "max_lines": 500, "level": "warn",
                 "note": "Claude Code recommends keeping SKILL.md under "
                         "500 lines"},
    "skill-description": {"file": "**/SKILL.md", "max_chars": 1536,
                          "part": "skill-description", "level": "error",
                          "note": "Claude Code truncates description + "
                                  "when_to_use at 1,536 characters in the "
                                  "skill listing"},
}
BUDGET_KEYS = {"name", "file", "exclude", "max_lines", "max_bytes",
               "max_chars", "combine", "part", "level", "note"}
VALID_LEVELS = {"error", "warn"}
VALID_COMBINE = {"none", "ancestors", "codex"}
VALID_PARTS = {"file", "skill-description"}
CODEX_NAMES = ("AGENTS.override.md", "AGENTS.md")
_HEADING_RE = re.compile(r"^ {0,3}(#{1,6})[ \t]+(\S.*?)(?:[ \t]+#+)?$")
# What Codex puts between concatenated files ("joined with blank lines").
_CHAIN_JOIN = "\n\n"


def validate_budgets(budgets, line_of=lambda d, k: None):
    errors = []
    if not isinstance(budgets, list):
        return ["budgets must be a list of {file, max_lines and/or max_bytes}"]
    for i, b in enumerate(budgets):
        where = f"budgets[{i}]"
        if not isinstance(b, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        for key in b:
            if key not in BUDGET_KEYS:
                close = difflib.get_close_matches(str(key),
                                                  sorted(BUDGET_KEYS), n=1)
                hint = f" (did you mean {close[0]!r}?)" if close else ""
                errors.append(f"{where}: unknown key {key!r}{hint}")
        files = b.get("file")
        if isinstance(files, str):
            files = [files]
        if not files or not isinstance(files, list) or \
                not all(isinstance(f, str) and f for f in files):
            errors.append(f"{where}: 'file' (a path or glob, or a list of "
                          "them) is required")
        exclude = b.get("exclude")
        if exclude is not None and (not isinstance(exclude, list) or not all(
                isinstance(g, str) for g in exclude)):
            errors.append(f"{where}: exclude must be a list of globs")
        if all(b.get(k) is None for k in ("max_lines", "max_bytes",
                                          "max_chars")):
            errors.append(f"{where}: give max_lines, max_bytes or max_chars")
        part = b.get("part", "file")
        if part not in VALID_PARTS:
            errors.append(f"{where}: part {part!r} not one of "
                          f"{sorted(VALID_PARTS)}")
        elif part == "skill-description" and (
                b.get("max_lines") is not None or
                b.get("max_bytes") is not None or
                b.get("combine", "none") != "none"):
            errors.append(f"{where}: part skill-description takes max_chars "
                          "only")
        for key in ("max_lines", "max_bytes", "max_chars"):
            val = b.get(key)
            if val is not None and not re.fullmatch(r"[1-9]\d*", str(val)):
                errors.append(f"{where}: {key} must be a positive integer")
        lvl = b.get("level", "error")
        if lvl not in VALID_LEVELS:
            errors.append(f"{where}: level {lvl!r} not one of "
                          f"{sorted(VALID_LEVELS)}")
        comb = b.get("combine", "none")
        if comb not in VALID_COMBINE:
            errors.append(f"{where}: combine {comb!r} not one of "
                          f"{sorted(VALID_COMBINE)}")
    return errors


def _budget_files(root, patterns, ignore_paths, files_cache, exclude=()):
    if isinstance(patterns, str):
        patterns = [patterns]
    out = set()
    for pattern in patterns:
        if not any(ch in pattern for ch in "*?["):
            if os.path.isfile(_resolve(root, pattern)):
                out.add(pattern)
            continue
        if not files_cache:
            files_cache.extend(_repo_files(root))
        out.update(f for f in files_cache if _path_glob(f, pattern))
    return sorted(f for f in out
                  if not _matches_any_glob(f, ignore_paths)
                  and not any(_path_glob(f, g) for g in exclude or ()))


def _frontmatter(text):
    """The raw lines of a leading '---' YAML block, or []."""
    lines = text.removeprefix("\ufeff").splitlines()
    if not lines or lines[0].rstrip() != "---":
        return []
    for i in range(1, len(lines)):
        if lines[i].rstrip() in ("---", "..."):
            return lines[1:i]
    return []


def _frontmatter_value(fm_lines, key):
    """A top-level scalar from frontmatter: plain, quoted, folded (>) or
    literal (|), with indented continuation lines. None when absent."""
    for i, line in enumerate(fm_lines):
        m = re.match(rf"^{re.escape(key)}\s*:\s?(.*)$", line)
        if not m:
            continue
        head = _strip_comment(m.group(1).strip()).strip()
        cont = []
        for nxt in fm_lines[i + 1:]:
            if nxt.strip() and not nxt[:1].isspace():
                break
            cont.append(nxt.strip())
        while cont and not cont[-1]:
            cont.pop()
        if head[:1] in (">", "|"):
            if head[0] == "|":
                return "\n".join(cont)
            return " ".join(c for c in cont if c)
        value = " ".join([head] + [_strip_comment(c).strip() for c in cont
                                  if c and not c.startswith("#")]).strip()
        return _unquote(value)
    return None


def _ondemand(rel, text):
    """Claude Code loads these on demand, under its per-file character cap:
    CLAUDE.md / CLAUDE.local.md below the root, any rules file below the
    root's own .claude/rules/, and root rules with a `paths:` frontmatter
    key. The root CLAUDE.md (./CLAUDE.md or ./.claude/CLAUDE.md) and
    unscoped root rules load at launch."""
    parts = PurePosixPath(rel).parts
    if parts[-1] in ("CLAUDE.md", "CLAUDE.local.md"):
        return len(parts) > 1 and parts != (".claude", "CLAUDE.md")
    if parts[:2] == (".claude", "rules"):
        return any(re.match(r"^paths\s*:", ln)
                   for ln in _frontmatter(text))
    return ".claude" in parts


def _read_budget_file(path):
    # Preserve CRLF for byte limits. Vendor hashes still normalize newlines.
    try:
        with open(path, encoding="utf-8", newline="") as stream:
            return stream.read()
    except (OSError, UnicodeDecodeError):
        return None


def _chain(root, rel, mode="ancestors", read=_read_budget_file):
    """Files from the root down to rel's directory, root first.

    ancestors: files with rel's name in each ancestor directory.
    codex: one file per directory, AGENTS.override.md before AGENTS.md,
    skipping a missing or empty one (Codex's per-directory rule)."""
    parts = PurePosixPath(rel).parts[:-1]
    names = (CODEX_NAMES if mode == "codex"
             else (PurePosixPath(rel).name,))
    chain = []
    for depth in range(len(parts) + 1):
        for name in names:
            cand = "/".join(parts[:depth] + (name,))
            path = _resolve(root, cand)
            text = read(path)
            if text is None:
                # An existing but unreadable override cannot be treated as
                # empty. Retain it so each affected chain reports the gap.
                if os.path.isfile(path):
                    chain.append(cand)
                    break
                continue
            if mode == "codex" and not text.strip():
                continue
            chain.append(cand)
            break
    return chain


def simulate_budget(segments, max_lines=None, max_bytes=None,
                    max_chars=None):
    """Find where a load limit cuts. segments: [(file, text)] in load order.

    Returns counts and an over flag. When over budget, also reports the
    last loaded line and Markdown headings past the cut."""
    lines = []  # (file, lineno, text-with-newline)
    for idx, (fname, text) in enumerate(segments):
        if idx:
            lines.append((None, 0, _CHAIN_JOIN))
        for n, ln in enumerate(text.splitlines(keepends=True), 1):
            lines.append((fname, n, ln))
    total_bytes = sum(len(t.encode("utf-8")) for _, _, t in lines)
    total_chars = sum(len(t) for _, _, t in lines)
    total_lines = sum(1 for f, _, _ in lines if f is not None)
    cut = None
    seen_lines = used = chars = 0
    for i, (fname, n, text) in enumerate(lines):
        size = len(text.encode("utf-8"))
        if fname is not None and max_lines and seen_lines + 1 > max_lines:
            cut, why = i, f"line limit {max_lines}"
            break
        if max_bytes and used + size > max_bytes:
            cut, why = i, f"byte limit {max_bytes:,}"
            break
        if max_chars and chars + len(text) > max_chars:
            cut, why = i, f"character limit {max_chars:,}"
            break
        used += size
        chars += len(text)
        if fname is not None:
            seen_lines += 1
    if cut is None:
        return {"total_lines": total_lines, "total_bytes": total_bytes,
                "total_chars": total_chars, "over": False}
    first = next(((f, n) for f, n, _ in lines[cut:] if f is not None),
                 (None, 0))
    lost = []
    fence = _MarkdownFence()
    for i, (fname, n, text) in enumerate(lines):
        if fname is None:
            fence = _MarkdownFence()
            continue
        if fence.skip(text) or i < cut:
            continue
        m = _HEADING_RE.match(text.rstrip())
        if m:
            lost.append({"file": fname, "line": n,
                         "heading": f"{m.group(1)} {m.group(2)}"})
    lost_lines = sum(1 for f, _, _ in lines[cut:] if f is not None)
    return {"total_lines": total_lines, "total_bytes": total_bytes,
            "total_chars": total_chars,
            "over": True, "reason": why, "loaded_lines": seen_lines,
            "loaded_bytes": used, "loaded_chars": chars,
            "lost_lines": lost_lines,
            "cut_file": first[0], "cut_line": first[1],
            "lost_headings": lost}


def check_budgets(root, budgets, ignore_paths=None):
    from functools import lru_cache
    read = lru_cache(maxsize=128)(_read_budget_file)
    files_cache = []
    results = []
    for b in budgets:
        level = b.get("level", "error")
        max_lines = int(b["max_lines"]) if b.get("max_lines") else None
        max_bytes = int(b["max_bytes"]) if b.get("max_bytes") else None
        max_chars = int(b["max_chars"]) if b.get("max_chars") else None
        combine = b.get("combine", "none")
        label = b.get("name") or (b["file"] if isinstance(b["file"], str)
                                  else ", ".join(b["file"]))
        matched = _budget_files(root, b["file"], ignore_paths or [],
                                files_cache, b.get("exclude"))
        if combine == "codex":
            # One chain per directory: the file Codex picks there.
            picked = {}
            for rel in matched:
                d = str(PurePosixPath(rel).parent)
                if d not in picked:
                    chain = _chain(root, rel, "codex", read)
                    if chain and str(PurePosixPath(chain[-1]).parent) == d:
                        picked[d] = chain[-1]
            matched = sorted(picked.values())
        for rel in matched:
            if b.get("select") == "claude-ondemand":
                content = read(_resolve(root, rel))
                if content is not None and not _ondemand(rel, content):
                    continue
            if b.get("part") == "skill-description":
                results.append(_skill_description_budget(
                    root, rel, label, level, max_chars, b.get("note"), read))
                continue
            chain = (_chain(root, rel, combine, read)
                     if combine in ("ancestors", "codex") else [rel])
            segments = []
            unreadable = None
            for part in chain:
                text = read(_resolve(root, part))
                if text is None:
                    unreadable = part
                    break
                if text and (combine != "codex" or text.strip()):
                    segments.append((part, text))
            if unreadable:
                results.append({"budget": label, "file": rel,
                                "status": "unreadable", "level": "error",
                                "note": f"could not read {unreadable}"})
                continue
            sim = simulate_budget(segments, max_lines, max_bytes, max_chars)
            status = ("over" if sim["over"] and level == "error" else
                      "warn" if sim["over"] else "ok")
            row = {"budget": label, "file": rel, "status": status,
                   "level": level, "chain": chain if len(chain) > 1 else None,
                   "max_lines": max_lines, "max_bytes": max_bytes,
                   "max_chars": max_chars, "note": b.get("note")}
            row.update(sim)
            results.append(row)
    summary = {s: sum(1 for r in results if r["status"] == s)
               for s in ("ok", "warn", "over", "unreadable")}
    return {"budgets": results, "summary": summary,
            "exit_code": 1 if summary["over"] or summary["unreadable"] else 0}


def _skill_description_budget(root, rel, label, level, max_chars, note,
                              read=_read_budget_file):
    text = read(_resolve(root, rel))
    row = {"budget": label, "file": rel, "level": level, "note": note,
           "part": "skill-description", "max_chars": max_chars}
    if text is None:
        row.update(status="unreadable", level="error",
                   note=f"could not read {rel}")
        return row
    fm = _frontmatter(text)
    desc = _frontmatter_value(fm, "description") or ""
    when = _frontmatter_value(fm, "when_to_use") or ""
    # when_to_use is appended to description; count one separating space.
    listing = desc + (" " + when if desc and when else when)
    row["total_chars"] = len(listing)
    over = len(listing) > max_chars
    row["over"] = over
    row["status"] = ("over" if over and level == "error" else
                     "warn" if over else "ok")
    if over:
        row["reason"] = f"character limit {max_chars:,}"
        row["lost_text"] = listing[max_chars:]
    return row


def render_budgets(result):
    s = result["summary"]
    _print(f"SSOT BUDGETS — {len(result['budgets'])} file(s) checked")
    _print("")
    for status, title in (("over", "OVER BUDGET (content is dropped)"),
                          ("warn", "OVER RECOMMENDED SIZE (advisory)"),
                          ("unreadable", "UNREADABLE")):
        rows = [r for r in result["budgets"] if r["status"] == status]
        if not rows:
            continue
        _print(f"{title} ({len(rows)}):")
        for r in rows:
            if status == "unreadable":
                _print(f"  - {r['file']}: {r['note']}")
                continue
            if r.get("part") == "skill-description":
                lost = r["lost_text"]
                _print(f"  - {r['file']} [{r['budget']}]: description + "
                       f"when_to_use is {r['total_chars']:,} characters; "
                       f"hits the {r['reason']}")
                _print(f"      cut off: \"{lost[:120]}"
                       f"{'...' if len(lost) > 120 else ''}\"")
                if r.get("note"):
                    _print(f"      ({r['note']})")
                continue
            chain = (" (chain: " + " + ".join(r["chain"]) + ")"
                     if r.get("chain") else "")
            size = (f"{r['total_chars']:,} characters"
                    if r.get("max_chars") else
                    f"{r['total_lines']} lines / {r['total_bytes']:,} bytes")
            _print(f"  - {r['file']}{chain} [{r['budget']}]: {size}; "
                   f"hits the {r['reason']}")
            hard = status == "over"
            _print(f"      {'last loaded' if hard else 'within the limit'}: "
                   f"{r['loaded_lines']} lines / {r['loaded_bytes']:,} "
                   f"bytes; {'cut' if hard else 'limit reached'} at "
                   f"{r['cut_file']}:{r['cut_line']}, "
                   f"{r['lost_lines']} line(s) past it")
            if r["lost_headings"]:
                _print("      sections past the "
                       f"{'cut (never loaded)' if hard else 'limit'}:")
                for h in r["lost_headings"][:12]:
                    _print(f"        {h['file']}:{h['line']}  {h['heading']}")
                more = len(r["lost_headings"]) - 12
                if more > 0:
                    _print(f"        ... and {more} more")
            if r.get("note"):
                _print(f"      ({r['note']})")
        _print("")
    _print(f"{s['ok']} within budget, {s['warn']} over a recommended size, "
           f"{s['over']} over a hard limit, {s['unreadable']} unreadable.")


# --------------------------------------------------------------------------- #
# Vendored copies. A file copied in from another repo (a shared skill, a
# prompt, a config) drifts two ways: upstream moves on, or someone edits the
# local copy. `vendor` compares each copy with its upstream file, and with an
# optional sha256 pin of the copy as last synced, so it can tell which.
#
#   vendored:
#     - name: writing-skill
#       file: skills/avoid-ai-writing/SKILL.md      # the local copy
#       upstream: {repo: avoid-ai-writing, file: SKILL.md}  (block mapping)
#       sha256: <hex of the copy at last sync>      # optional
#       local_section: "<!-- local -->"             # optional
#
# Text is compared with newlines normalized, so a CRLF checkout on Windows is
# not reported as drift. sha256 is taken over that same normalized UTF-8 text
# (above local_section when set). `vendor --print-sha` prints current values.
# --------------------------------------------------------------------------- #
VENDOR_KEYS = {"name", "file", "upstream", "sha256", "local_section", "note"}
UPSTREAM_KEYS = {"file", "repo", "sha256"}


def validate_vendored(vendored, repo_names=()):
    errors = []
    if not isinstance(vendored, list):
        return ["vendored must be a list of {file, upstream}"]
    seen = set()
    for i, v in enumerate(vendored):
        where = f"vendored[{i}]"
        if not isinstance(v, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        name = v.get("name") or v.get("file") or where
        if not isinstance(name, str):
            errors.append(f"{where}: name and file must be strings")
            continue
        if "local_section" in v and (not isinstance(v["local_section"], str)
                                     or not v["local_section"].strip()):
            errors.append(f"{name}: local_section must be a non-empty marker")
        if name in seen:
            errors.append(f"duplicate vendored name {name!r}")
        seen.add(name)
        for key in v:
            if key not in VENDOR_KEYS:
                close = difflib.get_close_matches(str(key),
                                                  sorted(VENDOR_KEYS), n=1)
                hint = f" (did you mean {close[0]!r}?)" if close else ""
                errors.append(f"{name}: unknown key {key!r}{hint}")
        if not isinstance(v.get("file"), str) or not v["file"].strip():
            errors.append(f"{name}: 'file' (the local copy) is required")
        up = v.get("upstream")
        if up is None and not v.get("sha256"):
            errors.append(f"{name}: give 'upstream', 'sha256' or both")
        if up is not None:
            if (not isinstance(up, dict) or not isinstance(up.get("file"), str)
                    or not up["file"].strip()):
                errors.append(f"{name}: upstream must be a mapping with "
                              "'file' (and optional 'repo')")
            else:
                for key in up:
                    if key not in UPSTREAM_KEYS:
                        errors.append(f"{name}.upstream: unknown key "
                                      f"{key!r}; allowed: file, repo, sha256")
                if "sha256" in up:
                    if not re.fullmatch(r"[0-9a-fA-F]{64}", str(up["sha256"])):
                        errors.append(f"{name}.upstream: sha256 must be 64 hex characters")
                    if not v.get("sha256"):
                        errors.append(f"{name}: upstream.sha256 requires a local sha256")
                repo = up.get("repo")
                if repo is not None and (not isinstance(repo, str) or repo not in repo_names):
                    errors.append(f"{name}.upstream: repo {repo!r} is not "
                                  "declared under 'repos:'")
        sha = v.get("sha256")
        if sha is not None and not re.fullmatch(r"[0-9a-fA-F]{64}",
                                                str(sha)):
            errors.append(f"{name}: sha256 must be 64 hex characters")
    return errors


def _above_marker(text, marker):
    if not marker:
        return text
    idx = text.find(marker)
    return text if idx < 0 else text[:idx]


def _sha(text):
    import hashlib
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _diff_summary(old, new, old_label, new_label):
    # Compare with line endings intact so a final-newline edit is visible.
    # The first two records alone are headers. Real content can start +++/---.
    records = difflib.unified_diff(old.splitlines(keepends=True),
                                   new.splitlines(keepends=True),
                                   old_label, new_label, lineterm="", n=0)
    diff = []
    added = removed = 0
    for index, record in enumerate(records):
        diff.append(record.removesuffix("\n"))
        if index < 2 or record.startswith("@@"):
            continue
        added += int(record.startswith("+"))
        removed += int(record.startswith("-"))
        if not record.endswith("\n"):
            diff.append(r"\ No newline at end of file")
    return added, removed, diff


def check_vendored(root, manifest, fetch=False, repo_overrides=None,
                   env=None, siblings=None):
    if siblings is None:
        siblings = _SiblingReader(fetch)
    repos = resolve_repos(root, manifest, repo_overrides, env)
    results = []
    for i, v in enumerate(manifest.get("vendored") or []):
        name = v.get("name") or v["file"]
        row = {"name": name, "file": v["file"], "status": None}
        copy = _read_file(_resolve(root, v["file"]))
        if copy is None:
            row.update(status="missing", note="local copy missing or unreadable")
            results.append(row)
            continue
        body = _above_marker(copy, v.get("local_section"))
        row["sha256"] = _sha(body)
        pinned = str(v["sha256"]).lower() if v.get("sha256") else None
        edited = pinned is not None and pinned != row["sha256"]
        if pinned:
            row.update(expected_sha256=pinned, local_changed=edited)
        up = v.get("upstream")
        upstream_text = None
        if up:
            if "sha256" in up:
                row["expected_upstream_sha256"] = str(up["sha256"]).lower()
            abspath, display, cross, err = _locate(root, up["file"],
                                                   up.get("repo"), repos)
            row["upstream"] = display
            if err:
                row["source"] = f"unverified ({err})"
            elif cross:
                upstream_text, row["source"] = siblings.read(abspath)
            else:
                upstream_text = _read_file(abspath)
                row["source"] = "local"
            if upstream_text is None and not err and \
                    not str(row["source"]).startswith("unverified"):
                row["source"] = f"unverified ({display} not readable)"
        if upstream_text is not None:
            matches = body == upstream_text
            row["upstream_sha256"] = _sha(upstream_text)
            if "sha256" in up:
                # An adaptation has two independently reviewed baselines.
                # Even a newly identical pair must pass both pins.
                moved = row["upstream_sha256"] != str(up["sha256"]).lower()
                row["upstream_changed"] = moved
                row["status"] = "edited" if edited else "stale" if moved else "in_sync"
                if edited or moved:
                    sides = ("local and upstream" if edited and moved else
                             "local" if edited else "upstream")
                    row["note"] = f"{sides} changed since the reviewed adaptation"
                    if v.get("note"):
                        row["note"] += f" ({v['note']})"
            elif matches:
                row["status"] = "edited" if edited else "in_sync"
                if edited:
                    row["note"] = ("copy matches upstream but not its "
                                   "sha256 pin; update the pin")
            else:
                row["status"] = "edited" if edited else "stale"
                row["note"] = (
                    "local copy was edited since it was pinned"
                    if edited else
                    "upstream changed since this copy was taken" if pinned else
                    "files differ; without a pin the changed side is unknown")
            if not matches and row["status"] != "in_sync":
                added, removed, diff = _diff_summary(
                    body, upstream_text, v["file"], row["upstream"])
                row["diff"] = diff
                row["added"], row["removed"] = added, removed
        elif up:
            row["status"] = "unverified"
            if edited:
                row["note"] = "upstream unavailable; local copy also differs from its pin"
        else:  # pin only, no upstream to compare
            row["status"] = "edited" if edited else "in_sync"
            if edited:
                row["note"] = "local copy no longer matches its sha256 pin"
        results.append(row)
    summary = {s: sum(1 for r in results if r["status"] == s)
               for s in ("in_sync", "stale", "edited", "missing",
                         "unverified")}
    bad = summary["stale"] + summary["edited"] + summary["missing"] + \
        summary["unverified"]
    return {"vendored": results, "summary": summary,
            "exit_code": 1 if bad else 0}


def render_vendored(result, show_diff=False):
    s = result["summary"]
    _print(f"SSOT VENDORED — {len(result['vendored'])} copied file(s)")
    _print("")
    unpinned = any(r["status"] == "stale" and "expected_sha256" not in r
                   for r in result["vendored"])
    stale_title = "STALE (files differ)" if unpinned else "STALE (upstream moved)"
    for status, title in (("stale", stale_title),
                          ("edited", "EDITED LOCALLY"),
                          ("missing", "MISSING"),
                          ("unverified", "UNVERIFIED")):
        rows = [r for r in result["vendored"] if r["status"] == status]
        if not rows:
            continue
        _print(f"{title} ({len(rows)}):")
        for r in rows:
            up = f" vs {r['upstream']}" if r.get("upstream") else ""
            delta = (f" (+{r['added']}/-{r['removed']} lines)"
                     if "added" in r else "")
            src = f" [{r['source']}]" if r.get("source") else ""
            _print(f"  - {r['name']}: {r['file']}{up}{delta}{src}")
            if r.get("note"):
                _print(f"      {r['note']}")
            if show_diff and r.get("diff"):
                for d in r["diff"][:40]:
                    _print(f"      {d}")
                if len(r["diff"]) > 40:
                    _print(f"      ... {len(r['diff']) - 40} more diff lines")
        _print("")
    _print(f"{s['in_sync']} in sync, {s['stale']} stale, {s['edited']} "
           f"edited locally, {s['missing']} missing, {s['unverified']} "
           "unverified.")


# --------------------------------------------------------------------------- #
# Reporting (human-readable)
# --------------------------------------------------------------------------- #
def _print(*a):
    print(*a)


def render_check(result):
    s = result["summary"]
    in_sync = [f for f in result["facts"] if f["status"] == "in_sync"]
    _print(f"SSOT CHECK — {result['generated']}")
    _print("")
    if in_sync:
        _print(f"IN SYNC ({len(in_sync)}): " +
               ", ".join(f["name"] for f in in_sync))
        _print("")

    drifted = [f for f in result["facts"] if f["status"] == "drifted"]
    if drifted:
        _print(f"DRIFTED ({len(drifted)}):")
        for f in drifted:
            for cp in f["copies"]:
                if cp["status"] != "drifted":
                    continue
                tag = {"canonical_suspect": " (canonical suspect)",
                       "overstated": " (floor overstates)",
                       "floor_lagging": " (floor lagging)"}.get(
                           cp.get("direction"), "")
                _print(f"  - {f['name']}{tag} — canonical says "
                       f"{cp.get('canonical_value')!r}, copy says "
                       f"{cp.get('value')!r}")
                _print(f"      canonical: {f['canonical']['file']}:"
                       f"{f['canonical'].get('line')}")
                _print(f"      copy:      {cp['file']}:{cp.get('line')}")
                if cp.get("cross_repo"):
                    _print(f"      source:    {cp.get('source')}")
                if cp.get("note"):
                    _print(f"      note: {cp['note']}")
        _print("")

    moved = [f for f in result["facts"] if f["status"] == "canonical_moved"]
    if moved:
        _print(f"CANONICAL MOVED ({len(moved)}):")
        for f in moved:
            _print(f"  - {f['name']} — {f['canonical'].get('error')} "
                   f"in {f['canonical']['file']}")
        _print("")

    stale = [f for f in result["facts"]
             if any(c["status"] == "stale_entry" for c in f["copies"])]
    if stale:
        _print(f"STALE MANIFEST ENTRY ({len(stale)}):")
        for f in stale:
            for cp in f["copies"]:
                if cp["status"] == "stale_entry":
                    _print(f"  - {f['name']} — {cp.get('note')} "
                           f"({cp['file']})")
        _print("")

    unver = [f for f in result["facts"]
             if any(c["status"] == "unverified" for c in f["copies"])]
    if unver:
        _print(f"UNVERIFIED cross-repo ({len(unver)}):")
        for f in unver:
            for cp in f["copies"]:
                if cp["status"] == "unverified":
                    _print(f"  - {f['name']} — {cp.get('note')} ({cp['file']})")
        _print("")

    missing = []
    for f in result["facts"]:
        if f["status"] == "repo_missing" and "error" in f["canonical"]:
            missing.append((f["name"], f["canonical"]["file"],
                            f["canonical"]["error"]))
        for cp in f["copies"]:
            if cp["status"] == "repo_missing":
                missing.append((f["name"], cp["file"], cp.get("note")))
    if missing:
        _print(f"REPO NOT FOUND ({len(missing)}):")
        for name, where, note in missing:
            _print(f"  - {name} — {where}: {note}")
        _print("      fix: clone it, or point at it with --repo NAME=PATH, "
               "$SSOT_REPO_<NAME>, or $SSOT_REPOS_DIR")
        _print("")

    for kind, title, hint in (
            ("stale_value", "STALE VALUE",
             "a superseded value is still asserted"),
            ("restated", "RESTATED",
             "the current value is written outside the canonical and its "
             "declared copies")):
        rows = [(f, g) for f in result["facts"]
                for g in f.get("guard", {}).get("findings", [])
                if g["kind"] == kind]
        if not rows:
            continue
        _print(f"{title} ({len(rows)}) — {hint}:")
        for f, g in rows:
            _print(f"  - {f['name']} — {g['file']}:{g['line']} has "
                   f"{g['value']!r}; owner: {f['canonical']['file']}")
            _print(f"      {g['text']}")
        _print("")

    ambiguous = [(f["name"], side) for f in result["facts"]
                 for side in [f["canonical"], *f["copies"]]
                 if side.get("warning")]
    if ambiguous:
        mode = ("fails under --strict" if result.get("strict")
                else "advisory; --strict fails")
        _print(f"AMBIGUOUS LOCATORS ({len(ambiguous)}, {mode}) — the pattern "
               f"matched more than once and the first match was used:")
        for name, side in ambiguous:
            _print(f"  - {name} — {side['file']}:{side.get('line')}: "
                   f"{side['warning']}")
        _print("      fix: anchor the pattern so it matches exactly once")
        _print("")

    fresh_stale = [f for f in result["facts"]
                   if f.get("freshness", {}).get("stale")]
    if fresh_stale:
        _print(f"STALE CANONICAL — freshness ({len(fresh_stale)}):")
        for f in fresh_stale:
            fr = f["freshness"]
            _print(f"  - {f['name']} — {f['canonical']['file']} last edited "
                   f"{fr['last_edit']} ({fr['age_days']}d ago, max "
                   f"{fr['max_age_days']}d); owner: {fr.get('owner')}")
        _print("")

    parts = [f"{s['facts_checked']} facts checked"]
    if s["problems"] == 0:
        parts.append("all in sync")
    else:
        if s["drifted"]:
            parts.append(f"{s['drifted']} drifted")
        if s["canonical_moved"]:
            parts.append(f"{s['canonical_moved']} canonical moved")
        if s["stale_entry"]:
            parts.append(f"{s['stale_entry']} stale entries")
        if s["unverified"]:
            parts.append(f"{s['unverified']} unverified")
        if s["freshness_stale"]:
            parts.append(f"{s['freshness_stale']} stale canonical")
        if s.get("repo_missing"):
            parts.append(f"{s['repo_missing']} repo not found")
        if s.get("stale_value"):
            n = s["stale_value"]
            parts.append(f"{n} stale value{'' if n == 1 else 's'}")
        if s.get("restated"):
            parts.append(f"{s['restated']} restated")
    for key, label in (("vendor_problems", "vendored"), ("budget_problems", "budget")):
        if s.get(key):
            count = s[key]
            parts.append(f"{count} {label} issue{'' if count == 1 else 's'}")
    if s.get("warnings"):
        parts.append(f"{s['warnings']} ambiguous")
    _print(", ".join(parts) + ".")
    if result.get("vendored"):
        _print("")
        render_vendored(result["vendored"])
    if result.get("budgets"):
        _print("")
        render_budgets(result["budgets"])


def render_explain(result, name):
    f = result["facts"][0]
    _print(f"FACT: {f['name']}  (type: {f['type']})")
    c = f["canonical"]
    if "value" in c:
        _print(f"  canonical: {c['file']}:{c.get('line')} = {c['value']!r} "
               f"[{c.get('source')}]")
    else:
        _print(f"  canonical: {c['file']} — {c.get('error')}")
    if f.get("freshness"):
        fr = f["freshness"]
        if fr.get("skipped"):
            _print(f"  freshness: {fr['note']}")
        else:
            flag = "STALE" if fr["stale"] else "ok"
            _print(f"  freshness: {flag} — last edit {fr['last_edit']} "
                   f"({fr['age_days']}d, max {fr['max_age_days']}d), "
                   f"owner {fr.get('owner')}")
    _print(f"  copies ({len(f['copies'])}):")
    for cp in f["copies"]:
        val = cp.get("value", "—")
        _print(f"    [{cp['status']}] {cp['file']}:{cp.get('line')} = {val!r}"
               + (f"  ({cp['note']})" if cp.get("note") else ""))
    if "guard" in f:
        g = f["guard"]
        _print(f"  guard ({'superseded + restated' if g['restated'] else 'superseded'}"
               f"): {len(g['findings'])} finding(s)")
        for item in g["findings"]:
            _print(f"    [{item['kind']}] {item['file']}:{item['line']} = "
                   f"{item['value']!r}")


def render_discover(result):
    _print(f"SSOT DISCOVER — {date.today().isoformat()}  "
           f"({result['files_scanned']} files scanned)")
    _print("")
    if result["drift"]:
        _print("LIVE DRIFT CANDIDATES (same unit, different values):")
        for d in result["drift"]:
            vals = " vs ".join(d["values"])
            _print(f"  - {d['unit']}: {vals}")
            for o in d["occurrences"]:
                _print(f"      {o['file']}:{o['line']}  {o['value']}  "
                       f"\"{o['context'][:70]}\"")
        _print("")
    _print(f"PROPOSED FACTS ({len(result['proposals'])}):")
    for p in result["proposals"]:
        _print(f"  - {p['name']}: {p['value']} — canonical guess: "
               f"{p['canonical_guess']} ({p['reason']})")
        _print(f"      copies: " +
               ", ".join(sorted(set(f for f in p['files']
                                    if f != p['canonical_guess']))))
    _print("")
    _print(f"DISCARDED (low confidence): {len(result['discarded'])} "
           "single-file values")
    _print("")
    _print("Draft manifest is NOT written. Curate these entries, assign "
           "canonicals, then create .ssot.yaml by hand or with AI assistance.")


def _gha_escape_data(value):
    return (str(value).replace("%", "%25").replace("\r", "%0D")
            .replace("\n", "%0A"))


def _gha_escape_property(value):
    return (_gha_escape_data(value).replace(":", "%3A")
            .replace(",", "%2C"))


def _github_annotation_file(result, occurrence):
    """Return a path relative to the GitHub workspace/current directory."""
    root = result.get("root")
    if not root:
        return occurrence["file"]
    absolute = os.path.join(root, occurrence["file"])
    base = os.environ.get("GITHUB_WORKSPACE") or os.getcwd()
    try:
        relative = os.path.relpath(absolute, base)
    except ValueError:  # Different Windows drives cannot be relativized.
        return occurrence["file"]
    return relative.replace(os.sep, "/")


def render_discover_github(result):
    """Emit one GitHub warning per uncovered occurrence, never a failure."""
    seen = set()
    warnings = 0

    # A live-drift candidate is more useful than the repeated-value proposal
    # for the same occurrence, so render drift first and de-duplicate afterward.
    for drift in result["drift"]:
        values = " vs ".join(drift["values"])
        for occurrence in drift["occurrences"]:
            identity = _occurrence_identity(occurrence)
            if identity in seen:
                continue
            seen.add(identity)
            message = (f"Potential untracked drift for {drift['unit']}: "
                       f"{values}. This occurrence is not covered by the "
                       "SSOT manifest.")
            _print("::warning file=%s,line=%s,col=%s,endColumn=%s,title=%s::%s" % (
                _gha_escape_property(
                    _github_annotation_file(result, occurrence)),
                occurrence["line"],
                occurrence["_col"], occurrence["_end_column"],
                _gha_escape_property("Untracked SSOT drift"),
                _gha_escape_data(message)))
            warnings += 1

    for proposal in result["proposals"]:
        for occurrence in proposal["occurrences"]:
            identity = _occurrence_identity(occurrence)
            if identity in seen:
                continue
            seen.add(identity)
            message = (f"{proposal['value']!r} appears in multiple files, "
                       "but this occurrence is not covered by the SSOT "
                       "manifest. Add it as a copy or ignore the path.")
            _print("::warning file=%s,line=%s,col=%s,endColumn=%s,title=%s::%s" % (
                _gha_escape_property(
                    _github_annotation_file(result, occurrence)),
                occurrence["line"],
                occurrence["_col"], occurrence["_end_column"],
                _gha_escape_property("Untracked SSOT candidate"),
                _gha_escape_data(message)))
            warnings += 1

    _print(f"ssot-check discover: {warnings} uncovered candidate "
           f"occurrence(s); advisory only.")


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #
def _fail_config(msg):
    print(f"ssot-check: {msg}", file=sys.stderr)
    return 2


def _public_discovery_result(value):
    """Remove private capture offsets before producing machine-readable JSON."""
    if isinstance(value, dict):
        return {key: _public_discovery_result(item)
                for key, item in value.items() if not key.startswith("_")}
    if isinstance(value, list):
        return [_public_discovery_result(item) for item in value]
    return value


def cmd_validate(args):
    try:
        manifest = load_manifest(args.manifest)
    except ManifestError as exc:
        return _fail_config(f"{args.manifest}: {exc}")
    errors = validate_manifest(manifest)
    if errors:
        print(f"INVALID — {args.manifest} ({len(errors)} error(s)):")
        for e in errors:
            print(f"  {e}")
        return 2
    n = len(manifest.get("facts", []))
    print(f"VALID — {args.manifest}: {n} fact(s), schema OK.")
    return 0


def _repo_overrides(args, manifest=None):
    out = {}
    for item in getattr(args, "repo", None) or []:
        name, sep, path = item.partition("=")
        if not sep or not name or not path:
            raise ManifestError(f"--repo expects NAME=PATH, got {item!r}")
        out[name] = path
    if manifest is not None:
        # An override for a name the manifest never declares would be
        # silently unused — the same quiet misread a typo must not cause.
        declared = manifest.get("repos") or {}
        unknown = sorted(n for n in out if n not in declared)
        if unknown:
            names = ", ".join(repr(n) for n in unknown)
            known = ", ".join(sorted(declared)) or "(none)"
            raise ManifestError(f"--repo names a repo the manifest does not "
                                f"declare: {names}; declared repos: {known}")
    return out


def cmd_check(args):
    try:
        manifest = load_manifest(args.manifest)
    except ManifestError as exc:
        return _fail_config(f"{args.manifest}: {exc}")
    errors = validate_manifest(manifest)
    if errors:
        print(f"ssot-check: manifest invalid ({len(errors)} error(s)); "
              "run `ssot_check.py validate` for details.", file=sys.stderr)
        for e in errors[:5]:
            print(f"  {e}", file=sys.stderr)
        return 2
    root = args.root or os.path.dirname(os.path.abspath(args.manifest))
    try:
        overrides = _repo_overrides(args, manifest)
    except ManifestError as exc:
        return _fail_config(str(exc))
    result = check(root, manifest, fetch=args.fetch,
                   repo_overrides=overrides, manifest_path=args.manifest,
                   strict=args.strict)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        render_check(result)
    return result["exit_code"]


# --------------------------------------------------------------------------- #
# fleet: run `check` in several repos and report once. Each repo is checked
# exactly as `check` would check it from its own root with its own manifest;
# fleet adds nothing but the loop, a combined summary and one exit code.
# --------------------------------------------------------------------------- #
def load_fleet_file(path):
    """Read a fleet file: `repos:` as a list of paths relative to the file,
    or of {path, manifest} mappings. Raises ManifestError."""
    data = load_manifest(path)
    # A misspelled key would otherwise be ignored: `manifst:` would fall back
    # to .ssot.yaml and the repo would be skipped instead of checked.
    for key in data:
        if key != "repos":
            raise ManifestError(f"{path}: unknown key {key!r}; a fleet file "
                                "has only 'repos:'")
    entries = data.get("repos")
    if not isinstance(entries, list) or not entries:
        raise ManifestError(f"{path}: needs a non-empty 'repos:' list")
    base = os.path.dirname(os.path.abspath(path))
    out = []
    for i, item in enumerate(entries):
        if isinstance(item, str):
            item = {"path": item}
        if not isinstance(item, dict) or not isinstance(item.get("path"),
                                                        str):
            raise ManifestError(f"{path}: repos[{i}] must be a path or a "
                                "{path, manifest} mapping")
        for key in item:
            if key not in ("path", "manifest"):
                close = difflib.get_close_matches(str(key),
                                                  ["path", "manifest"], n=1)
                hint = f" (did you mean {close[0]!r}?)" if close else ""
                raise ManifestError(f"{path}: repos[{i}]: unknown key "
                                    f"{key!r}{hint}; allowed: manifest, path")
        manifest = item.get("manifest", ".ssot.yaml")
        if not isinstance(manifest, str):
            raise ManifestError(f"{path}: repos[{i}].manifest must be a "
                                "string")
        rp = os.path.expanduser(item["path"])
        out.append({"path": rp if os.path.isabs(rp) else
                    os.path.normpath(os.path.join(base, rp)),
                    "manifest": manifest,
                    "explicit": "manifest" in item})
    return out


def fleet(entries, fetch=False, repo_overrides=None, env=None, today=None):
    """Check every entry. Returns a combined result dict."""
    repo_overrides = repo_overrides or {}
    results = []
    for entry in entries:
        root = os.path.abspath(os.path.expanduser(entry["path"]))
        # A manifest path is relative to the repo unless it is absolute or
        # starts with ~, and the check runs from the manifest's directory,
        # as `check -f PATH` does.
        mname = os.path.expanduser(entry.get("manifest") or ".ssot.yaml")
        mpath = mname if os.path.isabs(mname) else os.path.join(root, mname)
        row = {"repo": os.path.basename(root.rstrip(os.sep)) or root,
               "root": root, "manifest": mpath}
        if not os.path.isdir(root):
            row.update(status="repo_missing",
                       note=f"directory not found: {root}")
        elif not os.path.isfile(mpath) and entry.get("explicit"):
            row.update(status="config_error",
                       note=f"manifest not found: {entry['manifest']} (named "
                            "in the fleet file)")
        elif not os.path.isfile(mpath):
            row.update(status="no_manifest",
                       note=f"no {entry.get('manifest') or '.ssot.yaml'}")
        else:
            try:
                manifest = load_manifest(mpath)
                errors = validate_manifest(manifest)
            except ManifestError as exc:
                errors = [str(exc)]
            if errors:
                row.update(status="config_error", note=errors[0],
                           errors=errors)
            else:
                declared = manifest.get("repos") or {}
                mine = {n: p for n, p in repo_overrides.items()
                        if n in declared}
                res = check(os.path.dirname(mpath), manifest, fetch=fetch,
                            today=today,
                            repo_overrides=mine, env=env,
                            manifest_path=mpath)
                row.update(status="ok" if res["exit_code"] == 0
                           else "problems", result=res)
        results.append(row)
    statuses = [r["status"] for r in results]
    checked = statuses.count("ok") + statuses.count("problems")
    if "config_error" in statuses:
        code = 2
    elif not checked and "repo_missing" not in statuses:
        code = 2  # every repo was skipped: nothing was checked
    elif "problems" in statuses or "repo_missing" in statuses:
        code = 1
    else:
        code = 0
    return {"version": __version__,
            "generated": (today or date.today()).isoformat(),
            "repos": results,
            "summary": {s: statuses.count(s) for s in
                        ("ok", "problems", "no_manifest", "repo_missing",
                         "config_error")},
            "exit_code": code}


def render_fleet(result):
    _print(f"SSOT FLEET — {result['generated']}  "
           f"({len(result['repos'])} repos)")
    _print("")
    for row in result["repos"]:
        if row["status"] in ("ok", "problems"):
            res = row["result"]
            s = res["summary"]
            scope = f"{s['facts_checked']} facts"
            if "vendored" in res:
                scope += f", {len(res['vendored']['vendored'])} vendored files"
            if "budgets" in res:
                scope += f", {len(res['budgets']['budgets'])} budget checks"
            if row["status"] == "ok":
                _print(f"  ok        {row['repo']}: {scope} in sync")
            else:
                n = s["problems"]
                _print(f"  PROBLEMS  {row['repo']}: {n} "
                       f"problem{'' if n == 1 else 's'} in {scope}")
        else:
            label = {"no_manifest": "skipped", "repo_missing": "MISSING",
                     "config_error": "ERROR"}[row["status"]]
            _print(f"  {label:<9} {row['repo']}: {row['note']}")
    for row in result["repos"]:
        if row["status"] != "problems":
            continue
        _print("")
        _print(f"== {row['repo']} ({row['root']})")
        render_check(row["result"])
    s = result["summary"]
    _print("")
    _print(f"{s['ok']} in sync, {s['problems']} with problems, "
           f"{s['repo_missing']} missing, {s['config_error']} config errors, "
           f"{s['no_manifest']} without a manifest.")
    if not s["ok"] and not s["problems"] and not s["repo_missing"] \
            and not s["config_error"]:
        _print("No repo had a manifest, so nothing was checked.")


def cmd_fleet(args):
    entries = []
    if args.fleet:
        try:
            entries += load_fleet_file(args.fleet)
        except ManifestError as exc:
            return _fail_config(str(exc))
    entries += [{"path": p, "manifest": ".ssot.yaml"} for p in args.paths]
    if not entries:
        return _fail_config("fleet: give repo paths or --fleet FILE")
    try:
        overrides = _repo_overrides(args)
    except ManifestError as exc:
        return _fail_config(str(exc))
    result = fleet(entries, fetch=args.fetch, repo_overrides=overrides)
    # A repo that could not be read (missing directory, invalid manifest) may
    # be the one that declares the name; report that failure, not "unknown".
    if overrides and not any(r["status"] in ("config_error", "repo_missing")
                             for r in result["repos"]):
        declared = set()
        for row in result["repos"]:
            if "result" in row:
                declared.update(row["result"].get("repos") or {})
        unknown = sorted(n for n in overrides if n not in declared)
        if unknown:
            return _fail_config("--repo names a repo no manifest declares: " +
                                ", ".join(unknown))
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        render_fleet(result)
    return result["exit_code"]


# --------------------------------------------------------------------------- #
# owners: the lookup to make before an edit. Given files, say which facts each
# one owns (and where the copies are), which it only copies (and who owns
# them), and which vendored files it is a copy or the upstream of. `--hook`
# answers the same question about one pending Claude Code edit, and speaks only
# when that edit would create drift. Reads files; never writes or fetches.
# --------------------------------------------------------------------------- #
OWNERS_MAX_COPIES = 20
# Claude Code replaces hook context over 10,000 characters with a preview.
OWNERS_HOOK_CHARS = 9000


class _PlainReader:
    """Reads siblings as plain files. `owners` needs their values, not the
    checkout metadata _SiblingReader runs git for."""

    def read(self, path):
        content = _read_file(path)
        return content, "local" if content is not None else "not readable"


def _existing_dir(path):
    d = os.path.dirname(os.path.abspath(path))
    while not os.path.isdir(d) and os.path.dirname(d) != d:
        d = os.path.dirname(d)
    return d


class _FileMatcher:
    """Decides whether two paths are the same file, treating the worktrees of
    one repository as one: an agent edits its own worktree while a manifest
    elsewhere names the main checkout."""

    def __init__(self):
        self._dirs = {}

    def identity(self, path):
        """(git common dir, path inside the work tree), or None."""
        d = _existing_dir(path)
        if d not in self._dirs:
            out = _git(["rev-parse", "--show-toplevel", "--git-common-dir"], d)
            lines = out.splitlines() if out else []
            self._dirs[d] = (
                (os.path.realpath(lines[0]),
                 os.path.realpath(os.path.join(d, lines[1])))
                if len(lines) == 2 else None)
        found = self._dirs[d]
        if not found:
            return None
        rel = _rel_under_root(found[0], path)
        return (found[1], rel) if rel else None

    def same(self, path, target):
        if not path:
            return False
        if os.path.normcase(os.path.realpath(path)) == \
                os.path.normcase(os.path.realpath(target)):
            return True
        # Ask git only about a path that ends the way the target's does.
        mine = self.identity(target)
        if not mine or not path.replace(os.sep, "/").endswith("/" + mine[1]):
            return False
        return self.identity(path) == mine


def nearest_manifest(path):
    """The .ssot.yaml governing a file: the first one found walking up from
    it, not looking past the top of the file's repository."""
    d = _existing_dir(path)
    while True:
        cand = os.path.join(d, ".ssot.yaml")
        if os.path.isfile(cand):
            return cand
        if os.path.exists(os.path.join(d, ".git")) or os.path.dirname(d) == d:
            return None
        d = os.path.dirname(d)


def _owner_loc(root, loc_file, repo, repos, primary):
    """Describe where a locator points, with a path the reader can open."""
    abspath, display, cross, _ = _locate(root, loc_file, repo, repos)
    abspath = os.path.abspath(abspath) if abspath else None
    if abspath and (cross or not primary):
        display = abspath
    return {"file": display, "path": abspath}


def _short_note(note):
    note = " ".join(str(note or "").split())
    return note if len(note) <= 240 else note[:237] + "..."


def _value_of(content, loc):
    if content is None:
        return None, None
    value, line, _, _ = extract_locator(content, loc)
    return value, line


def _owned_fact(root, fact, repos, ignore_paths, is_target, before, after,
                primary):
    """Finding for a target that holds the fact's canonical value. `after` is
    None for a plain lookup, else the file's text once the edit is applied."""
    canon = fact["canonical"]
    ftype = fact.get("type", "string")
    value, line = _value_of(before, canon)
    finding = {"role": "owner", "fact": fact["name"], "value": value,
               "line": line, "note": _short_note(fact.get("note"))}
    current = value
    if after is not None:
        new, _ = _value_of(after, canon)
        if value is None or (new is not None
                             and values_match(value, new, ftype)[0]):
            return None  # nothing was declared here yet, or it is unchanged
        finding["new_value"] = new
        current = new if new is not None else value
    monotonic = str(fact.get("monotonic", "")).lower() == "true"
    copies = []
    for cp in fact.get("copies") or []:
        concretes = [cp["file"]] if cp.get("repo") else \
            _expand_copy_files(root, cp["file"], ignore_paths)
        for concrete in concretes:
            row = _owner_loc(root, concrete, cp.get("repo"), repos, primary)
            if current is None:
                row["status"] = "unverified"
            elif after is not None and is_target(concrete, cp.get("repo")):
                res = _compare_copy({}, after, cp, current, ftype, monotonic)
                row.update({k: res[k] for k in ("status", "value", "line")
                            if k in res})
            else:
                res = _check_one_copy(root, concrete, cp, current, ftype,
                                      monotonic, _PlainReader(), repos)
                row.update({k: res[k] for k in ("status", "value", "line")
                            if k in res})
            copies.append(row)
    if after is not None and finding["new_value"] is not None:
        copies = [c for c in copies if c["status"] != "in_sync"]
        if not copies:
            return None
    finding["copies"] = copies
    return finding


def _copied_fact(root, fact, cp, repos, is_target, before, after, primary):
    """Finding for a target that holds a declared copy of the fact."""
    canon = fact["canonical"]
    ftype = fact.get("type", "string")
    owner = _owner_loc(root, canon["file"], canon.get("repo"), repos, primary)
    if after is not None and is_target(canon["file"], canon.get("repo")):
        text = after
    else:
        text = _read_file(owner["path"]) if owner["path"] else None
    owner["value"], owner["line"] = _value_of(text, canon)
    value, line = _value_of(before, cp)
    finding = {"role": "copy", "fact": fact["name"], "value": value,
               "line": line, "owner": owner, "note": _short_note(cp.get("note"))}
    if after is None:
        return finding
    new, _ = _value_of(after, cp)
    if new == value:
        return None
    if new is not None and owner["value"] is not None:
        if cp.get("relation") == "floor":
            agrees = compare_floor(owner["value"], new,
                                   cp.get("max_gap_pct"))[0]
        else:
            agrees = values_match(owner["value"], new, ftype,
                                  cp.get("rounding"))[0]
        if agrees:
            return None  # the edit brings the copy into line with its owner
    finding["new_value"] = new
    return finding


def _vendored_findings(root, manifest, repos, matcher, target, before, after,
                       primary):
    out = []
    for v in manifest.get("vendored") or []:
        name = v.get("name") or v["file"]
        up = v.get("upstream") or {}
        marker = v.get("local_section")
        copy = _owner_loc(root, v["file"], None, repos, primary)
        source = _owner_loc(root, up["file"], up.get("repo"), repos,
                            primary) if up else None
        if matcher.same(copy["path"], target):
            finding = {"role": "vendored", "name": name, "upstream": source,
                       "local_section": marker, "adapted": "sha256" in up,
                       "note": _short_note(v.get("note"))}
            if after is not None:
                body = _above_marker(after, marker)
                if before is not None and body == _above_marker(before,
                                                                marker):
                    continue
                if source and source["path"] and \
                        body == _read_file(source["path"]):
                    continue  # re-copied from upstream
            out.append(finding)
        if source and matcher.same(source["path"], target):
            if after is not None:
                if after == before:
                    continue
                local = _read_file(copy["path"])
                if before is not None and local is not None:
                    in_sync = (_sha(before) == str(up["sha256"]).lower()
                               if "sha256" in up else
                               _above_marker(local, marker) == before)
                    # Say it once, when the two part ways, not on every
                    # later edit to a file whose copy is already behind.
                    if not in_sync or _above_marker(local, marker) == after:
                        continue
            out.append({"role": "upstream", "name": name, "copy": copy,
                        "note": _short_note(v.get("note"))})
    return out


def find_owners(target, manifests, after=None, repo_overrides=None, env=None,
                matcher=None):
    """Everything `manifests` declares about one file. `manifests` is a list
    of (path, manifest, primary); `after` is the text a pending edit would
    leave, which limits the findings to drift that edit creates."""
    matcher = matcher or _FileMatcher()
    before = _read_file(target)
    findings = []
    for mpath, manifest, primary in manifests:
        root = os.path.dirname(os.path.abspath(mpath))
        declared = manifest.get("repos") or {}
        repos = resolve_repos(root, manifest,
                              {n: p for n, p in (repo_overrides or {}).items()
                               if n in declared}, env)
        ignore_paths = manifest.get("ignore_paths") or []

        def is_target(loc_file, repo):
            return matcher.same(_locate(root, loc_file, repo, repos)[0],
                                target)

        found = []
        for fact in manifest.get("facts") or []:
            canon = fact["canonical"]
            if is_target(canon["file"], canon.get("repo")):
                found.append(_owned_fact(root, fact, repos, ignore_paths,
                                         is_target, before, after, primary))
            for cp in fact.get("copies") or []:
                files = [cp["file"]] if cp.get("repo") else \
                    _expand_copy_files(root, cp["file"], ignore_paths)
                if any(is_target(f, cp.get("repo")) for f in files):
                    found.append(_copied_fact(root, fact, cp, repos,
                                              is_target, before, after,
                                              primary))
        found += _vendored_findings(root, manifest, repos, matcher, target,
                                    before, after, primary)
        for f in found:
            if f:
                f["manifest"] = os.path.abspath(mpath)
                findings.append(f)
    return findings


def _load_valid_manifest(path):
    manifest = load_manifest(path)
    errors = validate_manifest(manifest)
    if errors:
        raise ManifestError(errors[0])
    return manifest


def _at(row):
    """`file:line = value`, or why there is no value to show."""
    if not row["path"]:
        return f"{row['file']} (repo not checked out here)"
    if row.get("value") is None:
        why = "value not found" if os.path.isfile(row["path"]) \
            else "file not found"
        return f"{row['file']} ({why})"
    line = f":{row['line']}" if row.get("line") else ""
    return f"{row['file']}{line} = {row['value']}"


def _held(f):
    """The value a looked-up file holds for a fact, and where."""
    if f["value"] is None:
        return (" (its pattern matches nothing here now; fix the entry in "
                f"{f['manifest']})")
    line = f" at line {f['line']}" if f["line"] else ""
    return f" = {f['value']}{line}"


def describe_owner(f):
    """Lines of plain advice for one finding; shared by the CLI and hook."""
    pending = "new_value" in f
    if f["role"] == "owner":
        n = len(f["copies"])
        if pending and f["new_value"] is None:
            head = (f"This edit removes or rewords '{f['fact']}' "
                    f"({f['value']}), which this file owns. Update its "
                    f"canonical pattern in {f['manifest']}. Declared copies:")
        elif pending:
            head = (f"This edit changes '{f['fact']}' from {f['value']} to "
                    f"{f['new_value']}. This file owns it; "
                    f"{n} cop{'y' if n == 1 else 'ies'} still to update:")
        else:
            head = (f"OWNS '{f['fact']}'" + _held(f) +
                    (". Change it here, then update its copies:" if n else
                     ". No declared copies."))
        lines = [head] + [f"  - {_at(c)}"
                          for c in f["copies"][:OWNERS_MAX_COPIES]]
        if n > OWNERS_MAX_COPIES:
            lines.append(f"  - ... and {n - OWNERS_MAX_COPIES} more")
    elif f["role"] == "copy":
        owner = _at(f["owner"])
        if pending and f["new_value"] is None:
            lines = [f"This edit removes or rewords a declared copy of "
                     f"'{f['fact']}' ({f['value']}). If that is intended, "
                     f"update its entry in {f['manifest']}. "
                     f"The owner is {owner}."]
        elif pending:
            was = f" from {f['value']}" if f["value"] is not None else ""
            lines = [f"This edit sets '{f['fact']}'{was} to "
                     f"{f['new_value']}, but this file only copies it. The "
                     f"owner is {owner}. If the value really changed, change "
                     "the owner and every copy; otherwise restore it."]
        else:
            lines = [f"COPIES '{f['fact']}'" + _held(f) +
                     f". Owned by {owner}. Change the owner, not just this "
                     "copy."]
    elif f["role"] == "vendored":
        src = f["upstream"]["file"] if f["upstream"] else None
        if f["adapted"]:
            text = (f"VENDORED '{f['name']}': a reviewed adaptation of {src}. "
                    "After changing it, review and update its sha256 pin.")
        elif src:
            text = (f"VENDORED '{f['name']}': a copy of {src}. Change that "
                    "file and re-copy it; an edit made only here is drift.")
        else:
            text = (f"VENDORED '{f['name']}': pinned by sha256, with no "
                    "upstream declared. An edit here breaks the pin.")
        if f["local_section"]:
            text += (f" Text from {f['local_section']!r} down is local and "
                     "free to edit.")
        lines = [text]
    else:
        lines = [f"UPSTREAM of '{f['name']}': {f['copy']['file']} is a copy "
                 "of this file. Re-copy it after this change."]
    if f.get("note"):
        lines.append(f"  note: {f['note']}")
    return lines


def _pending_text(tool_input, before):
    """The file's text after a Claude Code Edit or Write, or None when the
    payload does not describe one that would succeed."""
    if isinstance(tool_input.get("content"), str):
        return tool_input["content"].replace("\r\n", "\n")
    old, new = tool_input.get("old_string"), tool_input.get("new_string")
    if not isinstance(old, str) or not isinstance(new, str):
        return None
    old, new = old.replace("\r\n", "\n"), new.replace("\r\n", "\n")
    if before is None or not old:
        return new if not old and not before else None
    if old not in before:
        return None
    return before.replace(old, new, -1 if tool_input.get("replace_all")
                          else 1)


def _owner_manifests(target, args, fleet_entries, matcher, problems):
    """[(path, manifest, primary)] to consult for one file. The file's own
    manifest comes first, so its worktree wins over the fleet's checkout."""
    candidates = []
    own = args.manifest or nearest_manifest(target)
    if own:
        candidates.append((own, True))
    for entry in fleet_entries:
        name = os.path.expanduser(entry["manifest"])
        path = os.path.join(entry["path"], name)
        if not os.path.isdir(entry["path"]):
            problems.append(f"fleet repo not found: {entry['path']}")
        elif os.path.isfile(path) or entry["explicit"]:
            candidates.append((path, False))
    out = []
    for path, primary in candidates:
        if any(matcher.same(path, seen) for seen, _, _ in out):
            continue
        try:
            out.append((path, _load_valid_manifest(path), primary))
        except ManifestError as exc:
            problems.append(f"{path}: {exc}")
    return out


def _owners_hook(args, fleet_entries, overrides, problems):
    """Answer one Claude Code PreToolUse event. Never returns 2: Claude Code
    reads that as "block this edit"."""
    try:
        # Bytes, because Windows would decode the payload as cp1252.
        event = json.loads(getattr(sys.stdin, "buffer", sys.stdin).read())
        tool_input = event["tool_input"]
        target = tool_input["file_path"]
        if not isinstance(target, str):
            raise TypeError
    except (ValueError, KeyError, TypeError):
        print("ssot-check: owners --hook expects a PreToolUse event for Edit "
              "or Write on stdin", file=sys.stderr)
        return 1
    target = os.path.join(str(event.get("cwd") or "."), target)
    matcher = _FileMatcher()
    manifests = _owner_manifests(target, args, fleet_entries, matcher,
                                 problems)
    after = _pending_text(tool_input, _read_file(target))
    findings = [] if after is None else find_owners(
        target, manifests, after=after, repo_overrides=overrides,
        matcher=matcher)
    lines = []
    for f in findings:
        lines += describe_owner(f)
    lines += [f"Ownership lookup incomplete: {p}"
              for p in dict.fromkeys(problems)]
    if lines:
        text = f"context-drift, about {target}:\n" + "\n".join(lines)
        if len(text) > OWNERS_HOOK_CHARS:
            text = text[:OWNERS_HOOK_CHARS] + \
                "\n(cut short; run `ssot_check.py owners FILE` for the rest)"
        print(json.dumps({"hookSpecificOutput": {
            "hookEventName": "PreToolUse", "additionalContext": text}}))
    return 0


def cmd_owners(args):
    problems = []
    fleet_entries, overrides = [], {}
    try:
        overrides = _repo_overrides(args)
        if args.fleet:
            fleet_entries = load_fleet_file(args.fleet)
    except ManifestError as exc:
        if not args.hook:
            return _fail_config(str(exc))
        problems.append(str(exc))
    if args.hook:
        return _owners_hook(args, fleet_entries, overrides, problems)
    if not args.files:
        return _fail_config("owners: give at least one file")
    matcher = _FileMatcher()
    files, unread, declared = [], [], set()
    for name in args.files:
        manifests = _owner_manifests(name, args, fleet_entries, matcher,
                                     problems)
        for _, manifest, _ in manifests:
            declared.update(manifest.get("repos") or {})
        if not manifests:
            unread.append(name)
        files.append({"file": name,
                      "manifests": [os.path.abspath(p)
                                    for p, _, _ in manifests],
                      "findings": find_owners(
                          name, manifests, repo_overrides=overrides,
                          matcher=matcher)})
    problems = list(dict.fromkeys(problems))
    unknown = sorted(n for n in overrides if n not in declared)
    if unknown and not problems:
        return _fail_config("--repo names a repo no manifest declares: " +
                            ", ".join(unknown))
    if unread and not problems:
        problems.append("no .ssot.yaml found for " + ", ".join(unread) +
                        " (name one with -f or --fleet)")
    code = 2 if problems else 0
    if args.json:
        print(json.dumps({"version": __version__, "files": files,
                          "problems": problems, "exit_code": code}, indent=2,
                         ensure_ascii=False))
        return code
    for row in files:
        if not row["manifests"]:
            continue
        _print(row["file"])
        for f in row["findings"]:
            for line in describe_owner(f):
                _print(f"  {line}")
        if not row["findings"]:
            _print("  No declared fact or vendored file here (looked in "
                   f"{', '.join(row['manifests'])}).")
    for p in problems:
        _fail_config(p)
    return code


# --------------------------------------------------------------------------- #
# fix: rewrite drifted copies from their canonical value. The only command
# that edits files, so it is narrow on purpose: a dry run (a diff) unless
# --write; local copies with an exact relation and a regex locator only; and
# it refuses anything where the canonical may be the stale side.
# --------------------------------------------------------------------------- #
FIXABLE_TYPES = {"string", "integer", "currency", "semver"}


def _group_thousands(digits, sep):
    neg = digits.startswith("-")
    d = digits.lstrip("-")
    out = []
    while len(d) > 3:
        out.insert(0, d[-3:])
        d = d[:-3]
    out.insert(0, d)
    return ("-" if neg else "") + sep.join(out)


def format_like(canonical, copy, ftype):
    """Write the canonical value the way the copy writes its values.

    '1268' into a copy written '1,100+' gives '1,268+'; '$1500' into '1,200'
    gives '1,500'. What the copy does not show comes from the canonical:
    '$1,249.50' into '$999' gives '$1,249.50'. Returns None when the value
    cannot be carried over.
    """
    plus = "+" if copy.strip().endswith("+") else ""
    if ftype == "string":
        return canonical.strip()
    if ftype == "semver":
        core = canonical.strip().lstrip("vV")
        prefix = copy.strip()[:1] if copy.strip()[:1] in "vV" else ""
        return prefix + core + plus
    try:
        norm = normalize_value(canonical, ftype)
    except ValueError:
        return None
    body = _strip_trailing_plus(copy)
    # Under four digits, a copy says nothing about how it groups thousands.
    style = body if re.search(r"\d{4}|\d\D\d{3}", body.partition(".")[0]) \
        else canonical
    sep = ","
    for cand in (",", "_", " "):
        if re.search(r"\d" + re.escape(cand) + r"\d{3}", style):
            sep = cand
            break
    else:
        sep = ""
    if ftype == "integer":
        return (_group_thousands(norm, sep) if sep else norm) + plus
    # currency
    symbol = body[:1] if body[:1] in CURRENCY_SYMBOLS else ""
    whole, _, frac = norm.partition(".")
    m = re.search(r"\.(\d+)$", body)
    if frac and not m:  # the copy shows no cents, so write the canonical's
        m = re.search(r"\.(\d+)$", _strip_trailing_plus(canonical))
    if m:
        frac = frac.ljust(len(m.group(1)), "0")
    text = (_group_thousands(whole, sep) if sep else whole)
    return symbol + text + ("." + frac if frac else "") + plus


def _read_raw(path):
    try:
        with open(path, encoding="utf-8", newline="") as fh:
            return fh.read()
    except (OSError, UnicodeDecodeError):
        return None


def plan_fixes(root, manifest, result, snapshots=None):
    """Return (edits, refusals). edits: {relpath: [(start, end, old, new,
    fact)]}; refusals: [(fact, file, reason)] for drift fix will not touch."""
    if snapshots is None:
        snapshots = {}
    patterns, protected = {}, {}
    by_name = {f["name"]: f for f in result["facts"]}
    edits, refusals = {}, []
    for fact in manifest.get("facts") or []:
        fr = by_name.get(fact["name"])
        if not fr:
            continue
        ftype = fact.get("type", "string")
        cval = fr["canonical"].get("value")
        canon = fr["canonical"]
        if canon.get("source") == "local" and cval is not None:
            protected.setdefault(canon["file"], []).append((fact["canonical"], cval))
        for res in fr["copies"]:
            if res["status"] not in ("drifted", "in_sync"):
                continue
            cp = fact["copies"][res["locator_index"]]
            name, rel = fact["name"], res["file"]
            if res["status"] == "in_sync":
                if not res.get("cross_repo"):
                    protected.setdefault(rel, []).append((cp, res["value"]))
                continue
            reason = None
            if res.get("cross_repo"):
                reason = "in another repo; fix it there"
            elif fr["canonical"].get("warning"):
                reason = "ambiguous canonical pattern"
            elif cp.get("relation") == "floor":
                reason = "a floor is written by a person; pick the " \
                         "round number by hand"
            elif cp.get("rounding"):
                reason = "a rounded copy is written by its own script"
            elif cp.get("json") is not None:
                reason = "JSON copies are not rewritten"
            elif res.get("direction") == "canonical_suspect":
                reason = "canonical suspect: the copy is higher, so " \
                         "the canonical may be the stale side"
            elif ftype not in FIXABLE_TYPES:
                reason = f"type {ftype} is not rewritten"
            elif cval is None:
                reason = "no canonical value"
            elif not _inside(os.path.realpath(_resolve(root, rel)),
                             os.path.realpath(root)):
                # A literal copy path can be a symlink out of the repo;
                # writing through it would edit a file fix must not touch.
                reason = "resolves outside the repo (symlink); not " \
                         "rewritten"
            if reason:
                refusals.append((name, rel, reason))
                continue
            if rel not in snapshots:
                snapshots[rel] = _read_raw(_resolve(root, rel))
            content = snapshots[rel]
            if content is None:
                refusals.append((name, rel, "unreadable"))
                continue
            old, _, count, start, end = _extract_details(content,
                                                         cp["pattern"])
            if old is None:
                refusals.append((name, rel, "pattern no longer "
                                 "matches"))
                continue
            if count > 1:
                refusals.append((name, rel, f"pattern matches "
                                 f"{count}x; fix by hand or tighten it"))
                continue
            if old != res["value"]:
                refusals.append((name, rel, "copy changed since check"))
                continue
            try:
                normalize_value(old, ftype)
            except ValueError:
                # Writing over "1,100 users" would delete "users".
                refusals.append((name, rel, "the pattern captures more than "
                                 f"a plain {ftype} value; tighten it or fix "
                                 "by hand"))
                continue
            new = format_like(cval, old, ftype)
            ok = new is not None and values_match(cval, new, ftype)[0]
            if not ok:
                refusals.append((name, rel, "could not write the "
                                 "canonical in the copy's format"))
                continue
            edits.setdefault(rel, []).append((start, end, old, new,
                                              name))
            patterns.setdefault(rel, []).append((cp["pattern"], new))
    # Two facts editing overlapping text in one file cannot both be right.
    for rel, items in list(edits.items()):
        items.sort()
        reason = None
        if any(a[1] > b[0] for a, b in zip(items, items[1:])):
            reason = "overlaps another fact's edit in the same file"
        else:
            # A replacement can invalidate its own locator (e.g. a wider
            # number) or change the surrounding text another locator needs.
            preview = apply_edits(snapshots[rel], items)
            for pattern, expected in patterns[rel]:
                value, _, count = extract(preview, pattern)
                if count != 1 or value != expected:
                    reason = "replacement would invalidate a copy pattern"
                    break
            normalized = preview.replace("\r\n", "\n").replace("\r", "\n")
            original = snapshots[rel].replace("\r\n", "\n").replace("\r", "\n")
            for locator, expected in protected.get(rel, []):
                value, _, count, _ = extract_locator(normalized, locator)
                # A locator that was already ambiguous stays an advisory
                # warning; only a changed value or match count is a disturbance.
                before = extract_locator(original, locator)[2]
                if value != expected or count != before:
                    reason = "edit would disturb a canonical or in-sync locator"
                    break
        if reason:
            refusals.extend((item[4], rel, reason) for item in items)
            del edits[rel]
    return edits, refusals


def apply_edits(content, items):
    for start, end, _, new, _ in sorted(items, reverse=True):
        content = content[:start] + new + content[end:]
    return content


def cmd_fix(args):
    try:
        manifest = load_manifest(args.manifest)
    except ManifestError as exc:
        return _fail_config(f"{args.manifest}: {exc}")
    errors = validate_manifest(manifest)
    if errors:
        return _fail_config(f"manifest invalid; run validate ({errors[0]})")
    root = args.root or os.path.dirname(os.path.abspath(args.manifest))
    try:
        overrides = _repo_overrides(args, manifest)
    except ManifestError as exc:
        return _fail_config(str(exc))
    result = check(root, manifest, repo_overrides=overrides,
                   manifest_path=args.manifest)
    snapshots = {}
    edits, refusals = plan_fixes(root, manifest, result, snapshots)
    for rel in sorted(edits):
        before = snapshots[rel]
        after = apply_edits(before, edits[rel])
        _, _, diff = _diff_summary(before, after, f"a/{rel}", f"b/{rel}")
        for line in diff:
            _print(line)
        if args.write:
            try:
                with open(_resolve(root, rel), "r+", encoding="utf-8",
                          newline="") as fh:
                    if fh.read() != before:
                        raise ValueError("file changed after planning")
                    fh.seek(0)
                    fh.write(after)
                    fh.truncate()
            except (OSError, ValueError) as exc:
                for item in edits.pop(rel):
                    refusals.append((item[4], rel, f"write failed: {exc}"))
    n = sum(len(v) for v in edits.values())
    if refusals:
        _print("")
        _print(f"NOT FIXED ({len(refusals)}):")
        for name, where, reason in refusals:
            _print(f"  - {name} — {where}: {reason}")
    _print("")
    if not n:
        _print("Nothing to fix." if not refusals else
               "Nothing fix can rewrite safely.")
        return 1 if refusals else 0
    if not args.write:
        _print(f"{n} cop{'y' if n == 1 else 'ies'} in {len(edits)} "
               f"file{'' if len(edits) == 1 else 's'} would change. "
               "Re-run with --write to apply.")
        return 1
    after = check(root, manifest, repo_overrides=overrides,
                  manifest_path=args.manifest)
    fixed_files = set(edits)
    remaining = [c for f in after["facts"] for c in f["copies"]
                 if c["status"] == "drifted" or
                 (c["file"] in fixed_files and c["status"] != "in_sync")]
    _print(f"Rewrote {n} cop{'y' if n == 1 else 'ies'} in {len(edits)} "
           f"file{'' if len(edits) == 1 else 's'}; re-check: "
           + ("all rewritten copies in sync." if not remaining
              else f"{len(remaining)} copies still unresolved."))
    return 1 if (remaining or refusals) else 0


def cmd_discover(args):
    # The annotation text states that an occurrence is not covered by the
    # manifest, which is only established by the --untracked-only pass.
    if args.github_annotations and not args.untracked_only:
        return _fail_config(
            "discover --github-annotations requires --untracked-only")

    manifest = None
    manifest_ignore = []
    mpath = args.manifest
    explicit_manifest = mpath is not None
    if mpath is None:
        candidate = os.path.join(args.root or ".", ".ssot.yaml")
        if os.path.isfile(candidate):
            mpath = candidate
    if mpath is not None:
        try:
            manifest = load_manifest(mpath)
        except ManifestError as exc:
            if explicit_manifest or args.untracked_only:
                return _fail_config(f"{mpath}: {exc}")
        if manifest is not None:
            # Plain discovery historically honored ignore_paths from an
            # auto-loaded draft before the manifest had a complete facts
            # section. Preserve that useful behavior, but only for a valid
            # list of strings; explicit/coverage manifests remain strict.
            ignore_paths = manifest.get("ignore_paths")
            if isinstance(ignore_paths, list) and all(
                    isinstance(path, str) for path in ignore_paths):
                manifest_ignore = ignore_paths
            errors = validate_manifest(manifest)
            if errors:
                if explicit_manifest or args.untracked_only:
                    return _fail_config(
                        f"manifest invalid; run validate ({errors[0]})")
                manifest = None

    if args.untracked_only and manifest is None:
        return _fail_config(
            "discover --untracked-only requires a valid SSOT manifest")

    # Match check/explain: a manifest's relative paths are resolved against its
    # own directory unless --root says otherwise. Resolving them against the
    # working directory instead silently matches nothing, which reads as "the
    # manifest covers none of this" rather than as the misconfiguration it is.
    root = args.root
    if root is None:
        root = (os.path.dirname(os.path.abspath(mpath)) if mpath is not None
                else ".")

    result = discover(root, ignore_paths=args.ignore or manifest_ignore)
    if args.untracked_only:
        add_manifest_coverage(root, result, manifest)
        result = filter_uncovered_discovery(result)
        result["manifest"] = os.path.abspath(mpath)
        if not result["manifest_locators"]:
            print(f"ssot-check: no manifest locator resolved under {root!r}; "
                  "every occurrence will be reported as uncovered. Check "
                  "--root and the manifest's file paths.", file=sys.stderr)
    if args.json:
        print(json.dumps(_public_discovery_result(result), indent=2))
    elif args.github_annotations:
        render_discover_github(result)
    else:
        render_discover(result)
    return 0


def cmd_explain(args):
    try:
        manifest = load_manifest(args.manifest)
    except ManifestError as exc:
        return _fail_config(f"{args.manifest}: {exc}")
    errors = validate_manifest(manifest)
    if errors:
        return _fail_config(f"manifest invalid; run validate ({errors[0]})")
    root = args.root or os.path.dirname(os.path.abspath(args.manifest))
    try:
        overrides = _repo_overrides(args, manifest)
    except ManifestError as exc:
        return _fail_config(str(exc))
    result = explain(root, manifest, args.name, fetch=args.fetch,
                     repo_overrides=overrides, manifest_path=args.manifest)
    if result is None:
        return _fail_config(f"no fact named {args.name!r} in {args.manifest}")
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        render_explain(result, args.name)
    return 0


def cmd_pointers(args):
    manifest = None
    mpath = args.manifest
    if mpath is None and os.path.isfile(os.path.join(args.root or ".",
                                                     ".ssot.yaml")):
        mpath = os.path.join(args.root or ".", ".ssot.yaml")
    if mpath is not None:
        try:
            manifest = load_manifest(mpath)
        except ManifestError as exc:
            return _fail_config(f"{mpath}: {exc}")
        errors = validate_manifest(manifest)
        if errors:
            return _fail_config(f"manifest invalid; run validate "
                                f"({errors[0]})")
    root = args.root or (os.path.dirname(os.path.abspath(mpath)) if mpath
                         else ".")
    overrides = {}
    for item in args.repo or []:
        name, sep, path = item.partition("=")
        if not sep or not name or not path:
            return _fail_config(f"--repo expects NAME=PATH, got {item!r}")
        overrides[name] = path
    try:
        if args.skip_marker:
            re.compile(args.skip_marker)
    except re.error as exc:
        return _fail_config(f"--skip-marker: invalid regex ({exc})")
    result = check_pointers(root, manifest, paths=args.path,
                            ignore=args.ignore, marker=args.marker,
                            overrides=overrides,
                            skip_marker=args.skip_marker)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        render_pointers(result, strict=args.strict)
    return pointers_exit_code(result, strict=args.strict)


def _optional_manifest(args):
    """Load -f, or <root>/.ssot.yaml when present. Returns (manifest, path)
    or raises ManifestError. A missing default manifest is not an error."""
    mpath = args.manifest
    if mpath is None:
        cand = os.path.join(args.root or ".", ".ssot.yaml")
        mpath = cand if os.path.isfile(cand) else None
    if mpath is None:
        return None, None
    manifest = load_manifest(mpath)
    errors = validate_manifest(manifest)
    if errors:
        raise ManifestError(f"manifest invalid; run validate ({errors[0]})")
    return manifest, mpath


def cmd_budget(args):
    try:
        manifest, mpath = _optional_manifest(args)
    except ManifestError as exc:
        return _fail_config(str(exc))
    root = args.root or (os.path.dirname(os.path.abspath(mpath)) if mpath
                         else ".")
    if not os.path.isdir(root):
        return _fail_config(f"budget root is not a directory: {root}")
    budgets = []
    presets = []
    for item in args.preset or []:
        for token in item.split(","):
            name = token.strip()
            if name != "all" and name not in BUDGET_PRESETS:
                return _fail_config(f"--preset: unknown preset {name!r}; one of "
                                    f"{', '.join(sorted(BUDGET_PRESETS))}, all")
            presets.append(name)
    for name in (BUDGET_PRESETS if "all" in presets else dict.fromkeys(presets)):
        budgets.append(dict(BUDGET_PRESETS[name], name=name))
    declared = (manifest or {}).get("budgets") or []
    budgets.extend(declared)
    if not budgets:
        budgets = [dict(b, name=n) for n, b in BUDGET_PRESETS.items()]
    ignore = list((manifest or {}).get("ignore_paths") or []) + \
        list(args.ignore or [])
    result = check_budgets(root, budgets, ignore)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        render_budgets(result)
    return result["exit_code"]


def cmd_vendor(args):
    try:
        manifest = load_manifest(args.manifest)
    except ManifestError as exc:
        return _fail_config(f"{args.manifest}: {exc}")
    errors = validate_manifest(manifest)
    if errors:
        return _fail_config(f"manifest invalid; run validate ({errors[0]})")
    if not manifest.get("vendored"):
        return _fail_config(f"{args.manifest}: no 'vendored:' entries")
    root = args.root or os.path.dirname(os.path.abspath(args.manifest))
    try:
        overrides = _repo_overrides(args, manifest)
    except ManifestError as exc:
        return _fail_config(str(exc))
    result = check_vendored(root, manifest, fetch=args.fetch,
                            repo_overrides=overrides)
    if args.print_sha:
        for r in result["vendored"]:
            print(f"{r['name']}\t{r.get('sha256') or '-'}\t"
                  f"upstream {r.get('upstream_sha256') or '-'}")
        return 0
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        render_vendored(result, show_diff=args.diff)
    return result["exit_code"]


def _add_repo(sp):
    sp.add_argument("--repo", action="append", metavar="NAME=PATH",
                    help="where a named repo (manifest 'repos:') is checked "
                         "out on this machine; repeatable. Overrides "
                         "$SSOT_REPO_<NAME>, $SSOT_REPOS_DIR and the "
                         "manifest default")


def _add_fetch(sp):
    sp.add_argument("--fetch", action="store_true",
                    help="for cross-repo copies, run `git fetch` in the "
                         "sibling repo and compare against its remote-tracking "
                         "ref. This updates that repo's remote-tracking refs "
                         "and FETCH_HEAD and makes a network call; it never "
                         "pulls, rebases, or touches its working tree. Off by "
                         "default")


def build_parser():
    p = argparse.ArgumentParser(
        prog="ssot_check.py",
        description="Single-source-of-truth drift auditor (stdlib-only).")
    p.add_argument("--version", action="version",
                   version=f"ssot-check {__version__}")
    sub = p.add_subparsers(dest="command")

    def add_common(sp):
        sp.add_argument("-f", "--manifest", default=".ssot.yaml",
                        help="path to the manifest (default: .ssot.yaml)")
        sp.add_argument("--root", default=None,
                        help="repo root for relative paths "
                             "(default: manifest's directory)")

    c = sub.add_parser("check", help="verify copies against canonicals")
    add_common(c)
    c.add_argument("--json", action="store_true", help="machine-readable output")
    c.add_argument("--strict", action="store_true",
                   help="exit 1 when a pattern matches more than once "
                        "(an ambiguous locator) instead of only reporting it")
    _add_fetch(c)
    _add_repo(c)
    c.set_defaults(func=cmd_check)

    v = sub.add_parser("validate", help="check manifest structure")
    add_common(v)
    v.set_defaults(func=cmd_validate)

    d = sub.add_parser("discover", help="propose drift-prone facts from prose")
    d.add_argument("--root", default=None,
                   help="tree to scan (default: the manifest's directory, "
                        "or . when there is no manifest)")
    d.add_argument("-f", "--manifest", default=None,
                   help="manifest used to identify already-covered occurrences")
    d.add_argument("--ignore", action="append",
                   help="glob to skip (repeatable)")
    d.add_argument("--untracked-only", action="store_true",
                   help="with a manifest, report only uncovered occurrences")
    d.add_argument("--github-annotations", action="store_true",
                   help="emit advisory GitHub Actions warning annotations "
                        "(requires --untracked-only; --json takes precedence)")
    d.add_argument("--json", action="store_true", help="machine-readable output")
    d.set_defaults(func=cmd_discover)

    e = sub.add_parser("explain", help="show one fact's values")
    add_common(e)
    e.add_argument("name", help="fact name")
    e.add_argument("--json", action="store_true", help="machine-readable output")
    _add_fetch(e)
    _add_repo(e)
    e.set_defaults(func=cmd_explain)

    fx = sub.add_parser("fix", help="rewrite drifted local copies from the "
                                    "canonical (dry run unless --write)")
    add_common(fx)
    fx.add_argument("--write", action="store_true",
                    help="apply the changes; without it, only print a diff")
    _add_repo(fx)
    fx.set_defaults(func=cmd_fix)
    fl = sub.add_parser("fleet", help="check several repos and report once")
    fl.add_argument("paths", nargs="*", metavar="REPO",
                    help="repo directories, each with a .ssot.yaml")
    fl.add_argument("--fleet", metavar="FILE",
                    help="YAML file with a 'repos:' list of paths (relative "
                         "to the file) or {path, manifest} mappings")
    fl.add_argument("--json", action="store_true",
                    help="machine-readable output")
    _add_fetch(fl)
    _add_repo(fl)
    fl.set_defaults(func=cmd_fleet)
    pt = sub.add_parser("pointers",
                        help="check that every pointer marker's target "
                             "exists")
    pt.add_argument("--root", default=None,
                    help="tree to scan (default: the manifest's directory, "
                         "or .)")
    pt.add_argument("-f", "--manifest", default=None,
                    help="manifest whose ignore_paths and repos apply "
                         "(default: <root>/.ssot.yaml when present)")
    pt.add_argument("--marker", default=POINTER_MARKER,
                    help=f"pointer marker (default: {POINTER_MARKER})")
    pt.add_argument("--path", action="append",
                    help="glob of files to scan; repeatable (default: "
                         "Markdown, text and reST)")
    pt.add_argument("--ignore", action="append",
                    help="glob or dir/ prefix to skip; repeatable")
    pt.add_argument("--repo", action="append", metavar="NAME=PATH",
                    help="where another repo named by a pointer is checked "
                         "out; repeatable")
    pt.add_argument("--skip-marker", default=None,
                    help="regex; files matching it are skipped (default: "
                         "the manifest's guard_skip_marker)")
    pt.add_argument("--strict", action="store_true",
                    help="also fail on markers with no target")
    pt.add_argument("--json", action="store_true",
                    help="machine-readable output")
    pt.set_defaults(func=cmd_pointers)

    bg = sub.add_parser("budget",
                        help="simulate agent runtimes' load limits and name "
                             "the sections they never see")
    bg.add_argument("--root", default=None,
                    help="tree to scan (default: the manifest's directory, "
                         "or .)")
    bg.add_argument("-f", "--manifest", default=None,
                    help="manifest whose 'budgets:' and ignore_paths apply "
                         "(default: <root>/.ssot.yaml when present)")
    bg.add_argument("--preset", action="append",
                    help="built-in limit to apply: "
                         f"{', '.join(BUDGET_PRESETS)} or all; repeatable "
                         "or comma-separated. Default: the manifest's "
                         "budgets, or every preset when it declares none")
    bg.add_argument("--ignore", action="append",
                    help="glob to skip; repeatable")
    bg.add_argument("--json", action="store_true",
                    help="machine-readable output")
    bg.set_defaults(func=cmd_budget)

    vd = sub.add_parser("vendor",
                        help="check copied-in files (skills, prompts) "
                             "against their upstream")
    add_common(vd)
    vd.add_argument("--diff", action="store_true",
                    help="show the diff for stale or edited copies")
    vd.add_argument("--print-sha", action="store_true",
                    help="print each copy's current sha256 (for the pin) "
                         "and exit 0")
    vd.add_argument("--json", action="store_true",
                    help="machine-readable output")
    _add_fetch(vd)
    _add_repo(vd)
    vd.set_defaults(func=cmd_vendor)

    ow = sub.add_parser("owners",
                        help="before editing files: which facts they own, "
                             "which they only copy, and what is vendored")
    ow.add_argument("files", nargs="*", metavar="FILE")
    ow.add_argument("-f", "--manifest", default=None,
                    help="manifest to consult (default: the nearest "
                         ".ssot.yaml above each file, within its repo)")
    ow.add_argument("--fleet", metavar="FILE",
                    help="also consult the manifest of every repo in this "
                         "fleet file, so facts declared in other repos count")
    ow.add_argument("--hook", action="store_true",
                    help="answer a Claude Code PreToolUse event on stdin, "
                         "only when the edit would create drift")
    ow.add_argument("--json", action="store_true",
                    help="machine-readable output")
    _add_repo(ow)
    ow.set_defaults(func=cmd_owners)
    return p


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    parser = build_parser()
    # Default subcommand is `check`. Global options (--version, -h/--help) are
    # owned by the top-level parser and must not be swept into the default
    # subcommand — doing so routed `--version` to `check`, which rejected it.
    known = {"check", "validate", "discover", "explain", "fix", "fleet",
             "pointers", "budget", "vendor", "owners"}
    global_opts = {"-h", "--help", "--version"}
    # Only the first token can select a subcommand. Option values such as
    # --manifest check or --root budget may themselves look like commands.
    if not argv or argv[0] not in known | global_opts:
        argv = ["check"] + argv
    args = parser.parse_args(argv)
    if not getattr(args, "func", None):
        parser.print_help()
        return 2
    root = getattr(args, "root", None)
    if root is not None and not os.path.isdir(root):
        return _fail_config(f"{args.command} root is not a directory: {root!r}")
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
