"""Tests for the `fix` subcommand. Run: python3 -m unittest discover tests"""

import io
import os
import sys
import tempfile
import textwrap
import unittest
import unittest.mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import ssot_check as sc  # noqa: E402


def write(path, content, newline=None):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline=newline) as fh:
        fh.write(content)


def read(path):
    with open(path, encoding="utf-8", newline="") as fh:
        return fh.read()


BASE = """\
    facts:
      - name: subs
        type: integer
        canonical:
          file: owner.md
          pattern: 'Subscribers: ([\\d,]+)'
        copies:
          - file: kit.md
            pattern: '([\\d,]+) readers'
"""


class FormatLikeTests(unittest.TestCase):
    def test_carries_the_copy_format(self):
        cases = [("1268", "1,100+", "integer", "1,268+"),
                 ("1500", "1200", "integer", "1500"),
                 ("170020", "170 000", "integer", "170 020"),
                 ("$2,400", "2,200", "currency", "2,400"),
                 ("2400", "$2,200.00", "currency", "$2,400.00"),
                 ("1.2.3", "v1.2.0", "semver", "v1.2.3"),
                 ("1.2.3", "1.2.0", "semver", "1.2.3"),
                 (" new ", "old", "string", "new"),
                 # A copy without cents still needs the canonical's.
                 ("$49.50", "$49", "currency", "$49.50"),
                 ("$50.00", "$49", "currency", "$50"),
                 # A copy under 1,000 can't show how it groups thousands.
                 ("1,268", "950", "integer", "1,268"),
                 ("1268", "950", "integer", "1268"),
                 ("1,268", "1100", "integer", "1268"),
                 ("$1,249.50", "$999", "currency", "$1,249.50"),
                 ("2.1.0-rc.1", "v2.0.0", "semver", "v2.1.0-rc.1")]
        for canon, copy, ftype, want in cases:
            with self.subTest(canon=canon, copy=copy):
                self.assertEqual(sc.format_like(canon, copy, ftype), want)


class FixTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name
        self.mpath = os.path.join(self.root, ".ssot.yaml")

    def tearDown(self):
        self.tmp.cleanup()

    def setup_repo(self, manifest=BASE, owner="Subscribers: 1,268\n",
                   kit="Join 1,100 readers today.\n", newline=None):
        write(self.mpath, textwrap.dedent(manifest))
        write(os.path.join(self.root, "owner.md"), owner)
        write(os.path.join(self.root, "kit.md"), kit, newline=newline)

    def run_fix(self, *extra):
        out = io.StringIO()
        with unittest.mock.patch("sys.stdout", out):
            code = sc.main(["fix", "-f", self.mpath] + list(extra))
        return code, out.getvalue()

    def kit(self):
        return read(os.path.join(self.root, "kit.md"))

    def test_dry_run_shows_diff_and_writes_nothing(self):
        self.setup_repo()
        code, out = self.run_fix()
        self.assertEqual(code, 1)
        self.assertIn("-Join 1,100 readers today.", out)
        self.assertIn("+Join 1,268 readers today.", out)
        self.assertIn("Re-run with --write", out)
        self.assertEqual(self.kit(), "Join 1,100 readers today.\n")

    def test_write_rewrites_and_rechecks(self):
        self.setup_repo()
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(self.kit(), "Join 1,268 readers today.\n")
        self.assertIn("all rewritten copies in sync", out)
        m = sc.load_manifest(self.mpath)
        self.assertEqual(sc.check(self.root, m, env={})["exit_code"], 0)

    def test_never_deletes_text_captured_with_the_value(self):
        # The pattern captures more than the value, so writing the value over
        # the capture would drop "users", "/mo" or the euro sign.
        for ftype, owner, kit in [("integer", "1,268", "1,100 users"),
                                  ("integer", "1,268", "**1,100**"),
                                  ("integer", "12", "twelve"),
                                  ("currency", "$59", "$49/mo"),
                                  ("currency", "$59", "$49 per seat"),
                                  ("currency", "€59", "49€"),
                                  ("semver", "2.1.0", "2.0.0 (stable)"),
                                  ("semver", "2.1.0", "latest")]:
            with self.subTest(kit=kit):
                self.setup_repo(f"""\
                    facts:
                      - name: subs
                        type: {ftype}
                        canonical:
                          file: owner.md
                          pattern: 'Value: (.+)'
                        copies:
                          - file: kit.md
                            pattern: 'Value: (.+)'
                    """, owner=f"Value: {owner}\n", kit=f"Value: {kit}\n")
                code, out = self.run_fix("--write")
                self.assertEqual(code, 1, out)
                self.assertIn(f"captures more than a plain {ftype}", out)
                self.assertEqual(self.kit(), f"Value: {kit}\n")

    def test_symlink_out_of_the_repo_is_refused_and_left_alone(self):
        # A literal copy path inside the repo that is a symlink to a file
        # outside it: fix must not write through it.
        with tempfile.TemporaryDirectory() as outside_dir:
            outside = os.path.join(outside_dir, "kit.md")
            write(outside, "Join 1,100 readers today.\n")
            write(self.mpath, textwrap.dedent(BASE))
            write(os.path.join(self.root, "owner.md"), "Subscribers: 1,268\n")
            try:
                os.symlink(outside, os.path.join(self.root, "kit.md"))
            except (OSError, NotImplementedError):  # pragma: no cover
                self.skipTest("symlinks unavailable")
            code, out = self.run_fix("--write")
            self.assertEqual(code, 1, out)
            self.assertIn("resolves outside the repo (symlink)", out)
            self.assertEqual(read(outside), "Join 1,100 readers today.\n")

    def test_symlink_inside_the_repo_is_still_fixed(self):
        # Must-not-fire complement: a symlink to a file inside the repo is
        # an ordinary local copy and is rewritten.
        write(self.mpath, textwrap.dedent(BASE))
        write(os.path.join(self.root, "owner.md"), "Subscribers: 1,268\n")
        target = os.path.join(self.root, "docs", "kit.md")
        write(target, "Join 1,100 readers today.\n")
        try:
            os.symlink(target, os.path.join(self.root, "kit.md"))
        except (OSError, NotImplementedError):  # pragma: no cover
            self.skipTest("symlinks unavailable")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(read(target), "Join 1,268 readers today.\n")

    def test_in_sync_is_nothing_to_fix(self):
        self.setup_repo(kit="Join 1,268 readers today.\n")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0)
        self.assertIn("Nothing to fix.", out)

    def test_crlf_and_surroundings_preserved(self):
        self.setup_repo(kit="a\r\nJoin 1,100 readers\r\nb\r\n", newline="")
        self.run_fix("--write")
        self.assertEqual(self.kit(), "a\r\nJoin 1,268 readers\r\nb\r\n")

    def assert_refused(self, manifest, needle, kit="Join 1,100 readers\n",
                       owner="Subscribers: 1,268\n"):
        self.setup_repo(manifest=manifest, kit=kit, owner=owner)
        before = self.kit()
        code, out = self.run_fix("--write")
        self.assertEqual(code, 1, out)
        self.assertIn("NOT FIXED", out)
        self.assertIn(needle, out)
        self.assertEqual(self.kit(), before)

    def test_refuses_floor_rounding_and_json(self):
        self.assert_refused(BASE + "            relation: floor\n"
                                   "            max_gap_pct: 5\n",
                            "floor")
        self.assert_refused(BASE + "            rounding: floor-100\n",
                            "rounded copy", kit="Join 1,100 readers\n",
                            owner="Subscribers: 1,268\n")

    def test_refuses_canonical_suspect(self):
        self.assert_refused(BASE.replace("type: integer",
                                         "type: integer\n        "
                                         "monotonic: true"),
                            "canonical suspect", kit="Join 1,300 readers\n")

    def test_refuses_ambiguous_pattern(self):
        self.assert_refused(BASE, "matches 2x",
                            kit="Join 1,100 readers\nor 1,100 readers\n")

    def test_each_same_file_locator_keeps_its_monotonic_direction(self):
        header, first = BASE.replace("type: integer", "type: integer\n        monotonic: true").split("          - file:")
        readers = "          - file:" + first
        people = "          - file: k*.md\n            pattern: '([0-9,]+) people'\n"
        for order in (readers + people, people + readers):
            self.setup_repo(manifest=header + order, kit="1,300 readers and 1,100 people")
            code, out = self.run_fix("--write")
            self.assertEqual(code, 1, out)
            self.assertIn("canonical suspect", out)
            self.assertEqual(self.kit(), "1,300 readers and 1,268 people")
            self.assertIn(r"\ No newline at end of file", out)

    def test_same_file_unchanged_locator_is_not_an_edit(self):
        m = BASE + "          - file: kit.md\n            pattern: '([0-9,]+) people'\n"
        self.setup_repo(manifest=m, kit="1268 readers and 1,100 people")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertIn("Rewrote 1 copy", out)
        self.assertEqual(self.kit(), "1268 readers and 1,268 people")

    def test_refuses_ambiguous_canonical(self):
        self.assert_refused(BASE, "ambiguous canonical",
                            owner="Subscribers: 500\nSubscribers: 1,268\n")

    def test_refuses_replacement_that_would_break_its_pattern(self):
        self.assert_refused(BASE.replace("([\\d,]+) readers", "([0-9]{2}) readers"),
                            "invalidate a copy pattern", kit="55 readers\n", owner="Subscribers: 500\n")

    def test_refuses_edit_that_invalidates_another_locator(self):
        m = BASE + "          - file: kit.md\n            pattern: '1,100 readers and ([0-9,]+) people'\n"
        self.assert_refused(m, "disturb", kit="1,100 readers and 1,268 people")

    def test_already_ambiguous_neighbour_does_not_block_edit(self):
        m = BASE + "          - file: kit.md\n            pattern: '([0-9]+) people'\n"
        self.setup_repo(manifest=m, owner="Subscribers: 1268\n",
                        kit="1,100 readers, 1268 people, 1268 people",
                        newline="\n")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(self.kit(), "1,268 readers, 1268 people, 1268 people")

    def test_other_facts_ambiguous_canonical_does_not_block_edit(self):
        m = BASE + (
            "      - name: tier\n"
            "        type: string\n"
            "        canonical:\n"
            "          file: kit.md\n"
            "          pattern: 'tier (\\w+)'\n"
            "        copies:\n"
            "          - file: owner.md\n"
            "            pattern: 'Plan: (\\w+)'\n")
        self.setup_repo(manifest=m, owner="Subscribers: 1,268\nPlan: gold\n",
                        kit="1,100 readers, tier gold, tier gold\n",
                        newline="\n")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(self.kit(), "1,268 readers, tier gold, tier gold\n")

    def test_changed_file_is_not_overwritten(self):
        self.setup_repo()
        plan = sc.plan_fixes

        def plan_then_change(*args, **kwargs):
            edits = plan(*args, **kwargs)
            write(os.path.join(self.root, "kit.md"), "Updated elsewhere. 1,100 readers\n")
            return edits

        with unittest.mock.patch.object(sc, "plan_fixes", plan_then_change):
            code, out = self.run_fix("--write")
        self.assertEqual(code, 1, out)
        self.assertIn("changed after planning", out)
        self.assertEqual(self.kit(), "Updated elsewhere. 1,100 readers\n")

    def test_refuses_dates(self):
        m = textwrap.dedent("""\
            facts:
              - name: launch
                type: date
                canonical:
                  file: owner.md
                  pattern: 'Launch: (\\S+)'
                copies:
                  - file: kit.md
                    pattern: 'on (\\S+) readers'
            """)
        self.assert_refused(m, "type date", kit="on 2026-01-01 readers\n",
                            owner="Launch: 2026-02-02\n")

    def test_refuses_other_repo(self):
        with tempfile.TemporaryDirectory() as parent:
            root = os.path.join(parent, "main")
            write(os.path.join(root, "owner.md"), "Subscribers: 1,268\n")
            write(os.path.join(parent, "site", "kit.md"), "1,100 readers\n")
            mpath = os.path.join(root, ".ssot.yaml")
            write(mpath, textwrap.dedent(BASE).replace(
                "      - file: kit.md",
                "      - repo: site\n        file: kit.md").replace(
                "facts:", "repos:\n  site:\nfacts:"))
            out = io.StringIO()
            with unittest.mock.patch("sys.stdout", out), \
                    unittest.mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("SSOT_REPOS_DIR", None)
                os.environ.pop("SSOT_REPO_SITE", None)
                self.assertEqual(sc.main(["fix", "-f", mpath, "--write"]), 1)
            self.assertIn("in another repo", out.getvalue())
            self.assertEqual(read(os.path.join(parent, "site", "kit.md")),
                             "1,100 readers\n")

    def test_two_facts_in_one_file(self):
        m = BASE + textwrap.indent(textwrap.dedent("""\
            - name: price
              type: currency
              canonical:
                file: owner.md
                pattern: 'Price: \\$([\\d,]+)'
              copies:
                - file: kit.md
                  pattern: 'for \\$([\\d,.]+)'
            """), "      ")
        self.setup_repo(manifest=m, owner="Subscribers: 1,268\nPrice: $40\n",
                        kit="Join 1,100 readers for $35.00\n")
        code, out = self.run_fix("--write")
        self.assertEqual(code, 0, out)
        self.assertEqual(self.kit(), "Join 1,268 readers for $40.00\n")


if __name__ == "__main__":
    unittest.main()
