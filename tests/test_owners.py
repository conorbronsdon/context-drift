"""Tests for `owners` and its Claude Code hook mode.
Run: python3 -m unittest discover tests"""

import contextlib
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import ssot_check as sc  # noqa: E402

CLI = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "ssot_check.py")

# `hub` holds the manifest. `product` owns the price and has no manifest, the
# layout in which a change to the canonical has nothing local to warn about it.
HUB = """repos:
  product:
  skills:
facts:
  - name: price
    type: integer
    canonical:
      repo: product
      file: docs/price.md
      pattern: 'Price: ([\\d,]+)'
    copies:
      - file: kit.md
        pattern: 'Only ([\\d,]+)'
        note: written by scripts/kit.py
      - file: ad.md
        pattern: '([\\d,]+)\\+ paid'
        relation: floor
vendored:
  - name: style
    file: copied/STYLE.md
    upstream:
      repo: skills
      file: STYLE.md
    local_section: "<!-- local -->"
"""


def write(path, content):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(content)


def git(cwd, *args):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t",
                    "-c", "commit.gpgsign=false", *args],
                   cwd=cwd, check=True, capture_output=True)


class OwnersCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = os.path.realpath(tmp.name)
        env = {k: v for k, v in os.environ.items()
               if not k.startswith("SSOT_")}
        patcher = unittest.mock.patch.dict(os.environ, env, clear=True)
        patcher.start()
        self.addCleanup(patcher.stop)
        write(self.p("hub/.ssot.yaml"), HUB)
        write(self.p("hub/kit.md"), "Kit\nOnly 1,268\n")
        write(self.p("hub/ad.md"), "1,000+ paid\n")
        write(self.p("hub/other.md"), "Nothing declared.\n")
        write(self.p("hub/copied/STYLE.md"), "Rule one.\n<!-- local -->\nMine\n")
        write(self.p("skills/STYLE.md"), "Rule one.\n")
        write(self.p("product/docs/price.md"), "Intro\nPrice: 1268\n")
        write(self.p("fleet.yaml"), "repos:\n  - hub\n  - product\n")
        for repo in ("hub", "product", "skills"):
            git(self.p(repo), "init", "-q")

    def p(self, rel):
        return os.path.join(self.dir, *rel.split("/"))

    def run_cli(self, *args, stdin=""):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), \
                unittest.mock.patch.object(sys, "stdin", io.StringIO(stdin)):
            code = sc.main(["owners", *args])
        return code, out.getvalue(), err.getvalue()

    def lookup(self, rel, *args):
        code, out, err = self.run_cli(self.p(rel), "--json", *args)
        self.assertEqual(code, 0, err)
        return json.loads(out)["files"][0]["findings"]

    def hook(self, rel, *args, **tool_input):
        """The context the hook adds for an edit, or '' when it is silent."""
        event = {"hook_event_name": "PreToolUse", "cwd": self.dir,
                 "tool_input": {"file_path": self.p(rel), **tool_input}}
        code, out, err = self.run_cli("--hook", *args,
                                      stdin=json.dumps(event))
        self.assertEqual((code, err), (0, ""))
        if not out:
            return ""
        payload = json.loads(out)["hookSpecificOutput"]
        self.assertEqual(payload["hookEventName"], "PreToolUse")
        self.assertNotIn("permissionDecision", payload)
        return payload["additionalContext"]

    def edit(self, rel, old, new, *args):
        return self.hook(rel, *args, old_string=old, new_string=new)


class LookupTests(OwnersCase):
    def test_copy_names_its_owner(self):
        (f,) = self.lookup("hub/kit.md")
        self.assertEqual((f["role"], f["fact"], f["value"], f["line"]),
                         ("copy", "price", "1,268", 2))
        self.assertEqual(f["owner"]["path"], self.p("product/docs/price.md"))
        self.assertEqual((f["owner"]["value"], f["owner"]["line"]),
                         ("1268", 2))

    def test_owner_in_a_repo_without_a_manifest_needs_the_fleet(self):
        code, _, err = self.run_cli(self.p("product/docs/price.md"))
        self.assertEqual(code, 2)
        self.assertIn("no .ssot.yaml found", err)
        (f,) = self.lookup("product/docs/price.md", "--fleet",
                           self.p("fleet.yaml"))
        self.assertEqual((f["role"], f["value"]), ("owner", "1268"))
        self.assertEqual([c["path"] for c in f["copies"]],
                         [self.p("hub/kit.md"), self.p("hub/ad.md")])

    def test_vendored_copy_and_its_upstream(self):
        (f,) = self.lookup("hub/copied/STYLE.md")
        self.assertEqual(f["role"], "vendored")
        self.assertEqual(f["upstream"]["path"], self.p("skills/STYLE.md"))
        (f,) = self.lookup("skills/STYLE.md", "--fleet", self.p("fleet.yaml"))
        self.assertEqual((f["role"], f["copy"]["path"]),
                         ("upstream", self.p("hub/copied/STYLE.md")))

    def test_undeclared_file_says_where_it_looked(self):
        code, out, _ = self.run_cli(self.p("hub/other.md"))
        self.assertEqual(code, 0)
        self.assertIn("No declared fact", out)
        self.assertIn(self.p("hub/.ssot.yaml"), out)

    def test_a_worktree_of_the_owning_repo_is_the_same_file(self):
        repo = self.p("product")
        git(repo, "add", ".")
        git(repo, "commit", "-qm", "x")
        git(repo, "worktree", "add", "-q", self.p("wt/task"))
        (f,) = self.lookup("wt/task/docs/price.md", "--fleet",
                           self.p("fleet.yaml"))
        self.assertEqual((f["role"], f["fact"]), ("owner", "price"))

    def test_same_relative_path_in_an_unrelated_repo_is_not_a_match(self):
        write(self.p("clone/docs/price.md"), "Price: 1268\n")
        git(self.p("clone"), "init", "-q")
        self.assertEqual(self.lookup("clone/docs/price.md", "--fleet",
                                     self.p("fleet.yaml")), [])

    def test_a_manifest_reached_twice_is_reported_once(self):
        self.assertEqual(len(self.lookup("hub/kit.md", "--fleet",
                                         self.p("fleet.yaml"))), 1)

    def test_nearest_manifest_stops_at_the_repo_top(self):
        write(self.p(".ssot.yaml"), HUB)
        self.assertIsNone(sc.nearest_manifest(self.p("product/docs/price.md")))

    def test_owner_repo_not_checked_out_is_said(self):
        os.rename(self.p("product"), self.p("gone"))
        _, out, _ = self.run_cli(self.p("hub/kit.md"))
        self.assertIn("product:docs/price.md (repo not checked out here)", out)

    def test_a_pattern_that_no_longer_matches_is_said(self):
        write(self.p("hub/kit.md"), "Reworded\n")
        _, out, _ = self.run_cli(self.p("hub/kit.md"))
        self.assertIn("matches nothing here now", out)

    def test_config_errors_exit_2(self):
        write(self.p("hub/.ssot.yaml"), "facts: 3\n")
        self.assertEqual(self.run_cli(self.p("hub/kit.md"))[0], 2)
        self.assertEqual(self.run_cli()[0], 2)

    def test_missing_fleet_repo_is_not_skipped_quietly(self):
        write(self.p("fleet.yaml"), "repos:\n  - hub\n  - nowhere\n")
        code, _, err = self.run_cli(self.p("hub/kit.md"), "--fleet",
                                    self.p("fleet.yaml"))
        self.assertEqual(code, 2)
        self.assertIn("nowhere", err)

    def test_unknown_repo_override_exits_2(self):
        code, _, err = self.run_cli(self.p("hub/kit.md"), "--repo", "nope=/x")
        self.assertEqual(code, 2)
        self.assertIn("nope", err)


class HookTests(OwnersCase):
    def test_editing_only_a_copy_names_the_owner(self):
        text = self.edit("hub/kit.md", "Only 1,268", "Only 1,300")
        self.assertIn("from 1,268 to 1,300", text)
        self.assertIn(self.p("product/docs/price.md") + ":2 = 1268", text)
        self.assertIn("written by scripts/kit.py", text)

    def test_edits_that_leave_the_value_alone_are_silent(self):
        self.assertEqual(self.edit("hub/kit.md", "Kit", "Media kit"), "")
        self.assertEqual(self.edit("hub/kit.md", "1,268", "1268"),
                         "")  # reformatted, still equal to the owner
        self.assertEqual(self.edit("hub/other.md", "Nothing", "Zero"), "")

    def test_changing_the_owner_lists_only_copies_left_behind(self):
        text = self.edit("product/docs/price.md", "1268", "1300",
                         "--fleet", self.p("fleet.yaml"))
        self.assertIn("from 1268 to 1300", text)
        self.assertIn("1 copy still to update", text)
        self.assertIn(self.p("hub/kit.md") + ":2 = 1,268", text)
        # 1,000+ is still a true floor.
        self.assertNotIn("ad.md", text)

    def test_unrelated_edit_to_an_owner_with_drifted_copies_is_silent(self):
        write(self.p("hub/kit.md"), "Only 9\n")
        self.assertEqual(self.edit("product/docs/price.md", "Intro", "Hello",
                                   "--fleet", self.p("fleet.yaml")), "")

    def test_catching_a_copy_up_with_its_owner_is_silent(self):
        write(self.p("product/docs/price.md"), "Price: 1300\n")
        self.assertEqual(self.edit("hub/kit.md", "1,268", "1,300"), "")
        self.assertEqual(self.edit("hub/ad.md", "1,000", "1,200"), "")
        self.assertIn("this file only copies it",
                      self.edit("hub/ad.md", "1,000", "2,000"))

    def test_rewording_a_locator_away_points_at_the_manifest(self):
        text = self.edit("hub/kit.md", "Only 1,268", "Cheap")
        self.assertIn("removes or rewords", text)
        self.assertIn(self.p("hub/.ssot.yaml"), text)
        text = self.edit("product/docs/price.md", "Price: 1268", "Free",
                         "--fleet", self.p("fleet.yaml"))
        self.assertIn("Update its canonical pattern", text)

    def test_write_is_compared_with_the_whole_new_text(self):
        self.assertEqual(self.hook("hub/kit.md", content="New\nOnly 1,268\n"),
                         "")
        self.assertIn("to 5", self.hook("hub/kit.md", content="Only 5\n"))

    def test_owner_and_copy_changed_together_in_one_file(self):
        write(self.p("one/.ssot.yaml"),
              "facts:\n  - name: n\n    canonical:\n      file: a.md\n"
              "      pattern: 'N: (\\d+)'\n    copies:\n      - file: a.md\n"
              "        pattern: 'again (\\d+)'\n")
        write(self.p("one/a.md"), "N: 4, again 4\n")
        self.assertEqual(self.edit("one/a.md", "N: 4, again 4",
                                   "N: 5, again 5"), "")
        self.assertIn("1 copy still to update",
                      self.edit("one/a.md", "N: 4", "N: 5"))

    def test_vendored_copy_edit_is_sent_upstream(self):
        text = self.edit("hub/copied/STYLE.md", "Rule one.", "Rule 1.")
        self.assertIn(self.p("skills/STYLE.md"), text)
        self.assertEqual(self.edit("hub/copied/STYLE.md", "Mine", "Yours"), "")

    def test_recopying_from_upstream_is_silent(self):
        write(self.p("skills/STYLE.md"), "Rule two.\n")
        self.assertEqual(self.edit("hub/copied/STYLE.md", "one", "two"), "")

    def test_upstream_edit_speaks_once(self):
        args = ("--fleet", self.p("fleet.yaml"))
        self.assertIn("Re-copy",
                      self.edit("skills/STYLE.md", "one", "two", *args))
        write(self.p("skills/STYLE.md"), "Rule two.\n")
        self.assertEqual(self.edit("skills/STYLE.md", "two", "three", *args),
                         "")

    def test_adaptation_pins(self):
        def sha(text):
            return hashlib.sha256(text.encode()).hexdigest()
        write(self.p("ad/.ssot.yaml"),
              "vendored:\n  - name: guide\n    file: short.md\n"
              f"    sha256: {sha('Short.')}\n    upstream:\n"
              f"      file: full.md\n      sha256: {sha('Full.')}\n")
        write(self.p("ad/short.md"), "Short.")
        write(self.p("ad/full.md"), "Full.")
        self.assertIn("reviewed adaptation",
                      self.edit("ad/short.md", "Short", "Shorter"))
        self.assertIn("UPSTREAM", self.edit("ad/full.md", "Full", "Fuller"))

    def test_broken_setup_is_reported_and_never_blocks(self):
        # Exit 2 from a PreToolUse hook blocks the edit.
        text = self.edit("hub/kit.md", "Kit", "K", "--fleet",
                         self.p("missing.yaml"))
        self.assertIn("lookup incomplete", text)
        write(self.p("hub/.ssot.yaml"), "facts: 3\n")
        self.assertIn("lookup incomplete", self.edit("hub/kit.md", "Kit", "K"))
        for bad in ("", "[]", "{}", '{"tool_input": {"file_path": 3}}'):
            code, out, err = self.run_cli("--hook", stdin=bad)
            self.assertEqual((code, out), (1, ""))
            self.assertIn("PreToolUse", err)

    def test_an_edit_that_would_fail_is_silent(self):
        self.assertEqual(self.edit("hub/kit.md", "absent", "Only 9"), "")

    def test_a_new_file_or_no_manifest_is_silent(self):
        self.assertEqual(self.hook("hub/new/deep.md", content="x"), "")
        self.assertEqual(self.edit("product/docs/price.md", "1268", "9"), "")

    def test_output_stays_under_the_context_cap(self):
        copies = "".join(f"      - file: c{i}.md\n        pattern: '(\\d+)'\n"
                         for i in range(60))
        write(self.p("many/.ssot.yaml"),
              "facts:\n  - name: n\n    canonical:\n      file: a.md\n"
              "      pattern: 'N: (\\d+)'\n    copies:\n" + copies)
        write(self.p("many/a.md"), "N: 4\n")
        for i in range(60):
            write(self.p(f"many/c{i}.md"), "4\n")
        text = self.edit("many/a.md", "N: 4", "N: 5")
        self.assertIn("60 copies still to update", text)
        self.assertIn("and 40 more", text)
        self.assertEqual(text.count(".md:1 = 4"), 20)
        self.assertLess(len(text), 10000)

    def test_as_a_process_with_utf8_payload(self):
        event = {"tool_input": {"file_path": self.p("hub/kit.md"),
                                "old_string": "Only 1,268",
                                "new_string": "⏳ Only 9"}}
        run = subprocess.run([sys.executable, CLI, "owners", "--hook"],
                             input=json.dumps(event, ensure_ascii=False)
                             .encode("utf-8"), capture_output=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("to 9", json.loads(run.stdout)["hookSpecificOutput"]
                      ["additionalContext"])


if __name__ == "__main__":
    unittest.main()
