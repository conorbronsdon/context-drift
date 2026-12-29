"""Tests for bin/ssot-check. Run: python3 -m unittest discover tests"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)


class LauncherTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.tool = os.path.join(self.tmp.name, "tool")
        os.makedirs(os.path.join(self.tool, "bin"))
        for rel in ("ssot_check.py", "bin/ssot-check"):
            shutil.copy(os.path.join(REPO, rel), os.path.join(self.tool, rel))
        self.launcher = os.path.join(self.tool, "bin", "ssot-check")
        self.work = os.path.join(self.tmp.name, "work")
        os.makedirs(self.work)

    def run_cli(self, script, *args):
        env = {k: v for k, v in os.environ.items()
               if k not in ("PYTHONDONTWRITEBYTECODE", "PYTHONPYCACHEPREFIX")}
        return subprocess.run([sys.executable, script, *args], cwd=self.work,
                              env=env, capture_output=True, text=True)

    def write(self, name, text):
        with open(os.path.join(self.work, name), "w", encoding="utf-8") as fh:
            fh.write(text)

    def test_same_result_as_the_script(self):
        script = os.path.join(self.tool, "ssot_check.py")
        self.write("a.md", "Price: 4\n")
        self.write("b.md", "Only 5\n")
        self.write(".ssot.yaml", "facts:\n  - name: price\n    canonical:\n"
                   "      file: a.md\n      pattern: 'Price: (\\d+)'\n    copies:\n"
                   "      - file: b.md\n        pattern: 'Only (\\d+)'\n")
        for args, code in ((["--version"], 0), (["check"], 1), ([], 1),
                           (["validate"], 0), (["check", "-f", "none.yaml"], 2)):
            with self.subTest(args=args):
                got, want = self.run_cli(self.launcher, *args), self.run_cli(script, *args)
                self.assertEqual(want.returncode, code)
                self.assertEqual((got.returncode, got.stdout, got.stderr),
                                 (want.returncode, want.stdout, want.stderr))

    def test_caches_beside_the_tool_and_not_in_the_checked_repo(self):
        self.run_cli(self.launcher, "--version")
        self.assertTrue(os.listdir(os.path.join(self.tool, "__pycache__")))
        self.assertEqual(os.listdir(self.work), [])

    @unittest.skipIf(os.name == "nt", "symlinks need privileges on Windows")
    def test_works_through_a_symlink(self):
        link = os.path.join(self.tmp.name, "ssot-check")
        os.symlink(self.launcher, link)
        self.assertEqual(self.run_cli(link, "--version").returncode, 0)

    @unittest.skipIf(os.name == "nt", "no executable bit on Windows")
    def test_hook_entries_are_executable_files(self):
        with open(os.path.join(REPO, ".pre-commit-hooks.yaml"), encoding="utf-8") as fh:
            entries = re.findall(r"^  entry: (\S+)", fh.read(), re.M)
        self.assertEqual(len(entries), 4)
        for entry in entries:
            self.assertTrue(os.access(os.path.join(REPO, entry), os.X_OK), entry)


if __name__ == "__main__":
    unittest.main()
