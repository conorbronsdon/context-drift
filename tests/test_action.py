"""Execute the composite step with a recording CLI in a path containing spaces."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest

ACTION = (Path(__file__).resolve().parents[1] / "action.yml").read_text(encoding="utf-8")
SCRIPT = textwrap.dedent(ACTION.split("      run: |\n", 1)[1])


@unittest.skipUnless(shutil.which("bash") and shutil.which("python3"), "needs Bash and Python 3")
class ActionTests(unittest.TestCase):
    def run_step(self, status=0, **options):
        inputs = dict(manifest="path with spaces/*.yaml", root="", fetch="false",
                      json="false", strict="false", discover="off")
        inputs.update(options)
        with tempfile.TemporaryDirectory(prefix="action path ") as tmp:
            cli = Path(tmp) / "ssot_check.py"
            cli.write_text(
                "import json, sys\nprint(json.dumps(sys.argv[1:]))\n"
                f"if sys.argv[1] == 'check': sys.exit({status})\n",
                encoding="utf-8",
            )
            env = dict(os.environ, GITHUB_ACTION_PATH=tmp)
            for name, value in inputs.items():
                key = "SSOT_INPUT_" + name.upper()
                self.assertIn(key + ": ${{ inputs." + name + " }}", ACTION)
                env[key] = value
            result = subprocess.run(["bash", "-eo", "pipefail", "-c", SCRIPT],
                                    env=env, cwd=tmp, capture_output=True, text=True)
            return result, [json.loads(line) for line in result.stdout.splitlines()]

    def test_flags_and_paths(self):
        result, calls = self.run_step(fetch="TRUE", json="True", strict="tRue",
                                      discover="WARN", root="some root")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(calls, [
            ["check", "--manifest", "path with spaces/*.yaml", "--root", "some root",
             "--fetch", "--json", "--strict"],
            ["discover", "--manifest", "path with spaces/*.yaml", "--untracked-only",
             "--github-annotations", "--root", "some root"],
        ])

    def test_disabled(self):
        result, calls = self.run_step(discover="False", strict="FALSE")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(calls, [["check", "--manifest", "path with spaces/*.yaml"]])

    def test_invalid_input_stops_before_any_command(self):
        for key in ("strict", "json", "fetch", "discover"):
            with self.subTest(key=key):
                result, calls = self.run_step(**{"fetch": "true", key: "treu"})
                self.assertEqual(result.returncode, 2)
                self.assertIn("Invalid " + key, result.stderr)
                self.assertEqual(calls, [])

    def test_failed_check_skips_discovery_and_preserves_status(self):
        for status in (1, 2):
            with self.subTest(status=status):
                result, calls = self.run_step(status=status, discover="true")
                self.assertEqual(result.returncode, status)
                self.assertEqual(len(calls), 1)
