import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "run_mask_case.py"


class MaskProfileTest(unittest.TestCase):
    def test_paired_changes(self):
        spec = importlib.util.spec_from_file_location("run_mask_case", SCRIPT)
        run = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(run)
        full = run.options("mask")
        self.assertEqual(run.options("mask-no-sls"), full + ["--no-objective-sls"])
        self.assertEqual(set(full) - set(run.options("no-ray")), {
            "--trajectory-ray", "--trajectory-only-ray", "--mask-trajectory-ray",
            "--unbounded-threshold=1000000", "--prove-unbounded",
        })
        self.assertFalse(set(run.options("no-ray")) - set(full))
        for name, flag in [("mask-ordinary", "--strict-bound-sls"), ("mask-smt", "--smt-improvement")]:
            opts = run.options(name)
            self.assertEqual(set(opts) - set(full), {flag})
            self.assertEqual(set(full) - set(opts), {
                "--affine-face-search", "--adaptive-goal-score", "--step-domain-search",
            })
        for name in run.PROFILES:
            opts = run.options(name)
            self.assertEqual(len(opts), len({opt.split("=")[0] for opt in opts}))

    def test_smt2_conversion_and_output_isolation(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            source = d / "has spaces.smt2"
            source.write_text("(set-logic QF_NIA)\n(declare-const x Int)\n"
                              "(assert (>= x 0))\n(maximize x)\n(check-sat)\n")
            output = d / "fresh"
            cmd = [sys.executable, str(SCRIPT), str(source), "--timeout", "4",
                   "--out", str(output)]
            solver = SCRIPT.parents[1] / "z3-nia/build/z3-omt-mask"
            if not solver.exists():
                self.skipTest("requires the paired experiment build")
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
            self.assertEqual(r.returncode, 0, r.stderr)
            result = json.loads(r.stdout.splitlines()[-1])
            self.assertTrue(result["is_unbounded"])
            self.assertEqual(result["unbounded_direction_backend"], "mask_trajectory")
            self.assertTrue((output / "model.tsv").exists())
            self.assertTrue((output / "input.nia").exists())
            repeat = subprocess.run(cmd, capture_output=True, text=True, timeout=5)
            self.assertNotEqual(repeat.returncode, 0)
            self.assertEqual(sorted(p.name for p in d.iterdir()), ["fresh", source.name])


if __name__ == "__main__":
    unittest.main()
