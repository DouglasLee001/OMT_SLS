"""Retired SLS controls disappear while normal search/proof entrypoints remain."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get('NIA_EMBEDDED_Z3', ROOT / 'build/z3'))
REMOVED_FLAGS = (
    '--no-sls-objective-neighborhoods',
    '--no-sls-plateau',
    '--no-sls-block-repair',
)
REMOVED_METADATA = (
    'sls_objective_neighborhoods_enabled',
    'sls_objective_neighborhood_evaluations',
    'sls_plateau_enabled', 'sls_plateau_calls', 'sls_plateau_moves',
    'sls_block_repair_enabled', 'sls_block_repair_calls',
)
SOURCE = '''(set-logic QF_NIA)
(declare-const x Int)
(assert (and (<= 0 x) (<= x 3)))
(minimize (* (- x 1) (- x 1)))
(check-sat)
'''


class RemovedSlsControlsCliTests(unittest.TestCase):
    def invoke(self, options=(), execution=('--mode=sls',)):
        with tempfile.TemporaryDirectory(prefix='omt-removed-sls-cli-') as d:
            source = Path(d) / 'input.smt2'
            source.write_text(SOURCE)
            result = subprocess.run(
                [str(BINARY), '--nia-ls', str(source), *execution,
                 '--initialize=off', '--timeout=.1', *options],
                capture_output=True, text=True, timeout=10)
            self.assertEqual(source.read_text(), SOURCE)
            return result

    def final(self, execution):
        result = self.invoke(execution=execution)
        self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
        events = [json.loads(line) for line in result.stdout.splitlines() if line.startswith('{')]
        self.assertTrue(events, result.stdout)
        return events[-1]

    def test_ordinary_sls_entry_remains_usable(self):
        final = self.final(('--mode=sls',))
        self.assertFalse(final['prove_optimal'])
        self.assertFalse(final['is_optimal'])
        self.assertFalse(final['is_unbounded'])
        self.assertTrue(final['model_validated'])
        self.assertIsNotNone(final['objective_value'])

    def test_ordinary_optimal_entry_remains_usable(self):
        final = self.final(('--mode=optimal',))
        self.assertTrue(final['prove_optimal'])
        self.assertTrue(final['model_validated'])
        self.assertIsNotNone(final['objective_value'])

    def test_removed_controls_are_rejected(self):
        for flag in REMOVED_FLAGS:
            with self.subTest(flag=flag):
                result = self.invoke((flag,))
                self.assertEqual(result.returncode, 2, (result.stdout, result.stderr))
                self.assertIn('unknown option', result.stderr)

    def test_removed_controls_with_values_are_rejected(self):
        for flag in REMOVED_FLAGS:
            with self.subTest(flag=flag):
                result = self.invoke((flag + '=yes',))
                self.assertEqual(result.returncode, 2)
                self.assertIn('unknown option', result.stderr)

    def test_help_omits_removed_controls(self):
        result = subprocess.run([str(BINARY), '--nia-ls', '--help'],
                                text=True, capture_output=True, timeout=5)
        self.assertEqual(result.returncode, 0)
        for flag in REMOVED_FLAGS:
            self.assertNotIn(flag, result.stdout)

    def test_final_metadata_omits_removed_controls(self):
        for execution in (('--mode=sls',), ('--mode=optimal',)):
            with self.subTest(execution=execution):
                final = self.final(execution)
                for key in REMOVED_METADATA:
                    self.assertNotIn(key, final)


if __name__ == '__main__':
    unittest.main()
