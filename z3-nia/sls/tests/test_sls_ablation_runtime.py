"""Removed SLS controls stay rejected; normal proof options retain their routing."""
import importlib.util
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[3]
ADAPTER_PATH = ROOT / 'z3-nia/experiment/runtime_adapter.py'
SPEC = importlib.util.spec_from_file_location('sls_ablation_adapter', ADAPTER_PATH)
ADAPTER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ADAPTER)
RETIRED_OPTIONS = (
    '--no-sls-objective-neighborhoods',
    '--no-sls-plateau',
    '--no-sls-block-repair',
)
PROOF_OPTIONS = ('--guarded-product', '--smt-exchange=backend',
                 '--optimality-bv-seconds=120')


class SlsControlRemovalTests(unittest.TestCase):
    def test_removed_sls_controls_are_rejected(self):
        for option in RETIRED_OPTIONS:
            for options in ([option], [option + '=true']):
                with self.subTest(options=options), self.assertRaisesRegex(
                        ValueError, 'unsupported solver option'):
                    ADAPTER.validated_solver_options(options)

    def test_full_proof_configuration_reaches_native_optimization(self):
        self.assertEqual(ADAPTER.validated_solver_options(PROOF_OPTIONS), PROOF_OPTIONS)
        command = ADAPTER.translate_command(
            ['old', 'case.nia', '--optimize', '--timeout=1200'],
            'embedded', '/solver', '/converter', PROOF_OPTIONS)
        self.assertEqual(command, ['/solver', '--nia-ls', '--native-input',
                                  'case.nia', '--optimize', '--timeout=1200',
                                  *PROOF_OPTIONS])

    def test_import_still_uses_only_import_controls(self):
        command = ADAPTER.translate_command(
            ['python', '/converter', 'case.smt2', '-o', 'case.nia', '--keep-definitions'],
            'embedded', '/solver', '/converter', PROOF_OPTIONS)
        self.assertEqual(command, ['/solver', '--nia-ls', 'case.smt2', '--import-only',
                                  '--export-native=case.nia', '--keep-definitions'])

    def test_frozen_baseline_command_is_unchanged(self):
        original = ['old', 'case.nia', '--optimize']
        self.assertEqual(ADAPTER.translate_command(
            original, 'baseline', '/solver', '/converter', PROOF_OPTIONS), original)


if __name__ == '__main__':
    unittest.main()
