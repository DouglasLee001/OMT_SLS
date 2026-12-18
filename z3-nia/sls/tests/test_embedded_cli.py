"""Small CLI regressions for the source-embedded Z3/NIA shell.

Set NIA_EMBEDDED_Z3 to the newly built shell. No external converter or old
NIA executable is invoked by these tests.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get('NIA_EMBEDDED_Z3', ROOT / 'build' / 'z3'))
SOURCE = '(set-logic QF_NIA)\n(declare-const x Int)\n(assert (= x 3))\n(minimize x)\n(check-sat)\n'


class EmbeddedCliTests(unittest.TestCase):
    def run_cli(self, *args, cwd=None, success=True):
        result = subprocess.run([str(BINARY), '--nia-ls', *map(str, args)],
                                cwd=cwd, text=True, capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0 if success else 2,
                         (result.stdout, result.stderr))
        return result

    def fixture(self, directory):
        source = Path(directory) / 'input.smt2'
        source.write_text(SOURCE)
        return source

    def test_embedded_help(self):
        result = self.run_cli('--help')
        for token in ('--nia-ls', '--native-input', '--mode', 'sls', 'unbounded', 'optimal'):
            self.assertIn(token, result.stdout)

    def test_goal_seed_can_publish_after_the_candidate_deadline(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'goal-seed.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n'
                '(assert (and (>= x 2) (<= x 20)))\n(minimize x)\n(check-sat)\n')
            model = root / 'model.tsv'
            pending = model.with_suffix('.tsv.tmp')
            os.mkfifo(pending)
            command = [str(BINARY), '--nia-ls', str(source), '--mode=sls', '--keep-definitions',
                       '--goal-initialization', '--initialize=off', '--target=4', '--timeout=5',
                       f'--model-output={model}']
            with subprocess.Popen(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as solver:
                try:
                    # Hold the model writer past the 0.2-second candidate slice.
                    time.sleep(0.5)
                    reader = os.open(pending, os.O_RDONLY | os.O_NONBLOCK)
                    try:
                        stdout, stderr = solver.communicate(timeout=8)
                    finally:
                        os.close(reader)
                finally:
                    if solver.poll() is None:
                        solver.kill()
            self.assertEqual(solver.returncode, 0, (stdout, stderr))
            first = json.loads(stdout.splitlines()[0])
            self.assertEqual(first['event'], 'incumbent')
            self.assertEqual(first['origin'], 'goal_seed')
            self.assertEqual(first['objective_value'], '2')
            self.assertTrue(first['model_validated'])
            self.assertGreater(first['elapsed_seconds'], 0.2)

    def test_step_domain_ray_from_the_first_feasible_model(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'unbounded.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n'
                '(assert (>= x 0))\n(maximize x)\n(check-sat)\n')
            result = self.run_cli(source, '--mode=optimal', '--keep-definitions',
                                  '--initialize=off', '--timeout=.5',
                                  '--prove-unbounded', '--step-domain-ray')
            events = [json.loads(line) for line in result.stdout.splitlines()]
            incumbents = [event for event in events if event['event'] == 'incumbent']
            self.assertEqual(len(incumbents), 1)
            final = events[-1]
            self.assertEqual(final['termination'], 'unbounded_proved')
            self.assertEqual(final['unbounded_direction_backend'], 'step_domain_ray')
            self.assertEqual(final['objective_value'], incumbents[0]['objective_value'])
            self.assertEqual(final['unbounded_certificate']['objective_polynomial'], ['0', '1'])

    def test_stalled_axis_ray_waits_for_the_incumbent_and_keeps_finite_proofs(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            options = ('--keep-definitions', '--initialize=off', '--stalled-axis-ray')
            early = self.run_cli(source, '--mode=optimal', '--timeout=.10', '--optimality-stall=1', *options)
            first = json.loads(early.stdout.splitlines()[-1])
            self.assertTrue(first['stalled_axis_ray'])
            self.assertEqual(first['step_domain_ray_attempts'], 0)

            ran = self.run_cli(source, '--mode=optimal', '--timeout=2', '--optimality-stall=.015', *options)
            final = json.loads(ran.stdout.splitlines()[-1])
            self.assertEqual(final['step_domain_ray_attempts'], 1)
            self.assertTrue(final['is_optimal'])
            self.assertFalse(final['is_unbounded'])
            self.assertEqual(final['objective_value'], '3')
            self.assertGreaterEqual(final['elapsed_seconds'] - final['time_to_best_seconds'], .015 - 1e-6)
            self.run_cli(source, '--mode=unbounded', *options, success=False)

    def test_projection_requires_trajectory_and_reports_restoration_separately(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.fixture(directory)
            for flag in ('--projected-trajectory-ray', '--restore-trajectory-ray'):
                self.run_cli(path, '--mode=optimal', flag, '--timeout=.25', success=False)
                result = self.run_cli(path, '--mode=optimal', '--trajectory-ray', flag, '--timeout=.25')
                final = json.loads(result.stdout.splitlines()[-1])
                self.assertTrue(final['projected_trajectory_ray'])
                self.assertEqual(final['restore_trajectory_ray'], flag == '--restore-trajectory-ray')
                self.assertEqual(final['projected_ray_attempts'], 0)

    def test_standalone_projection_checks_the_direction_before_raw_trajectory(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'direct.nia'
            path.write_text(
                'NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 61\n'
                'DIRECTION max\nVARIABLES 1\n0 I 61\nLITERALS 1\n1 L 0 1\n-1 1 0 1\n'
                'CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1\nEND\n')
            args = ('--native-input', path, '--mode=unbounded', '--trajectory-ray',
                    '--trajectory-only-ray', '--projected-trajectory-only', '--timeout=.5')
            self.run_cli(*args, success=False)
            self.run_cli(*args, '--restore-trajectory-ray', '--polynomial-trajectory-ray', success=False)
            for flag in ('--projected-trajectory-ray', '--restore-trajectory-ray'):
                response = self.run_cli(*args, flag)
                final = json.loads(response.stdout.splitlines()[-1])
                self.assertTrue(final['projected_trajectory_only'])
                self.assertEqual(final['unbounded_direction_backend'], 'projected_trajectory')
                self.assertEqual(final['projected_ray_attempts'], final['trajectory_ray_attempts'])

            mask_args = args[:-2] + ('--mask-trajectory-ray', '--timeout=.5')
            self.run_cli(*mask_args, '--restore-trajectory-ray', success=False)
            final = json.loads(self.run_cli(*mask_args).stdout.splitlines()[-1])
            self.assertTrue(final['mask_trajectory_ray'])
            self.assertFalse(final['projected_trajectory_ray'])
            self.assertEqual(final['unbounded_direction_backend'], 'mask_trajectory')

    def test_stalled_axis_ray_certifies_a_tail_beyond_the_native_assignment_range(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'one-incumbent.nia'
            maximum = (1 << 127) - 1
            path.write_text(
                'NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 78\n'
                'DIRECTION max\nVARIABLES 1\n0 I 78\nLITERALS 3\n1 E 0 1\n1 1 0 1\n'
                f'2 L {maximum} 1\n-1 1 0 1\n3 E {-maximum} 1\n1 1 0 1\n'
                'CLAUSES 2\n2 1 2\n2 1 -3\nOBJECTIVE 0 1\n1 1 0 1\nEND\n')
            result = self.run_cli('--native-input', path, '--mode=optimal', '--initialize=off',
                                  '--trajectory-ray', '--trajectory-only-ray', '--stalled-axis-ray',
                                  '--optimality-stall=.015', '--timeout=.5')
            events = [json.loads(line) for line in result.stdout.splitlines()]
            self.assertEqual([e['objective_value'] for e in events if e['event'] == 'incumbent'], ['0'])
            final = events[-1]
            self.assertEqual(final['termination'], 'unbounded_proved')
            self.assertEqual(final['unbounded_direction_backend'], 'step_domain_ray')
            self.assertEqual(final['step_domain_ray_attempts'], 1)
            self.assertEqual(final['unbounded_certificate']['start'], str(maximum + 1))

    def test_escape_memory_is_selected_only_with_the_adaptive_score(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            options = ('--mode=optimal', '--keep-definitions', '--timeout=.05')
            result = self.run_cli(source, *options, '--goal-escape-memory', success=False)
            self.assertIn('requires --adaptive-goal-score', result.stderr)
            for memory in ((), ('--goal-escape-memory',)):
                result = self.run_cli(source, *options, '--adaptive-goal-score', *memory)
                terminal = json.loads(result.stdout.splitlines()[-1])
                self.assertEqual(terminal['goal_escape_memory'], bool(memory))
                self.assertTrue(terminal['model_validated'])
                self.assertEqual(terminal['objective_value'], '3')

    def test_integer_budget_proof_uses_the_original_objective_and_hard_budget(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'integer-budget.smt2'
            trace = Path(directory) / 'proof.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n'
                '(declare-const z Int)\n(assert (and (>= x 1) (>= y 1) (>= z 1)))\n'
                '(assert (= (+ x y z) 3))\n(maximize (* x y z))\n(check-sat)\n')
            result = self.run_cli(source, '--mode=optimal', '--integer-budget-proof',
                                  '--optimality-stall=.025', '--timeout=2', f'--optimality-query-output={trace}')
            final = json.loads(result.stdout.splitlines()[-1])
            self.assertTrue(final['is_optimal'])
            self.assertEqual(final['objective_value'], '1')
            self.assertEqual(final['integer_budget_proof_attempts'], 1)
            self.assertIn('omt_integer_budget status=proved', result.stderr)
            certificate = json.loads(Path(str(trace) + '.integer-budget.json').read_text())
            self.assertEqual(certificate['direction'], 'max')
            self.assertEqual(certificate['incumbent'], '1')
            self.assertEqual(certificate['mapping']['remaining'], 0)
            self.run_cli(source, '--mode=sls', '--integer-budget-proof', success=False)

    def test_quadratic_ellipsoid_certifies_the_accepted_improvement(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'quadratic.smt2'
            trace = Path(directory) / 'strict.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n'
                '(declare-const cost Int)\n'
                '(assert (>= x 0))\n(assert (>= y 0))\n'
                '(assert (= cost (+ (* (- x 9) (- x 9)) (* (- y 6) (- y 6)) '
                '(* (- x 9) (- y 6)))))\n(minimize cost)\n(check-sat)\n')
            settings = ('--mode=optimal', '--keep-definitions', '--initialize=off',
                        '--no-objective-sls', '--objective-frontier', '--optimality-stall=.025', '--timeout=2')
            result = self.run_cli(source, *settings, '--quadratic-ellipsoid',
                                  f'--optimality-query-output={trace}')
            events = [json.loads(line) for line in result.stdout.splitlines()]
            final = events[-1]
            self.assertTrue(final['is_optimal'])
            self.assertEqual(final['objective_value'], '0')
            self.assertEqual(final['frontier_proved_bound'], '0')
            self.assertEqual(final['quadratic_ellipsoid_attempts'], 1)
            improvement = [e for e in events if e.get('origin') == 'quadratic_ellipsoid']
            self.assertEqual([e['objective_value'] for e in improvement], ['0'])
            prefix = '; omt-quadratic-ellipsoid '
            header, strict = trace.read_text().split('\n', 1)
            self.assertTrue(header.startswith(prefix))
            certificate = json.loads(header.removeprefix(prefix))
            self.assertEqual(certificate['starting_value'], events[0]['objective_value'])
            self.assertEqual(certificate['incumbent'], '0')
            self.assertIn('(check-sat)', strict)
            self.assertIn('omt_quadratic_ellipsoid_proved value=0', result.stderr)
            self.run_cli(source, '--mode=sls', '--quadratic-ellipsoid', success=False)
            self.run_cli(source, *settings, '--quadratic-ellipsoid', '--plain-z3-proof', success=False)
            collision = self.run_cli(source, *settings, '--quadratic-ellipsoid',
                                     f'--optimality-query-output={trace}', f'--model-output={trace}', success=False)
            self.assertIn('--optimality-query-output conflicts', collision.stderr)

            fallback = self.run_cli(self.fixture(directory), *settings, '--quadratic-ellipsoid')
            self.assertIn('omt_quadratic_ellipsoid status=unsupported', fallback.stderr)
            self.assertTrue(json.loads(fallback.stdout.splitlines()[-1])['is_optimal'])

    def test_symbolic_cover_reaches_the_original_strict_query(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'symbolic-cover.smt2'
            trace = Path(directory) / 'strict.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n'
                '(declare-const b Bool)\n(assert (>= x 2))\n(assert (<= x 3))\n'
                '(assert (= y 3))\n(assert b)\n(minimize (* x (ite b y (+ y 1))))\n(check-sat)\n')
            settings = ('--mode=optimal', '--keep-definitions', '--optimality-stall=.025', '--timeout=2')
            result = self.run_cli(source, *settings, '--symbolic-cover-proof',
                                  f'--optimality-query-output={trace}')
            final = json.loads(result.stdout.splitlines()[-1])
            self.assertTrue(final['is_optimal'])
            self.assertEqual(final['objective_value'], '6')
            self.assertGreaterEqual(final['symbolic_cover_proof_attempts'], 1)
            self.assertIn('omt_symbolic_cover status=proved', result.stderr)
            header = trace.read_text().splitlines()[0]
            prefix = '; omt-symbolic-cover '
            self.assertTrue(header.startswith(prefix))
            certificate = json.loads(header.removeprefix(prefix))
            self.assertEqual(certificate['incumbent'], '6')
            self.assertIn('(check-sat)', certificate['projection_smt2'])
            self.run_cli(source, *settings, '--plain-z3-proof', '--symbolic-cover-proof', success=False)

            contents = trace.read_bytes()
            conflict = self.run_cli(source, *settings, '--symbolic-cover-proof',
                                    f'--export-native={trace}',
                                    f'--optimality-query-output={trace}', success=False)
            self.assertIn('--optimality-query-output conflicts with --export-native', conflict.stderr)
            self.assertEqual(trace.read_bytes(), contents)

    def test_product_threshold_certifies_the_strict_bound_in_difference_logic(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'shifted-product.smt2'
            query = Path(directory) / 'proof.smt2'
            scaled_differences = ''.join(
                f'(assert (<= (* (- {k}) (- x y)) (* {k} 100)))\n' for k in range(1, 9))
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n'
                '(assert (>= x 3))\n(assert (>= y 4))\n'
                f'{scaled_differences}'
                '(maximize (+ (* -2 x y) (* 2 x) (* 4 y) -4))\n(check-sat)\n')
            settings = ('--mode=optimal', '--keep-definitions', '--optimality-stall=.025', '--timeout=3')
            on = self.run_cli(source, *settings, '--symbolic-cover-proof', '--product-threshold-proof',
                              f'--optimality-query-output={query}')
            final = json.loads(on.stdout.splitlines()[-1])
            self.assertEqual((final['is_optimal'], final['objective_value']), (True, '-6'))
            self.assertGreaterEqual(final['product_threshold_proof_attempts'], 1)
            self.assertIn('omt_product_threshold status=proved', on.stderr)
            header, original_strict = query.read_text().split('\n', 1)
            tag = '; omt-product-threshold '
            self.assertTrue(header.startswith(tag))
            certificate = json.loads(header.removeprefix(tag))
            self.assertEqual(certificate['incumbent'], '-6')
            self.assertGreater(certificate['shifted_products'], 0)
            self.assertIn('(check-sat)', certificate['difference_smt2'])
            self.assertIn('(check-sat)', original_strict)
            off = self.run_cli(source, *settings, '--symbolic-cover-proof')
            self.assertEqual(json.loads(off.stdout.splitlines()[-1])['product_threshold_proof_attempts'], 0)
            self.run_cli(source, '--mode=sls', '--product-threshold-proof', success=False)
            self.run_cli(source, *settings, '--plain-z3-proof', '--product-threshold-proof', success=False)

    def test_product_threshold_can_publish_a_validated_source_improvement(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'product-improvement.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n(declare-const y Int)\n'
                '(declare-const cost Int)\n(assert (and (>= x 1) (<= x 2) (>= y 3) (<= y 4)))\n'
                '(assert (= cost (* x y)))\n(maximize cost)\n(check-sat)\n')
            settings = ('--mode=optimal', '--keep-definitions', '--initialize=off',
                        '--no-objective-sls', '--optimality-stall=.025', '--timeout=3')
            arm = (*settings, '--product-threshold-proof')
            on = self.run_cli(source, *arm, '--product-threshold-witness')
            events = [json.loads(line) for line in on.stdout.splitlines()]
            candidates = [event for event in events if event.get('origin') == 'product_threshold']
            self.assertTrue(candidates)
            self.assertTrue(all(event['model_validated'] for event in candidates))
            self.assertEqual(events[-1]['product_threshold_witnesses_accepted'], len(candidates))
            self.assertEqual((events[-1]['is_optimal'], events[-1]['objective_value']), (True, '8'))
            off = self.run_cli(source, *arm)
            self.assertEqual(json.loads(off.stdout.splitlines()[-1])['product_threshold_witnesses_accepted'], 0)
            self.run_cli(source, *settings, '--product-threshold-witness', success=False)

    def test_no_objective_sls_keeps_first_model_and_accepts_z3_improvements(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'strict-bound.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n'
                '(assert (and (>= x 0) (<= x 3)))\n(maximize x)\n(check-sat)\n')
            settings = ('--mode=optimal', '--keep-definitions', '--initialize=off',
                        '--optimality-stall=.05', '--optimality-timeout=.3', '--timeout=2',
                        '--step-domain-search', '--adaptive-goal-score', '--optimality-proof-budget=1')
            regular = self.run_cli(source, *settings)
            control = self.run_cli(source, *settings, '--no-objective-sls')
            standard = [json.loads(line) for line in regular.stdout.splitlines()]
            events = [json.loads(line) for line in control.stdout.splitlines()]
            incumbents = [event for event in events if event['event'] == 'incumbent']
            self.assertEqual(incumbents[0]['objective_value'], standard[0]['objective_value'])
            self.assertGreater(len(incumbents), 1)
            self.assertTrue(all(event['origin'] == 'z3' for event in incumbents[1:]))
            self.assertTrue(events[-1]['no_objective_sls'])
            self.assertTrue(events[-1]['is_optimal'])
            self.assertEqual(events[-1]['objective_value'], '3')
            self.assertEqual(events[-1]['optimality_proof_budget_seconds'], 1)
            self.run_cli(source, '--mode=sls', '--no-objective-sls', success=False)
            self.run_cli(source, *settings, '--no-objective-sls', '--smt-improvement', success=False)

    def test_objective_activity_transfers_paired_probes_to_the_source_check(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'paired-probe.smt2'
            source.write_text(
                '(set-logic QF_NIA)\n(declare-const x Int)\n'
                '(assert (>= x 0))\n(assert (<= (* x x) 4))\n(maximize x)\n(check-sat)\n')
            options = ('--mode=optimal', '--initialize=off', '--optimality-stall=.075',
                       '--optimality-timeout=.6', '--timeout=2')
            reference = source.with_name('off.smt2')
            self.run_cli(source, *options, f'--optimality-query-output={reference}')
            for mode, extra in (('initial', ()), ('all', ('--optimality-resume',))):
                with self.subTest(mode=mode):
                    query = source.with_name(f'{mode}.smt2')
                    result = self.run_cli(source, *options, *extra, f'--objective-activity={mode}',
                                          f'--optimality-query-output={query}')
                    terminal = json.loads(result.stdout.splitlines()[-1])
                    self.assertEqual(terminal['objective_activity'], mode)
                    self.assertGreater(terminal['objective_activity_pairs'], 0)
                    self.assertGreater(terminal['objective_activity_handoffs'], 0)
                    self.assertIn('omt_source_activity variables=', result.stderr)
                    self.assertTrue(terminal['is_optimal'])
                    self.assertEqual(terminal['objective_value'], '2')
                    self.assertEqual(query.read_text(), reference.read_text())
            self.run_cli(source, '--mode=sls', '--objective-activity=all', success=False)
            self.run_cli(source, *options, '--objective-activity=all', '--plain-z3-proof', success=False)

    def test_finite_proof_budget_preserves_feasible_search(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            options = ('--mode=optimal', '--keep-definitions', '--timeout=.25',
                       '--optimality-stall=.001', '--optimality-timeout=.1',
                       '--optimality-resume', '--optimality-burst', '--optimality-proof-budget', '.00001')
            result = self.run_cli(source, *options)
            final = json.loads(result.stdout.splitlines()[-1])
            self.assertEqual(final['optimality_proof_budget_seconds'], .00001)
            self.assertEqual(final['objective_value'], '3')
            self.assertTrue(final['model_validated'])
            self.assertFalse(final['is_optimal'])
            prefix = 'omt_optimality_burst seconds='
            allotments = [float(line[len(prefix):]) for line in result.stderr.splitlines() if line.startswith(prefix)]
            self.assertTrue(allotments)
            self.assertLessEqual(max(allotments), .00001)

            search = self.run_cli(source, *options, '--smt-improvement')
            searched = json.loads(search.stdout.splitlines()[-1])
            self.assertEqual(searched['optimality_proof_budget_seconds'], 0)
            self.assertTrue(searched['is_optimal'])
            self.run_cli(source, '--mode=optimal', '--optimality-proof-budget=0', success=False)
            self.run_cli(source, '--mode=sls', '--optimality-proof-budget=1', success=False)

    def test_import_export_and_absolute_source(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            native = Path(directory) / 'native.nia'
            result = self.run_cli(source.name, '--import-only', '--keep-definitions',
                                  '--export-native=' + str(native), cwd=directory)
            metadata = json.loads(result.stdout)
            self.assertEqual(metadata['source'], str(source.resolve()))
            self.assertEqual(metadata['direction'], 'min')
            self.assertTrue(native.read_text().startswith('NIA_LS_OMT 1\n'))
            self.assertIn('SOURCE ' + str(source.resolve()).encode().hex(), native.read_text())
            native_metadata = json.loads(self.run_cli('--native-input', native, '--import-only').stdout)
            self.assertEqual(native_metadata, metadata)

    def test_sls_mode_and_legacy_native_passthrough(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            native = Path(directory) / 'native.nia'
            model = Path(directory) / 'model.tsv'
            result = self.run_cli(source, '--mode=sls', '--keep-definitions', '--target=4',
                                  '--initialize=off', '--restart-repair=off', '--timeout', '.5',
                                  '--model-output', model, '--export-native=' + str(native))
            final = json.loads(result.stdout.splitlines()[-1])
            self.assertEqual(final['event'], 'final')
            self.assertEqual(final['objective_value'], '3')
            self.assertFalse(final['prove_optimal'])
            self.assertFalse(final['is_unbounded'])
            self.assertEqual(final['optimality_attempts'], 0)
            self.assertEqual(final['unbounded_attempts'], 0)
            self.assertTrue(model.exists())
            imported = re.search(r'nia_embedded_import_seconds=([0-9.eE+-]+)', result.stderr)
            self.assertIsNotNone(imported, result.stderr)
            self.assertGreaterEqual(final['elapsed_seconds'], float(imported.group(1)))
            native_result = self.run_cli('--native-input', native, '--optimize', '--target=4',
                                         '--initialize=off', '--restart-repair=off', '--timeout=.5')
            native_final = json.loads(native_result.stdout.splitlines()[-1])
            self.assertEqual(native_final['objective_value'], '3')
            self.assertFalse(native_final['prove_optimal'])
            self.assertIsNone(native_final['unbounded_threshold'])

    def test_modes_select_only_the_requested_proofs(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            for mode in ('unbounded', 'optimal'):
                args = [source, '--mode=' + mode, '--keep-definitions', '--initialize=off',
                        '--restart-repair=off', '--timeout=.2']
                if mode == 'optimal':
                    args += ['--optimality-stall=.01', '--optimality-timeout=.02']
                final = json.loads(self.run_cli(*args).stdout.splitlines()[-1])
                self.assertEqual(final['prove_optimal'], mode == 'optimal')
                self.assertEqual(final['unbounded_threshold'], '1000000')

    def test_mode_conflicts_and_input_overwrite_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            source = self.fixture(directory)
            original = source.read_text()
            for options in (('--mode=sls', '--prove-optimal'),
                            ('--mode=sls', '--optimality-resume'),
                            ('--mode=unbounded', '--prove-optimal'),
                            ('--mode=optimal', '--first-solution'),
                            ('--mode=unknown',),
                            ('--import-only', '--export-native=' + str(source))):
                result = self.run_cli(source, *options, success=False)
                self.assertTrue(result.stderr.strip())
            self.assertEqual(source.read_text(), original)

    def assert_input_conflict(self, protected, *arguments, absent=()):
        original = {path: path.read_bytes() for path in protected}
        result = subprocess.run([str(BINARY), '--nia-ls', *map(str, arguments)],
                                text=True, capture_output=True, timeout=10)
        for path, contents in original.items():
            self.assertTrue(path.is_file(), (path, result.stdout, result.stderr))
            self.assertEqual(path.read_bytes(), contents,
                             ('protected input changed', path, result.stdout, result.stderr))
        for path in absent:
            self.assertFalse(path.exists(), ('output written before conflict rejection', path))
        self.assertEqual(result.returncode, 2, (result.stdout, result.stderr))
        self.assertIn('input', result.stderr.lower())

    def test_model_output_and_derived_paths_cannot_replace_inputs(self):
        # The writer touches MODEL, MODEL.tmp, MODEL.prev and MODEL.prev.tmp.
        # Keep an old model present to exercise the backup paths on the old binary.
        for suffix in ('', '.tmp', '.prev', '.prev.tmp'):
            for native_route in (False, True):
                with self.subTest(suffix=suffix, native=native_route), tempfile.TemporaryDirectory() as directory:
                    folder = Path(directory)
                    model = folder / 'model'
                    source = folder / ('model' + suffix)
                    source.write_text(SOURCE)
                    if source != model:
                        model.write_text('previous model\n')
                    native = folder / 'native.nia'
                    if native_route:
                        self.run_cli(source, '--import-only', '--keep-definitions',
                                     '--export-native=' + str(native))
                    exported = folder / 'must-not-be-exported.nia'
                    inputs = ['--native-input', native] if native_route else [source, '--keep-definitions']
                    protected = [source, native] if native_route else [source]
                    self.assert_input_conflict(protected, *inputs, '--mode=sls', '--target=4',
                        '--initialize=off', '--restart-repair=off', '--timeout=.2',
                        '--model-output=' + str(model), '--export-native=' + str(exported),
                        absent=[exported])

    def test_native_metadata_source_and_native_ir_are_protected(self):
        for output_kind, protected_kind in (('export', 'source'), ('model', 'native'),
                                            ('query', 'source'), ('query', 'native')):
            with self.subTest(output=output_kind, protected=protected_kind), tempfile.TemporaryDirectory() as directory:
                folder = Path(directory)
                source = self.fixture(directory)
                native = folder / 'native.nia'
                self.run_cli(source, '--import-only', '--keep-definitions',
                             '--export-native=' + str(native))
                target = source if protected_kind == 'source' else native
                options = ['--import-only', '--export-native=' + str(target)] if output_kind == 'export' else [
                    '--mode=' + ('optimal' if output_kind == 'query' else 'sls'),
                    '--initialize=off', '--restart-repair=off', '--timeout=.2',
                    ('--optimality-query-output=' if output_kind == 'query' else '--model-output=') + str(target)]
                if output_kind == 'query':
                    options += ['--optimality-stall=.01', '--optimality-timeout=.02']
                self.assert_input_conflict([source, native], '--native-input', native, *options)

        # The legacy default query output is derived from the native path too.
        with tempfile.TemporaryDirectory() as directory:
            native = Path(directory) / 'native.nia'
            source = Path(str(native) + '.optimality.smt2')
            source.write_text(SOURCE)
            self.run_cli(source, '--import-only', '--keep-definitions',
                         '--export-native=' + str(native))
            self.assert_input_conflict([source, native], '--native-input', native,
                '--mode=optimal', '--initialize=off', '--restart-repair=off', '--timeout=.2',
                '--optimality-stall=.01', '--optimality-timeout=.02')

    def test_initial_query_derived_output_cannot_replace_metadata_source(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            query = folder / 'proof.smt2'
            source = Path(str(query) + '.initial.smt2')
            source.write_text(SOURCE)
            native = folder / 'native.nia'
            self.run_cli(source, '--import-only', '--keep-definitions',
                         '--export-native=' + str(native))
            self.assert_input_conflict([source, native], '--native-input', native,
                '--mode=optimal', '--initialize=off', '--restart-repair=off', '--timeout=.2',
                '--initial-z3-after=.01', '--optimality-query-output=' + str(query))

    def test_output_input_aliases_are_rejected(self):
        for alias_kind, output_kind in (('symlink', 'model'), ('hardlink', 'model'),
                                        ('normalized', 'model'), ('symlink', 'export'),
                                        ('hardlink', 'query')):
            with self.subTest(alias=alias_kind, output=output_kind), tempfile.TemporaryDirectory() as directory:
                folder = Path(directory)
                source = self.fixture(directory)
                native = folder / 'native.nia'
                self.run_cli(source, '--import-only', '--keep-definitions',
                             '--export-native=' + str(native))
                alias = folder / 'input-alias'
                if alias_kind == 'symlink':
                    alias.symlink_to(source)
                elif alias_kind == 'hardlink':
                    os.link(source, alias)
                else:
                    (folder / 'subdir').mkdir()
                    alias = folder / 'subdir' / '..' / source.name
                options = ['--import-only', '--export-native=' + str(alias)] if output_kind == 'export' else [
                    '--mode=' + ('optimal' if output_kind == 'query' else 'sls'),
                    '--initialize=off', '--restart-repair=off', '--timeout=.2',
                    ('--optimality-query-output=' if output_kind == 'query' else '--model-output=') + str(alias)]
                if output_kind == 'query':
                    options += ['--optimality-stall=.01', '--optimality-timeout=.02']
                self.assert_input_conflict([source, native], '--native-input', native, *options)
                if alias_kind == 'symlink':
                    self.assertTrue(alias.is_symlink(), 'input alias was replaced before rejection')

    def test_native_flags_are_validated_before_metadata_or_export(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            native = folder / 'incomplete.nia'
            native.write_text('NIA_LS_OMT 1\n')
            exported = folder / 'must-not-be-exported.nia'
            for options, diagnostic in (
                    (['--optimize', '--prove-optimal', '--initial-z3-after=-1'], 'invalid initial Z3 timing'),
                    (['--optimize', '--optimality-resume'], 'require --prove-optimal'),
                    (['--optimize', '--timeout='], 'invalid timeout')):
                with self.subTest(options=options):
                    result = self.run_cli('--native-input', native, *options,
                        '--export-native=' + str(exported), success=False)
                    self.assertIn(diagnostic, result.stderr)
                    self.assertFalse(exported.exists())
                    self.assertEqual(native.read_text(), 'NIA_LS_OMT 1\n')
            # Successful flag validation still fails closed on malformed metadata.
            result = self.run_cli('--native-input', native, '--import-only',
                '--export-native=' + str(exported), success=False)
            self.assertIn('native input header', result.stderr)
            self.assertFalse(exported.exists())

    def test_normal_z3_entrypoint_remains_available(self):
        result = subprocess.run([str(BINARY), '-version'], text=True,
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('5.1.0', result.stdout)


if __name__ == '__main__':
    unittest.main()
