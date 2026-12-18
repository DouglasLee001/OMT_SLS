import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get('NIA_EMBEDDED_Z3', ROOT / 'build/z3'))
SOURCE = '''(set-logic QF_NIA)
(declare-const x Int)
(assert (and (<= 0 x) (<= x 10)))
(maximize x)
(check-sat)
'''


class SmtIncumbentEngineTests(unittest.TestCase):
    def run_solver(self, execution, text=SOURCE):
        with tempfile.TemporaryDirectory(prefix='omt-smt-incumbent-') as temporary:
            source = Path(temporary) / 'input.smt2'
            source.write_text(text)
            return subprocess.run([str(BINARY), '--nia-ls', str(source), '--timeout=2',
                                   '--initialize=off', *execution],
                                  capture_output=True, text=True, timeout=8)

    def test_smt_improvement_starts_search_and_proof_without_local_moves(self):
        run = self.run_solver(('--mode=optimal', '--smt-improvement', '--optimality-resume'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['smt_improvement'])
        self.assertTrue(final['is_optimal'])
        self.assertTrue(final['model_validated'])
        self.assertEqual(final['objective_value'], '10')
        self.assertGreater(final['optimality_attempts'], 0)
        self.assertEqual(final['steps'], 0)

    def test_smt_improvement_requires_an_active_source_backend(self):
        run = self.run_solver(('--optimize', '--smt-improvement'))
        self.assertEqual(run.returncode, 2)
        self.assertIn('requires --prove-optimal', run.stderr)

    def test_strict_bound_sls_uses_common_source_proofs_in_both_directions(self):
        for direction, value in (('maximize', '10'), ('minimize', '0')):
            with self.subTest(direction=direction):
                run = self.run_solver(('--mode=optimal', '--strict-bound-sls', '--seed=0',
                                       '--optimality-stall=.15', '--optimality-proof-budget=.5'),
                                      SOURCE.replace('maximize', direction))
                self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
                final = json.loads(run.stdout.strip().splitlines()[-1])
                self.assertEqual(final['objective_value'], value)
                self.assertTrue(final['is_optimal'])
                self.assertTrue(final['strict_bound_sls'])
                self.assertGreater(final['strict_bound_sls_attempts'], 0)
                self.assertEqual(final['steps'], 0)
                self.assertEqual(final['optimality_proof_budget_seconds'], .5)

    def test_strict_bound_sls_conflicts_with_the_other_objective_engines(self):
        for other in ('--smt-improvement', '--adaptive-goal-score', '--incumbent-search=direct'):
            with self.subTest(other=other):
                run = self.run_solver(('--mode=optimal', '--strict-bound-sls', other))
                self.assertEqual(run.returncode, 2)
                self.assertIn('--strict-bound-sls conflicts', run.stderr)

    def test_sparse_incumbent_search_uses_the_source_proof_window(self):
        run = self.run_solver(('--mode=optimal', '--incumbent-search=sparse',
                               '--optimality-stall=.02', '--optimality-proof-budget=.6'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertEqual(final['incumbent_search'], 'sparse')
        self.assertGreater(final['incumbent_search_attempts'], 0)
        self.assertTrue(final['is_optimal'])
        self.assertEqual(final['objective_value'], '10')

    def test_local_affine_faces_are_a_distinct_search_option(self):
        run = self.run_solver(('--mode=sls', '--affine-face-search'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['affine_face_search'])
        self.assertEqual(final['objective_value'], '10')

    def test_quadratic_objective_can_use_a_polynomial_trajectory(self):
        source = '(declare-const x Int)\n(assert (>= x 1))\n(maximize (* x x))\n(check-sat)\n'
        run = self.run_solver(('--mode=unbounded', '--trajectory-ray', '--polynomial-trajectory-ray'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['is_unbounded'], (final, run.stderr))
        self.assertEqual(final['unbounded_direction_backend'], 'polynomial_trajectory')
        self.assertEqual(final['unbounded_certificate']['kind'], 'polynomial_ray')

    def test_each_smt_improvement_can_trigger_a_ray_within_the_same_burst(self):
        source = '(declare-const x Int)(assert (>= x 1))(maximize x)(check-sat)'
        run = self.run_solver(('--mode=optimal', '--smt-improvement', '--optimality-burst',
                               '--optimality-timeout=.3', '--trajectory-ray', '--polynomial-trajectory-ray'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['is_unbounded'], (final, run.stderr))
        self.assertEqual(final['unbounded_direction_backend'], 'trajectory')
        self.assertEqual(final['optimality_sat_models_accepted'], 1)

    def test_trajectory_only_search_keeps_ray_proofs_without_threshold_backend(self):
        source = '(declare-const x Int)(assert (>= x 1))(maximize x)(check-sat)'
        run = self.run_solver(('--mode=unbounded', '--trajectory-ray', '--trajectory-only-ray',
                               '--mixed-trajectory-ray'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['is_unbounded'], (final, run.stderr))
        self.assertTrue(final['trajectory_only_ray'])
        self.assertTrue(final['mixed_trajectory_ray'])
        self.assertEqual(final['unbounded_direction_backend'], 'trajectory')
        self.assertEqual(final['unbounded_direction_steps'], 0)

    def test_mix_certifies_a_ray_during_the_ordinary_incumbent_search(self):
        source = '''(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (or (and (= x 0) (= y (- 1))) (and (= x 1) (= y 1)) (and (>= x 2) (= y 0))))
(maximize x)
(check-sat)
'''
        run = self.run_solver(('--optimize', '--prove-unbounded', '--trajectory-ray', '--trajectory-only-ray',
                               '--mixed-trajectory-ray', '--seed=0'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        events = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
        final = events[-1]
        self.assertTrue(final['is_unbounded'], (final, run.stderr))
        self.assertEqual(final['unbounded_direction_backend'], 'mixed_trajectory')
        self.assertEqual(final['mixed_ray_attempts'], 1)
        self.assertEqual(final['unbounded_certificate']['direction'], ['1', '0'])

    def test_axis_projection_publishes_its_rebased_witness_before_ordinary_search(self):
        source = ('(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)'
                  '(assert (>= y 1))(assert (>= (* x y) 25))(maximize x)(check-sat)')
        run = self.run_solver(('--mode=unbounded', '--axis-projection'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        events = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
        self.assertEqual(events[0]['origin'], 'axis_projection')
        self.assertTrue(events[-1]['is_unbounded'])
        self.assertEqual(events[-1]['unbounded_direction_backend'], 'axis_projection')

    def test_residue_bound_certificate_runs_on_the_original_formula(self):
        source = '''(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(declare-const t Int)
(assert (= (* x x) (+ (* 5 y) t)))
(assert (<= 2 t))
(assert (<= t 4))
(minimize t)
(check-sat)
'''
        run = self.run_solver(('--mode=optimal', '--residue-bound-proof', '--optimality-stall=.01'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['is_optimal'], (final, run.stderr))
        self.assertEqual(final['objective_value'], '4')
        self.assertIn('residue_bound modulus=5', final['optimality_reason'])

    def test_certified_gap_proof_uses_a_scoped_source_interval(self):
        run = self.run_solver(('--mode=optimal', '--optimality-burst',
                               '--optimality-stall=.01', '--certified-gap-proof'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['is_optimal'], (final, run.stderr))
        self.assertEqual(final['objective_value'], '10')
        self.assertTrue(final['certified_gap_proof'])

    def test_local_step_domains_and_adaptive_scores_share_model_validation(self):
        run = self.run_solver(('--mode=sls', '--step-domain-search', '--adaptive-goal-score'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['step_domain_search'])
        self.assertTrue(final['adaptive_goal_score'])
        self.assertTrue(final['model_validated'])
        self.assertEqual(final['objective_value'], '10')

    def test_growing_objective_repair_imports_a_checked_joint_model(self):
        source = '''(set-logic QF_NIA)
(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const w Int)
(declare-const b Bool)
(assert (and (>= x 0) (<= x 5) (= x y) (= z (* 2 y)) (= w (* z z)) (or (= w 0) b)))
(maximize x)(check-sat)
'''
        run = self.run_solver(('--mode=sls', '--keep-definitions', '--coordinate-core',
                               '--direct-coordinate-repair', '--objective-neighborhood-repair'), source)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertEqual(final['objective_value'], '5')
        self.assertTrue(final['model_validated'])
        self.assertTrue(final['direct_coordinate_repair'])
        self.assertGreater(final['objective_neighborhood_selections'], 0)

    def test_coordinate_core_keeps_scalar_progress_without_legacy_extrapolation(self):
        source = '(declare-const x Int)\n(assert (>= x 1))\n(maximize x)\n(check-sat)\n'
        target = 1 << 42
        for coordinate_core in (False, True):
            with self.subTest(coordinate_core=coordinate_core):
                args = ('--mode=sls', f'--target={target}')
                if coordinate_core:
                    args += ('--coordinate-core',)
                run = self.run_solver(args, source)
                self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
                final = json.loads(run.stdout.strip().splitlines()[-1])
                self.assertEqual(final['coordinate_core'], coordinate_core)
                self.assertEqual(final['termination'], 'target_beaten')
                self.assertGreater(int(final['objective_value']), target)
                self.assertEqual(final['legacy_acceleration_moves'] > 0, not coordinate_core)

    def test_goal_initialization_can_publish_a_checked_first_model(self):
        run = self.run_solver(('--mode=sls', '--goal-initialization'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        events = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
        self.assertEqual(events[0]['origin'], 'goal_seed')
        self.assertTrue(events[0]['model_validated'])
        self.assertEqual(events[0]['objective_value'], '10')
        self.assertTrue(events[-1]['goal_seed_accepted'])

    def test_operator_policies_exercise_the_same_safe_candidate_pool(self):
        for policy in ('round-robin', 'ucb'):
            with self.subTest(policy=policy):
                run = self.run_solver(('--mode=sls', '--step-domain-search', '--affine-face-search',
                                       f'--operator-schedule={policy}'))
                self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
                final = json.loads(run.stdout.strip().splitlines()[-1])
                self.assertEqual(final['operator_schedule'], policy)
                self.assertGreater(sum(final['operator_trials']), 0)
                self.assertEqual(final['objective_value'], '10')

    def test_frontier_keeps_integer_upper_bound_in_maximization_direction(self):
        run = self.run_solver(('--mode=optimal', '--objective-frontier', '--optimality-stall=.01'))
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        final = json.loads(run.stdout.strip().splitlines()[-1])
        self.assertTrue(final['objective_frontier'])
        self.assertTrue(final['is_optimal'])
        self.assertEqual(final['objective_value'], '10')
        self.assertEqual(final['frontier_proved_bound'], '10')

    def test_feedback_requires_the_source_slice_and_keeps_exact_proof(self):
        options = ('--mode=optimal', '--keep-definitions', '--coordinate-core', '--optimality-stall=.05')
        rejected = self.run_solver((*options, '--sls-guided-slice'))
        self.assertEqual(rejected.returncode, 2)
        self.assertIn('requires --objective-slice', rejected.stderr)
        padding = ''.join(f'(declare-const pad{i} Int)(assert (>= pad{i} 0))' for i in range(20))
        source = ('(set-logic QF_NIA)(declare-const cost Int)(declare-const x Int)'
                  '(assert (= cost x))(assert (>= x 5))' + padding + '(minimize cost)(check-sat)')
        for guided, queries in ((False, 2), (True, 1)):
            with self.subTest(guided=guided):
                flags = (*options, '--objective-slice')
                if guided:
                    flags += ('--sls-guided-slice',)
                run = self.run_solver(flags, source)
                self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
                final = json.loads(run.stdout.strip().splitlines()[-1])
                self.assertEqual(final['sls_guided_slice'], guided)
                self.assertTrue(final['is_optimal'])
                self.assertEqual(final['objective_value'], '5')
                self.assertIn(f'objective_slice queries={queries} selected=2', final['optimality_reason'])


if __name__ == '__main__':
    unittest.main()
