"""The frozen runner accepts only well-scoped second-round controls."""
import importlib.util
from pathlib import Path
import unittest

SCRIPT = Path(__file__).resolve().parents[2] / 'experiment/runtime_adapter.py'


class Round2AdapterTests(unittest.TestCase):
    def module(self):
        spec = importlib.util.spec_from_file_location('round2_adapter', SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module

    def test_new_controls_are_frozen_and_forwarded_to_optimization_only(self):
        adapter = self.module()
        options = ('--smt-exchange=backend',
                   '--isolate-exchange-context', '--slack-repair')
        try:
            validated = adapter.validated_solver_options(options)
        except ValueError as error:
            self.fail('supported experiment options must be accepted: ' + str(error))
        self.assertEqual(validated, options)
        command = adapter.translate_command(['/native', '/input.nia', '--optimize'],
                                            'embedded', '/solver', '/converter.py', options)
        self.assertEqual(command[-len(options):], list(options))
        import_command = adapter.translate_command(['python3', '/converter.py', '/input.smt2', '-o', '/input.nia'],
                                                   'embedded', '/solver', '/converter.py', options)
        self.assertFalse(set(options).intersection(import_command))

    def test_missing_backends_and_valued_boolean_controls_are_rejected(self):
        adapter = self.module()
        for options in [('--isolate-exchange-context',), ('--slack-repair=yes',),
                        ('--smt-exchange=backend', '--isolate-exchange-context=yes')]:
            with self.subTest(options=options), self.assertRaises(ValueError):
                adapter.validated_solver_options(options)

    def test_standard_optimize_bound_requires_the_matching_backend(self):
        adapter = self.module()
        options = ('--independent-optimize', '--seed-optimize-bound')
        self.assertEqual(adapter.validated_solver_options(options), options)
        with self.assertRaisesRegex(ValueError, 'requires --independent-optimize'):
            adapter.validated_solver_options(options[1:])

    def test_escape_memory_requires_adaptive_goal_score(self):
        adapter = self.module()
        options = ('--adaptive-goal-score', '--goal-escape-memory')
        self.assertEqual(adapter.validated_solver_options(options), options)
        with self.assertRaisesRegex(ValueError, 'requires --adaptive-goal-score'):
            adapter.validated_solver_options(options[1:])

    def test_mixed_trajectory_controls_are_scoped_to_unbounded_proof_runs(self):
        adapter = self.module()
        flags = ('--trajectory-ray', '--trajectory-only-ray', '--mixed-trajectory-ray', '--step-domain-ray')
        command = ['/native', '/input.nia', '--optimize', '--prove-unbounded']
        proof = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', flags)
        self.assertEqual(tuple(proof[-len(flags):]), flags)
        plain = adapter.translate_command(command[:-1], 'embedded', '/solver', '/converter.py', flags)
        self.assertFalse(set(flags).intersection(plain))
        with self.assertRaisesRegex(ValueError, 'requires --trajectory-ray'):
            adapter.validated_solver_options(('--mixed-trajectory-ray',))

    def test_projected_displacements_are_scoped_to_trajectory_proofs(self):
        adapter = self.module()
        command = ['/native', '/input.nia', '--optimize', '--prove-unbounded']
        for flag in ('--projected-trajectory-ray', '--restore-trajectory-ray'):
            options = ('--trajectory-ray', flag)
            proof = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options)
            self.assertEqual(tuple(proof[-2:]), options)
            plain = adapter.translate_command(command[:-1], 'embedded', '/solver', '/converter.py', options)
            self.assertFalse(set(options).intersection(plain))
            with self.assertRaisesRegex(ValueError, 'requires --trajectory-ray'):
                adapter.validated_solver_options((flag,))

    def test_standalone_projection_cannot_mix_trajectory_methods(self):
        adapter = self.module()
        flags = ('--trajectory-ray', '--restore-trajectory-ray', '--projected-trajectory-only')
        self.assertEqual(adapter.validated_solver_options(flags), flags)
        for invalid in (flags[::2], flags + ('--mixed-trajectory-ray',), flags + ('--polynomial-trajectory-ray',)):
            with self.assertRaises(ValueError):
                adapter.validated_solver_options(invalid)
        plain = adapter.translate_command(['/native', 'x.nia', '--optimize'], 'embedded', '/solver', 'c', flags)
        self.assertFalse(set(plain).intersection(flags))

    def test_mask_trajectory_is_independent_of_projection_and_lifting(self):
        adapter = self.module()
        flags = ('--trajectory-ray', '--mask-trajectory-ray')
        self.assertEqual(adapter.validated_solver_options(flags), flags)
        for conflict in ('--polynomial-trajectory-ray', '--mixed-trajectory-ray',
                         '--projected-trajectory-ray', '--restore-trajectory-ray'):
            with self.assertRaises(ValueError):
                adapter.validated_solver_options(flags + (conflict,))
        with self.assertRaises(ValueError):
            adapter.validated_solver_options(flags[1:])
        plain = adapter.translate_command(['/native', 'x.nia', '--optimize'], 'embedded', '/solver', 'c', flags)
        self.assertFalse(set(plain).intersection(flags))

    def test_stalled_axis_ray_is_forwarded_only_with_both_proofs(self):
        adapter = self.module()
        flag = '--stalled-axis-ray'
        base = ['/native', '/input.nia', '--optimize']
        for proof_modes in ((), ('--prove-unbounded',), ('--prove-optimal',),
                            ('--prove-unbounded', '--prove-optimal')):
            with self.subTest(proof_modes=proof_modes):
                command = adapter.translate_command([*base, *proof_modes], 'embedded',
                                                    '/solver', '/converter.py', (flag,))
                self.assertEqual(flag in command, len(proof_modes) == 2)

    def test_integer_budget_proof_is_a_finite_proof_option(self):
        adapter = self.module()
        flag = '--integer-budget-proof'
        self.assertEqual(adapter.validated_solver_options((flag,)), (flag,))
        base = ['/native', '/input.nia', '--optimize']
        self.assertIn(flag, adapter.translate_command([*base, '--prove-optimal'], 'embedded',
                                                      '/solver', '/converter.py', (flag,)))
        self.assertNotIn(flag, adapter.translate_command(base, 'embedded', '/solver', '/converter.py', (flag,)))
        with self.assertRaisesRegex(ValueError, 'incompatible'):
            adapter.validated_solver_options((flag, '--plain-z3-proof'))

    def test_no_objective_sls_can_keep_the_frozen_search_options(self):
        adapter = self.module()
        flag = '--no-objective-sls'
        options = ('--step-domain-search', '--adaptive-goal-score', '--optimality-proof-budget=120', flag)
        self.assertEqual(adapter.validated_solver_options(options), options)
        base = ['/native', '/input.nia', '--optimize']
        self.assertIn(flag, adapter.translate_command([*base, '--prove-optimal'], 'embedded',
                                                      '/solver', '/converter.py', options))
        self.assertNotIn(flag, adapter.translate_command(base, 'embedded', '/solver', '/converter.py', options))
        for alternative in ('--smt-improvement', '--strict-bound-sls'):
            with self.assertRaisesRegex(ValueError, 'conflicts'):
                adapter.validated_solver_options((flag, alternative))

    def test_objective_activity_is_forwarded_to_coupled_proofs(self):
        adapter = self.module()
        base = ['/native', '/input.nia', '--optimize']
        for mode in ('initial', 'all'):
            option = f'--objective-activity={mode}'
            self.assertIn(option, adapter.translate_command([*base, '--prove-optimal'], 'embedded',
                                                            '/solver', '/converter.py', (option,)))
            self.assertNotIn(option, adapter.translate_command(base, 'embedded', '/solver', '/converter.py', (option,)))
        with self.assertRaisesRegex(ValueError, 'incompatible'):
            adapter.validated_solver_options(('--objective-activity=all', '--plain-z3-proof'))
        with self.assertRaises(ValueError):
            adapter.validated_solver_options(('--objective-activity=bogus',))

    def test_conditional_bound_requires_coupled_proof_and_local_optimization(self):
        adapter = self.module()
        flag = '--conditional-objective-bound'
        options = (flag, '--guarded-product')
        command = ['/native', '/input.nia', '--optimize', '--prove-optimal']
        proof = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options)
        self.assertEqual(tuple(proof[-len(options):]), options)
        search_only = adapter.translate_command(command[:-1], 'embedded', '/solver', '/converter.py', (flag,))
        self.assertNotIn(flag, search_only)
        for incompatible in ('--plain-z3-proof', '--independent-optimize', '--smt-improvement'):
            with self.subTest(incompatible=incompatible), self.assertRaisesRegex(ValueError, 'conflict|incompatible'):
                adapter.validated_solver_options((flag, incompatible))

    def test_source_projection_keeps_the_same_independent_optimize_backend(self):
        adapter = self.module()
        flag = '--source-projection-proof'
        options = ('--independent-optimize', flag)
        command = ['/native', '/input.nia', '--optimize', '--prove-optimal', '--optimality-resume']
        active = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options)
        baseline = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options[:-1])
        self.assertEqual(active, [*baseline, flag])
        search = adapter.translate_command(command[:3], 'embedded', '/solver', '/converter.py', (flag,))
        self.assertNotIn(flag, search)
        with self.assertRaisesRegex(ValueError, 'incompatible'):
            adapter.validated_solver_options((flag, '--plain-z3-proof'))

    def test_cumulative_proof_budget_is_forwarded_to_either_backend(self):
        adapter = self.module()
        flag = '--optimality-proof-budget=120'
        command = ['/native', '/input.nia', '--optimize', '--prove-optimal', '--optimality-resume']
        for options in ((flag,), ('--independent-optimize', flag)):
            proof = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options)
            self.assertEqual(tuple(proof[-len(options):]), options)
        search = adapter.translate_command(command[:3], 'embedded', '/solver', '/converter.py', (flag,))
        self.assertNotIn(flag, search)
        for invalid in ('nan', '0', '-2'):
            with self.assertRaisesRegex(ValueError, 'positive seconds'):
                adapter.validated_solver_options((f'--optimality-proof-budget={invalid}',))

    def test_incumbent_search_is_scoped_to_proof_windows(self):
        adapter = self.module()
        command = ['/native', '/input.nia', '--optimize', '--prove-optimal']
        for method in ('direct', 'affine', 'sparse'):
            flag = '--incumbent-search=' + method
            active = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', (flag,))
            self.assertEqual(active[-1], flag)
            inactive = adapter.translate_command(command[:-1], 'embedded', '/solver', '/converter.py', (flag,))
            self.assertNotIn(flag, inactive)
        with self.assertRaises(ValueError):
            adapter.validated_solver_options(('--incumbent-search=unknown',))

    def test_strict_bound_sls_is_an_optimization_search_engine(self):
        adapter = self.module()
        options = ('--strict-bound-sls', '--optimality-proof-budget=120')
        command = ['/native', '/input.nia', '--optimize', '--prove-optimal']
        active = adapter.translate_command(command, 'embedded', '/solver', '/converter.py', options)
        self.assertEqual(tuple(active[-2:]), options)
        converter = ['/python', '/converter.py', '/input.smt2', '-o', '/input.nia']
        self.assertNotIn(options[0], adapter.translate_command(converter, 'embedded', '/solver', '/converter.py', options))
        with self.assertRaisesRegex(ValueError, 'conflicts'):
            adapter.validated_solver_options(options + ('--step-domain-search',))


if __name__ == '__main__':
    unittest.main()
