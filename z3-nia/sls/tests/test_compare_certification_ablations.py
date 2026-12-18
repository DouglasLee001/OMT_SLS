import importlib.util
import json
from pathlib import Path
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[2] / 'experiment/compare_certification_ablations.py'


class CertificationAblationTests(unittest.TestCase):
    def module(self):
        self.assertTrue(SCRIPT.is_file(), 'certification comparison entry point is missing')
        spec = importlib.util.spec_from_file_location('certification_ablation_test', SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module

    def test_exact_mcnemar_uses_only_discordant_pairs(self):
        compare = self.module()
        self.assertEqual(compare.mcnemar(0, 0), 1)
        self.assertEqual(compare.mcnemar(0, 5), 0.0625)
        self.assertEqual(compare.mcnemar(5, 1), 0.21875)

    def test_large_discordant_count_has_nonzero_probability(self):
        self.assertGreater(self.module().mcnemar(2300, 0), 0)

    def test_holm_preserves_labels_and_monotonicity(self):
        self.assertEqual(self.module().holm({'a': 0.025, 'b': 0.01, 'c': 0.02}),
                         {'a': 0.04, 'b': 0.03, 'c': 0.04})

    def test_block_flip_keeps_related_cases_together(self):
        compare = self.module()
        self.assertEqual(compare.block_p_value([5, 0]), 1)
        self.assertEqual(compare.block_p_value([3, 2]), 0.5)

    def test_acceptance_requires_significance_across_source_blocks(self):
        compare = self.module()
        for block_deltas, accepted in (([20], False), ([1] * 20, True)):
            with self.subTest(blocks=len(block_deltas)):
                pair = dict(groups={'all': {'net_certified': 20}}, mcnemar_p=compare.mcnemar(20, 0),
                            block_tests={'source': {'p': compare.block_p_value(block_deltas)},
                                         'family': {'p': 1}})
                compare.assess_significance({'guarded-product': pair})
                self.assertTrue(pair['benchmark_significant_drop'])
                self.assertEqual(pair['source_block_significant_drop'], accepted)
                self.assertEqual(pair['significant_drop'], accepted)
                self.assertEqual(pair['block_tests']['family']['holm_p'], 1)

    def test_ablation_ignores_snapshot_paths_but_rejects_changed_seed(self):
        compare = self.module()
        manifest = dict(solver_sha256='a' * 64, solver_options=['--seed=1', '--guarded-product'],
                        seed=1, started_utc='earlier', solver='/full/source/nia_ls')
        full = dict(directory='/full', manifest=manifest)
        reduced = dict(directory='/reduced', manifest=dict(manifest, started_utc='later',
                       solver='/reduced/source/nia_ls', solver_options=['--seed=1']))
        self.assertEqual(compare.matched_change(full, reduced, 'guarded-product'), 'remove --guarded-product')
        reduced['manifest'].update(seed=2, solver_options=['--seed=2'])
        with self.assertRaisesRegex(ValueError, 'unexpected settings.*seed, solver_options'):
            compare.matched_change(full, reduced, 'guarded-product')

    def test_ray_ablation_allows_the_disabled_threshold_serialization(self):
        compare = self.module()
        manifest = dict(solver_sha256='a' * 64, prove_unbounded=True, unbounded_threshold='1000000',
                        large_target_magnitude='1000000', solver_options=['--trajectory-ray'])
        full = dict(directory='/full', manifest=manifest)
        reduced = dict(directory='/no-ray', manifest=dict(manifest, prove_unbounded=False, unbounded_threshold=None))
        self.assertEqual(compare.matched_change(full, reduced, 'unbounded-ray'), 'prove_unbounded=false')
        reduced['manifest']['large_target_magnitude'] = None
        with self.assertRaisesRegex(ValueError, 'unexpected settings.*large_target_magnitude'):
            compare.matched_change(full, reduced, 'unbounded-ray')

    def test_legacy_ray_contrast_removes_trajectory_option_only(self):
        compare = self.module()
        manifest = dict(solver_sha256='a' * 64, prove_unbounded=True, unbounded_threshold='1000000',
                        solver_options=['--seed=1', '--trajectory-ray'])
        full = dict(directory='/full', manifest=manifest)
        legacy = dict(directory='/legacy-ray', manifest=dict(manifest, solver_options=['--seed=1']))
        self.assertEqual(compare.matched_change(full, legacy, 'legacy-ray'), 'remove --trajectory-ray')
        legacy['manifest'].update(prove_unbounded=False, unbounded_threshold=None)
        with self.assertRaisesRegex(ValueError, 'unexpected settings.*prove_unbounded, unbounded_threshold'):
            compare.matched_change(full, legacy, 'legacy-ray')

    def test_narrow_ray_latency_uses_the_fixed_baseline_cohort(self):
        compare = self.module()
        names = ('QF_NIA/family/one@0.smt2', 'QF_NIA/family/one@1.smt2',
                 'QF_NIA/family/two@0.smt2', 'QF_NIA/family/excluded.smt2')
        cases = {name: dict(filename=name, suite='original') for name in names}

        def run(values):
            return dict(budget=1200, cases=cases, observations={
                name: dict(state='A1' if seconds is not None else 'B', proof_time=seconds)
                for name, seconds in zip(names, values)})

        result = compare.ray_latency(run((4, 6, 2, 1)), run((None, 3, 1, None)),
                                     run((20, 20, 20, None)))
        self.assertEqual(result['cases'], 3)
        self.assertEqual((result['full_certified'], result['legacy_certified']), (3, 2))
        self.assertAlmostEqual(result['legacy_par2_seconds'], 2404 / 3)
        self.assertEqual(result['both_certified_median_gain_seconds'], -2)
        self.assertEqual((result['faster_blocks'], result['slower_blocks'], result['block_p']), (1, 1, 1))

    def test_detects_incompatible_certified_claims_between_other_arms(self):
        compare = self.module()

        def run(directory, state, score):
            return dict(directory=directory, observations={
                'case': dict(state=state, scores={'NIA_LS': score}, objective=str(score[1]))})

        arms = {'full': run('/full', 'B', (1, 0)),
                'one': run('/one', 'A2', (1, 2)), 'two': run('/two', 'A2', (1, 3))}
        with self.assertRaisesRegex(ValueError, 'conflicting certified conclusions.*case'):
            compare.check_proof_agreement(arms)
        arms['two'] = run('/two', 'A1', (2, 0))
        with self.assertRaisesRegex(ValueError, 'conflicting certified conclusions.*case'):
            compare.check_proof_agreement(arms)
        arms['two'] = run('/two', 'A2', (1, 2))
        compare.check_proof_agreement(arms)

    def test_rejects_missing_matched_rows(self):
        compare = self.module()
        with tempfile.TemporaryDirectory() as directory:
            run = Path(directory)
            cases = [dict(filename=f'QF_NIA/suite/instance{i}.smt2', direction='min',
                          category='original', suite='original') for i in (1, 2)]
            manifest = dict(cases=cases, timeout=1200, prove_optimal=True,
                            prove_unbounded=True, scalar_target_enabled=False,
                            known_optimum_stop_enabled=False)
            (run / 'manifest.json').write_text(json.dumps(manifest))
            (run / 'summary.json').write_text('{"selected": 2, "completed": 2}')
            (run / 'results.csv').write_text(
                'filename,category,suite,direction,status,best_value,model_validated,time_to_best_seconds,wall_seconds\n'
                'QF_NIA/suite/instance1.smt2,original,original,min,timeout,,false,,1200\n')
            with self.assertRaisesRegex(ValueError, 'does not contain every selected instance'):
                compare.load_run(run)


if __name__ == '__main__':
    unittest.main()
