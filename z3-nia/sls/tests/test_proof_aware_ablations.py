from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'experiment'))
from proof_aware_ablations import loss_counts, loss_reasons, paired_losses
from compare_certification_ablations import _score, matched_change


class ProofAwareAblationTests(unittest.TestCase):
    def test_same_objective_without_a_proof_is_a_loss(self):
        exact = (1, -42)
        self.assertEqual(loss_reasons('B', exact, [('A2', exact), ('B', exact)]), {'proof'})
        self.assertFalse(loss_reasons('A2', exact, [('A2', exact), ('B', exact)]))

    def test_two_reasons_count_as_one_lost_instance(self):
        loss = loss_reasons('B', (1, 3), [('A2', (1, 6)), ('A1', (2, 0))])
        self.assertEqual(loss, {'objective', 'proof'})
        self.assertEqual(loss_counts({1: loss, 2: {'objective'}, 3: {'proof'}, 4: set()}),
                         {'total': 3, 'objective_only': 1, 'proof_only': 1, 'both': 1})

    def test_objective_order_retains_large_integer_precision_and_direction(self):
        for direction, favorable, worse, infinity in (
            ('min', '-10000000000000000000000000000000000000002',
             '-10000000000000000000000000000000000000001', '-oo'),
            ('max', '10000000000000000000000000000000000000002',
             '10000000000000000000000000000000000000001', 'oo'),
        ):
            def score(value):
                return _score(value, direction, 'case', 'solver')
            self.assertEqual(loss_reasons('B', score(worse), [('B', score(favorable))]), {'objective'})
            self.assertEqual(loss_reasons('B', score(favorable), [('A1', score(infinity))]),
                             {'objective', 'proof'})
            self.assertFalse(loss_reasons('B', score(favorable), [('C', score('NA'))]))

    def test_source_blocks_propagate_loss_differences_together(self):
        cases = {key: dict(suite='original', filename=f'QF_NIA/family/{stem}.smt2')
                 for key, stem in [('one', 'source@1'), ('two', 'source@2'), ('three', 'other@1')]}
        result = paired_losses(cases, {'one': set(), 'two': {'objective'}, 'three': set()},
                               {'one': {'proof'}, 'two': set(), 'three': {'objective'}})
        self.assertEqual(result['new_losses'], 2)
        self.assertEqual(result['rescued'], 1)
        self.assertEqual(result['net_losses'], 1)
        self.assertEqual(result['source_nonzero_blocks'], 1)
        self.assertEqual(result['source_p'], 1)

    def test_target_engine_replacement_preserves_seed_and_certification_options(self):
        options = ['--seed=0', '--trajectory-ray', '--goal-initialization', '--repair-goal-seed',
                   '--step-domain-search', '--guarded-step-jumps', '--operator-schedule=ucb']
        full = {'directory': '/full', 'manifest': {'solver_sha256': 'a' * 64, 'timeout': 1200,
                                                   'solver_options': options}}
        reduced = {'directory': '/replace', 'manifest': dict(full['manifest'],
                   solver_options=[*options[:4], '--smt-improvement'])}
        self.assertEqual(matched_change(full, reduced, 'objective-search'),
                         'replace local objective search with strict-bound SMT')
        reduced['manifest']['solver_options'].remove('--repair-goal-seed')
        with self.assertRaisesRegex(ValueError, 'unexpected settings'):
            matched_change(full, reduced, 'objective-search')

    def test_finite_proof_replacement_preserves_search_and_ray_certification(self):
        options = ['--seed=0', '--trajectory-ray', '--step-domain-search', '--guarded-product',
                   '--source-projection-proof']
        full = {'directory': '/full', 'manifest': {'solver_sha256': 'a' * 64, 'timeout': 1200,
                                                   'prove_optimal': True, 'prove_unbounded': True,
                                                   'solver_options': options}}
        reduced = {'directory': '/independent', 'manifest': dict(full['manifest'],
                   solver_options=[*options[:-1], '--independent-optimize'])}
        self.assertEqual(matched_change(full, reduced, 'finite-proof-path'),
                         'replace coupled finite proof with independent Optimize')
        for unrelated in ('--step-domain-search', '--trajectory-ray'):
            with self.subTest(unrelated=unrelated):
                invalid = {'directory': '/confounded', 'manifest': dict(reduced['manifest'],
                           solver_options=[flag for flag in reduced['manifest']['solver_options'] if flag!=unrelated])}
                with self.assertRaisesRegex(ValueError, 'unexpected settings'):
                    matched_change(full, invalid, 'finite-proof-path')
        with self.assertRaisesRegex(ValueError, 'finite-proof-path'):
            matched_change(full, reduced, 'finite-proof-path', removed_option='--source-projection-proof')

    def test_feasibility_search_control_keeps_the_finite_proof_budget(self):
        options = ['--seed=0', '--step-domain-ray', '--goal-initialization',
                   '--optimality-proof-budget=120', '--source-projection-proof',
                   '--step-domain-search', '--adaptive-goal-score']
        full = {'directory': '/full', 'manifest': {'solver_sha256': 'a' * 64, 'solver_options': options,
                                                   'timeout': 1200, 'prove_optimal': True}}
        reduced = {'directory': '/strict', 'manifest': dict(full['manifest'],
                   solver_options=[*options[:5], '--strict-bound-sls'])}
        self.assertEqual(matched_change(full, reduced, 'strict-bound-sls'),
                         'replace local objective search with strict-bound feasibility SLS')
        reduced['manifest']['solver_options'].remove('--optimality-proof-budget=120')
        with self.assertRaisesRegex(ValueError, 'unexpected settings'):
            matched_change(full, reduced, 'strict-bound-sls')

    def test_seeded_finite_proof_control_keeps_both_search_and_rays(self):
        flags = ['--seed=0', '--trajectory-ray', '--step-domain-search', '--optimality-proof-budget=120',
                 '--source-projection-proof']
        full = {'directory': '/full', 'manifest': {'solver_sha256': 'a' * 64, 'prove_optimal': True,
                                                   'optimality_resume': True, 'prove_unbounded': True,
                                                   'solver_options': flags}}
        seeded = {'directory': '/seeded', 'manifest': dict(full['manifest'],
                  solver_options=[*flags[:-1], '--independent-optimize', '--seed-optimize-bound'])}
        self.assertEqual(matched_change(full, seeded, 'seeded-finite-proof'),
                         'replace coupled finite proof with first-bound Optimize')
        for unrelated in ('--step-domain-search', '--trajectory-ray', '--seed-optimize-bound'):
            with self.subTest(unrelated=unrelated), self.assertRaisesRegex(ValueError, 'unexpected settings'):
                modified = dict(seeded['manifest'], solver_options=[flag for flag in seeded['manifest']['solver_options']
                                                                    if flag != unrelated])
                matched_change(full, dict(seeded, manifest=modified), 'seeded-finite-proof')


if __name__ == '__main__':
    unittest.main()
