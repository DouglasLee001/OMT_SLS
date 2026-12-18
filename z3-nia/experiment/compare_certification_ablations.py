#!/usr/bin/env python3
"""Compare finished, matched certification runs and report the acceptance gates."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
from statistics import median
import sys

ANALYZER = Path(__file__).resolve()
REPORT_SCRIPTS = ANALYZER.parents[2] / 'script'
if not (REPORT_SCRIPTS / 'report_results.py').is_file():
    REPORT_SCRIPTS = ANALYZER.parents[1] / 'reference/script'
sys.path.insert(0, str(REPORT_SCRIPTS))
from report_results import (BASE_FIELDS, COMBINED_FIELDS, case_name, checked_time,
                            load_competitors, load_nia_run, markdown_table, read_csv)
from result_comparison import SOLVERS, STATES, _score

BUDGET = 1200
NODES = {'node3', 'node4', 'node5'}
JOBS_PER_NODE = 180
ALPHA = Decimal('0.05')
FEATURES = ('guarded-product', 'finite-cover', 'unbounded-ray')
OBJECTIVE_SEARCH = 'objective-search'
STRICT_BOUND_SLS = 'strict-bound-sls'
FINITE_PROOF_PATH = 'finite-proof-path'
SEEDED_FINITE_PROOF = 'seeded-finite-proof'
SLS_OBJECTIVE_OPTIONS = {
    '--affine-face-search', '--step-domain-search', '--polynomial-arc-search',
    '--guarded-step-jumps', '--objective-neighborhood-repair',
    '--adaptive-goal-score', '--goal-escape-memory', '--operator-schedule',
}
STRICT_BOUND_SLS_REPLACED_OPTIONS = SLS_OBJECTIVE_OPTIONS | {
    '--coordinate-core', '--direct-coordinate-repair', '--slack-repair', '--incumbent-search',
}
CERTIFIED = ('A1', 'A2')
OUTCOMES = ('win', 'tie', 'loss')
PROOF_TIME = {'A1': 'time_to_unbounded_seconds', 'A2': 'time_to_optimality_seconds'}
HASH = re.compile(r'[0-9a-f]{64}\Z')
SOURCE_BLOCK_RULE = ('Original cases share a block within their benchmark family when they have the same source stem '
                     'after removing objective, obligation, subproblem, and iteration suffixes. Generated cases '
                     'share a block by template and parameter settings after removing generator seeds and file digests.')


def mcnemar(full_only, reduced_only):
    """Two-sided exact McNemar test, conditioned on the discordant count."""
    n = full_only + reduced_only
    term = tail = 1
    for k in range(1, min(full_only, reduced_only) + 1):
        term = term * (n - k + 1) // k
        tail += term
    return min(Decimal(1), Decimal(2 * tail) / Decimal(1 << n))


def holm(p_values):
    adjusted = {}
    previous = 0.0
    for remaining, name in zip(range(len(p_values), 0, -1), sorted(p_values, key=p_values.get)):
        previous = min(1.0, max(previous, remaining * p_values[name]))
        adjusted[name] = previous
    return adjusted


def block_p_value(block_deltas):
    """Exact two-sided sign flips of sums, with one flip per nonzero block."""
    deltas = [delta for delta in block_deltas if delta]
    frequencies = {0: 1}
    for delta in deltas:
        counts = defaultdict(int)
        for total, count in frequencies.items():
            counts[total + delta] += count
            counts[total - delta] += count
        frequencies = counts
    observed = abs(sum(deltas))
    tail = sum(count for total, count in frequencies.items() if abs(total) >= observed)
    return Decimal(tail) / Decimal(1 << len(deltas))


def sha256(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def indexed(rows, key, path):
    result = {}
    for row in rows:
        name = key(row)
        if not name or name in result:
            raise ValueError(f'{path}: empty or duplicate case name {name!r}')
        result[name] = row
    return result


def load_run(directory):
    directory = Path(directory).resolve()
    manifest = read_json(directory / 'manifest.json')
    if (manifest.get('prove_optimal') is not True or type(manifest.get('prove_unbounded')) is not bool
            or manifest.get('scalar_target_enabled') is not False
            or manifest.get('known_optimum_stop_enabled') is not False):
        raise ValueError(f'{directory}: independent certification protocol required')
    budget = Decimal(checked_time(manifest.get('timeout'), directory))
    if budget <= 0:
        raise ValueError(f'{directory}: case timeout must be positive')
    nia, directions = load_nia_run(directory)
    cases = indexed(manifest['cases'], case_name, directory / 'manifest.json')
    raw_path = directory / 'results.csv'
    raw = indexed(read_csv(raw_path, ('filename', 'category', 'suite', 'status', 'prove_unbounded',
                                     'wall_seconds', *PROOF_TIME.values())), case_name, raw_path)
    combined_path = directory / 'combined.csv'
    combined = indexed(read_csv(combined_path, COMBINED_FIELDS), lambda row: row['文件名'], combined_path)
    if not (cases.keys() == raw.keys() == combined.keys() == nia.keys()):
        raise ValueError(f'{directory}: CSV rows do not cover the selected manifest exactly')
    frozen_reference = directory / 'source/result/competitor.csv'
    opponents = load_competitors(frozen_reference) if frozen_reference.is_file() else None
    observations = {}
    for name, row in combined.items():
        direction, result = directions[name], raw[name]
        if result['status'] in ('error', 'interrupted'):
            raise ValueError(f'{directory}: {result["status"]} solver result for {name}')
        if result['prove_unbounded'] != str(manifest['prove_unbounded']).lower():
            raise ValueError(f'{directory}: unbounded-proof setting disagrees with native result for {name}')
        states, scores = {}, {}
        for solver in SOLVERS:
            state = row[solver + '状态']
            score = _score(row[solver + '目标值'], direction, name, solver)
            if score[0] != {'A1': 2, 'A2': 1, 'B': 1, 'C': 0}.get(state):
                raise ValueError(f'{directory}: status and objective disagree for {name}, {solver}')
            states[solver], scores[solver] = state, score
        if any(row['NIA_LS' + field] != nia[name][field] for field in ('状态', '目标值', '时间（秒）')):
            raise ValueError(f'{directory}: combined CSV disagrees with native result for {name}')
        peer_row = {field: row[field] for field in BASE_FIELDS[1:]}
        if opponents is not None and peer_row != {field: opponents[name][field] for field in BASE_FIELDS[1:]}:
            raise ValueError(f'{directory}: combined CSV disagrees with frozen competitors for {name}')
        state = states['NIA_LS']
        proof_time = None
        if state in CERTIFIED:
            if state == 'A1' and not manifest['prove_unbounded']:
                raise ValueError(f'{directory}: unbounded proof reported with ray certification disabled for {name}')
            proof_time = Decimal(checked_time(result[PROOF_TIME[state]], name))
            latest = min(budget, Decimal(result['wall_seconds']))
            if proof_time > latest + Decimal('0.000001'):
                raise ValueError(f'{directory}: proof time exceeds runtime or case timeout for {name}')
        observations[name] = dict(state=state, states=states, scores=scores, peers=peer_row,
                                  objective=row['NIA_LS目标值'], proof_time=proof_time,
                                  par2=proof_time if proof_time is not None else 2 * budget)
    return dict(directory=directory, manifest=manifest, cases=cases, observations=observations, budget=budget,
                provenance={file: sha256(directory / file) for file in ('manifest.json', 'results.csv', 'combined.csv')})


def family(case):
    if case['suite'] == 'new':
        return f'new/{case["category"]}'
    parts = Path(case['filename']).parent.parts
    return '/'.join(parts[:3 if parts[1:2] == ('20170427-VeryMax',) else 2])


def source_block(case):
    """Use the original source stem or generated template/parameter cell."""
    stem = Path(case['filename']).stem
    if case['suite'] == 'original':
        stem = re.split(r'@\d+$|__p\d+|_Iteration\d+|-obl-\d+', stem)[0]
    else:
        stem = re.sub(r'--[0-9a-f]{12}$', '', stem)
        stem = re.sub(r'-(?:seed|s)\d+(?=-|$)', '', stem)
    return family(case), stem


def run_groups(cases):
    groups = defaultdict(list)
    for name, case in cases.items():
        groups[case['suite']].append(name)
        group = family(case)
        if group != case['suite']:
            groups[group].append(name)
    return {'all': sorted(cases), **dict(sorted(groups.items()))}


def outcome(left, right):
    return 'win' if left > right else 'loss' if left < right else 'tie'


def wtl(values):
    counts = Counter(values)
    return {key: counts[key] for key in OUTCOMES}


def run_stats(run, names):
    rows = [run['observations'][name] for name in names]
    state_counts = {solver: Counter(row['states'][solver] for row in rows) for solver in SOLVERS}
    peers = {solver: [row['scores'][solver] for row in rows] for solver in SOLVERS[:2]}
    peers['best_competitor'] = list(map(max, *peers.values()))
    return dict(cases=len(rows), states={solver: {state: counts[state] for state in STATES}
                                        for solver, counts in state_counts.items()},
                certified={solver: sum(counts[state] for state in CERTIFIED) for solver, counts in state_counts.items()},
                par2_seconds=float(sum(row['par2'] for row in rows) / len(rows)),
                objective={peer: wtl(outcome(row['scores']['NIA_LS'], score) for row, score in zip(rows, scores))
                           for peer, scores in peers.items()})


def check_alignment(full, other, *, reference=False):
    left, right = full['cases'], other['cases']
    directory = other['directory']
    if left.keys() != right.keys():
        raise ValueError(f'{directory}: matched cases differ ({len(left.keys() - right.keys())} missing, '
                         f'{len(right.keys() - left.keys())} extra)')
    if full['budget'] != other['budget']:
        raise ValueError(f'{directory}: case budget differs from full run')
    for name, case in left.items():
        record = right[name]
        hashes = (case.get('source_sha256'), record.get('source_sha256'))
        matching_input = hashes[0] == hashes[1] if all(hashes) else (
            reference or hashes[0] == hashes[1] and case.get('source') == record.get('source'))
        if case['direction'] != record['direction'] or not matching_input:
            raise ValueError(f'{directory}: input metadata differs for {name}')
        if full['observations'][name]['peers'] != other['observations'][name]['peers']:
            raise ValueError(f'{directory}: frozen competitor row differs for {name}')


def check_proof_agreement(runs):
    """Every accepted proof for the same instance must certify the same result."""
    certified = {}
    for arm, run in runs.items():
        for name, row in run['observations'].items():
            if row['state'] not in CERTIFIED:
                continue
            conclusion = row['state'], row['scores']['NIA_LS']
            prior = certified.setdefault(name, (conclusion, arm, row['objective']))
            if conclusion != prior[0]:
                raise ValueError(f'conflicting certified conclusions for {name}: '
                                 f'{prior[1]}={prior[0][0]} {prior[2]}, '
                                 f'{arm}={row["state"]} {row["objective"]}')


def matched_change(full, other, feature, *, removed_option=None):
    incidental = {'cases', 'solver', 'converter', 'started_utc', 'embedded_receipt'}
    settings = {key: value for key, value in full['manifest'].items() if key not in incidental}
    actual = {key: value for key, value in other['manifest'].items() if key not in incidental}
    if not HASH.fullmatch(settings.get('solver_sha256', '')):
        raise ValueError(f'{full["directory"]}: invalid frozen solver hash')
    if feature in (OBJECTIVE_SEARCH, STRICT_BOUND_SLS) and removed_option is None:
        options = settings.get('solver_options', [])
        if {'--smt-improvement', '--strict-bound-sls'}.intersection(options):
            raise ValueError(f'{full["directory"]}: full run must use local objective search')
        local_options, replacement, engine = (
            (SLS_OBJECTIVE_OPTIONS, '--smt-improvement', 'strict-bound SMT') if feature == OBJECTIVE_SEARCH
            else (STRICT_BOUND_SLS_REPLACED_OPTIONS, '--strict-bound-sls', 'strict-bound feasibility SLS'))
        settings['solver_options'] = [value for value in options
                                      if value.partition('=')[0] not in local_options]
        settings['solver_options'].append(replacement)
        change = f'replace local objective search with {engine}'
    elif feature in (FINITE_PROOF_PATH, SEEDED_FINITE_PROOF):
        options = settings.get('solver_options', [])
        seeded = feature == SEEDED_FINITE_PROOF
        if (removed_option is not None or settings.get('prove_optimal') is not True
                or (seeded and settings.get('optimality_resume') is not True)
                or options.count('--source-projection-proof') != 1 or '--independent-optimize' in options
                or '--seed-optimize-bound' in options):
            raise ValueError(f'{full["directory"]}: {feature} requires the coupled source projection and a backend-only replacement')
        settings['solver_options'] = [value for value in options if value != '--source-projection-proof']
        settings['solver_options'].append('--independent-optimize')
        if seeded:
            settings['solver_options'].append('--seed-optimize-bound')
        change = 'replace coupled finite proof with ' + ('first-bound Optimize' if seeded else 'independent Optimize')
    elif removed_option is not None or feature in ('guarded-product', 'legacy-ray'):
        option = removed_option or ('--guarded-product' if feature == 'guarded-product' else '--trajectory-ray')
        if feature == 'legacy-ray' and settings.get('prove_unbounded') is not True:
            raise ValueError(f'{full["directory"]}: legacy-ray contrast requires enabled ray certification')
        if settings.get('solver_options', []).count(option) != 1:
            raise ValueError(f'{full["directory"]}: full run lacks {option}')
        settings['solver_options'] = [value for value in settings['solver_options'] if value != option]
        change = f'remove {option}'
    else:
        field = 'optimality_cutset' if feature == 'finite-cover' else 'prove_unbounded'
        if settings.get(field) is not True:
            raise ValueError(f'{full["directory"]}: full run must enable {field}')
        settings[field] = False
        if field == 'prove_unbounded':
            # The runner serializes an inactive ray threshold as null.
            settings['unbounded_threshold'] = None
        change = f'{field}=false'
    for key in ('nodes', 'node_pool', 'solver_options'):
        if key in settings and key in actual:
            settings[key], actual[key] = sorted(settings[key]), sorted(actual[key])
    differing = sorted(key for key in settings.keys() | actual.keys() if settings.get(key) != actual.get(key))
    if differing:
        raise ValueError(f'{other["directory"]}: unexpected settings in {feature} ablation: {", ".join(differing)}')
    return change


def confirmatory_snapshot(run):
    directory, manifest = run['directory'], run['manifest']
    summary = read_json(directory / 'summary.json')
    state = read_json(directory / 'slurm_state.json')
    completed = read_json(directory / 'finalized.json')
    if (run['budget'] != BUDGET or Counter(case['suite'] for case in run['cases'].values()) != {'original': 5744, 'new': 566}
            or manifest.get('selection_complete') is not True or manifest.get('selection_from') is not None
            or set(manifest.get('nodes', [])) != NODES or manifest.get('jobs_per_node') != JOBS_PER_NODE
            or set(summary.get('actual_worker_nodes', [])) != NODES
            or summary.get('complete') is not True or summary.get('worker_errors') != []
            or completed.get('returncode') != 0):
        raise ValueError(f'{directory}: confirmatory study requires a successful 6,310-case run with '
                         '1,200 seconds per case and 180 workers on each of node3, node4 and node5')
    seed = manifest.get('seed')
    seed_options = [option.removeprefix('--seed=') for option in manifest['solver_options']
                    if option.startswith('--seed=')]
    if (type(seed) is not int or not 0 <= seed < 2**32 or len(seed_options) != 1
            or not re.fullmatch(r'[0-9]{1,10}', seed_options[0]) or int(seed_options[0]) != seed):
        raise ValueError(f'{directory}: confirmatory study requires an explicitly recorded solver seed')
    for name, case in run['cases'].items():
        if not HASH.fullmatch(case.get('source_sha256', '')):
            raise ValueError(f'{directory}: missing frozen input hash for {name}')
    if (state.get('manifest_sha256') != run['provenance']['manifest.json']
            or state.get('solver_options') != manifest['solver_options']
            or set(state.get('nodes', [])) != NODES or state.get('jobs_per_node') != JOBS_PER_NODE
            or state.get('timeout') != BUDGET or state.get('selected') != len(run['cases'])):
        raise ValueError(f'{directory}: scheduler metadata disagrees with manifest')
    files = state['snapshot']['files']
    runtime = {file: digest for file, digest in files.items()
               if file.startswith(('source/lib/', 'source/script/')) or
               file in ('source/nia_ls', 'source/result/competitor.csv')}
    if (runtime.get('source/nia_ls') != manifest['solver_sha256']
            or 'source/result/competitor.csv' not in runtime):
        raise ValueError(f'{directory}: missing frozen executable or competitor hash')
    for file, digest in runtime.items():
        path = directory / file
        if '..' in Path(file).parts or path.resolve() != path or sha256(path) != digest:
            raise ValueError(f'{directory}: changed frozen runtime file {file}')
    return dict(runtime=runtime, resources={key: state[key] for key in ('partition', 'memory_mb', 'shards')})


def paired(full, other, groups, details):
    cases = full['cases']
    left, right = full['observations'], other['observations']
    deltas = {name: int(left[name]['state'] in CERTIFIED) - int(right[name]['state'] in CERTIFIED) for name in cases}
    result = {}
    for group, names in groups.items():
        full_only = sum(deltas[name] == 1 for name in names)
        reduced_only = sum(deltas[name] == -1 for name in names)
        result[group] = dict(cases=len(names), full_only=full_only, other_only=reduced_only,
                             net_certified=full_only - reduced_only,
                             par2_gain_seconds=float(sum(right[name]['par2'] - left[name]['par2']
                                                        for name in names) / len(names)),
                             objective=wtl(outcome(left[name]['scores']['NIA_LS'], right[name]['scores']['NIA_LS'])
                                           for name in names))
    totals = result['all']
    block_tests = {}
    for key, block in (('source', source_block), ('family', family)):
        blocks = defaultdict(int)
        for name, difference in deltas.items():
            blocks[block(cases[name])] += difference
        block_tests[key] = dict(blocks=len(blocks), nonzero=sum(delta != 0 for delta in blocks.values()),
                                p=block_p_value(blocks.values()))
    report = dict(groups=result, mcnemar_p=mcnemar(totals['full_only'], totals['other_only']), block_tests=block_tests)
    if details:
        report['pairs'] = [dict(filename=name, direction=cases[name]['direction'],
                                **{f'{arm}_{field}': row[field] for arm, row in
                                   (('full', left[name]), ('other', right[name])) for field in ('state', 'objective')},
                                full_proof_seconds=None if left[name]['proof_time'] is None else float(left[name]['proof_time']),
                                other_proof_seconds=None if right[name]['proof_time'] is None else float(right[name]['proof_time']))
                           for name in groups['all']]
    return report


def ray_latency(full, legacy, baseline):
    """Measure time to A1 on the fixed cohort already certified by the baseline."""
    cohort = [name for name, row in baseline['observations'].items() if row['state'] == 'A1']
    if not cohort:
        return None
    penalty = 2 * full['budget']
    left, right = full['observations'], legacy['observations']
    full_certified = legacy_certified = 0
    full_total = legacy_total = Decimal(0)
    blocks = defaultdict(Decimal)
    joint_gains = []
    for name in cohort:
        a, b = left[name], right[name]
        is_full, is_legacy = a['state'] == 'A1', b['state'] == 'A1'
        full_certified += is_full
        legacy_certified += is_legacy
        t_full = a['proof_time'] if is_full else penalty
        t_legacy = b['proof_time'] if is_legacy else penalty
        full_total += t_full
        legacy_total += t_legacy
        gain = t_legacy - t_full
        blocks[source_block(full['cases'][name])] += gain
        if is_full and is_legacy:
            joint_gains.append(gain)
    faster = sum(gain > 0 for gain in blocks.values())
    slower = sum(gain < 0 for gain in blocks.values())
    return dict(cases=len(cohort), full_certified=full_certified, legacy_certified=legacy_certified,
                full_par2_seconds=float(full_total / len(cohort)),
                legacy_par2_seconds=float(legacy_total / len(cohort)),
                par2_gain_seconds=float((legacy_total - full_total) / len(cohort)),
                both_certified=len(joint_gains),
                both_certified_median_gain_seconds=float(median(joint_gains)) if joint_gains else None,
                faster_blocks=faster, slower_blocks=slower, tied_blocks=len(blocks) - faster - slower,
                block_p=mcnemar(faster, slower))


def assess_significance(contrasts):
    instance_adjusted = holm({name: pair['mcnemar_p'] for name, pair in contrasts.items()})
    block_adjusted = {scale: holm({name: pair['block_tests'][scale]['p'] for name, pair in contrasts.items()})
                      for scale in ('source', 'family')}
    for name, pair in contrasts.items():
        pair['holm_p'] = instance_adjusted[name]
        for scale, adjusted in block_adjusted.items():
            pair['block_tests'][scale]['holm_p'] = adjusted[name]
        positive = pair['groups']['all']['net_certified'] > 0
        pair['benchmark_significant_drop'] = positive and pair['holm_p'] < ALPHA
        pair['source_block_significant_drop'] = positive and pair['block_tests']['source']['holm_p'] < ALPHA
        pair['significant_drop'] = pair['benchmark_significant_drop'] and pair['source_block_significant_drop']


def compare_study(full_directory, ablations, *, baseline_directory=None, legacy_ray_directory=None,
                  pilot=False, details=False):
    if not ablations or set(ablations) - set(FEATURES) or not pilot and set(ablations) != set(FEATURES):
        raise ValueError('provide the required --without NAME=DIR arms: ' + ', '.join(FEATURES))
    full = load_run(full_directory)
    frozen = None if pilot else confirmatory_snapshot(full)
    groups = run_groups(full['cases'])
    runs = {'full': full}

    def compare_arm(feature, directory):
        other = load_run(directory)
        check_alignment(full, other)
        change = matched_change(full, other, feature)
        if not pilot and confirmatory_snapshot(other) != frozen:
            raise ValueError(f'{directory}: frozen runtime or resource configuration differs from full run')
        runs[feature] = other
        return dict(change=change, **paired(full, other, groups, details))

    contrasts = {feature: compare_arm(feature, directory) for feature, directory in ablations.items()}
    assess_significance(contrasts)
    legacy_ray = None if legacy_ray_directory is None else compare_arm('legacy-ray', legacy_ray_directory)
    baseline = None
    if baseline_directory is not None:
        previous = load_run(baseline_directory)
        check_alignment(full, previous, reference=True)
        runs['historical baseline'] = previous
        baseline = paired(full, previous, groups, details)
    check_proof_agreement(runs)
    reports = {name: dict(directory=str(run['directory']), provenance=run['provenance'],
                          solver_sha256=run['manifest'].get('solver_sha256'), seed=run['manifest'].get('seed'),
                          groups={group: run_stats(run, names) for group, names in groups.items()})
               for name, run in runs.items()}
    stats = reports['full']['groups']['all']
    success = stats['certified']['NIA_LS'] > 5900
    losses = stats['objective']['best_competitor']['loss'] < 50
    all_primary = set(contrasts) == set(FEATURES)
    benchmark_significance = all_primary and all(pair['benchmark_significant_drop'] for pair in contrasts.values())
    source_significance = all_primary and all(pair['source_block_significant_drop'] for pair in contrasts.values())
    significance = benchmark_significance and source_significance
    report = dict(pilot=pilot, timeout_seconds=float(full['budget']), alpha=ALPHA, runs=reports,
                  ablations=contrasts, baseline=baseline,
                  comparison_script_sha256=sha256(Path(__file__)), source_block_rule=SOURCE_BLOCK_RULE,
                  gate=dict(certified_over_5900=success, losses_under_50=losses,
                            all_benchmark_drops_significant=benchmark_significance,
                            all_source_block_drops_significant=source_significance, all_significant_drops=significance,
                            passed=not pilot and success and losses and significance))
    if legacy_ray is not None:
        report['legacy_ray'] = legacy_ray
        if baseline is not None:
            report['legacy_ray_latency'] = ray_latency(full, runs['legacy-ray'], runs['historical baseline'])
    return report


def render_markdown(report):
    def format_wtl(wtl_counts):
        return '/'.join(str(wtl_counts[outcome]) for outcome in OUTCOMES)

    gate = report['gate']
    lines = ['# Certification ablations', '',
             f'**Acceptance gate {"PASS" if gate["passed"] else "FAIL"}.**', '',
             f'Certified means A1 or A2. PAR2 uses time to proof and charges {2 * report["timeout_seconds"]:g} '
             'seconds for each uncertified instance. All objective columns show wins/ties/losses from the '
             'solver or full-arm perspective, with exact direction-aware comparisons.', '']
    lines += markdown_table(['Requirement', 'Result'], [
        [label, 'Pass' if gate[key] else 'Fail'] for key, label in (
            ('certified_over_5900', 'More than 5,900 certified'),
            ('losses_under_50', 'Fewer than 50 losses against the per-case best competitor'),
            ('all_benchmark_drops_significant', 'All three drops significant after instance-level Holm correction'),
            ('all_source_block_drops_significant', 'All three drops significant after source-block Holm correction'))]) + ['']
    if report['pilot']:
        lines += ['Pilot analysis is ineligible for the confirmatory gate.', '']
    lines += markdown_table(['Arm', 'A1', 'A2', 'B', 'C', 'Certified', 'PAR2 (s)',
                             'vs Z3', 'vs OptiMathSAT', 'vs per-case best'], [
        [name, *(stats['states']['NIA_LS'][state] for state in STATES), stats['certified']['NIA_LS'],
         f'{stats["par2_seconds"]:.3f}', *(format_wtl(stats['objective'][peer]) for peer in (*SOLVERS[:2], 'best_competitor'))]
        for name, run in report['runs'].items() for stats in (run['groups']['all'],)])
    lines += ['', '## Full against each comparison arm', '',
              'Two-sided exact McNemar tests use discordant instances. The paired block tests flip the signed '
              'differences of whole blocks. The gate requires a positive certified gain and both the '
              f'instance-level and source-block Holm p-values below {report["alpha"]:g} for each primary ablation. '
              'Whole-family tests provide sensitivity estimates.', '', report['source_block_rule'], '']
    pairs = dict(report['ablations'])
    if 'legacy_ray' in report:
        pairs['legacy-ray'] = report['legacy_ray']
    if report['baseline'] is not None:
        pairs['historical baseline'] = report['baseline']
    lines += markdown_table(['Comparison', 'Only full', 'Only other', 'Net', 'PAR2 gain (s)', 'Objective W/T/L',
                             'McNemar p', 'Holm p', 'Source p (Holm)', 'Family p (Holm)',
                             'Source / family nonzero blocks'], [
        [name, totals['full_only'], totals['other_only'], totals['net_certified'],
         f'{totals["par2_gain_seconds"]:.3f}', format_wtl(totals['objective']), f'{pair["mcnemar_p"]:.6g}',
         f'{pair["holm_p"]:.6g}' if 'holm_p' in pair else '—',
         *(f'{test["p"]:.6g} ({test["holm_p"]:.6g})' if 'holm_p' in test else f'{test["p"]:.6g}'
           for test in pair['block_tests'].values()),
         ' / '.join(f'{test["nonzero"]}/{test["blocks"]}' for test in pair['block_tests'].values())]
        for name, pair in pairs.items() for totals in (pair['groups']['all'],)])
    latency = report.get('legacy_ray_latency')
    if latency is not None:
        lines += ['', '## Time to unbounded certification on the fixed baseline cohort', '',
                  f'This secondary comparison fixes the {latency["cases"]} historically certified A1 instances. '
                  f'A missing A1 proof is charged {2 * report["timeout_seconds"]:g} seconds.', '']
        lines += markdown_table(['Arm', 'A1', 'Unbounded PAR2 (s)'], [
            ['full', latency['full_certified'], f'{latency["full_par2_seconds"]:.3f}'],
            ['legacy-ray', latency['legacy_certified'], f'{latency["legacy_par2_seconds"]:.3f}']])
        median_gain = latency['both_certified_median_gain_seconds']
        if median_gain is not None:
            lines += ['', f'Among {latency["both_certified"]} jointly certified cases, '
                      f'the median paired time saved by full is {median_gain:.6f} seconds.']
        lines += ['', f'Source-block signs after summing paired PAR2 gains are {latency["faster_blocks"]} faster, '
                  f'{latency["slower_blocks"]} slower and {latency["tied_blocks"]} tied. '
                  f'The two-sided exact sign test gives p = {latency["block_p"]:.6g}.']
    lines += ['', '## Groups', '']
    lines += markdown_table(['Comparison', 'Group', 'Cases', 'Only full', 'Only other', 'Net',
                             'PAR2 gain (s)', 'Objective W/T/L'], [
        [name, group, result['cases'], result['full_only'], result['other_only'], result['net_certified'],
         f'{result["par2_gain_seconds"]:.3f}', format_wtl(result['objective'])]
        for name, pair in pairs.items() for group, result in pair['groups'].items() if group != 'all'])
    lines += ['', '## Run directories', '']
    for name, run in report['runs'].items():
        change = pairs.get(name, {}).get('change')
        lines.append(f'- {name} `{run["directory"]}`' + (f' ({change})' if change else ''))
    return '\n'.join(lines) + '\n'


def json_decimal(number):
    # Keep conventional numeric p-values and preserve tails below float range.
    if not isinstance(number, Decimal):
        raise TypeError(f'Unsupported report field type: {type(number).__name__}')
    return float(number) or str(number)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', required=True, type=Path)
    parser.add_argument('--without', action='append', default=[], metavar='NAME=DIR',
                        help='one per mechanism: ' + ', '.join(FEATURES))
    parser.add_argument('--baseline', type=Path, help='optional historical reference arm')
    parser.add_argument('--legacy-ray', type=Path, help='optional narrow control that removes trajectory rays only')
    parser.add_argument('--format', choices=('markdown', 'json'), default='markdown')
    parser.add_argument('--case-details', action='store_true', help='include each paired case in JSON')
    parser.add_argument('--pilot', action='store_true', help='allow aligned exploratory runs with legacy metadata')
    args = parser.parse_args(argv)
    if args.case_details and args.format != 'json':
        parser.error('--case-details requires --format json')
    try:
        ablations = {}
        for entry in args.without:
            name, separator, path = entry.partition('=')
            if not separator or not path or name in ablations:
                raise ValueError(f'invalid or duplicate --without argument: {entry}')
            ablations[name] = Path(path)
        report = compare_study(args.full, ablations, baseline_directory=args.baseline,
                               legacy_ray_directory=args.legacy_ray, pilot=args.pilot, details=args.case_details)
    except (OSError, ValueError, TypeError, KeyError, csv.Error) as error:
        parser.exit(2, f'{parser.prog}: {error}\n')
    if args.format == 'json':
        print(json.dumps(report, ensure_ascii=False, indent=2, default=json_decimal))
    else:
        print(render_markdown(report), end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
