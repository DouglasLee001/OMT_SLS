#!/usr/bin/env python3
"""Measure single-mechanism ablations using objective and certification losses."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from compare_certification_ablations import (
    ALPHA, CERTIFIED, FEATURES, FINITE_PROOF_PATH, SEEDED_FINITE_PROOF, OBJECTIVE_SEARCH, STRICT_BOUND_SLS, SOLVERS,
    block_p_value, check_alignment,
    check_proof_agreement, confirmatory_snapshot, holm, json_decimal, load_run,
    markdown_table, matched_change, mcnemar, source_block,
)


def loss_reasons(state, score, opponents):
    reasons = set()
    for peer_state, peer_score in opponents:
        if score < peer_score:
            reasons.add('objective')
        if state not in CERTIFIED and peer_state in CERTIFIED:
            reasons.add('proof')
    return frozenset(reasons)


def losses_against(run, solvers):
    return {
        name: loss_reasons(row['state'], row['scores']['NIA_LS'],
                           ((row['states'][solver], row['scores'][solver]) for solver in solvers))
        for name, row in run['observations'].items()
    }


def loss_counts(losses):
    by_reason = Counter(map(frozenset, losses.values()))
    return dict(total=len(losses) - by_reason[frozenset()],
                objective_only=by_reason[frozenset(('objective',))],
                proof_only=by_reason[frozenset(('proof',))],
                both=by_reason[frozenset(('objective', 'proof'))])


def paired_losses(cases, full, reduced):
    changed = Counter()
    block_changes = Counter()
    for name, case in cases.items():
        difference = int(bool(reduced[name])) - int(bool(full[name]))
        changed[difference] += 1
        block_changes[source_block(case)] += difference
    return dict(new_losses=changed[1], rescued=changed[-1], net_losses=changed[1] - changed[-1],
                instance_p=mcnemar(changed[1], changed[-1]), source_p=block_p_value(block_changes.values()),
                source_blocks=len(block_changes), source_nonzero_blocks=sum(delta != 0 for delta in block_changes.values()))


def run_record(run, losses):
    states = Counter(row['state'] for row in run['observations'].values())
    return dict(directory=str(run['directory']), cases=len(run['cases']), states=dict(states),
                certified=sum(states[state] for state in CERTIFIED), losses_vs_competitors=loss_counts(losses),
                provenance=run['provenance'], solver_options=run['manifest']['solver_options'])


def compare(full_directory, ablations, *, removed_options=None, pilot=False, details=False):
    removed_options = removed_options or {}
    if set(removed_options) - ablations.keys():
        raise ValueError('each removed option must correspond to an ablation arm')
    if not ablations or ('full' in ablations) or (not pilot and len(ablations) != 3):
        raise ValueError('a study requires a full run and three named ablation runs')
    full = load_run(full_directory)
    snapshot = None if pilot else confirmatory_snapshot(full)
    runs = {'full': full}
    full_losses = losses_against(full, SOLVERS[:2])
    records = {'full': run_record(full, full_losses)}
    paired = {}
    observed_changes = set()
    for feature, path in ablations.items():
        reduced = load_run(path)
        check_alignment(full, reduced, reference=pilot)
        if not pilot:
            if confirmatory_snapshot(reduced) != snapshot:
                raise ValueError(f'{path}: frozen runtime or resources differ from full run')
            if (feature not in (*FEATURES, OBJECTIVE_SEARCH, STRICT_BOUND_SLS, FINITE_PROOF_PATH, SEEDED_FINITE_PROOF)
                    and feature not in removed_options):
                raise ValueError(f'{feature}: specify the single option removed from the full run')
            change = matched_change(full, reduced, feature, removed_option=removed_options.get(feature))
            if change in observed_changes:
                raise ValueError(f'{feature}: two arms have the same protocol change {change}')
            observed_changes.add(change)
        runs[feature] = reduced
        losses = losses_against(reduced, SOLVERS[:2])
        records[feature] = run_record(reduced, losses)
        full_comparison = {
            name: loss_reasons(row['state'], row['scores']['NIA_LS'],
                               [(full['observations'][name]['state'], full['observations'][name]['scores']['NIA_LS'])])
            for name, row in reduced['observations'].items()
        }
        paired[feature] = dict(paired_losses(full['cases'], full_losses, losses),
                               losses_against_full=loss_counts(full_comparison))
        if not pilot:
            paired[feature]['change'] = change
        if details:
            paired[feature]['cases'] = {
                name: dict(full_loss=sorted(full_losses[name]), without_loss=sorted(losses[name]),
                           against_full_loss=sorted(full_comparison[name]))
                for name in full['cases']
            }
    check_proof_agreement(runs)
    inst = holm({name: contrast['instance_p'] for name, contrast in paired.items()})
    source = holm({name: contrast['source_p'] for name, contrast in paired.items()})
    for name, contrast in paired.items():
        contrast.update(instance_holm=inst[name], source_holm=source[name],
                        significant=(contrast['net_losses'] > 0 and inst[name] < ALPHA and source[name] < ALPHA))
    full_record = records['full']
    gate = dict(full_certified=full_record['certified'] >= 5300,
                full_losses=full_record['losses_vs_competitors']['total'] <= 100,
                ablation_losses=all(records[name]['losses_vs_competitors']['total'] > 300 for name in paired),
                ablation_significance=all(row['significant'] for row in paired.values()))
    eligibility = not pilot and len(paired) == 3
    return dict(pilot=pilot, cases=len(full['cases']), runs=records, comparisons=paired,
                gate=dict(gate, passed=eligibility and all(gate.values())))


def render_markdown(study):
    verdict = '探索' if study['pilot'] else ('通过' if study['gate']['passed'] else '未通过')
    lines = ['# 目标值与证明联合消融', '', f'全集 {study["cases"]} 例。验收状态为{verdict}。', '']
    lines += markdown_table(['配置', '成功', '目标值差', '缺证明', '两项均落后', '总负例'], [
        [name, run['certified'], losses['objective_only'], losses['proof_only'], losses['both'], losses['total']]
        for name, run in study['runs'].items() for losses in [run['losses_vs_competitors']]
    ])
    lines += ['', '关闭组的配对变化以完整组对手负例为参照。', '']
    lines += markdown_table(['关闭项', '新增负例', '挽回负例', '净增', '直接输给完整组', '逐例 Holm p', '源分块 Holm p'], [
        [name, pair['new_losses'], pair['rescued'], pair['net_losses'], pair['losses_against_full']['total'],
         f'{pair["instance_holm"]:.6g}', f'{pair["source_holm"]:.6g}']
        for name, pair in study['comparisons'].items()
    ])
    return '\n'.join(lines) + '\n'


def key_values(entries):
    mapped = {}
    for entry in entries:
        name, separator, value = entry.partition('=')
        if not separator or not name or not value or name in mapped:
            raise ValueError(f'invalid or duplicate NAME=VALUE argument: {entry}')
        mapped[name] = value
    return mapped


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', required=True, type=Path)
    parser.add_argument('--without', required=True, action='append', metavar='NAME=DIR')
    parser.add_argument('--removed-option', action='append', default=[], metavar='NAME=--FLAG')
    parser.add_argument('--format', choices=('markdown', 'json'), default='markdown')
    parser.add_argument('--pilot', action='store_true')
    parser.add_argument('--case-details', action='store_true')
    args = parser.parse_args(argv)
    if args.case_details and args.format != 'json':
        parser.error('--case-details requires --format json')
    try:
        report = compare(args.full, {name: Path(path) for name, path in key_values(args.without).items()},
                         removed_options=key_values(args.removed_option), pilot=args.pilot, details=args.case_details)
    except (OSError, ValueError, TypeError, KeyError, csv.Error) as error:
        parser.exit(2, f'{parser.prog}: {error}\n')
    if args.format == 'json':
        print(json.dumps(report, ensure_ascii=False, indent=2, default=json_decimal))
    else:
        print(render_markdown(report), end='')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
