#!/usr/bin/env python3
"""Rebuild current MICA-OMT and run the full seed-1 suite on node4 and node5."""

import concurrent.futures
import csv
import hashlib
import json
import os
import shlex
import shutil
import socket
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path


SHARED = Path('/data/shared/lbh/OMT')
NODES = ('node4', 'node5')
JOBS = 180
TIMEOUT = 1200
FIELDS = ('name', 'suite', 'category', 'direction', 'status', 'objective',
          'time_to_best_seconds', 'time_to_proof_seconds', 'wall_seconds',
          'termination', 'returncode', 'log')


def solve(run, entry, env, timeout):
    log = run / 'cases' / f"{entry['index']:04d}.log"
    started = datetime.now(timezone.utc)
    cmd = ['timeout', '--kill-after=5s', str(timeout + 10), 'bash', str(run / 'run.sh'),
           entry['source'], '--seed=1', f'--timeout={timeout}']
    with log.open('w') as output:
        rc = subprocess.run(cmd, env=env, stdout=output, stderr=subprocess.STDOUT).returncode
    wall = (datetime.now(timezone.utc) - started).total_seconds()
    final, incumbent = {}, {}
    with log.open(errors='replace') as output:
        for line in output:
            if not line.startswith('{'):
                continue
            try:
                event = json.loads(line)
            except json.JSONDecodeError:
                continue
            if event.get('event') == 'final':
                final = event
            elif event.get('event') == 'incumbent' and event.get('model_validated'):
                incumbent = event
    status = 'C'
    objective, best_time, proof_time = 'NA', None, None
    model = final if final.get('model_validated') else incumbent
    if final.get('is_unbounded'):
        status = 'A1'
        objective = '-oo' if entry['direction'] == 'min' else '+oo'
        proof_time = final.get('time_to_unbounded_seconds')
    elif model:
        status = 'A2' if final.get('is_optimal') else 'B'
        objective = model['objective_value']
        best_time = model.get('time_to_best_seconds', model.get('elapsed_seconds'))
        proof_time = final.get('time_to_optimality_seconds') if status == 'A2' else None
    return [*(entry[k] for k in FIELDS[:4]), status, objective, best_time, proof_time,
            wall, final.get('termination', 'missing_final_event'), rc, log.name]


def worker(run, rank, jobs=JOBS, timeout=TIMEOUT):
    entries = json.loads((run / 'manifest.json').read_text())[rank::len(NODES)]
    env = dict(os.environ, MICA_BINARY=str(run / 'build' / 'mica-omt'))
    with (run / f'shard-{rank}.csv').open('w', newline='') as output:
        writer = csv.writer(output)
        writer.writerow(FIELDS)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            pending = [pool.submit(solve, run, entry, env, timeout) for entry in entries]
            for case in concurrent.futures.as_completed(pending):
                writer.writerow(case.result())
                output.flush()
    print(f'{socket.gethostname()} rank {rank} finished {len(entries)} cases', flush=True)


def batch(run):
    process = ['srun', '--nodes=2', '--ntasks=2', '--ntasks-per-node=1',
               f'--cpus-per-task={JOBS}', sys.executable, '-B', str(run / 'launcher.py'),
               '--worker', str(run)]
    subprocess.run(process, check=True)
    rows = []
    for rank in range(len(NODES)):
        with (run / f'shard-{rank}.csv').open(newline='') as shard:
            rows.extend(csv.DictReader(shard))
    names = [entry['name'] for entry in json.loads((run / 'manifest.json').read_text())]
    by_name = {row['name']: row for row in rows}
    if len(rows) != len(names) or set(by_name) != set(names):
        raise RuntimeError('Completed shards do not match the manifest')
    with (run / 'results.csv').open('w', newline='') as output:
        writer = csv.DictWriter(output, FIELDS)
        writer.writeheader()
        writer.writerows(by_name[name] for name in names)
    counts = Counter(row['status'] for row in rows)
    failures = sum(row['returncode'] != '0' or row['termination'] == 'missing_final_event'
                   for row in rows)
    (run / 'summary.md').write_text(
        f'# MICA-OMT\n\nSeed 1, {len(rows)} inputs, {TIMEOUT}s each.\n\n'
        '| A1 | A2 | B | C | A1+A2 | Abnormal exits or missing final events |\n'
        '| --- | --- | --- | --- | --- | --- |\n'
        f"| {counts['A1']} | {counts['A2']} | {counts['B']} | {counts['C']} | "
        f"{counts['A1'] + counts['A2']} | {failures} |\n")


def launch():
    root = Path(__file__).resolve().parents[1]
    entries = json.loads((root / 'evaluation' / 'inputs.json').read_text())
    if len(entries) != 6310 or len({entry['name'] for entry in entries}) != 6310:
        raise RuntimeError('Expected 6310 distinct registered inputs')
    for i, entry in enumerate(entries):
        source = (root / entry['bundled_path'] if 'bundled_path' in entry
                  else SHARED / 'benchmarks' / entry['name'])
        if hashlib.sha256(source.read_bytes()).hexdigest() != entry['sha256']:
            raise RuntimeError(f'Benchmark differs from the registry: {source}')
        entry.update(index=i, source=str(source))
    stamp = datetime.now(timezone.utc).strftime('%Y%m%d_%H%M%S_%f')
    run = SHARED / 'result' / f'NIA_{stamp}'
    (run / 'cases').mkdir(parents=True)
    (run / 'manifest.json').write_text(json.dumps(entries, indent=2) + '\n')
    shutil.copy2(root / 'run.sh', run / 'run.sh')
    shutil.copy2(__file__, run / 'launcher.py')
    print(f'Results: {run}', flush=True)
    subprocess.run(['bash', str(root / 'rebuild.sh'), str(run / 'build'), '12'],
                   cwd=root, check=True)
    batch_cmd = shlex.join([sys.executable, '-B', str(run / 'launcher.py'), '--batch', str(run)])
    subprocess.run(['sbatch', '--parsable', '--job-name=mica-omt', '--partition=all',
                    f'--nodelist={",".join(NODES)}', '--nodes=2', '--ntasks=2',
                    '--ntasks-per-node=1', f'--cpus-per-task={JOBS}', '--mem=110000M',
                    f'--chdir={run}', f'--output={run}/slurm-%j.log', f'--wrap={batch_cmd}'],
                   check=True)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        launch()
    elif len(sys.argv) == 3 and sys.argv[1] == '--batch':
        batch(Path(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--worker':
        worker(Path(sys.argv[2]), int(os.environ['SLURM_PROCID']))
    else:
        raise SystemExit('Usage: python3 -B build/run_mica_slurm.py')
