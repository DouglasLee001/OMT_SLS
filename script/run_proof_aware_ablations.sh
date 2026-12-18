#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && $2 != --prepare-only ) ]]; then
    printf 'Usage: %s NEW_STUDY_DIR [--prepare-only]\n' "$0" >&2
    exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
study=$(realpath -m -- "$1")
solver=${OMT_ABLATION_SOLVER:-$repo/z3-nia/build/z3}
if [[ ! -x $solver ]]; then
    printf 'Missing executable %s\n' "$solver" >&2
    exit 2
fi
mkdir -- "$study"
mkdir -- "$study/report" "$study/scheduler-bin"
cp -- "$solver" "$study/z3"
cp -- "$repo/z3-nia/experiment/"{proof_aware_ablations,compare_certification_ablations}.py "$study/report/"
cp -- "$repo/script/"{report_results,result_comparison,smtlib,verify_optimize}.py "$study/report/"
git -C "$repo" diff --binary HEAD -- z3-nia/sls z3-nia/source z3-nia/experiment script >"$study/source.patch"

python3 -B - "$repo" "$study" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tarfile

repo, study = map(Path, sys.argv[1:])
executable = study / 'z3'
untracked = subprocess.check_output(['git', '-C', str(repo), 'ls-files', '--others', '--exclude-standard',
                                     '-z', '--', 'z3-nia/sls', 'z3-nia/source', 'z3-nia/experiment', 'script'])
archive_path = study / 'workspace-untracked.tar.gz'
with tarfile.open(archive_path, 'w:gz') as archive:
    for entry in untracked.split(b'\0'):
        if entry:
            path = Path(entry.decode())
            archive.add(repo / path, arcname=str(path), recursive=False)
receipt = dict(
    executable=str(executable), executable_sha256=sha256(executable.read_bytes()).hexdigest(),
    version=subprocess.check_output([executable, '--version'], text=True).strip(),
    workspace_head=subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip(),
    workspace_patch_sha256=sha256((study / 'source.patch').read_bytes()).hexdigest(),
    workspace_untracked_sha256=sha256(archive_path.read_bytes()).hexdigest(),
)
(study / 'build-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
PY

common=(--seed=0 --trajectory-ray --polynomial-trajectory-ray --goal-initialization
        --smt-exchange=backend --optimality-bv-seconds=120 --guarded-product
        --residue-bound-proof --optimality-proof-budget=120)
objective=(--step-domain-search --affine-face-search --adaptive-goal-score)
prepare() {
    local arm=$1
    shift
    local ray=()
    if [[ $arm == unbounded-ray ]]; then ray=(--no-unbounded-ray); fi
    local options=()
    local option
    for option in "${common[@]}" "$@"; do options+=("--solver-option=$option"); done
    bash "$repo/script/run_z3_nia_slurm.sh" --prepare-only --hash-inputs --queue-workers \
        --nodes node3,node4,node5 --partition compute --jobs 180 --timeout 1200 --memory-mb 96000 \
        --solver "$study/z3" --build-record "$study/build-receipt.json" \
        --job-name "omt_proof_${arm//-/_}" --output "$study/$arm" "${ray[@]}" "${options[@]}"
}

prepare full "${objective[@]}" --source-projection-proof --trajectory-only-ray
prepare objective-search --source-projection-proof --trajectory-only-ray --smt-improvement
prepare seeded-finite-proof "${objective[@]}" --trajectory-only-ray --independent-optimize --seed-optimize-bound
prepare unbounded-ray "${objective[@]}" --source-projection-proof --trajectory-only-ray

PYTHONPATH="$study/report" python3 -B - "$study" <<'PY'
from collections import Counter
from pathlib import Path
import sys

from compare_certification_ablations import matched_change, read_json

root = Path(sys.argv[1])
arms = ('full', 'objective-search', 'seeded-finite-proof', 'unbounded-ray')
runs = {arm: dict(directory=root / arm, manifest=read_json(root / arm / 'manifest.json')) for arm in arms}
cases = runs['full']['manifest']['cases']
if Counter(case['suite'] for case in cases) != {'original': 5744, 'new': 566}:
    raise ValueError('expected the complete original and generated OMT(NIA) cohorts')

def resources(arm):
    state = read_json(root / arm / 'slurm_state.json')
    files = {name: value for name, value in state['snapshot']['files'].items()
             if name not in ('source/embedded_receipt.json', 'source/solver_options.json')}
    return files, [state[key] for key in ('partition', 'nodes', 'jobs_per_node', 'timeout', 'memory_mb', 'shards')]

full_resources = resources('full')
for arm in arms:
    manifest = runs[arm]['manifest']
    if not manifest['selection_complete'] or manifest['cases'] != cases or resources(arm) != full_resources:
        raise ValueError(f'{arm}: different frozen instances, runtime or resources')
    if arm != 'full':
        matched_change(runs['full'], runs[arm], arm)
PY

cat >"$study/scheduler-bin/sbatch" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
exec env -u SBATCH_EXCLUSIVE -u SBATCH_OVERSUBSCRIBE /usr/bin/sbatch --exclusive "$@"
SH
chmod +x "$study/scheduler-bin/sbatch"

cat >"$study/run-frozen.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
study=$PWD
exec 9>study.lock
flock -n 9
sha256sum --quiet -c protocol.sha256
export PATH="$study/scheduler-bin:$PATH" TMPDIR=/tmp PYTHONDONTWRITEBYTECODE=1
for arm in full objective-search seeded-finite-proof unbounded-ray; do
    printf 'Running %s\n' "$arm"
    env -u PYTHONPATH python3 -B "$study/$arm/source/script/run_embedded_slurm.py" _schedule "$study/$arm" \
        >>"$study/$arm/controller.log" 2>&1
done

analysis=(--full "$study/full" --without "objective-search=$study/objective-search"
    --without "seeded-finite-proof=$study/seeded-finite-proof" --without "unbounded-ray=$study/unbounded-ray")
python3 -B report/proof_aware_ablations.py "${analysis[@]}" --format json --case-details >comparison.json.pending
python3 -B report/proof_aware_ablations.py "${analysis[@]}" >summary.md.pending
mv -- comparison.json.pending comparison.json
mv -- summary.md.pending summary.md
sha256sum comparison.json summary.md >results.sha256
SH

(cd "$study" && sha256sum z3 build-receipt.json source.patch workspace-untracked.tar.gz report/*.py scheduler-bin/sbatch run-frozen.sh \
    */manifest.json */slurm_state.json >protocol.sha256)
printf 'Study: %s\n' "$study"
if [[ ${2:-} == --prepare-only ]]; then
    printf 'Run: bash %q\n' "$study/run-frozen.sh"
else
    exec bash "$study/run-frozen.sh"
fi
