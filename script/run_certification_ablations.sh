#!/usr/bin/env bash
set -euo pipefail

repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ $# -lt 2 || $# -gt 3 ]]; then
    printf 'Usage: %s NEW_STUDY_DIR BASELINE_RUN_DIR [SEED=0]\n' "$0" >&2
    exit 2
fi

study="$(realpath -m -- "$1")"
baseline="$(realpath -- "$2")"
seed="${3:-0}"
if [[ ! $seed =~ ^(0|[1-9][0-9]{0,9})$ || ! -s "$baseline/nia_ls.csv" ]] || (( seed > 4294967295 )); then
    printf 'Expected an unsigned seed and a completed baseline result directory.\n' >&2
    exit 2
fi
mkdir -- "$study"
printf 'Study: %s\n' "$study"
cp -- "$repo/z3-nia/build/z3" "$study/z3"
cp -- "$repo/script/run_certification_ablations.sh" "$study/submit-study.sh"
mkdir -p -- "$study/report/experiment" "$study/report/reference/script"
analyzer="$study/report/experiment/compare_certification_ablations.py"
cp -- "$repo/z3-nia/experiment/compare_certification_ablations.py" "$analyzer"
cp -- "$repo/z3-nia/reference/script/"{report_results,result_comparison,smtlib}.py \
    "$study/report/reference/script/"
cp -- "$repo/script/verify_optimize.py" "$study/report/reference/script/"
python3 -B "$analyzer" --help > "$study/report/analyzer-help.txt"
git -C "$repo" diff --binary HEAD -- z3-nia/sls/src z3-nia/sls/frontend z3-nia/source \
    z3-nia/experiment/run_embedded_slurm.py z3-nia/experiment/runtime_adapter.py \
    script/verify_optimize.py > "$study/source.patch"
python3 -B - "$repo" "$study" "$baseline" "$seed" <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess
import sys

repo, study, baseline = map(Path, sys.argv[1:4])
commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
record = {'git_commit': commit, 'seed': int(sys.argv[4]), 'baseline': str(baseline),
          'executable_sha256': hashlib.sha256((study / 'z3').read_bytes()).hexdigest(),
          'source_patch_sha256': hashlib.sha256((study / 'source.patch').read_bytes()).hexdigest()}
(study / 'build-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
PY

prepare() {
    local arm="$1"
    shift
    bash "$repo/script/run_z3_nia_slurm.sh" --prepare-only --hash-inputs \
        --solver "$study/z3" --build-record "$study/build-receipt.json" \
        --nodes node3,node4,node5 --partition all --jobs 180 --timeout 1200 \
        --memory-mb 96000 --queue-workers --job-name "omt_${arm}" \
        --solver-option="--seed=$seed" --solver-option=--smt-exchange=backend \
        --solver-option=--optimality-bv-seconds=120 --output "$study/$arm" "$@"
}

# Freeze every arm before submitting any so all use one binary and protocol.
prepare full --solver-option=--guarded-product --solver-option=--trajectory-ray
prepare no-guard --solver-option=--trajectory-ray
prepare no-cover --solver-option=--guarded-product --solver-option=--trajectory-ray --no-optimality-cutset
prepare legacy-ray --solver-option=--guarded-product
prepare no-ray --solver-option=--guarded-product --solver-option=--trajectory-ray --no-unbounded-ray

# Close the narrow comparisons first. The whole ray ablation leaves many
# mathematically unbounded problems searching until the time limit.
for arm in full no-guard no-cover legacy-ray no-ray; do
    printf 'Running %s\n' "$arm"
    python3 -B "$study/$arm/source/script/run_embedded_slurm.py" _schedule "$study/$arm" \
        > "$study/$arm/controller.log" 2>&1
done

analysis=(--full "$study/full" --baseline "$baseline"
    --without "guarded-product=$study/no-guard" --without "finite-cover=$study/no-cover"
    --without "unbounded-ray=$study/no-ray" --legacy-ray "$study/legacy-ray")
python3 -B "$analyzer" "${analysis[@]}" \
    > "$study/summary.md.new"
mv -- "$study/summary.md.new" "$study/summary.md"
python3 -B "$analyzer" "${analysis[@]}" \
    --format json --case-details > "$study/comparison.json.new"
mv -- "$study/comparison.json.new" "$study/comparison.json"
