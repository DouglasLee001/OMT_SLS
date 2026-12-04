#!/usr/bin/env bash
set -euo pipefail

bundle_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if [[ $# -eq 1 && $1 == --version ]]; then
    cat -- "$bundle_dir/VERSION"
    exit 0
fi
if [[ $# -lt 1 || $1 == --help ]]; then
    printf '%s\n' 'MICA-OMT 1.0.0 — model-informed integer optimality certification' \
        'Usage: ./run.sh INPUT.smt2 [solver options]' \
        'Default: MICA-OMT; seed and timeout may be supplied.'
    if [[ $# -lt 1 ]]; then exit 2; else exit 0; fi
fi
input=$1
shift

exec "${MICA_BINARY:-$bundle_dir/solver/mica-omt}" --nia-ls "$input" \
    --mode=optimal --timeout=1200 --large-target=1000000 \
    --unbounded-threshold=1000000 \
    --optimality-stall=10 --optimality-timeout=30 \
    --optimality-resume --optimality-burst --optimality-balanced \
    --initial-z3-after=300 --initial-z3-timeout=120 \
    --search-guided-proof --proof-certificate=structural \
    --proof-certificate-backend=gram --proof-feedback=off "$@"
