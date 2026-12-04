#!/usr/bin/env bash
set -euo pipefail
project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if [[ $# -gt 2 ]]; then
    printf '%s\n' 'Usage: ./rebuild.sh [NEW_OUTPUT_DIRECTORY=build/solver] [JOBS=4]' >&2
    exit 2
fi
output_dir="$(realpath -m -- "${1:-$project_dir/build/solver}")"
if [[ -e "$output_dir" ]]; then
    printf '%s\n' 'Choose a new output directory; existing builds are preserved.' >&2
    exit 2
fi
export CXX="$project_dir/tools/cxx"
export PYTHONDONTWRITEBYTECODE=1
python3 -B "$project_dir/tools/build.py" \
    --output "$output_dir" --jobs "${2:-4}" \
    --z3-include "$project_dir/sdk/z3/include" \
    --z3-library "$project_dir/solver/lib/libz3.so.5.1" \
    --soplex-include "$project_dir/sdk/soplex/include" \
    --soplex-include "$project_dir/sdk/boost/include" \
    --soplex-library "$project_dir/sdk/soplex/lib/libsoplex.a"
mkdir -p -- "$output_dir/lib"
cp -p -- "$project_dir"/solver/lib/* "$output_dir/lib/"
printf 'Run this build with: MICA_BINARY="%s/mica-omt" ./run.sh INPUT.smt2\n' "$output_dir"
