#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"

bash "$project_dir/z3-nia/build.sh"
exec bash "$project_dir/script/run_tactic_chain.sh" \
    --nodes node3,node4,node5 --jobs 180 --timeout 1200 "$@"
