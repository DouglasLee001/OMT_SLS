#!/usr/bin/env bash
set -euo pipefail

paper_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$paper_dir"
mkdir -p build
export TEXINPUTS="$paper_dir/template//:${TEXINPUTS:-}"

if command -v xelatex >/dev/null 2>&1; then
    for pass in 1 2 3; do
        if ! xelatex -interaction=nonstopmode -halt-on-error -file-line-error \
            -output-directory=build main.tex >"build/compile-$pass.txt" 2>&1; then
            tail -n 70 "build/compile-$pass.txt" >&2
            exit 1
        fi
    done
else
    tectonic_command="${TECTONIC_BIN:-$paper_dir/build/tools/tectonic}"
    if command -v tectonic >/dev/null 2>&1 && [[ ! -x "$tectonic_command" ]]; then
        tectonic_command="$(command -v tectonic)"
    fi
    if [[ ! -x "$tectonic_command" ]]; then
        printf '%s\n' '需要 XeLaTeX 或 Tectonic。可用 TECTONIC_BIN 指定编译器。' >&2
        exit 1
    fi
    bundle="${TECTONIC_BUNDLE:-$paper_dir/build/tools/tlextras-2022.0r0.zip}"
    bundle_args=()
    if [[ -f "$bundle" ]]; then bundle_args=(--bundle "$bundle"); fi
    export XDG_CACHE_HOME="${XDG_CACHE_HOME:-$paper_dir/build/cache}"
    if ! "$tectonic_command" -X compile --outdir build --keep-logs \
        -Z "search-path=$paper_dir/template" \
        "${bundle_args[@]}" main.tex >build/compile-tectonic.txt 2>&1; then
        tail -n 70 build/compile-tectonic.txt >&2
        exit 1
    fi
fi

cp -- build/main.pdf main.pdf
printf 'PDF：%s/main.pdf\n' "$paper_dir"
