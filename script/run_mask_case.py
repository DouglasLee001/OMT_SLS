#!/usr/bin/env python3
"""Run one SMT2 or native instance with a paired trajectory experiment profile."""
import argparse
from contextlib import nullcontext
import hashlib
from pathlib import Path
import subprocess
import tempfile


SOLVER = Path(__file__).resolve().parents[1] / "z3-nia/build/z3-omt-mask"
BUILD_SHA256 = "6140f74922c46dda73d60737a2b40e306982f005b83afaa796412e4c250be025"
COMMON = (
    "--seed=0", "--goal-initialization", "--smt-exchange=backend",
    "--optimality-bv-seconds=120", "--guarded-product", "--residue-bound-proof",
    "--optimality-proof-budget=120", "--source-projection-proof",
    "--optimality-stall=10", "--optimality-timeout=30",
    "--optimality-search-window=0.0", "--initial-z3-after=300.0",
    "--initial-z3-timeout=120.0", "--large-target=1000000", "--prove-optimal",
    "--optimality-resume", "--optimality-burst", "--optimality-cutset",
    "--optimality-balanced",
)
TRAJECTORY = (
    "--trajectory-ray", "--trajectory-only-ray",
    "--unbounded-threshold=1000000", "--prove-unbounded",
)
SEARCH = ("--step-domain-search", "--affine-face-search", "--adaptive-goal-score")
MASK = ("--mask-trajectory-ray",)
PROFILES = {
    "mask": TRAJECTORY + SEARCH + MASK,
    "mask-no-sls": TRAJECTORY + SEARCH + MASK + ("--no-objective-sls",),
    "no-ray": SEARCH,
    "mask-ordinary": TRAJECTORY + ("--strict-bound-sls",) + MASK,
    "mask-smt": TRAJECTORY + ("--smt-improvement",) + MASK,
}


def options(name):
    return [*COMMON, *PROFILES[name]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--profile", choices=PROFILES, default="mask")
    parser.add_argument("--timeout", type=int, default=1200, help="seconds after conversion")
    parser.add_argument("--out", type=Path, help="new directory for the model and proof queries")
    parser.add_argument("--solver", type=Path, help="explicit alternative build for local testing")
    args = parser.parse_args()
    src = args.input.resolve()
    if not src.is_file() or src.suffix.lower() not in (".nia", ".smt2"):
        parser.error("expected a .nia or .smt2 file")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    solver = (args.solver or SOLVER).resolve()
    if not solver.is_file():
        parser.error("build z3-nia first and specify --solver z3-nia/build/z3")
    if args.solver is None:
        with solver.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != BUILD_SHA256:
                parser.error("the experimental binary has changed since the paired run")
    if args.out:
        if args.out.exists():
            parser.error("--out must name a new directory")
        args.out.mkdir(parents=True)
        workspace = nullcontext(args.out.resolve())
    else:
        workspace = tempfile.TemporaryDirectory(prefix="omt-mask-")
    with workspace as tmp:
        folder = Path(tmp)
        native = src
        if src.suffix.lower() == ".smt2":
            native = folder / "input.nia"
            with (folder / "import.json").open("w") as log:
                convert = subprocess.run(
                    [solver, "--nia-ls", src, "--import-only", f"--export-native={native}"],
                    cwd=folder, stdout=log,
                )
            if convert.returncode or not native.is_file():
                parser.error("SMT2 conversion failed\n" + (folder / "import.json").read_text()[-1200:])
        cmd = [solver, "--nia-ls", "--native-input", native, "--optimize",
               f"--timeout={args.timeout}", f"--model-output={folder / 'model.tsv'}",
               f"--optimality-query-output={folder / 'strict.smt2'}", *options(args.profile)]
        return subprocess.run(cmd, cwd=folder).returncode


if __name__ == "__main__":
    raise SystemExit(main())
