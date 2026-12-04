#!/usr/bin/env python3
"""Build the SLS frontend against an existing Z3 library, without rebuilding Z3."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import shlex
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def optional_git(*arguments):
    if shutil.which('git') is None:
        return None
    result = subprocess.run(['git', '-C', str(ROOT), *arguments],
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return result.stdout if result.returncode == 0 else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--z3-include', type=Path, default=ROOT / 'sdk/z3/include')
    parser.add_argument('--z3-library', type=Path, default=ROOT / 'solver/lib/libz3.so.5.1')
    parser.add_argument('--soplex-include', type=Path, action='append', default=[],
                        help='optional public SoPlex/extra dependency include directory; repeat as needed')
    parser.add_argument('--soplex-library', type=Path,
                        help='optional public SoPlex library, paired with --soplex-include')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if bool(args.soplex_include) != bool(args.soplex_library):
        parser.error('--soplex-library and --soplex-include must be supplied together')
    soplex_includes = [p.resolve(strict=True) for p in args.soplex_include]
    soplex_library = args.soplex_library.resolve(strict=True) if args.soplex_library else None
    if soplex_library and not any((p / 'soplex.h').is_file() for p in soplex_includes):
        parser.error('--soplex-include must include the public soplex.h directory')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    api = args.z3_include.resolve(strict=True)
    library = args.z3_library.resolve(strict=True)
    lib = library.parent
    library_digest = sha(library)
    sdk_headers = sorted(api.glob('z3*.h')) + [api / 'c++/z3++.h']
    sdk_digests = {str(p): sha(p) for p in sdk_headers}
    main_cpp = out / 'main.cpp'
    main_cpp.write_text('#include "nia_frontend.h"\n'
                        'int main(int argc,char** argv){'
                        'if(nia::embedded::requested(argc,argv))'
                        'return nia::embedded::run_frontend(argc,argv);'
                        'return nia::embedded::run_plain_query_cli(argc,argv);}\n')
    sls = ROOT
    sources = sorted((sls / 'src').glob('*.cpp')) + sorted((sls / 'frontend').glob('*.cpp')) + [main_cpp]
    headers = sorted((sls / 'src').glob('*.h')) + sorted((sls / 'frontend').glob('*.h'))
    initial_sources = {str(p): sha(p) for p in sources + headers}
    # Compile immutable copies, so an independent next iteration can edit the
    # workspace while this candidate is tested without losing its provenance.
    snapshot = out / 'source_snapshot'
    frozen = {}
    for path in sources + headers:
        relative = path.relative_to(sls) if path != main_cpp else Path('main.cpp')
        target = snapshot / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
        if sha(target) != initial_sources[str(path)] or sha(path) != initial_sources[str(path)]:
            raise RuntimeError('source changed while freezing: ' + str(path))
        frozen[str(path)] = target
    recipe = Path(__file__).resolve()
    shutil.copy2(recipe, snapshot / 'build.py')
    compiler = [os.environ.get('CXX', 'g++'), '-std=gnu++17', '-O3', '-g0', '-w', '-DNIA_LS_EMBEDDED',
                '-ffile-prefix-map=' + str(ROOT) + '=.',
                '-I' + str(api), '-I' + str(api / 'c++'),
                '-I' + str(snapshot / 'src'), '-I' + str(snapshot / 'frontend')]
    optional_backend = dict(enabled=bool(soplex_library))
    dependency_digests = {}
    if soplex_library:
        compiler += ['-DNIA_LS_USE_SOPLEX', *['-I' + str(p) for p in soplex_includes]]
        # The native LP is the only translation unit that includes SoPlex.
        # Record its complete external header closure before compiling, then
        # check the same files and library again before accepting the build.
        dependency_source = frozen[str(sls / 'src/nia_omt_exact_coefficient.cpp')]
        dependency_command = [*compiler, '-MM', str(dependency_source)]
        scan = subprocess.run(dependency_command, text=True, capture_output=True, check=True)
        (out / 'coefficient-dependencies.make').write_text(scan.stdout)
        for name in shlex.split(scan.stdout.split(':', 1)[1].replace('\\\n', ' ')):
            path = Path(name).resolve(strict=True)
            if not path.is_relative_to(snapshot):
                dependency_digests[str(path)] = sha(path)
        dependency_digests[str(soplex_library)] = sha(soplex_library)
        optional_backend.update(library=str(soplex_library), library_sha256=sha(soplex_library),
                                include_dirs=list(map(str, soplex_includes)),
                                dependency_command=dependency_command,
                                dependency_sha256=dependency_digests,
                                timer='CPU; caller supplies hard wallclock supervision')

    def compile_one(source):
        target = out / (source.stem + '.o')
        result = subprocess.run([*compiler, '-c', str(frozen[str(source)]), '-o', str(target)],
                                capture_output=True, text=True)
        (out / (source.stem + '.log')).write_text(result.stdout + result.stderr)
        if result.returncode:
            raise RuntimeError(str(source) + '\n' + result.stderr)
        return target

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        objects = list(pool.map(compile_one, sources))
    if initial_sources != {original: sha(path) for original, path in frozen.items()}:
        raise RuntimeError('immutable source snapshot changed during compilation')
    if library_digest != sha(library) or sdk_digests != {str(p): sha(p) for p in sdk_headers}:
        raise RuntimeError('Z3 SDK changed during compilation')
    if dependency_digests != {name: sha(Path(name)) for name in dependency_digests}:
        raise RuntimeError('optional coefficient dependency changed during compilation')
    subprocess.run([compiler[0], '-o', str(out / 'mica-omt'), *map(str, objects),
                    '-L' + str(lib), '-Wl,-rpath,$ORIGIN/lib:' + str(lib),
                    str(library), *([str(soplex_library)] if soplex_library else []), '-lgmpxx', '-lgmp'], check=True)
    if dependency_digests != {name: sha(Path(name)) for name in dependency_digests}:
        raise RuntimeError('optional coefficient dependency changed during linking')
    git_head = optional_git('rev-parse', 'HEAD')
    git_diff = optional_git('diff', '--binary')
    receipt = dict(binary=str(out / 'mica-omt'), binary_sha256=sha(out / 'mica-omt'),
                   library=str(library), library_sha256=library_digest,
                   compiler=compiler,
                   compiler_version=subprocess.check_output([compiler[0], '--version'], text=True).splitlines()[0],
                   source_sha256=initial_sources,
                   source_snapshot_files={name: str(path) for name, path in frozen.items()},
                   z3_headers_sha256=sdk_digests,
                   optional_coefficient_backend=optional_backend,
                   recipe_sha256=sha(snapshot / 'build.py'),
                   git_commit=git_head.decode().strip() if git_head is not None else None,
                   git_diff_sha256=hashlib.sha256(git_diff).hexdigest() if git_diff is not None else None,
                   proof_path='public default solver; no additional Z3 core changes',
                   library_may_include_existing_project_patches=True)
    (out / 'build.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(dict(binary=receipt['binary'], binary_sha256=receipt['binary_sha256'], objects=len(objects))))


if __name__ == '__main__':
    main()
