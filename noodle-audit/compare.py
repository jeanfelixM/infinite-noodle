#!/usr/bin/env python3
"""Compare the proof with a separate Mathlib-only statement and test the opposite statement."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
NAME = 'Noodle.stationary_noodle'


def run(cmd, cwd, env, *, capture=False, destination=None):
    cmd = [str(x) for x in cmd]
    print('+', shlex.join(cmd), flush=True)
    if destination:
        with destination.open('xb') as f:
            subprocess.run(cmd, check=True, cwd=cwd, env=env, stdout=f)
        sha = hashlib.sha256()
        with destination.open('rb') as f:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                sha.update(chunk)
        print(sha.hexdigest(), destination, flush=True)
    elif capture:
        return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()
    else:
        subprocess.run(cmd, check=True, cwd=cwd, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof', type=Path, default=HERE.parent / 'noodle-lean',
                        help='built proof project')
    parser.add_argument('--packages', type=Path, help='optional local Lake dependencies')
    parser.add_argument('--exporter', type=Path, required=True, help='lean4export 3.1.0 built on 4.33.1')
    parser.add_argument('--checker', type=Path, required=True, help='con-leche executable')
    parser.add_argument('--matched', type=Path, help='optional checkNoodle executable')
    parser.add_argument('--out', type=Path, required=True, help='a new directory for the exports')
    params = parser.parse_args()
    project = params.proof.resolve(strict=True)
    exporter = params.exporter.resolve(strict=True)
    checker = params.checker.resolve(strict=True)
    matched = params.matched.resolve(strict=True) if params.matched else None
    work = params.out.resolve()
    lake = ['lake', '--no-ansi']
    if params.packages:
        lake += ['--packages=' + str(params.packages.resolve(strict=True))]
    env = os.environ.copy()
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH'):
        env.pop(key, None)
    env.setdefault('LEAN_NUM_THREADS', '3')
    env['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.33.1'
    version = run(['lean', '--version'], project, env, capture=True)
    print(version, flush=True)
    if 'version 4.33.1,' not in version:
        sys.exit('Use Lean 4.33.1')
    # Obtain absolute paths from the built proof, separating the local project.
    prefix = Path(run(['lean', '--print-prefix'], project, env, capture=True))
    lean = prefix / 'bin' / 'lean'
    raw_path = run([*lake, 'env', 'printenv', 'LEAN_PATH'], project, env, capture=True)
    lib = (project / '.lake/build/lib/lean').resolve()
    dirs = [(project / p).resolve() for p in raw_path.split(os.pathsep) if p]
    deps = [d for d in dirs if d != lib]
    if lib not in dirs or not (lib / 'Noodle.olean').is_file():
        sys.exit('Build the Noodle project first')
    if any((d / 'Noodle.olean').exists() or (d / 'Noodle').exists() for d in deps):
        sys.exit('Another Noodle module is on the challenge search path')
    work.mkdir(parents=True, exist_ok=False)
    solution = work / 'solution.ndjson'
    run([*lake, 'env', exporter, 'Noodle', '--', NAME], project, env, destination=solution)
    original = (HERE / 'external-target.lean.in').read_text(encoding='utf-8')
    if original.count('Set.Finite') != 1:
        sys.exit('Unexpected challenge format')

    def make_challenge(name, source):
        cwd = work / name
        cwd.mkdir()
        (cwd / 'Challenge.lean').write_text(source, encoding='utf-8')
        isolated = env.copy()
        isolated['LEAN_PATH'] = os.pathsep.join(map(str, deps))
        print('Challenge LEAN_PATH', isolated['LEAN_PATH'], flush=True)
        run([lean, '-j2', '-o', 'Challenge.olean', 'Challenge.lean'], cwd, isolated)
        isolated['LEAN_PATH'] = str(cwd) + os.pathsep + isolated['LEAN_PATH']
        target = work / (name + '.ndjson')
        run([exporter, 'Challenge', '--', NAME], cwd, isolated, destination=target)
        return target

    challenge = make_challenge('challenge', original)
    flags = [str(checker), '--verified', '--jobs=3']
    run(flags + ['--compare', challenge, solution], work, env)
    wrong = make_challenge('wrong', original.replace('Set.Finite', 'Set.Infinite'))
    cmd = flags + ['--compare', str(wrong), str(solution)]
    print('+', shlex.join(cmd), '(expect type mismatch)', flush=True)
    result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, flush=True)
    if (result.returncode != 1 or NAME not in result.stdout or
            'has another type' not in result.stdout):
        sys.exit('Negative control did not return the expected rejection')
    # In addition to the single exported root, ask for the wider set directly from oleans.
    roots = re.findall(r'``(Noodle\.[A-Za-z0-9_.]+)', (project/'Replay.lean').read_text(encoding='utf-8'))
    if len(set(roots)) != 26 or NAME not in roots:
        sys.exit('Unexpected list of replay roots')
    run(flags + ['--olean', '--search-path=' + os.pathsep.join(map(str, dirs))] +
        ['--constant=' + name for name in roots] + ['Noodle'], project, env)
    if matched:
        run([*lake, 'env', matched], project, env)
    print('All requested comparisons and the negative control passed.', flush=True)


if __name__ == '__main__':
    main()
