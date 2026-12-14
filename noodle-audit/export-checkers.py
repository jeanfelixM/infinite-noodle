#!/usr/bin/env python3
"""Replay an already exported proof, using the programs bundled with Lean 4.36.0."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path, help="directory containing the Lean 4.36.0 binaries")
    parser.add_argument("solution", type=Path, help="the Lean 4 solution in NDJSON export format 3.1.0")
    parser.add_argument("--try-cross-version", action="store_true",
                        help="also try Lean4Lean 4.36 on 4.33 input (expected to fail on Nat.mod)")
    options = parser.parse_args()
    folder = options.bin.resolve(strict=True)
    source = options.solution.resolve(strict=True)
    version = subprocess.check_output([folder / 'lean', '--version'], text=True).strip()
    print(version)
    if "version 4.36.0," not in version:
        sys.exit("Expected the checker suite shipped with Lean 4.36.0")
    proof_hash = hashlib.sha256()
    with source.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            proof_hash.update(chunk)
    print("Export", source.name, proof_hash.hexdigest(), "SHA-256", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / 'nanoda.json'
        config.write_text(json.dumps({
            'use_stdin': False, 'export_file_path': str(source),
            'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
            'unpermitted_axiom_hard_error': True, 'num_threads': 3,
            'nat_extension': True, 'string_extension': True,
        }))
        programs = [
            ['nanoda_bin', str(config)],
            ['con-ron', '--verified', '--jobs=3', str(source)],
            ['con-leche', '--verified', '--jobs=3', str(source)],
            ['leanchecker', '--from-export', str(source)],
            ['leanchecker-paranoid', '--from-export', str(source)],
        ]
        if options.try_cross_version:
            programs.append(['lean4lean', '--import', str(source)])
        failed = []
        for program, *args in programs:
            start = time.monotonic()
            print(datetime.now(timezone.utc).isoformat(),
                  shlex.join([program] + args).replace(str(source), source.name)
                  .replace(str(config), 'nanoda.json'), flush=True)
            result = subprocess.run([folder / program] + args, cwd=tmp)
            print(program, "exit", result.returncode, "time %.2f s" % (time.monotonic()-start), flush=True)
            if result.returncode != 0:
                failed.append(program)
        if failed:
            sys.exit("Check the failures from " + ", ".join(failed))
    print("All selected bundled checkers returned 0.")

if __name__ == "__main__":
    main()
