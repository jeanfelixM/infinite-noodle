#!/usr/bin/env python3
"""Build the stationary noodle project and verify its main statements."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-cache", action="store_true",
                        help="skip the Mathlib cache download")
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the entire imported environment with leanchecker")
    parser.add_argument("--packages", type=Path, help="Lake override for local dependency paths")
    args = parser.parse_args()
    packages = args.packages.resolve(strict=True) if args.packages else None
    os.chdir(ROOT)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(name, None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    lake = ["lake", "--no-ansi"]
    if packages:
        lake.append("--packages=" + str(packages))
        print("Using local dependencies from", packages, flush=True)

    def run(*cmd):
        print("+", *cmd, flush=True)
        subprocess.run(cmd, check=True)

    checks = Path("SOURCE_SHA256")
    if checks.exists():
        names = set()
        for line in checks.read_text(encoding="utf-8").splitlines():
            checksum, name = line.split("  ", 1)
            digest = hashlib.sha256(Path(name).read_bytes()).hexdigest()
            if digest != checksum:
                sys.exit("SHA-256 mismatch: " + name)
            names.add(name)
        current = {p.as_posix() for p in Path("Noodle").rglob("*.lean")}
        current.update(p.as_posix() for p in Path(".").glob("*.lean"))
        if current.difference(names):
            sys.exit("Unexpected Lean files: " + ", ".join(sorted(current.difference(names))))
        print(len(names), "local file digests match SOURCE_SHA256", flush=True)

    deps = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    print("Mathlib pin", next(d["rev"] for d in deps if d["name"] == "mathlib"), flush=True)
    run("lean", "--version")
    run("lake", "--version")
    if not args.skip_cache:
        modules = set()
        for src in Path("Noodle").glob("*.lean"):
            for line in src.read_text(encoding="utf-8").splitlines():
                if line.startswith("import Mathlib."):
                    modules.add(line.split()[1])
        if not modules:
            sys.exit("No Mathlib imports found")
        run(*lake, "exe", "cache", "get", "--repo=leanprover-community/mathlib4",
            *sorted(modules))

    run(*lake, "--no-cache", "--wfail", "build", "Noodle")
    run(*lake, "env", "lean", "-j2", "Verify.lean")
    run(*lake, "env", "lean", "-j2", "Replay.lean")
    if args.fresh:
        run(*lake, "env", "leanchecker", "--fresh", "--verbose", "Noodle")
    print("All requested project checks passed.", flush=True)

if __name__ == "__main__":
    main()
