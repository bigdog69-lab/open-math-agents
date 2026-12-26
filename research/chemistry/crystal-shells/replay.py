"""Reproduce all finite checks for stability of 12-site neighbourhoods."""

import argparse
import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

from shells import require

here = Path(__file__).resolve().parent


def run(*args):
    subprocess.run(list(map(str, args)), cwd=work, check=True)


def verify(file, digest):
    got = sha256((work / file).read_bytes()).hexdigest()
    require(got == digest)
    print("SHA-256", file, got, flush=True)


def replay():
    work.mkdir(parents=True, exist_ok=False)
    flags = ["-std=c++20", "-O3", "-fwrapv"]
    if args.native:
        flags += ["-march=native", "-mprefer-vector-width=512"]
    if args.sanitize:
        flags = ["-std=c++20", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    run(os.environ.get("CXX", "g++"), *flags, here / "caps.cpp", "-o", work / "caps")
    run(sys.executable, here / "grid.py", "grid.txt")
    verify("grid.txt", "b79f0d2f3085b95c6983611073e523ecefdc2bca4ab79e31ab7c9e9788bafcdb")
    run(work / "caps", "grid.txt", "12.txt", "11.txt")
    require((work / "12.txt").read_bytes() == b"")
    verify("11.txt", "ec598c1186c7f9141f74867d9a0618b2b3bc38e347f9e834f17abd63cb41b981")
    run(sys.executable, here / "gap.py", "grid.txt", "11.txt")
    run(sys.executable, here / "shells.py")
    run(sys.executable, here / "metric.py")
    print("All cap, marked-point, graph and position checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("shell-checks"))
    compiler = parser.add_mutually_exclusive_group()
    compiler.add_argument("--native", action="store_true")
    compiler.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    work = args.work.resolve()
    replay()
