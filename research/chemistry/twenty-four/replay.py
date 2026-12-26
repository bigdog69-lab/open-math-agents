"""Reproduce all finite checks for the sharp shell profile."""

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
    run(work / "caps", "grid.txt")
    verify("7.txt", "f184e2de0a483e6da58a0fb0bcb910cad1189e2ad5852a68020bafd0520261be")
    verify("8.txt", "31c05f23bae5552db9365c67a3acc7ac7775bc45f5235b5ac96beefde6958573")
    verify("9.txt", "15c168a9d1acc2671c1cb95d536384c3eabae700bf3ff43e6d94824f28656219")
    require((work / "12.txt").read_bytes() == b"")
    verify("10.txt", "e8897a2a29e4b9272be3313af4e89048cb60816afdc32a3f3e7582e282b81544")
    verify("11.txt", "547f97e9120c2133fcfe5790f3559a75742475f974cd6d19f016f180994e3d24")
    run(sys.executable, here / "checks.py")
    run(sys.executable, here / "count.py")
    run(sys.executable, here / "shells.py")
    run(sys.executable, here / "pentagon.py")
    run(sys.executable, here / "examples.py")
    run(sys.executable, here / "metric.py")
    print("All sharp shell and position checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("bond-checks"))
    compiler = parser.add_mutually_exclusive_group()
    compiler.add_argument("--native", action="store_true")
    compiler.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    work = args.work.resolve()
    replay()
