"""Build a fresh checker, regenerate the cells and verify the bound."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
from tables import numbers, small, twins, axes, layers
from verify import verify

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

here = Path(__file__).resolve().parent


def run(mode):
    flags = ["-std=c++17", "-Wall", "-Wextra", "-fno-sanitize-recover=all"]
    flags += (
        ["-O2", "-fsanitize=undefined"]
        if mode == "sanitize"
        else ["-O3", "-fsanitize=signed-integer-overflow"]
    )
    if mode != "basic":
        flags += ["-DAUDIT", "-D_GLIBCXX_ASSERTIONS"]
    run_python = [sys.executable, "-B"]
    print("Running", mode, "checks", flush=True)
    for file, ref in (("tables.py", "groups.log"), ("example.py", "example.log")):
        data = subprocess.check_output([*run_python, here / file])
        assert data == (here / ref).read_bytes()
        print(file, "OK", flush=True)
    assert len(set(numbers)) == len(numbers) == 161
    assert len(axes) == 165 and set(axes) == set(numbers) | layers
    assert set(axes) | small | set(twins) == set(range(1, 231))
    print("Catalogue: 58 small, 7 mirror settings, 4 layer arguments, 161 subdivisions", flush=True)
    counts = {}
    ledger = []
    with tempfile.TemporaryDirectory(prefix="facets-") as wd:
        folder = Path(wd).resolve()
        binary = folder / "check"
        subprocess.run(
            [os.environ.get("CXX", "g++"), *flags, here / "check.cpp", "-o", binary], check=True
        )
        print("No. roots nodes depth triples quads axis meshes graphs cells", flush=True)
        for n in sorted(numbers):
            data = subprocess.check_output([*run_python, here / "cover.py", str(n)])
            line = subprocess.check_output([binary], input=data, cwd=folder)
            fields = list(map(int, line.split()))
            assert len(fields) == 10 and fields[0] == n and min(fields) >= 0
            assert line == (" ".join(map(str, fields)) + "\n").encode()
            print(*fields, flush=True)
            counts[n] = fields[-1]
            ledger.append(line)
        assert b"".join(ledger) == (here / "runs.txt").read_bytes()
        extra = []
        print("Fixed loci. No. roots nodes depth triples", flush=True)
        for n in sorted(axes):
            data = subprocess.check_output([*run_python, here / "fixed.py", str(n)])
            if not data:
                continue
            line = subprocess.check_output([binary, "fixed"], input=data, cwd=folder)
            fields = list(map(int, line.split()))
            assert len(fields) == 5 and fields[0] == n and min(fields) >= 0
            assert line == (" ".join(map(str, fields)) + "\n").encode()
            print(*fields, flush=True)
            extra.append(line)
        assert b"".join(extra) == (here / "fixed.txt").read_bytes()
        # Require a proof for every cell, even if the reference logs match.
        stats = verify(folder, counts)
        assert stats == (2779, 25981, 117255)
    print("PASS. All finite tests of the 38-facet bound. Example with 38 facets.", flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 2 or sys.argv[1:] not in ([], ["basic"], ["audit"], ["sanitize"]):
        sys.exit("Usage: python3 -B reproduce.py [basic|audit|sanitize]")
    run(sys.argv[1] if sys.argv[1:] else "audit")
