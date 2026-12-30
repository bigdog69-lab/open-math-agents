"""Check dimension coverage and the order of the four 28-particle cuts.

The four uniform files must also pass uniform/twentyeight.py. This script
runs the fixed-dimension tests with sector28.py and checks all dependencies.
It takes cuts at 26 particles and below, and cuts of order 1,3,5, as input.
"""
import gzip
import json
from decimal import Decimal
from pathlib import Path
from sector28 import replay

if not __debug__:
    raise RuntimeError("Run without -O")

root = Path(__file__).resolve().parent


def split(a, b):
    assert a >= 1 and b >= 1 and a % 2 == b % 2 == 1
    return tuple(sorted((a, b)))


def dependencies(p, q, used):
    if p > q:
        assert not used
        return []
    l = q - p + 1
    assert set(used) <= {"Z", "V", "U"}
    return ([split(2*p-1, l)] if "V" in used else []) + ([split(p, l)] if "Z" in used else [])


def check():
    known = {(p, n-p) for n in range(2, 27, 2) for p in range(1, n//2 + 1, 2)}
    known.update([(1, 27), (3, 25), (5, 23)])
    for p in [13, 21, 11, 19]:
        q = 28-p
        file = root / "uniform" / f"{p}-{q}.json.gz"
        with gzip.open(file, "rt") as inp:
            data = json.load(inp, parse_int=lambda s: int(Decimal(s)))
        assert (data["p"], data["q"], data["minimum"]) == (p, q, 36)
        skip = data.get("skip", 0)
        assert skip == (2 if p > q else 0)
        need = dependencies(p, q, "VZU" if p < q else "")
        assert set(need) <= known
        print(file.name, "from dimension", 36+2*skip, "uses", need, flush=True)
        del data
        a, b = split(p, q)
        for d in range(36, 36+2*skip, 2):
            path = root / "sector" / f"{a}-{b}-{d}.json.gz"
            pair, used = replay(path)
            assert pair == (a, b) and used == ["V", "Z"]
            need = dependencies(a, b, used)
            assert set(need) <= known
            print(path.name, "uses", need, flush=True)
        known.add((a, b))
    assert {split(p, 28-p) for p in range(1, 28, 2)} <= known
    print("PASS four finite certificates and all comparison dependencies")


if __name__ == "__main__":
    check()
