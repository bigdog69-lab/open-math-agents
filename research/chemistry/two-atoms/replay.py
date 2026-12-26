"""Check the sphere exclusions. Python 3, standard library only, exact integers.

The input consists of choices of subdivision and positive cycles. No floating
point results, search matrices or SAT solver are trusted by this verifier.
"""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import hashlib
import sys

FULL = 16384
HALF = FULL//2
RADIAL = 1024
UNIT = 1 << 62


def require(test, why="invalid proof"):
    if not test:
        raise ValueError(why)


@lru_cache(None)
def cosine(k):
    """Enclose UNIT times the cosine of k/FULL of a turn."""
    if k == 0:
        return UNIT, UNIT
    if k == FULL//4:
        return 0, 0
    if k > FULL//4:
        a, b = cosine(HALF-k)
        return -b, -a
    a, b = cosine(k+k)
    u = (UNIT+a)*(UNIT//2)
    v = (UNIT+b)*(UNIT//2)
    return isqrt(u), isqrt(v-1)+1


@lru_cache(None)
def single(p, q):
    """Return a lower bound for the necessary azimuthal gap in ticks."""
    s2 = RADIAL**2
    # A stereographic direction has axial coordinate (s²-p²)/(s²+p²)
    # and transverse radius 2sp/(s²+p²). The scalar product is at most 1/2.
    num = (s2+p*p)*(s2+q*q)-2*(s2-p*p)*(s2-q*q)
    den = 2*(2*RADIAL*p)*(2*RADIAL*q)
    if num < -den:
        return FULL
    if num >= den:
        return 0
    low, high = 0, HALF+1
    while high-low > 1:
        m = (low+high)//2
        if den*cosine(m)[0] >= UNIT*num:
            low = m
        else:
            high = m
    return low


@lru_cache(None)
def gap(a, b):
    """The worst bound occurs at a corner, as proved in the note."""
    return min(single(p, q) for p in a for q in b)


def first(labels, n):
    """Keep every prefix which could start a least dihedral representative."""
    k = len(labels)
    if k == n:
        for row in (labels,labels[::-1]):
            for t in range(n):
                if row[t:]+row[:t] < labels:
                    return False
    else:
        for length in range(1,k):
            if labels[-length:] < labels[:length]:
                return False
        for length in range(2,k+1):
            if labels[length-1::-1] < labels[:length]:
                return False
    return True


def verify(case, data):
    if case == 1:
        n, allowed = 11, 3
        grid = (0,274,533,800,1162,1774)
        require(grid[-2]**2*7 >= 9*RADIAL**2)
        require(grid[-1]**2 >= 3*RADIAL**2)
    else:
        require(case == 2)
        n, allowed = 12, 12
        grid = (0,294,556,875,1359,2269)
        t = 3*grid[-1]-4*RADIAL
        require(t > 0 and t**2 >= 7*RADIAL**2)
    root = list(zip(grid,grid[1:]))
    proof = iter(data)
    complete = splits = closed = 0

    def cycle(box, command):
        nonlocal closed
        m = command-32
        require(2 <= m <= len(box), "bad cycle size")
        last = prev = next(proof)
        require(prev < len(box), "bad vertex")
        surplus = 0
        for r in range(m):
            cur = next(proof) if r+1 < m else last
            require(cur < len(box) and cur != prev, "bad edge")
            surplus += gap(box[prev],box[cur])
            if cur < prev:
                surplus -= FULL
            prev = cur
        require(surplus > 0, "cycle has no positive excess")
        closed += 1

    def refine(box):
        nonlocal splits
        tag = next(proof)
        if tag >= 32:
            cycle(box, tag)
            return
        i = tag % 16
        require(i < n, "bad split index")
        a, b = box[i]
        mid = (a+b)//2
        require(a < mid < b, "empty split")
        splits += 1
        pair = [(a,mid),(mid,b)]
        if tag >= 16:
            pair.reverse()
        for piece in pair:
            box[i] = piece
            refine(box)
        box[i] = a, b

    def coarse(labels, left):
        nonlocal complete
        for i in range(len(root)):
            quota = left - (i == len(root)-1)
            if quota < 0:
                continue
            word = labels+(i,)
            if not first(word,n):
                continue
            cmd = next(proof)
            if cmd != 255:
                cycle([root[j] for j in word],cmd)
            elif len(word) == n:
                complete += 1
                refine([root[j] for j in word])
            else:
                coarse(word,quota)

    try:
        coarse((), allowed)
    except StopIteration:
        raise ValueError("truncated proof") from None
    require(next(proof,None) is None, "unused proof data")
    return complete,splits,closed


def main():
    case = int(sys.argv[1])
    path = Path(sys.argv[2])
    data = path.read_bytes()
    print("Proof bytes",len(data),"SHA-256",hashlib.sha256(data).hexdigest(),flush=True)
    words,splits,leaves = verify(case,data)
    print("CHECKED case",case,"complete words",words,"splits",splits,"cycles",leaves)


if __name__ == "__main__":
    main()
