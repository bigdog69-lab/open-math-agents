"""Audit the integer data directly from the ten submitted-format Lean files.

Requires Python 3.10+. Run python3 check.py PATH_TO_PROOFS. The default is
proofs/ beside this script. The auditor handles the discrete certificates. Lean separately proves
the connection to Euclidean geometry.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run the auditor without -O so that all assertions execute")
N = 11
S = 1024
T = 1 << 17
U = 1 << 48
STEM = "touching-close-packed-atoms-share-four-neighbours.R1.H4.R1."
AREA = 4096**N


@lru_cache(None)
def lower_cos(k):
    """Floor lower bound on cosine in units of 2^-48."""
    a = max(0, U - 1 - 986961 * k * k // 6400000)
    for _ in range(10):
        a = max(0, 2*a-U)**2 // U
    return 2 * max(0, a-(1 << 33)) - U


def field(text, part):
    s = text.split("def " + part + " :", 1)[1].split("⟨", 1)[1].split("⟩", 1)[0]
    return tuple(int(x.strip(), 0) for x in s.split(","))


def bits(w, pos, width):
    return (w >> (width * pos)) & ((1 << width) - 1)


@lru_cache(None)
def validate(data, positive):
    m, a, b, children, table, *extra = data
    assert 1 <= m <= 256
    assert all(x >= 0 for x in data)
    lo = [bits(a, i, 12) for i in range(m)]
    hi = [bits(b, i, 12) for i in range(m)]
    assert lo[0] == 0 and hi[0] == (1775 if positive else 1774)
    kids = [(bits(children, 2*i, 8), bits(children, 2*i+1, 8)) for i in range(m)]
    for i, (j,k) in enumerate(kids):
        assert j < m and k < m
        assert lo[i] < hi[i] <= hi[0] and lo[j] <= lo[i] and hi[k] >= hi[i]
        if hi[j] < lo[k]:
            assert not positive and hi[j] >= 1025 and lo[k] <= 1773
    if positive:
        cols, rows, colmap, clearances = extra
    gaps = [[0]*m for _ in range(m)]
    clear = [[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            v, u = sorted((i,j))
            addr = u*(u+1)//2 + v if positive else m*i+j
            g = gaps[i][j] = bits(table, addr, 17)
            if g:
                for l in [min(lo[i],1773), min(hi[i],1774)]:
                    for r in [min(lo[j],1773), min(hi[j],1774)]:
                        # No corner satisfies the pair separation test at gap g-1.
                        num = 3*S*S*(l*l+r*r) - S**4 - l*l*r*r
                        assert U*num < 8*S*S*l*r*lower_cos(g-1)
            if positive:
                addr = bits(rows, i, 8)*cols + bits(colmap, j, 8)
                h = clear[i][j] = bits(clearances, addr, 15)
                if h:
                    z = max(S,lo[j]) if hi[j] <= 1774 else S
                    assert min(lo[i],1773)*z*lower_cos(h-1) > U*S*S
    assert gaps == [list(r) for r in zip(*gaps)]
    return lo, hi, kids, gaps, clear


def digits(seq, r):
    c = 0
    for y in seq:
        c = c*r+y
    return c


def inspect(text, positive):
    cfg = list(field(text, "cfg"))
    if positive:
        a, b, shift, c, d = cfg + [0]*(5-len(cfg))
    else:
        assert cfg == [1774,3,1025,0,256]
    lo, hi, children, gap, clear = validate(field(text, "sphereTable"), positive)
    counts = Counter()

    def rank(v):
        if not positive:
            return digits([int(x >= 1025) for x in v],4)
        h = digits([int(x >= 1774) for x in v],4)
        return AREA*h + digits(v,4096)

    def bucket(v):
        h = digits([int(x >= 1774) for x in v],4)
        y = v[shift:] + v[:shift]
        return 4**N*h + digits([(x >= 380)+(x >= 900)+(x >= 1774) for x in y],4)

    illustrated = False

    def tick(datum, w, height):
        nonlocal illustrated
        assert height > 0 and datum
        if not (datum & 1):
            mask = (datum >> 1) & 2047
            cycle = [w[i] for i in range(N) if mask & (1<<i)]
            assert len(cycle) >= 2
            assert sum(gap[x][y] for x,y in zip(cycle, cycle[1:]+cycle[:1])) > T
            counts['cycles'] += 1
            return datum >> 12
        k = (datum >> 1) & 15
        datum >>= 5
        if k < N:
            counts['splits'] += 1
            parent = w[k]
            for v in children[parent]:
                w[k] = v
                datum = tick(datum, w, height-1)
            w[k] = parent
            return datum
        if k == 11:
            assert positive
            j, n = datum & 15, 4 + ((datum >> 4) & 3)
            assert j < N
            datum >>= 6
            slots = set(range(N))
            example = (len(cfg)==2 and name=="36" and j==3 and n==4 and
                       [lo[x] for x in w] == [168,756,630,1540,168,756,380,1774,0,1774,1774])
            if example and not illustrated:
                print("Worked example, half-open radial labels",[(lo[z],hi[z]) for z in w])
            for _ in range(n):
                start, m = datum & 15, (datum >> 4) & 1023
                datum >>= 14
                assert start < N and m
                walk = [start] + [(start+r+1) % N for r in range(10) if m >> r & 1]
                length = sum(gap[w[x]][w[y]] for x,y in zip(walk,walk[1:]))
                end = walk[-1]
                assert length + clear[w[start]][w[j]] + clear[w[end]][w[j]] > T
                slots &= {(start+t) % N for t in range((end-start) % N)}
                if example and not illustrated:
                    print("  ",walk,length,clear[w[start]][w[j]],clear[w[end]][w[j]],sorted(slots))
            illustrated |= example
            assert not slots
            counts['paths'] += n
            counts['marker'] += 1
            return datum
        L = [lo[z] for z in w]
        H = [hi[z]-1 for z in w]
        counts['rank/count'] += 1
        if k == 15:
            p = datum & 15
            assert p < N
            temp = H[p:]+H[:p]
            if datum & 16:
                temp = temp[::-1]
            assert rank(temp) < rank(L)
            return datum >> 5
        if not positive:
            assert (k == 12 and sum(y >= 1162 for y in L) > 3) or (
                k == 13 and sum(y >= 1162 for y in H) < 3)
        elif k == 12:
            if datum & 1:
                assert sum(y >= 1774 for y in L) > 3
            else:
                assert sum(y >= 1774 for y in H) < 3
            datum >>= 1
        elif k == 13:
            assert (b and rank(L) >= b) or (d and bucket(L) >= d)
        else:
            assert k == 14 and (rank(H) < a or bucket(H) < c)
        return datum

    roots = {}
    expr = r"have p(\d+) : safe 11 sphereTable cfg (0x[0-9a-f]+) :=\s+([^\n]+)"
    for serial, (name, box, rule) in enumerate(re.findall(expr,text)):
        assert int(name) == serial
        w = list(int(box,16).to_bytes(N, 'little'))
        if rule.startswith("checked"):
            m = re.fullmatch(r"checked \(by decide\) validData (\d+) (0x[0-9a-f]+) \(by decide \+kernel\)",rule)
            assert m
            assert tick(int(m[2],16), w, int(m[1])) == 1
        else:
            m = re.fullmatch(r"safe_split validData (\d+) \(by decide\) p(\d+) p(\d+)",rule)
            assert m
            i = int(m[1])
            assert i < N
            counts['splits'] += 1
            for j, v in enumerate(children[w[i]]):
                assert roots.pop(m[2+j]) == w[:i]+[v]+w[i+1:]
        roots[name] = w
    (root,) = re.findall(r"exact safe_all validData \(by decide \+kernel\) p(\d+)",text)
    assert roots == {root:[0]*N}
    assert counts['cycles'] + counts['marker'] + counts['rank/count'] == counts['splits'] + 1
    if len(cfg)==2:
        assert illustrated
    return cfg,counts


def main(folder):
    def read(key):
        p = folder/(STEM + key+'.lean')
        cfg,c = inspect(p.read_text(),key != 'H1')
        print(key.ljust(19), ' '.join(f"{k}={c[k]}" for k in
              ('splits','cycles','marker','paths','rank/count')),flush=True)
        return cfg,c
    _, low = read("H1")
    limits = [0,1029*AREA,4113*AREA,4161*AREA,0]
    high = Counter()
    for i,n in enumerate((1,3,2,3),1):
        end,phase = 0,None
        for j in range(1,n+1):
            k = f"H2.R1.H{i}" + (f".R1.H{j}" if n>1 else "")
            cfg,counts = read(k)
            high.update(counts)
            assert cfg[:2] == limits[i-1:i+1]
            if n>1:
                assert len(cfg)==5 and end==cfg[3] and 0 <= cfg[2] < N
                if j>1:
                    assert end > 0 and phase==cfg[2]
                phase,end=cfg[2],cfg[4]
                assert (j==n and end==0) or (j<n and end>cfg[3])
            else:
                assert len(cfg)==2
        assert end==0
    print("Positive case",dict(high))
    print("Both cases",dict(high+low))
    print("All integer certificates passed.")

if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'proofs')
