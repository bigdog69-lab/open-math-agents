"""Independent checks of the Python companion. Run with assertions enabled."""
from itertools import combinations
from math import isqrt
from layers import solve, packing, embedded, parameters


def finite_check(limit):
    """Optimize directly over f and g. No quadratic vertex shortcut.

    For every q, the balanced construction loses at most ceil(m/2) cross
    contacts compared with the degree cap. Budgets with f+g greater than
    twice m cannot improve on it, even if they hit that cap exactly.
    """
    pairs = second = 0
    for p in range(1, limit+1):
        m = isqrt(12*p-4)+1
        candidates = [(k, f, k-f) for k in range(1, 2*m+1)
                      for f in range(k+1) if 12*p+3*(k-2*f-1)**2 <= k*k+3]
        for q in sorted({0, 3*p, *range(max(0, p-m-1), p+m+2)}):
            t = max(3*p-k+min(3*p, 3*q, 2*q+p-f, q+2*p-g)
                    for k, f, g in candidates)
            cert = solve(p, q)
            assert cert.score == t and parameters(p, q, t+1) is None
            if cert.test_line_count > cert.m:
                second += 1
            pairs += 1
    print(f"Direct optimization through p = {limit}: {pairs} pairs, {second} use test two")


def metric_check(p, q):
    """Compute every squared distance. Use no lattice-shift contact tables."""
    c = solve(p, q)
    lower, upper = packing(c)
    xyz = list(embedded(lower, upper))
    assert len(xyz) == p+q and len(set(xyz)) == p+q
    inside = cross = 0
    for (x, y, z), (u, v, w) in combinations(xyz, 2):
        dist = (x-u)**2 + 3*(y-v)**2 + 24*(z-w)**2
        assert dist >= 36
        if dist == 36:
            inside += (z == w == 0)
            cross += (z != w)
    assert inside+cross == c.score
    return inside, cross


def main():
    if not __debug__:
        raise SystemExit("Do not run with -O")
    finite_check(200)
    pairs = [(p, q) for p in range(1, 41) for q in range(2*p+4)]
    pairs.extend([(102, 106), (102, 94), (114, 125), (127, 114),
                  (200, 200), (200, 0), (200, 600)])
    for p, q in pairs:
        metric_check(p, q)
    print(f"Independent all-pairs distance checks: {len(pairs)} packings")
    for p, q in [(1, 0), (3, 1), (10, 6), (38, 38), (102, 106), (102, 94)]:
        a, b = metric_check(p, q)
        c = solve(p, q)
        print(f"p={p}, q={q}, m={c.m}, k={c.test_line_count}, f={c.f}, g={c.g}, "
              f"internal={a}, cross={b}, charged={c.score}")
    for i in [6, 24, 80, 200]:
        p = 10**i
        m = isqrt(12*p-4)+1
        assert solve(p, p).score == 6*p-m-(m+1)//2
        assert solve(p, 2*p).score == 6*p-m
        assert solve(p, 0).score == 3*p-m
    print("Large integer checks passed, including p = 10^200")


if __name__ == "__main__":
    main()

