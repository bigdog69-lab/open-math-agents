"""Exact small-state checks. These tests are illustrative and are not
premises of either proof. Amplitudes are pairs of integers, normalized
only after taking contractions. Orbital subsets are bit masks.
"""
from math import comb as C
from fractions import Fraction as Q
from random import Random

ZERO = 0, 0


def test(flag):
    if not flag:
        raise ArithmeticError("test failed")


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mult(x, y):
    return x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def conj(x):
    return x[0], -x[1]


def square(x):
    return x[0]**2+x[1]**2


def act(state, word, create):
    answer = {}
    for mask, value in state.items():
        if any(bool(mask & a) == create for a in word):
            continue
        sign = 1
        for a in word:
            if (mask & (a-1)).bit_count() % 2:
                sign *= -1
            mask ^= a
        answer[mask] = (sign*value[0], sign*value[1])
    return answer


def inner(a, b):
    s = ZERO
    for mask in a.keys() & b.keys():
        s = add(s, mult(conj(a[mask]), b[mask]))
    return s


def experiment(state, d, n):
    norm = inner(state, state)[0]
    test(norm > 0)
    particle, moment, gram_sizes = [], [], []
    for r in range(n+1):
        masks = [m for m in range(1 << d) if m.bit_count() == r]
        words = [[1 << j for j in range(d) if m >> j & 1] for m in masks]
        a = [act(state, w, False) for w in words]
        b = [act(state, w[::-1], True) for w in words]
        v = ZERO
        p = q = 0
        for i, x in enumerate(masks):
            for j, y in enumerate(masks):
                e, h = inner(a[i], a[j]), inner(b[i], b[j])
                c = mult(e, h)
                if r % 2 and not (x & y):
                    test(c == (-square(e), 0))
                p += square(e)
                q += square(h)
                v = add(v, c)
        test(v[1] == 0 and v[0] >= 0)
        particle.append(Q(p, norm**2))
        moment.append(Q(v[0], norm**2))
        gram_sizes.append((p, q))
    test(particle == particle[::-1])
    L = []
    for r, p in enumerate(particle):
        expected = sum((-1)**j*C(n-j, r-j)*particle[j] for j in range(r+1))
        test(moment[r] == expected)
        test(gram_sizes[r][0]*gram_sizes[r][1] >= (moment[r]*norm**2)**2)
        # Infer the primitive masses by triangular inversion.
        low = sum(L[j]*Q(C(n-j, r-j)**2, C(d-2*j, r-j)) for j in range(len(L)))
        if r <= d-n:
            L.append(p-low)
            test(L[-1] >= 0)
        else:
            test(p == low)
    for j in range(len(L)):
        w = [Q(C(n-j, r-j)**2, C(d-2*j, r-j)*C(n, r)) for r in range(j, n+1)]
        for r in range(max(1, j), n):
            a = r*(n+1-r)
            t = j*(d+1-j)
            prev = 0 if r == j else w[r-j-1]
            test(a*prev == (a+(d-n)*r-t)*w[r-j])
    # Invert the two-copy transfer moments, from the last down.
    mass = [Q(0)]*(n+1)
    for r in range(n, -1, -1):
        v = sum(mass[i]*C(i, r)*C(i+r, r) for i in range(r+1, n+1))
        mass[r] = (moment[r]-v)/C(2*r, r)
        test(mass[r] >= 0 and (not r % 2 or not mass[r]))
    test(sum(mass) == 1)


if __name__ == "__main__":
    rng = Random(270102)
    count = 0
    for d in range(2, 10):
        for n in range(1, min(d, 5)+1):
            pool = [m for m in range(1 << d) if m.bit_count() == n]
            states = [{pool[0]: (1, 0)},
                      {m: (rng.randint(-3, 3), rng.randint(-3, 3)) for m in pool}]
            if not any(map(square, states[1].values())):
                states[1][pool[0]] = (1, -1)
            for state in states:
                experiment(state, d, n)
                count += 1
    print(count, "states checked with integer real and imaginary parts")
    print("PASS")
