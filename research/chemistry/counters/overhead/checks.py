"""Exact finite checks for The cost of signaling completion.

Run with Python 3.10 or newer and assertions enabled. No dependencies.
These exercises probe individual steps and examples. They do not certify
the asymptotic theorem or resolve the constant-factor question.
"""
from collections import deque
from fractions import Fraction
from itertools import product, combinations
from math import factorial
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")


def scales():
    n = 0
    for d, s, w, m in product(range(1, 10), (1, 2, 17), (1, 3), (1, 29)):
        a = 8 * factorial(d) * (s + 1) * (w + 1) * (m + 1)
        p, t, last = s, 0, 0
        for j in range(d + 1):
            l = a ** (2 ** j)
            t += p
            assert p == s * factorial(j) * a ** (2 ** j - 1)
            assert t <= 2*p and 8*w*p <= l and l - w*p >= last
            assert m + w*t <= l
            if j:
                following = 8 * factorial(d) * (t + 1) * (w + 1) * (m + w*t + 1)
                assert following <= l ** 4
            p, last = (j+1)*l*p, l
            n += 1
    print(f"OK  thresholds and phase bounds in {n} cases")


def ge(a, b):
    return all(i >= j for i, j in zip(a, b, strict=True))


def add(a, b, c=1):
    return tuple(i + c*j for i, j in zip(a, b, strict=True))


def minimal(vectors):
    return {x for x in vectors if not any(y != x and ge(x, y) for y in vectors)}


def alternatives():
    """Two controls with a loop each and one edge in each direction.
    Enumerate all assignments of two effects per edge from {-1,0,1}.
    Use A as base vertex and one copy of every edge for V.
    """
    unit = list(product((-1, 0, 1), repeat=2))
    nonnegative = descent = 0
    s, h, w, e = 2, 2, 1, 4
    t = (2*w*s+1)**h
    d = factorial(h)*(w*s)**h
    ustar = 2*s*e + s*(t*d + h*d*(2*w*s*e + t*d*w*s))
    b = 1+t*w*s+w*(ustar+s)

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b, strict=True))

    def det(a, b):
        return a[0]*b[1]-a[1]*b[0]

    for aa, ab, bb, ba in product(unit, repeat=4):
        cross = add(ab, ba)
        cycles = (aa, bb, cross)
        v = add(add(aa, bb), cross)
        cols = cycles + ((-1, 0), (0, -1))
        # Try all independent pairs, allowing a zero coefficient. The two
        # slack columns ensure rank two. Scale solutions to integers.
        solution = None
        for i, j in combinations(range(len(cols)), 2):
            r, z = cols[i], cols[j]
            den = det(r, z)
            if den == 0:
                continue
            x, y = -det(v, z), -det(r, v)
            if x*den < 0 or y*den < 0:
                continue
            terms = [0]*len(cols)
            terms[i], terms[j] = abs(x), abs(y)
            solution = abs(den), terms
            break
        separator = next((y for y in product(range(d+1), repeat=2)
                          if dot(y, v) < 0 and all(dot(y, c) <= 0 for c in cycles)), None)
        assert (solution is None) != (separator is None)
        if solution is None:
            descent += 1
            # Any additional closed walk has nonpositive weighted change.
            for c in cycles:
                assert dot(separator, add(v, c)) <= -1
            continue
        nonnegative += 1
        copies, (i, j, k, sx, sy) = solution
        tour = [aa]*(copies+i) + [ab] + [bb]*(copies+j) + [ba] + [ab, ba]*(copies+k-1)
        assert len(tour) <= ustar
        start = (b, b)
        state = start
        for vector in tour:
            assert min(state) >= w
            state = add(state, vector)
        assert state == add(start, (sx, sy)) and ge(state, start)
    assert nonnegative+descent == 9**4 and nonnegative and descent
    print(f"OK  directed graphs, {nonnegative} tours and {descent} decreasing weights")


def size_bounds():
    n = 0
    for dim in range(1, 15):
        c = 1 << (100*(dim+1)**2)
        w = 3
        for h in range(1, dim+1):
            for s in (1, 2, 11, 2**117):
                e = s*(dim+1)**6
                t, d = (2*w*s+1)**h, factorial(h)*(w*s)**h
                u = 2*s*e+s*(t*d+h*d*(2*w*s*e+t*d*w*s))
                b = 1+t*w*s+w*(u+s)
                x = c*(s+1)
                a = 8*factorial(dim)*(s+1)*(w+1)*(b+1)
                # Compare integer bit lengths, using that x >= 2^(bit_length-1).
                assert max(t, d, u, b).bit_length() <= 20*(dim+1)*(x.bit_length()-1)
                assert a.bit_length() <= 24*(dim+1)*(x.bit_length()-1)
                for j in range(1, h+1):
                    # c(s j! a^(2^j-1) + 1) <= 2 c s j! a^(2^j-1)
                    lhs = (2*c*s*factorial(j)).bit_length()+a.bit_length()*(2**j-1)
                    rhs = (x.bit_length()-1)*32*(dim+1)*2**j
                    assert lhs <= rhs
                    n += 1
    print(f"OK  component and buffer bounds, {n} integer comparisons")


def clipping():
    # Two species, the first is visible. Build a finite basis for reaching
    # a changing guard by zero or more steps, using backward preimages.
    vectors = [v for v in product(range(3), repeat=2) if sum(v) <= 2]
    rules = [(u, v) for u in vectors for v in vectors if u != v]
    n = 0
    depth = 0
    for system in combinations(rules, 3):
        guards = {u for u, v in system if u[0] != v[0]}
        basis = minimal(guards)
        steps = 0
        while True:
            before = {add(u, tuple(max(z, 0) for z in add(g, v, -1)))
                      for g in basis for u, v in system}
            new = minimal(before | basis)
            if new == basis:
                break
            steps += 1
            basis = new
        depth = max(depth, steps)
        k = 2*(1+steps)
        assert all(max(v) <= k for v in basis)
        for v in product((0, 1, 2, k+1, k+8), repeat=2):
            decision = any(ge(v, g) for g in basis)
            start = tuple(min(x, k) for x in v)
            frontier = {start}
            for _ in range(steps):
                frontier |= {add(add(z, u, -1), y)
                             for z in frontier for u, y in system if ge(z, u)}
            assert decision == any(ge(z, g) for z in frontier for g in guards)
            n += 1
    print(f"OK  clipping, {n} comparisons, maximum backward depth {depth}")


def bridges():
    rng = Random(82914876)
    prefixes = 0
    tied = 0
    # A signed cycle effect is implemented by putting all its demands first.
    # The covering tour visits each vertex. Its only possible gain is in
    # the last (free) coordinate. Test all prefixes by exact fractions.
    for _ in range(1200):
        h, s, w = rng.randrange(2, 6), rng.randrange(2, 9), rng.randrange(1, 4)
        m = s*w
        t = rng.randrange(2, 13)
        types = {}
        while len(types) < t:
            v = tuple(rng.randrange(-m, m+1) for j in range(h))
            types[v] = rng.randrange(1, 13)
        items = [(Fraction(i, a), rng.random(), v)
                 for v, a in types.items() for i in range(1, a+1)]
        items.sort()
        delta = (0,)*h
        for v, a in types.items():
            delta = add(delta, v, a)
        tour = 2*s
        # Use the actual number of types, smaller than the a priori bound.
        b = 1+t*m+w*(tour+s)
        start = tuple(b + max(0, -x) + rng.randrange(6) for x in delta)
        end = add(start, delta)
        assert min(end) >= b
        gain = (0,)*(h-1) + (rng.randrange(w+1),)
        part = (0,)*h
        prev = None
        for k, (fraction, _, v) in enumerate(items):
            x = add(add(start, part), gain, k)
            assert min(x) > w*(tour+s)
            part = add(part, v)
            assert max(abs(y - fraction*z) for y, z in zip(part, delta)) <= t*m
            tied += (fraction == prev)
            prev = fraction
            prefixes += 1
        final = add(add(start, part), gain, len(items))
        assert part == delta and ge(final, end) and final[:-1] == end[:-1]
    print(f"OK  signed cycle ordering, {prefixes} prefixes including {tied} ties")


def endpoint_boxes():
    rng = Random(432175)
    n = 0
    for _ in range(160):
        h, w = 2, 2
        steps = rng.randrange(5)
        k, b = rng.randrange(1, 5), rng.randrange(1, 5)
        clip = (rng.randrange(k), k)
        path = [(tuple(rng.randrange(3) for j in range(h)),
                 tuple(rng.randrange(3) for j in range(h))) for i in range(steps)]
        l = list(clip)
        v = (0, 0)
        for u, y in path:
            l = list(map(max, l, add(u, v, -1)))
            v = add(v, add(y, u, -1))
        l = list(map(max, l, add((b, b), v, -1)))
        assert max(l) <= k+b+w*steps
        for point in product(range(16), repeat=h):
            x = point
            ok = tuple(min(z, k) for z in x) == clip
            for u, y in path:
                ok &= ge(x, u)
                x = add(x, add(y, u, -1))
            ok &= min(x) >= b
            assert ok == (ge(point, l) and point[0] == clip[0])
            if ok:
                assert x == add(point, v)
                for u, y in reversed(path):
                    assert ge(x, y)
                    x = add(x, add(u, y, -1))
                assert x == point
            n += 1
    print(f"OK  reverse guards, endpoint box and inverse path, {n} comparisons")

def macro_graph(n, guard=True):
    # Abstract clock, both directions. Count is the net transfer so far.
    graph = {}
    def edge(s, t, amount=0):
        graph.setdefault(s, set()).add((t, amount))
        graph.setdefault(t, set()).add((s, -amount))
    for a in range(n+1):
        if a == 0 or not guard:
            edge(('entry', a, 0), ('outer', a, 0))
        if a < n:
            edge(('outer', a, 0), ('inner', a, 0))
            edge(('inner', a, n), ('resetB', a, n))
            edge(('resetB', a, 0), ('outer', a+1, 0))
            for b in range(n):
                edge(('inner', a, b), ('inner', a, b+1), 1)
                edge(('resetB', a, b+1), ('resetB', a, b))
            edge(('resetA', a+1, 0), ('resetA', a, 0))
    edge(('outer', n, 0), ('resetA', n, 0))
    edge(('resetA', 0, 0), ('exit', 0, 0))
    return graph


def macro_test():
    trials = 0
    for n in range(2, 10):
        entry, exit_ = ('entry', 0, 0), ('exit', 0, 0)
        graph = macro_graph(n)
        for cap in range(n*n+3):
            for root, sign, target in ((entry, 1, exit_), (exit_, -1, entry)):
                q = [root]
                values = {root: 0}
                while q:
                    z = q.pop()
                    for y, inc in graph[z]:
                        val = values[z]+sign*inc
                        if not 0 <= val <= cap:
                            continue
                        if y not in values:
                            values[y] = val
                            q.append(y)
                        assert values[y] == val
                assert (target in values) == (cap >= n*n)
                if target in values:
                    assert values[target] == n*n
                trials += 1
        # Negative control. Omitting Entry's guard admits an incorrect return.
        faulty = macro_graph(n, False)
        assert (('entry', 1, 0), 0) in faulty['outer', 1, 0]
        assert (('entry', 1, 0), 0) not in graph['outer', 1, 0]
    print(f"OK  abstract reversible clock, {trials} boundary tests and 8 negative controls")


class Net:
    """Actual reactions with one control token, scratch and return markers."""
    def __init__(self):
        self.locations = 0
        self.names = {}
        self.out = {}
        self.procedures = {}
        self.modules = 0

    def atom(self, name):
        if name not in self.names:
            self.names[name] = len(self.names)
        return self.names[name]

    def location(self):
        self.locations += 1
        self.out[self.locations] = []
        return self.locations

    def edge(self, p, q, take=(), give=()):
        assert len(take) <= 2 and len(give) <= 2  # plus control
        f = tuple(self.atom(x) for x in take if x is not None)
        g = tuple(self.atom(x) for x in give if x is not None)
        self.out[p].append((f, q, g))
        self.out[q].append((g, p, f))

    def call(self, p, q, k, src, dest):
        a, b = self.repeat(k, src, dest)
        self.modules += 1
        marker = ('marker', self.modules)
        self.edge(p, a, (), (marker,))
        self.edge(b, q, (marker,), ())

    def test(self, p, q, k, token):
        # The indicated side of a pair must be full.
        r = self.location()
        scratch = ('scratch', k)
        self.call(p, r, k, token, scratch)
        self.call(r, q, k, scratch, token)

    def repeat(self, k, src, dest):
        key = k, src, dest
        if key in self.procedures:
            return self.procedures[key]
        start, end = self.location(), self.location()
        self.procedures[key] = start, end
        if k == 0:
            m = self.location()
            self.edge(start, m, (src,), (dest,))
            self.edge(m, end, (src,), (dest,))
            return start, end
        j = k-1
        a, aa, b, bb = [(x, j) for x in ('A', 'Abar', 'B', 'Bbar')]
        outer, inner, reset_b, reset_a, g, t = [self.location() for _ in range(6)]
        self.test(start, outer, j, aa)
        self.test(outer, g, j, bb)
        self.edge(g, inner, (aa,), (aa,))
        self.edge(inner, inner, (bb, src), (b, dest))
        self.test(inner, reset_b, j, b)
        self.edge(reset_b, reset_b, (b,), (bb,))
        self.test(reset_b, t, j, bb)
        self.edge(t, outer, (aa,), (a,))
        self.test(outer, reset_a, j, a)
        self.edge(reset_a, reset_a, (a,), (aa,))
        self.test(reset_a, end, j, aa)
        return start, end

    def component(self, root, counts):
        initial = tuple(counts.get(i, 0) for i in self.names)
        q = deque([(root, initial)])
        seen = set(q)
        while q:
            node, v = q.popleft()
            for f, nxt, g in self.out[node]:
                z = list(v)
                for i in f:
                    z[i] -= 1
                if any(z[i] < 0 for i in f):
                    continue
                for i in g:
                    z[i] += 1
                key = (nxt, tuple(z))
                if key not in seen:
                    seen.add(key)
                    q.append(key)
        return seen


def microscopic_test():
    size = 0
    for k in range(3):
        n = 2**(2**k)
        initial = {(x, j): 2**(2**j) for j in range(k) for x in ('Abar','Bbar')}
        for src, dest in [('X', 'Y'), (None, 'Y'), ('X', None)]:
            net = Net()
            a, b = net.repeat(k, src, dest)
            for root, last, x, y in ((a, b, src, dest), (b, a, dest, src)):
                for amount in (0, n-1, n, n+1):
                    counts = dict(initial)
                    if x is not None:
                        counts[x] = amount
                    seen = net.component(root, counts)
                    size += len(seen)
                    values = lambda d: tuple(d.get(i, 0) for i in net.names)
                    expected = {(root, values(counts))}
                    if x is None or amount >= n:
                        if x is not None:
                            counts[x] -= n
                        if y is not None:
                            counts[y] = n
                        expected.add((last, values(counts)))
                    assert {z for z in seen if z[0] in (a, b)} == expected
    print(f"OK  elementary reversible reactions, {size} states across 72 components")


if __name__ == '__main__':
    scales()
    alternatives()
    size_bounds()
    clipping()
    bridges()
    endpoint_boxes()
    macro_test()
    microscopic_test()
