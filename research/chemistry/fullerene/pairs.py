"""Test the four-triple formula against the independent face matching cost."""

from pathlib import Path

from analyze import dual, kernel, parse


def inspect(a):
    d, f = dual(a)
    x = kernel(a)
    P = [i for i, v in enumerate(d) if len(v) == 5 and sum(x[h] < 0 for h in f[i]) == 2]
    S = [i for i, v in enumerate(d) if len(v) == 5 and i not in P]
    groups = []
    for i in S:
        y = [
            j
            for j in d[i]
            if len(d[j]) == 6
            and all(
                len(d[u]) == 5 for u in [d[i][(d[i].index(j) + z) % 5] for z in [-1, 1]]
            )
            and not any(x[h] < 0 for h in set(f[i]) & set(f[j]))
        ]
        assert len(y) == 1
        groups.append([k for k in d[i] if k in d[y[0]] and k in P] + [i])
    assert len(groups) == 4 and all(len(j) == 3 for j in groups)
    assert sorted(sum(groups, [])) == sorted(P + S)
    dist = {}
    for j in P + S:
        q = [j]
        x0 = {j: 0}
        for x1 in q:
            for w in d[x1]:
                if w not in x0:
                    x0[w] = x0[x1] + 1
                    q.append(w)
        for x1 in P + S:
            dist[j, x1] = x0[x1]
    g = groups
    return [
        min(
            dist[x, y]
            for i in range(4)
            for j in range(i)
            for x in g[i][:a]
            for y in g[j][:b]
        )
        for a, b in [(2, 2), (3, 3), (3, 2)]
    ]


if __name__ == "__main__":
    for line in open("analysis.txt"):
        if line.split()[-1] != "12":
            continue
        t, i, p = line.split()[:3]
        values = inspect(list(parse(Path(t + "v.pl")))[int(i) - 1])
        assert 2 * values[0] + 4 == int(p)
        print(t, i, p, *values, 2 * values[0] + 4 == int(p), flush=True)
