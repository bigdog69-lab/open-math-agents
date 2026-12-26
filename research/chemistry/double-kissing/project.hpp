#pragma once
// Single-centre refinement retains both the interval hull and its valid angular bounds.
#include "joint.hpp"
struct Projection {
    Region a{};
    D d{};
    int pivot = 0;
    bool valid = false;
    void pick(int n) {
        pivot = 0;
        for (int i = 1; i < n; i++)
            if (a[i].l > a[pivot].l)
                pivot = i;
    }
    Projection reversed(int n) const {
        Projection b{};
        b.valid = valid;
        b.pivot = n - 1 - pivot;
        for (int i = 0; i < n; i++) {
            b.a[i] = a[n - 1 - i];
            for (int j = 0; j < n; j++)
                b.d[i][j] = d[n - 1 - j][n - 1 - i];
        }
        return b;
    }
};
constexpr int NEVER = 32 * T;
template <int K> struct Solo {
    static constexpr int Q = K * M;
    int e[Q][Q], size[M];
    bool alive[Q];
    Bin cell[Q];
    long long count = 0, rounds = 0;
    bool refine(const Grid &g, Projection &p, int n, int fuel) {
        count++;
        int N = n * K;
        for (int i = 0; i < n; i++) {
            int z = p.a[i].r - p.a[i].l;
            size[i] = min(z, K);
            for (int j = 0; j < K; j++) {
                alive[K * i + j] = j < size[i];
                cell[K * i + j] = {p.a[i].l + z * j / size[i], p.a[i].l + z * (j + 1) / size[i]};
            }
        }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                if (!alive[i] || !alive[j] || (i / K == j / K && i != j))
                    e[i][j] = NEVER;
                else if (i == j)
                    e[i][j] = 0;
                else
                    e[i][j] = max(p.d[i / K][j / K], g.gap(cell[i], cell[j]) - T * int(j < i));
            }
        for (int it = 0; it < fuel; it++) {
            ++rounds;
            int change = 0;
            for (int z = 0; z < n; z++)
                for (int i = 0; i < N; i++)
                    if (alive[i] && i / K != z) {
                        alignas(64) int mn[Q];
                        fill(mn, mn + N, NEVER);
                        int base = z * K;
                        for (int k = base; k < base + size[z]; k++) {
                            int v = e[i][k];
                            if (v >= NEVER)
                                continue;
                            for (int j = 0; j < N; j++)
                                mn[j] = min(mn[j], v + e[k][j]);
                        }
                        for (int j = 0; j < N; j++) {
                            int v = mn[j] > NEVER / 2 ? NEVER : mn[j];
                            change |= int(v > e[i][j]);
                            e[i][j] = max(e[i][j], v);
                        }
                    }
            for (int i = 0; i < N; i++)
                if (alive[i]) {
                    for (int j = 0; j < N; j++)
                        if (alive[j]) {
                            if (e[i][j] + e[j][i] > 0) {
                                change |= int(e[i][j] != NEVER || e[j][i] != NEVER);
                                e[i][j] = e[j][i] = NEVER;
                            }
                        }
                    for (int z = 0; z < n; z++) {
                        bool ok = false;
                        for (int k = z * K; k < (z + 1) * K; k++)
                            ok |= e[i][k] < NEVER;
                        if (!ok) {
                            alive[i] = false;
                            for (int j = 0; j < N; j++)
                                e[i][j] = e[j][i] = NEVER;
                            change = 1;
                            break;
                        }
                    }
                }
            for (int i = 0; i < n; i++) {
                bool ok = false;
                for (int k = i * K; k < (i + 1) * K; k++)
                    ok |= alive[k];
                if (!ok)
                    return false;
            }
            if (!change)
                break;
        }
        for (int i = 0; i < n; i++) {
            int first = i * K, last = (i + 1) * K - 1;
            while (!alive[first])
                first++;
            while (!alive[last])
                last--;
            p.a[i] = {cell[first].l, cell[last].r};
            for (int j = 0; j < n; j++)
                if (i != j) {
                    int v = NEVER;
                    for (int k = first; k <= last; k++)
                        for (int q = j * K; q < (j + 1) * K; q++)
                            v = min(v, e[k][q]);
                    if (v >= NEVER)
                        return false;
                    p.d[i][j] = v;
                }
        }
        for (int k = 0; k < n; k++)
            for (int i = 0; i < n; i++) {
                int v = p.d[i][k];
                if (v + p.d[k][i] > 0)
                    return false;
                for (int j = 0; j < n; j++)
                    p.d[i][j] = max(p.d[i][j], v + p.d[k][j]);
            }
        return true;
    }
};
template <int K> vector<Projection> project(const Grid &g, int n, const string &f, int refine) {
    auto list = loadside(g, f, n);
    vector<Projection> out(list.size());
    Solo<K> u;
    Test t{g, n};
    long long count = 0;
    for (int i = 0; i < int(list.size()); i++) {
        auto &p = out[i];
        p.a = list[i];
        p.valid = t.initial(p.a, p.d);
        for (int j = 0; j < refine && p.valid; j++) {
            auto d = p.d;
            p.valid = u.refine(g, p, n, 9);
            if (d == p.d)
                break;
        }
        count += p.valid;
        p.pick(n);
    }
    cout << "project " << n << " K " << K << " regions " << list.size() << " kept " << count
         << " rounds " << u.rounds << " seconds " << double(clock()) / CLOCKS_PER_SEC << endl;
    return out;
}
bool combineD(const Grid &g, int m, const Projection &a, const Projection &b, Matrix &d) {
    if (!a.valid || !b.valid)
        return false;
    int pi = a.pivot, pj = b.pivot;
    int w = g.cross[a.a[pi].l][b.a[pj].l];
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < m; j++)
            d[i][j] = a.d[i][j];
        for (int j = 0; j < P - m; j++) {
            d[i][m + j] = a.d[i][pi] + w + b.d[pj][j];
            d[m + j][i] = b.d[j][pj] + w - T + a.d[pi][i];
        }
    }
    for (int i = m; i < P; i++)
        for (int j = m; j < P; j++)
            d[i][j] = b.d[i - m][j - m];
    return true;
}
