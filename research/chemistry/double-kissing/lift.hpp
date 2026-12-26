#pragma once
// Lift each point to several possible subintervals before eliminating inconsistent choices.
#include "joint.hpp"
constexpr int INF = 32 * T;
inline int ceilingGap(int z, int w) {
    if (z >= INF || w == 0)
        return z;
    int l = Joint::down(z + w - 1);
    return max(z, l * T + w);
}
template <int K> struct Lift {
    static constexpr int Q = P * K;
    int d[Q][Q], w[Q][Q];
    Bin cells[Q];
    int ncell[P];
    bool alive[Q];
    long long rounds = 0, tests = 0;
    void prepare(const Joint &s, const Box &a, const Matrix &bounds) {
        for (int i = 0; i < P; i++) {
            int n = ncell[i] = min(K, a[i].r - a[i].l);
            int width = a[i].r - a[i].l;
            for (int t = 0; t < K; t++) {
                int u = i * K + t;
                alive[u] = t < n;
                cells[u] = t < n ? Bin{a[i].l + t * width / n, a[i].l + (t + 1) * width / n} : a[i];
            }
        }
        for (int u = 0; u < Q; u++)
            for (int v = 0; v < Q; v++) {
                int i = u / K, j = v / K;
                w[u][v] = 0;
                if (!alive[u] || !alive[v])
                    d[u][v] = INF;
                else if (i == j)
                    d[u][v] = u == v ? 0 : INF;
                else if ((i < s.m) == (j < s.m)) {
                    int r = s.g.gap(cells[u], cells[v]);
                    d[u][v] = max(bounds[i][j], r - T * int(j < i));
                } else {
                    w[u][v] = s.g.cross[cells[u].l][cells[v].l];
                    d[u][v] = ceilingGap(bounds[i][j], w[u][v]);
                }
            }
    }
    bool filter(bool &changed) {
        for (int u = 0; u < Q; u++)
            if (alive[u]) {
                for (int v = u + 1; v < Q; v++)
                    if (alive[v] && u / K != v / K) {
                        int a = d[u][v], b = d[v][u];
                        if (a >= INF && b >= INF)
                            continue;
                        int p = ceilingGap(a, w[u][v]), q = ceilingGap(b, w[v][u]);
                        if (p + q > 0)
                            p = q = INF;
                        if (p > a || q > b)
                            changed = true;
                        d[u][v] = p;
                        d[v][u] = q;
                    }
            }
        for (int u = 0; u < Q; u++)
            if (alive[u]) {
                for (int j = 0; j < P; j++) {
                    bool ok = false;
                    for (int v = j * K; v < j * K + ncell[j]; v++)
                        ok |= d[u][v] < INF;
                    if (!ok) {
                        alive[u] = false;
                        changed = true;
                        for (int v = 0; v < Q; v++)
                            d[u][v] = d[v][u] = INF;
                        break;
                    }
                }
            }
        for (int i = 0; i < P; i++) {
            bool ok = false;
            for (int k = 0; k < K; k++)
                ok |= alive[i * K + k];
            if (!ok)
                return false;
        }
        return true;
    }
    bool relax(int count) {
        bool change = true;
        if (!filter(change))
            return false;
        for (int it = 0; it < count && change; it++) {
            change = false;
            rounds++;
            for (int k = 0; k < P; k++) {
                int base = k * K;
                for (int u = 0; u < Q; u++)
                    if (alive[u] && u / K != k) {
                        alignas(64) int low[Q];
                        fill(low, low + Q, INF);
                        for (int x = base; x < base + ncell[k]; x++)
                            if (d[u][x] < INF) {
                                int z = d[u][x];
                                for (int v = 0; v < Q; v++)
                                    low[v] = min(low[v], z + d[x][v]);
                            }
                        int moved = 0;
                        for (int v = 0; v < Q; v++) {
                            int z = low[v] > (INF / 2) ? INF : low[v];
                            moved |= int(z > d[u][v]);
                            d[u][v] = max(d[u][v], z);
                        }
                        if (d[u][u] > 0) {
                            for (int v = 0; v < Q; v++)
                                d[u][v] = d[v][u] = INF;
                            alive[u] = false;
                        }
                        change = change || bool(moved);
                    }
            }
            if (!filter(change))
                return false;
        }
        return true;
    }
    bool improve(Joint &s, Box &a, Matrix &bounds, int steps) {
        tests++;
        prepare(s, a, bounds);
        if (!relax(steps))
            return false;
        for (int i = 0; i < P; i++) {
            int first = i * K, last = i * K + ncell[i] - 1;
            while (!alive[first])
                ++first;
            while (!alive[last])
                --last;
            a[i] = {cells[first].l, cells[last].r};
            for (int j = 0; j < P; j++)
                if (i != j) {
                    int z = INF;
                    for (int u = first; u <= last; u++)
                        for (int v = j * K; v < (j + 1) * K; v++)
                            z = min(z, d[u][v]);
                    if (z >= INF)
                        return false;
                    bounds[i][j] = max(bounds[i][j], z);
                }
        }
        for (int k = 0; k < P; k++)
            for (int i = 0; i < P; i++) {
                int z = bounds[i][k];
                if (z + bounds[k][i] > 0)
                    return false;
                for (int j = 0; j < P; j++)
                    bounds[i][j] = max(bounds[i][j], z + bounds[k][j]);
            }
        return true;
    }
};
