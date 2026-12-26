#pragma once
#include "bounds.hpp"

// M[u][v] is a lower bound, conditional on two choices of radial
// subintervals u and v. A point is represented by K consecutive indices.
template <int K, int N> struct Conditional {
    static constexpr int width = ((K * N + 15) / 16) * 16;
    alignas(64) Int M[N * K][width];
    Band part[N * K];
    bool live[N * K];
    int n, count;
    void start(const State &s) {
        n = s.n;
        count = n * K;
        check(n <= N);
        for (int i = 0; i < n; i++) {
            auto b = s.span[i];
            int m = min(b.count(), K);
            check(m > 0);
            for (int j = 0; j < K; j++) {
                int u = K * i + j;
                live[u] = j < m;
                if (live[u])
                    part[u] = {b.lo + b.count() * j / m, b.lo + b.count() * (j + 1) / m};
            }
        }
        for (int u = 0; u < count; u++)
            for (int v = 0; v < count; v++) {
                int i = u / K, j = v / K;
                if (!live[u] || !live[v] || (i == j && u != v))
                    M[u][v] = BAD;
                else if (u == v)
                    M[u][v] = 0;
                else {
                    bool cross = s.mixed(i, j);
                    int g = G.gap(part[u], part[v], cross);
                    if (g > T / 2)
                        M[u][v] = BAD;
                    else if (cross)
                        M[u][v] = nextGap(s.d[i][j], g);
                    else
                        M[u][v] = max(s.d[i][j], g - T * (i > j));
                }
            }
    }
    bool consistent(const State &s) {
        for (int u = 0; u < count; u++)
            if (live[u]) {
                for (int v = u + 1; v < count; v++)
                    if (live[v]) {
                        auto &a = M[u][v];
                        auto &b = M[v][u];
                        if (a + b > 0) {
                            a = b = BAD;
                            continue;
                        }
                        if (s.mixed(u / K, v / K)) {
                            int g = G.gap(part[u], part[v], true);
                            a = nextGap(a, g);
                            b = nextGap(b, g);
                            if (a + b > 0)
                                a = b = BAD;
                        }
                    }
                for (int i = 0; i < n; i++) {
                    bool ok = false;
                    for (int v = K * i; v < K * (i + 1); v++)
                        ok |= live[v] && M[u][v] < BAD;
                    if (!ok || M[u][u] > 0) {
                        live[u] = false;
                        for (int v = 0; v < count; v++)
                            M[u][v] = M[v][u] = BAD;
                        break;
                    }
                }
            }
        for (int i = 0; i < n; i++)
            if (none_of(live + K * i, live + K * (i + 1), [](bool v) { return v; }))
                return false;
        return true;
    }
    bool sweep() {
        // Any actual point k occupies at least one of its subintervals.
        // Minimize the sum of two conditional bounds over that choice.
        int changes = 0;
        for (int k = 0; k < n; k++)
            for (int u = 0; u < count; u++)
                if (live[u] && u / K != k) {
                    alignas(64) Int t[width];
                    fill(t, t + count, BAD);
                    for (int x = K * k; x < K * (k + 1); x++) {
                        auto a = M[u][x];
                        if (a >= BAD)
                            continue;
                        for (int v = 0; v < count; v++)
                            t[v] = min(t[v], a + M[x][v]);
                    }
                    for (int v = 0; v < count; v++) {
                        int b = t[v] > 3 * T ? BAD : t[v];
                        changes |= int(b > M[u][v]);
                        M[u][v] = max(M[u][v], b);
                    }
                }
        return changes != 0;
    }
    bool improve(State &s, int rounds) {
        start(s);
        if (!consistent(s))
            return false;
        for (int i = 0; i < rounds; i++) {
            bool changed = sweep();
            if (!consistent(s))
                return false;
            if (!changed)
                break;
        }
        for (int i = 0; i < n; i++) {
            int l = i * K, r = l + K - 1;
            while (!live[l])
                l++;
            while (!live[r])
                r--;
            s.span[i] = {part[l].lo, part[r].hi};
            for (int j = 0; j < n; j++)
                if (i != j) {
                    int b = BAD;
                    for (int u = l; u <= r; u++)
                        for (int v = j * K; v < (j + 1) * K; v++)
                            b = min(b, M[u][v]);
                    if (b > 3 * T)
                        return false;
                    s.d[i][j] = max(s.d[i][j], b);
                }
        }
        return s.close();
    }
};
