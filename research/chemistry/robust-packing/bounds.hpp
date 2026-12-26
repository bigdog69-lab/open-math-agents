#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <string>
#include <tuple>
#include <ctime>
#include <utility>
using namespace std;
constexpr int T = 262144;
#ifdef POSITIVE_TEST
constexpr int L = 18;
#else
constexpr int L = 19;
#endif
constexpr int BAD = 24 * T;
using Int = int32_t;
void check(bool test) {
    if (!test)
        throw runtime_error("check failed");
}
struct Band {
    int lo, hi;
    int count() const {
        return hi - lo;
    }
    bool operator==(const Band &) const = default;
};
struct Grid {
    int step, top, bond, unit;
    vector<vector<int>> same, other;
    void read(string file) {
        ifstream in(file);
        int t, p;
        check(bool(in >> t >> p >> step >> bond >> unit));
        check(t == T && (p == 1776 || p == 2240) &&
              (step == 1 || step == 2 || step == 4 || step == 8));
        check(unit >= 1 && bond >= unit && bond * 1000LL <= 1001LL * unit);
        top = p / step;
        same = other = vector<vector<int>>(top + 1, vector<int>(top + 1));
        for (int i = 0; i <= top; i++)
            for (int j = 0; j <= i; j++) {
                int u, v;
                check(bool(in >> u >> v));
                check(0 <= u && u <= T / 2 + 1 && 0 <= v && v <= T / 2 + 1);
                same[j][i] = same[i][j] = u;
                other[j][i] = other[i][j] = v;
            }
        string x;
        check(!(in >> x) && in.eof());
    }
    // All four corners are used even for a cross pair.
    int gap(Band a, Band b, bool cross) const {
        const auto &g = cross ? other : same;
        return min({g[a.lo][b.lo], g[a.lo][b.hi], g[a.hi][b.lo], g[a.hi][b.hi]});
    }
};
Grid G;

// Smallest integer at least z whose distance from T*Z is >= g.
int nextGap(int z, int g) {
    if (!g)
        return z;
    if (g > T / 2 || z >= BAD)
        return BAD;
    int r = z % T;
    if (r < 0)
        r += T;
    if (r < g)
        return z + g - r;
    if (r > T - g)
        return z + T + g - r;
    return z;
}
using Row = array<Int, L>;
struct State {
    int n, first;
    array<Band, L> span{};
    array<Row, L> d{};
    bool mixed(int i, int j) const {
        return (i < first) != (j < first);
    }
    // Lower bounds on t[j]-t[i]. These labels can differ by at most
    // three turns after choosing the relative lift of the two sides.
    bool close() {
        for (int k = 0; k < n; k++)
            for (int i = 0; i < n; i++) {
                int delta = d[i][k];
                if (delta + d[k][i] > 0)
                    return false;
                for (int j = 0; j < n; j++)
                    d[i][j] = max(d[i][j], delta + d[k][j]);
            }
        for (int i = 0; i < n; i++)
            if (d[i][i] > 0)
                return false;
        return true;
    }
    bool add(int a, int b, int val) {
        if (d[a][b] >= val)
            return true;
        if (d[b][a] + val > 0)
            return false;
        // This operation starts with closed bounds. Paths using the
        // new edge once give the closure if no positive cycle is formed.
        for (int i = 0; i < n; i++) {
            int x = d[i][a] + val;
            if (x > d[i][b])
                for (int j = 0; j < n; j++)
                    d[i][j] = max(d[i][j], x + d[b][j]);
        }
        return true;
    }
    bool sameSideStart() {
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int g = G.gap(span[i], span[j], false);
                if (g > T / 2)
                    return false;
                d[i][j] = g;
                d[j][i] = g - T;
            }
        return close();
    }
    bool tightenPair(int i, int j) {
        int w = G.gap(span[i], span[j], mixed(i, j));
        if (w > T / 2)
            return false;
        if (!mixed(i, j))
            return add(i, j, w - T * (i > j)) && add(j, i, w - T * (j > i));
        return add(i, j, nextGap(d[i][j], w)) && add(j, i, nextGap(d[j][i], w));
    }
};
