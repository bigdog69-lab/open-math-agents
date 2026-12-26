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
constexpr int L = 12;
constexpr int P = 560;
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
    int gapTable[P + 1][P + 1];
    void read(string file) {
        ifstream in(file);
        int t, p, step;
        check(bool(in >> t >> p >> step));
        check(t == T && p == 2240 && step == 4);
        for (int i = 0; i <= P; i++)
            for (int j = 0; j <= i; j++) {
                int v;
                check(bool(in >> v) && v >= 0 && v <= T / 2 + 1);
                gapTable[i][j] = gapTable[j][i] = v;
            }
        string x;
        check(!(in >> x) && in.eof());
    }
    int gap(Band a, Band b) const {
        const auto &g = gapTable;
        return min({g[a.lo][b.lo], g[a.lo][b.hi], g[a.hi][b.lo], g[a.hi][b.hi]});
    }
} G;
using Row = array<Int, L>;
struct State {
    int n;
    array<Band, L> span{};
    array<Row, L> d{};
    // d[i][j] is a lower bound on the difference t[j]-t[i].
    // Positive cycles imply infeasibility.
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
    bool sameSideStart() {
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int g = G.gap(span[i], span[j]);
                if (g > T / 2)
                    return false;
                d[i][j] = g;
                d[j][i] = g - T;
            }
        return close();
    }
};
