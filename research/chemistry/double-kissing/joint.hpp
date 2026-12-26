#pragma once
// Matrix entries are lower bounds, with row index the subtrahend and column index the minuend.
#include "single.hpp"
#ifdef CONTROL18
constexpr int P = 18, NEG = -8 * T;
#else
constexpr int P = 19, NEG = -8 * T;
#endif
using Row = array<int, P>;
using Matrix = array<Row, P>;
using Box = array<Bin, P>;
struct Cut {
    int i, j, p, bias;
};
struct Joint {
    const Grid &g;
    int m, n;
    long long nodes = 0, splits = 0, passes = 0, arcs = 0;
    Matrix last{};
    static int down(int a) {
        return (a + 8 * T) / T - 8;
    }
    int space(const Box &a, int i, int j) {
        if (i >= m || j < m)
            return g.gap(a[i], a[j]);
        return g.cross[a[i].l][a[j].l];
    }
    bool init(const Box &a, Matrix &d) {
        int piv = 0, q = m;
        for (int i = 0; i < P; i++) {
            int &r = i < m ? piv : q;
            if (a[i].l > a[r].l)
                r = i;
            d[i].fill(NEG);
            d[i][i] = 0;
            for (int j = (i < m ? 0 : m); j < i; j++) {
                int x = g.gap(a[i], a[j]);
                if (x > T / 2)
                    return false;
                d[j][i] = x;
                d[i][j] = x - T;
            }
        }
        int sep = space(a, piv, q);
        d[piv][q] = sep;
        d[q][piv] = sep - T;
        for (int k = 0; k < P; k++)
            for (int i = 0; i < P; i++)
                if (k != i) {
                    int w = d[i][k];
                    if (w + d[k][i] > 0)
                        return false;
                    if (w <= NEG + 2 * T)
                        continue;
                    for (int j = 0; j < P; j++)
                        d[i][j] = max(d[i][j], w + d[k][j]);
                }
        return true;
    }
    bool arc(Matrix &d, int i, int j, int w) {
        if (w <= d[i][j])
            return true;
        if (w + d[j][i] > 0)
            return false;
        ++arcs;
        for (int k = 0; k < P; k++) {
            int z = d[k][i] + w;
            if (z > d[k][j])
                for (int l = 0; l < P; l++)
                    d[k][l] = max(d[k][l], z + d[j][l]);
        }
        return true;
    }
    bool reduce(const Box &a, Matrix &d, Cut &cut) {
        bool again;
        do {
            passes++;
            again = false;
            cut = {-1, -1, 0, 0};
            for (int i = 0; i < m; i++)
                for (int j = m; j < P; j++) {
                    int w = space(a, i, j);
                    if (!w)
                        continue;
                    int l = d[i][j], h = -d[j][i];
                    int t = down(l + w - 1), u = down(h - w);
                    if (u < t)
                        return false;
                    int ll = t * T + w, hh = (u + 1) * T - w;
                    if (ll > l) {
                        if (!arc(d, i, j, ll))
                            return false;
                        again = true;
                    }
                    if (hh < h) {
                        if (!arc(d, j, i, -hh))
                            return false;
                        again = true;
                    }
                    if (t < u) {
                        int gain = 2 * w + min((t + 1) * T - w - l, h - ((t + 1) * T + w));
                        if (gain > cut.bias)
                            cut = {i, j, (t + 1) * T, gain};
                    }
                }
        } while (again);
        return true;
    }
    bool visit(const Box &a, Matrix d) {
        nodes++;
        Cut c;
        if (!reduce(a, d, c))
            return false;
        if (c.i < 0) {
            last = d;
            return true;
        }
        splits++;
        int w = space(a, c.i, c.j);
        Matrix e = d;
        if (arc(e, c.i, c.j, c.p + w) && visit(a, e))
            return true;
        return arc(d, c.j, c.i, -c.p + w) && visit(a, d);
    }
    bool fits(const Box &a) {
        Matrix d;
        return init(a, d) && visit(a, d);
    }
};
vector<Region> loadside(const Grid &g, const string &fn, int n) {
    ifstream in(fn);
    require(in.good());
    vector<Region> v;
    int x, y;
    while (in >> x) {
        Region a{};
        for (int i = 0; i < n; i++) {
            if (i)
                in >> x;
            in >> y;
            require(in.good());
            require(0 <= x && x < y && y <= 1774);
            a[i] = {g.idx(x), g.idx(y)};
        }
        v.push_back(a);
    }
    require(in.eof() && !v.empty());
    return v;
}
Box combine(const Region &a, const Region &b, int m, bool reverse) {
    Box v{};
    for (int i = 0; i < P; i++)
        v[i] = i < m ? a[i] : b[reverse ? P - 1 - i : i - m];
    return v;
}
