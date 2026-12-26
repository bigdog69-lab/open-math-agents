#pragma once
// All intervals are closed. A split always retains the shared boundary in both children.
#include "profiles.hpp"

struct Bin {
    int l, r;
};
using Region = array<Bin, M>;
struct Change {
    I row{}, col{};
    int gain = 0;
};
struct Grid {
    vector<int> pts;
    vector<vector<int>> g, cross;
    int idx(int x) const {
        auto it = lower_bound(pts.begin(), pts.end(), x);
        require(it != pts.end() && *it == x);
        return int(it - pts.begin());
    }
    Grid(vector<int> extra, int step, const Cosines &cs) {
        pts = extra;
        for (int i = 0; i < 1774; i += step)
            pts.push_back(i);
        pts.push_back(1774);
        sort(pts.begin(), pts.end());
        pts.erase(unique(pts.begin(), pts.end()), pts.end());
        int m = int(pts.size());
        g.assign(m, vector<int>(m));
        cross.assign(m, vector<int>(m));
        for (int i = 0; i < m; i++)
            for (int j = 0; j <= i; j++) {
                g[i][j] = g[j][i] = min(T / 2 + 1, cs.at(pts[i], pts[j]));
                long long num = 1LL * scale * scale, den = 1LL * pts[i] * pts[j];
                int l = -1, r = T / 2;
                if (den <= num)
                    r = 0;
                while (r - l > 1) {
                    int t = (l + r) / 2;
                    if (wide(num) * one < wide(den) * cs.lo[t])
                        l = t;
                    else
                        r = t;
                }
                cross[i][j] = cross[j][i] = r;
            }
    }
    int gap(Bin a, Bin b) const {
        return min({g[a.l][b.l], g[a.l][b.r], g[a.r][b.l], g[a.r][b.r]});
    }
    Region region(const Side &s, const I &w) const {
        Region a{};
        for (int i = 0; i < s.n; i++)
            a[i] = {idx(s.xs[w[i]]), idx(s.xs[w[i] + 1])};
        return a;
    }
};
struct Test {
    const Grid &g;
    int n;
    long long visits = 0;
    Region witness{};
    bool initial(const Region &a, D &d) const {
        for (int i = 0; i < n; i++) {
            d[i][i] = 0;
            for (int j = 0; j < i; j++) {
                int w = g.gap(a[i], a[j]);
                if (w > T / 2)
                    return false;
                d[j][i] = w;
                d[i][j] = w - T;
            }
        }
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (j != i) {
                    int v = d[j][i];
                    if (v + d[i][j] > 0)
                        return false;
                    for (int k = 0; k < n; k++)
                        d[j][k] = max(d[j][k], v + d[i][k]);
                }
        return true;
    }
    bool trim(const Region &a, const D &d, int x, Bin b, Change &z) const {
        I &r = z.row, &c = z.col;
        r = d[x];
        bool any = false;
        z.gain = 0;
        for (int i = 0; i < n; i++) {
            c[i] = d[i][x];
            if (i == x)
                continue;
            int w = g.gap(b, a[i]);
            int p = w - T * int(i < x), q = w - T * int(i > x);
            if (p > r[i]) {
                r[i] = p;
                any = true;
            }
            if (q > c[i]) {
                c[i] = q;
                any = true;
            }
            if (r[i] + c[i] > 0)
                return false;
        }
        if (!any)
            return true;
        for (int i = 0; i < n; i++)
            if (i != x) {
                if (r[i] > d[x][i])
                    for (int j = 0; j < n; j++)
                        r[j] = max(r[j], r[i] + d[i][j]);
                if (c[i] > d[i][x])
                    for (int j = 0; j < n; j++)
                        c[j] = max(c[j], c[i] + d[j][i]);
            }
        for (int i = 0; i < n; i++)
            if (i != x) {
                if (r[i] + c[i] > 0)
                    return false;
                z.gain += r[i] + c[i] - d[x][i] - d[i][x];
            }
        return true;
    }
    void advance(const D &d, const Change &z, D &e) const {
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                e[i][j] = max(d[i][j], z.col[i] + z.row[j]);
    }
    bool visit(Region a, const D &d) {
        visits++;
        int best = -1, weight = -1, force = -1, cut = 0;
        Change win[2];
        bool ok[2] = {};
        for (int i = 0; i < n; i++) {
            auto [l, r] = a[i];
            if (r - l <= 1)
                continue;
            int m = (l + r) / 2;
            Change u, v;
            bool le = trim(a, d, i, {l, m}, u), re = trim(a, d, i, {m, r}, v);
            if (!le && !re)
                return false;
            int f = (!le || !re);
            int score = f ? (u.gain + v.gain + T / 2) : (u.gain + v.gain + 4 * min(u.gain, v.gain));
            if (f > force || (f == force && score > weight)) {
                force = f;
                weight = score;
                best = i;
                cut = m;
                win[0] = u;
                win[1] = v;
                ok[0] = le;
                ok[1] = re;
            }
        }
        if (best < 0) {
            witness = a;
            return true;
        }
        Bin init = a[best];
        int start = int(win[1].gain < win[0].gain);
        for (int k : {start, 1 - start})
            if (ok[k]) {
                D e{};
                advance(d, win[k], e);
                a[best] = k ? Bin{cut, init.r} : Bin{init.l, cut};
                if (visit(a, e))
                    return true;
            }
        return false;
    }
    bool exists(Region a) {
        D d{};
        return initial(a, d) && visit(a, d);
    }
    bool contract(Region &a, bool both) {
        if (!exists(a))
            return false;
        for (int i = 0; i < n; i++) {
            auto [l, r] = a[i];
            int u = l, v = witness[i].r;
            Region y = witness;
            while (v > u + 1) {
                int mid = (u + v) / 2;
                a[i] = {u, mid};
                if (exists(a)) {
                    v = witness[i].r;
                    y = witness;
                } else
                    u = mid;
            }
            a[i] = {u, r};
            witness = y;
            if (both) {
                int left = y[i].l, right = r;
                while (right > left + 1) {
                    int mid = (right + left) / 2;
                    a[i] = {mid, right};
                    if (exists(a)) {
                        left = witness[i].l;
                        y = witness;
                    } else
                        right = mid;
                }
                a[i] = {u, right};
                witness = y;
            }
        }
        return true;
    }
};
