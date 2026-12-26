#pragma once
// Increasing the number of subintervals after 8 and 55 nodes only affects search speed.
#include "joint.hpp"
struct Patch {
    Row r{}, c{};
    int gain = 0;
};
#include "lift.hpp"
#ifndef LEVEL
#define LEVEL 3
#endif
struct Solver : Joint {
    Lift<3> lift{};
    Lift<7> medium{};
    Lift<11> fine{};
    long long start = 0;
    static constexpr int first = 8, second = 55;
    long long tests() const {
        return lift.tests + medium.tests + fine.tests;
    }
    long long totalRounds() const {
        return lift.rounds + medium.rounds + fine.rounds;
    }
    bool adapt(Box &a, Matrix &d) {
        long long count = nodes - start;
        if (count <= first)
            return lift.improve(*this, a, d, rounds);
        if (count <= second)
            return medium.improve(*this, a, d, rounds);
        return fine.improve(*this, a, d, rounds);
    }
    int interval = 1;
    int rounds = 6;
    int mode = 0;
    long long radial = 0, both = 0, forced = 0, term = 0, maxDepth = 0;
    Box witness{};
    bool trim(const Box &a, const Matrix &d, int x, Bin b, Patch &z) {
        auto &r = z.r;
        auto &c = z.c;
        r = d[x];
        bool any = false;
        z.gain = 0;
        for (int i = 0; i < P; i++) {
            c[i] = d[i][x];
            if (i == x)
                continue;
            int u, v;
            if ((x < m) == (i < m)) {
                int w = g.gap(b, a[i]);
                u = w - T * int(i < x);
                v = w - T * int(x < i);
            } else {
                int w = g.cross[b.l][a[i].l];
                if (!w)
                    continue;
                int l = down(r[i] + w - 1), h = down(-c[i] - w);
                if (l > h)
                    return false;
                u = l * T + w;
                v = -(h + 1) * T + w;
            }
            if (u > r[i]) {
                r[i] = u;
                any = true;
            }
            if (v > c[i]) {
                c[i] = v;
                any = true;
            }
            if (r[i] + c[i] > 0)
                return false;
        }
        if (!any)
            return true;
        for (int i = 0; i < P; i++)
            if (i != x) {
                if (r[i] > d[x][i])
                    for (int j = 0; j < P; j++)
                        r[j] = max(r[j], r[i] + d[i][j]);
                if (c[i] > d[i][x])
                    for (int j = 0; j < P; j++)
                        c[j] = max(c[j], c[i] + d[j][i]);
            }
        for (int i = 0; i < P; i++)
            if (i != x) {
                if (r[i] + c[i] > 0)
                    return false;
                z.gain += r[i] + c[i] - d[x][i] - d[i][x];
            }
        return true;
    }
    void apply(Matrix &d, const Patch &z) {
        for (int i = 0; i < P; i++)
            for (int j = 0; j < P; j++)
                d[i][j] = max(d[i][j], z.c[i] + z.r[j]);
    }
    bool solve(Box a, Matrix d, int depth = 0) {
        if (!depth)
            start = nodes;
        nodes++;
        maxDepth = max(maxDepth, (long long)depth);
        Cut cut;
        if (!reduce(a, d, cut))
            return false;
        if ((depth % interval == 0) && (!(mode & 2) || cut.i < 0)) {
            if (!adapt(a, d))
                return false;
            if (!reduce(a, d, cut))
                return false;
        }
        bool orient = cut.i >= 0 && !(mode & 1);
        int best = -1, score = -1, kill = -1, mid = -1;
        Patch win[2];
        bool ok[2] = {};
        if (!orient)
            for (int i = 0; i < P; i++) {
                auto [l, r] = a[i];
                if (r - l <= 1)
                    continue;
                int t = (l + r) / 2;
                Patch u, v;
                bool le = trim(a, d, i, {l, t}, u), re = trim(a, d, i, {t, r}, v);
                if (!le && !re) {
                    both++;
                    return false;
                }
                int forced = (!le || !re);
                int gain = u.gain + v.gain + (forced ? T / 2 : 4 * min(u.gain, v.gain));
                if (forced > kill || (forced == kill && gain > score)) {
                    best = i;
                    score = gain;
                    kill = forced;
                    mid = t;
                    win[0] = u;
                    win[1] = v;
                    ok[0] = le;
                    ok[1] = re;
                }
            }
        if (cut.i >= 0 && (orient || best < 0 || (!kill && cut.bias * 2 > score))) {
            ++splits;
            int w = space(a, cut.i, cut.j);
            Matrix e = d;
            if (arc(e, cut.i, cut.j, cut.p + w) && solve(a, e, depth + 1))
                return true;
            return arc(d, cut.j, cut.i, -cut.p + w) && solve(a, d, depth + 1);
        }
        if (best < 0) {
            require(cut.i < 0);
            witness = a;
            last = d;
            term++;
            return true;
        }
        ++radial;
        forced += kill;
        auto [l, r] = a[best];
        for (int k : {0, 1})
            if (ok[k]) {
                Matrix e = d;
                apply(e, win[k]);
                a[best] = k ? Bin{mid, r} : Bin{l, mid};
                if (solve(a, e, depth + 1))
                    return true;
            }
        return false;
    }
    bool test(const Box &a) {
        Matrix d;
        return init(a, d) && solve(a, d);
    }
    void witnessOut(ostream &out) {
        for (auto b : witness)
            out << g.pts[b.l] << "-" << g.pts[b.r] << " ";
        out << "\n";
        for (int i = 0; i < P; i++)
            out << last[0][i] << " ";
        out << endl;
    }
};
