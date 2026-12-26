#include "packet.hpp"
#include <chrono>
#include <iostream>
using namespace std;

uint64_t visits = 0, zvisits = 0, sites = 0, leaf = 0;

I limit;
using Clock = chrono::steady_clock;
auto start = Clock::now();
long millis() {
    return chrono::duration_cast<chrono::milliseconds>(Clock::now() - start).count();
}
void stat() {
    printf("nodes %lu z %lu sites %lu leaf %lu ms %ld\n", visits, zvisits, sites, leaf, millis());
    fflush(stdout);
}
struct Acc {
    W c = 0, d[4]{}, e = 0;
    void add(const Atom &a, const Atom &b, int sign) {
        I x = a.c * sign, y = b.c * sign;
        c += W(x) * b.c;
        for (int i = 0; i < 2; i++) {
            d[i] += W(y) * a.d[i];
            d[i + 2] += W(x) * b.d[i];
        }
        e += W(mag(x)) * b.e + W(mag(y)) * a.e + W(a.width()) * b.width();
    }
    Joint val() const {
        Joint z;
        z.c = down(c);
        for (int i = 0; i < 4; i++)
            z.d[i] = down(d[i]);
        z.e = up(e) + 5;
        z.guard();
        return z;
    }
};
struct Pair {
    Joint A, B, K[4], delta0, inv, W, base[2], support;
    I low, high;
    bool active;

    I zbad = 0, peak = -CAP;
    Pair(const Site &a, const Site &b, int sign) {
        auto x = put(a.x, 0), y = put(b.x, 2).times(sign);
        Joint dx = x - y, pp = put(a.P, 0), qq = put(b.P, 2);
        auto ds = sq(dx);
        delta0 = ds + pp + qq;
        I gap = max({I(0), a.pmin - b.pmax, b.pmin - a.pmax});
        I ax = max({I(0), dx.lo(), -dx.hi()});
        I axmax = max(mag(dx.lo()), mag(dx.hi()));
        I far = max({I(0), a.t.l - b.t.h, b.t.l - a.t.h});
        low = max({S, prod(ax, ax) + prod(gap, gap), prod(far, far),
                   delta0.lo() - 2 * up(::W(a.pmax) * b.pmax)});
        high = min(up(::W(axmax) * axmax) + up(::W(a.pmax + b.pmax) * (a.pmax + b.pmax)),
                   delta0.hi() + 2 * up(::W(a.pmax) * b.pmax));
        if (high < low)
            return;
        // For any positive c, the AM-GM inequality bounds the dot product by
        // (c * |w|^2 + |v|^2 / c)/2. Use a supporting plane in the two squared
        // radii and a tangent to the axial square. Every feasible z is >= support.
        I cr = quot(root(max(S / 1024, qq.c)), root(max(S / 1024, pp.c)));
        cr = clamp(cr, S / 16, 16 * S);
        auto ax0 = Joint::fixed(dx.c);
        support = (dx.times(2) - ax0) * ax0 + (Joint::fixed(S - cr)) * pp +
                  (Joint::fixed(S - quot(S, cr) - 1)) * qq;
        low = max(low, support.lo());
        if (high < low)
            return;
        auto vx = put(a.A, 0) - put(b.A, 2).times(sign);
        auto bp = put(a.B, 0), bq = put(b.B, 2);
        B = (bp + bq).half();
        A = dx * (vx - B * dx) + (bp - bq) * (pp - qq).half();
        for (int i = 0; i < 2; i++)
            base[i] = put(a.end[i], 0) + put(b.end[i], 2);
        active = !a.h.empty() && !b.h.empty();
        if (!active)
            return;
        Acc v[4];
        for (int j = 0; j < D.d; j++) {
            auto &f = D.feat[j];
            v[f.k].add(a.h[j], b.h[j], f.par ? sign : 1);
        }
        for (int k = 0; k < 4; k++)
            K[k] = v[k].val().times(2 * (D.m - 1));
        inv = (put(a.J, 0) * put(b.J, 2)).half();
        W = put(a.W, 0) * put(b.W, 2);
    }
    Joint kernel(I l, I h) const {
        if (!active)
            return {};
        Joint c = (delta0 - Joint::range(l, h)) * inv;
        auto bound = [](const Joint &q) {
            I a = max(q.lo(), -S), b = min(q.hi(), S);
            if (a > b)
                return Joint::fixed(0, S);
            return (b - a) < q.width() ? Joint::range(a, b) : q;
        };
        c = bound(c);
        Joint v = sq(c);
        Joint y = bound(v.times(2) - W);
        Joint z = bound((v.times(4) - W.times(3)) * c);
        return K[0] + c * K[1] + y * K[2] + z * K[3];
    }
    I constrained(const Joint &p, I h) const {
        I v = p.hi();
        if (v < limit || support.hi() <= h)
            return v;
        // Subtract nonnegative multiples of support - h. Only the sign of
        // the multipliers matters for correctness. Ratios target kinks.
        for (int i = 0; i < 4; i++) {
            I a = p.d[i], b = support.d[i];
            if (!a || !b || ((a > 0) != (b > 0)) || mag(a) > 64 * ::W(mag(b)))
                continue;
            I lambda = quot(mag(a), mag(b));
            Joint q = p - Joint::fixed(lambda) * (support - Joint::fixed(h));
            v = min(v, q.hi());
            if (v < limit)
                break;
        }
        return v;
    }
    I check(I l, I h) const {
        zvisits++;
        Joint psd = kernel(l, h);
        Joint aa = (B + A * Joint::fixed(quot(S, h))).times(D.m - 1);
        Joint ab = (B + A * Joint::fixed(quot(S, l) + 1)).times(D.m - 1);
        I hi = -CAP;
        for (int k = 1; k >= 0; k--) {
            auto t = attraction(l, h, k ? D.U : D.L);
            auto e = base[k] + psd;
            for (I f : {t.lo, t.hi}) {
                Joint z = Joint::fixed(f);
                hi = max({hi, constrained(e + aa * z, h), constrained(e + ab * z, h)});
            }
        }
        return hi;
    }
    bool range(I l, I h, int depth = 0) {
        I score = check(l, h);
        if (score < limit)
            return true;
        I o = l + (h - l) / 2;
        if (depth > 23 || h - l < 256)
            return false;
        if (depth >= 2 && (depth % 2 == 0 || score > limit + S / 6)) {
            I p = clamp(I(S * 25 / 16), l, h);
            if (p > l && p < h) {
                peak = check(p, p);
                zbad = p;
                if (peak >= limit)
                    return false;
            }
            peak = check(o, o);
            zbad = o;
            if (peak >= limit)
                return false;
        }
        if (h - l > S && l < 4 * S)
            o = l + S * 3 / 4;
        return range(l, o, depth + 1) && range(o, h, depth + 1);
    }
    bool clear() {
        if (low > high)
            return true;
        peak = check(low, low);
        zbad = low;
        if (peak >= limit)
            return false;
        if (low < 25 * S / 16 && high > 25 * S / 16) {
            zbad = 25 * S / 16;
            peak = check(zbad, zbad);
            if (peak >= limit)
                return false;
        }
        return range(low, high);
    }
    int axis(const Site &a, const Site &b) {
        I vi = quot(S, zbad);
        Joint p = B + A * Joint::fixed(vi);
        I s[4] = {a.t.h - a.t.l, a.t.v - a.t.u, b.t.h - b.t.l, b.t.v - b.t.u};
        I peakScore = -1;
        int axis = 0;
        for (int j = 0; j < 4; j++) {
            I v = mag(p.d[j]) + mag(base[1].d[j]) / 4;
            I w = (j % 2 == 1 ? s[j] * 2 : s[j]);
            I sc = v + w / 10;
            if (sc > peakScore) {
                peakScore = sc;
                axis = j;
            }
        }
        return axis;
    }
};
struct Cell {
    Site a;
    unique_ptr<Cell> children[2][2];
    Cell(Tile t) : a(t) {
        sites++;
    }
    Cell &child(int axis, int k) {
        auto &p = children[axis][k];
        if (!p)
            p = make_unique<Cell>(a.t.side(axis, k));
        return *p;
    }
};
void trace(const Tile &t) {
    printf("%.11f %.11f %.11f %.11f ", show(t.l), show(t.h), show(t.u), show(t.v));
}
bool walk(Cell &a, Cell &b, int sign, int depth = 0) {
    visits++;
    Pair node(a.a, b.a, sign);
    if (node.clear()) {
        leaf++;
        return true;
    }
    if (depth > 60) {
        printf("stopped %d ", depth);
        trace(a.a.t);
        trace(b.a.t);
        printf("sign %d z %f max %.12f\n", sign, show(node.zbad), show(node.peak));
        return false;
    }
    int i = node.axis(a.a, b.a);
    for (int j = 0; j < 2; j++) {
        bool ok = i < 2 ? walk(a.child(i, j), b, sign, depth + 1)
                        : walk(a, b.child(i - 2, j), sign, depth + 1);
        if (!ok)
            return false;
    }
    return true;
}
uint64_t tail_nodes = 0;
void tail(Tile box, int depth = 0) {
    need(depth < 40, "tail not proved");
    tail_nodes++;
    Site p(box);
    // For the other radius >= 7, q >= 7-r and its velocity is beta Q.
    Atom dl = p.A - D.beta * p.x, db = p.B - D.beta;
    auto val = [](Atom v) { return mag(v.c) + v.width(); };
    Atom diff = Atom::fixed(val(dl) + up(W(val(db)) * p.pmax));
    Atom iv = Atom::fixed(1 + quot(S, 7 * S - box.h));
    Atom cost = (D.lam[1] * sq(cube(iv)) * (D.beta + diff * iv)).times(D.m - 1);
    I bound = max(p.end[0].hi(), p.end[1].hi()) + S / 10000 + 1 + cost.hi();
    if (bound < limit)
        return;
    int i = box.h - box.l < box.v - box.u;
    for (int j = 0; j < 2; j++)
        tail(box.side(i, j), depth + 1);
}
#ifndef POINT_CONTROLS
int main(int argc, char **argv) {
    need(argc == 2);
    D.read(argv[1]);
    limit = 2 * S / D.m - S / 100000;
    vector<Tile> arr;
    for (int i = 0; i < D.n; i++) {
        auto l = D.R[i], h = i + 1 == D.n ? 7 * S : D.R[i + 1];
        for (I r = l; r < h; r += S / 4)
            for (I t = 0; t < S; t += S / 4)
                arr.push_back(Tile{i, r, min(h, r + S / 4), t, t + S / 4});
    }
    printf("tiles %zu n %d cap %.10f\n", arr.size(), D.m + 2, show(limit));
    fflush(stdout);
    need(D.R.back() == S * 9 / 2);
    if (D.m == 11) {
        need(D.L == DEN * 45 / 100 && D.U <= DEN * 102 / 100);
        need(D.beta.hi() <= 110 * S / 1000);
    } else {
        need(D.m <= 10 && D.beta.hi() <= 120 * S / 1000);
        need(D.L == DEN / 2 && D.U <= DEN * 120 / 100);
    }
    for (auto box : arr)
        if (box.band + 1 < D.n)
            tail(box);
    printf("tail nodes %lu\n", tail_nodes);
    fflush(stdout);
    I k = 0;
    long last = 0;
    for (size_t i = 0; i < arr.size(); i++)
        for (size_t j = i; j < arr.size(); j++) {
            if (arr[i].band == D.n - 1)
                continue;
            for (int sign : {1, -1}) {
                I index = k++;
                Cell one(arr[i]), two(arr[j]);
                bool ok = walk(one, two, sign);
                if (!ok || millis() - last >= 3000) {
                    printf("through %ld %zu %zu %d ", index, i, j, sign);
                    stat();
                    last = millis();
                }
                if (!ok)
                    return 1;
            }
        }
    need(k == 11932 && 2 * leaf == visits + k, "incomplete tree");
    printf("total %ld ", k);
    stat();
    return 0;
}
#endif
