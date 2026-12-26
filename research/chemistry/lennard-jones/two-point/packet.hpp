#pragma once
#include "affine.hpp"
#include <vector>
#include <string>
#include <fstream>
#include <memory>
using Poly = array<Atom, 4>;
struct Feature {
    int k, par;
    Atom amplitude;
    vector<Poly> data;
};
constexpr I DEN = 100000000;
struct Data {
    int m, n, d;
    I L, U;
    Atom lam[2];
    vector<I> R;
    vector<array<Poly, 2>> field;
    vector<Feature> feat;
    Atom beta;
    void read(string path) {
        ifstream f(path);
        I denom;
        need(bool(f >> m >> n >> d >> L >> U >> denom));
        need(m >= 8 && m <= 12 && n >= 2 && n < 24 && d <= 500 && d >= 0 && denom == DEN);
        need(0 < L && L < U && U <= 2 * DEN);
        lam[0] = Atom::ratio(L, DEN);
        lam[1] = Atom::ratio(U, DEN);
        R.resize(n);
        for (int i = 0; i < n; i++) {
            I v;
            need(bool(f >> v) && v > 0 && v <= 384);
            R[i] = v * (S / 64);
            need(i == 0 ? R[i] == S : R[i] > R[i - 1]);
        }
        auto get = [&]() {
            I x;
            need(bool(f >> x) && -2 * DEN <= x && x <= 2 * DEN);
            return x ? Atom::ratio(x, DEN) : Atom{};
        };
        field.resize(n);
        for (auto &radial : field)
            for (auto &p : radial)
                for (auto &a : p)
                    a = get();
        beta = field.back()[0][0];
        need(beta.c == field.back()[1][0].c && beta.lo() > 0 && beta.hi() < S / 4);
        for (auto &p : field.back())
            for (int j = 1; j < 4; j++)
                need(p[j].c == 0);
        feat.resize(d);
        for (auto &a : feat) {
            I w;
            need(bool(f >> a.k >> a.par >> w));
            need(a.k >= 0 && a.k <= 3 && (a.par == 0 || a.par == 1) && w > 0 && w <= DEN);
            I lo = quot(w, DEN);
            a.amplitude = Atom::range(root(lo), 1 + root(lo + 1));
            a.data.resize(n);
            for (int i = 0; i + 1 < n; i++)
                for (auto &t : a.data[i])
                    t = get();
        }
        string x;
        need(!(f >> x) && f.eof());
    }
};
Data D;
Atom force(Atom z, Atom l) {
    Atom i = z.inv(), a = cube(i);
    return i * a * (l - (Atom::fixed(S) + l) * a);
}
struct Tile {
    int band;
    I l, h, u, v;
    Tile side(int dim, int k) const {
        Tile t = *this;
        if (dim == 0)
            (k ? t.l : t.h) = (l + h) / 2;
        else
            (k ? t.u : t.v) = (u + v) / 2;
        need(t.l < t.h && t.u < t.v);
        return t;
    }
};
struct Site {
    Tile t;
    Atom x, P, A, B, W, J, end[2], add;
    vector<Atom> h;
    I pmin, pmax;
    Site(Tile box) : t(box) {
        int i = t.band;
        Atom r = Atom::variable(0, t.l, t.h);
        Atom q = Atom::variable(1, t.u, t.v);
        auto y = q.times(2) - Atom::fixed(S);
        bool outside = i + 1 == D.n;
        auto theta =
            outside ? Atom{} : (r - Atom::fixed(D.R[i])) * Atom::ratio(S, D.R[i + 1] - D.R[i]);
        const Atom one = Atom::fixed(S), half = Atom::fixed(S / 2);
        auto val = [&](const Poly &a, const Poly &b) {
            auto co = [&](int j) { return a[j] + theta * (b[j] - a[j]); };
            // cubic Chebyshev polynomial evaluated by Horner's rule
            return ((co(3).times(4) * y + co(2).times(2)) * y + co(1) - co(3).times(3)) * y +
                   co(0) - co(2);
        };
        x = (r + half) * q;
        P = sq(r) - sq(x - half);
        J = r.inv();
        W = P * sq(J);
        need(P.hi() >= 0);
        pmin = root(max(I(0), P.lo()));
        pmax = root(P.hi()) + 1;
        A = x * (outside ? D.beta : val(D.field[i][0], D.field[i + 1][0]));
        B = outside ? D.beta : val(D.field[i][1], D.field[i + 1][1]);
        if (!outside) {
            h.reserve(D.feat.size());
            Atom norms[4];
            for (auto &f : D.feat) {
                Atom v = val(f.data[i], f.data[i + 1]) * f.amplitude;
                if (f.par)
                    v = v * q;
                h.push_back(v);
                norms[f.k] = norms[f.k] + sq(v);
            }
            add = ((norms[3] * W + norms[2]) * W + norms[1]) * W + norms[0];
        }
        for (int b = 0; b < 2; b++) {
            end[b] = force(sq(r), D.lam[b]) * ((x - half) * (A - half) + B * P) +
                     force(sq(r) + x.times(2), D.lam[b]) * ((x + half) * (A + half) + B * P) + add;
        }
    }
};
struct Span {
    I lo, hi;
};
Span attraction(I q, I z, I lam) {
    // Enclose f_lambda(x)*x for q <= x <= z, using a concave quadratic
    // in u=x^(-3). The endpoints may differ from exact values by one tick.
    I il = quot(S, z), ih = quot(S, q) + 1;
    I a = prod(prod(il, il), il), b = up(W(ih) * up(W(ih) * ih));
    I mid = clamp(quot(lam, 2 * (DEN + lam)), a, b);
    auto phi = [&](I x) { return fit((W(lam) * S - W(DEN + lam) * x) / DEN); };
    return {min(prod(a, phi(a)), prod(b, phi(b))) - 8, prod(mid, phi(mid)) + 8};
}
