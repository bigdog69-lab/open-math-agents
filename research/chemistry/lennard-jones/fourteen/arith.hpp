#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>

namespace cert {
using I = std::int64_t;
using W = __int128_t;
constexpr int shift = 39;
constexpr I Q = I(1) << shift;
constexpr I cap = I(1) << 58;
[[noreturn]] inline void fail(const char *msg) {
    std::cerr << "check failed: " << msg << '\n';
    std::abort();
}
inline void check(bool ok, const char *msg) {
    if (!ok)
        fail(msg);
}
inline I fit(W a) {
    check(-cap < a && a < cap, "fixed point range");
    return I(a);
}
inline I mag(I a) {
    return a < 0 ? -a : a;
}
inline I low(W n) {
    return fit(n >> shift);
}
inline I up(W n) {
    return fit((n + Q - 1) >> shift);
}
inline I mul(I a, I b) {
    return low(W(a) * b);
}
inline I upper(I a, I b) {
    return up(W(a) * b);
}
inline I pos_div(I a, I b) {
    check(a >= 0 && b > 0, "nonnegative quotient");
    return fit((W(a) * Q + b - 1) / b);
}

// c + d*xi + z*eta + error, |xi|, |eta| <= 1 and |error| <= e.
// Every component is in units of 1/Q. No floating-point operations.
struct A {
    I c, d, z, e;
    static A make(I c, I d = 0, I z = 0, I e = 0) {
        check(e >= 0 && W(mag(c)) + mag(d) + mag(z) + e < cap, "affine range");
        return {c, d, z, e};
    }
    static A from(I v) { return make(fit(v), 0, 0, 1); }
    static A range(I lo, I hi) {
        check(lo <= hi, "ordered interval");
        I mid = lo + (hi - lo) / 2;
        return make(mid, 0, 0, hi - mid);
    }
    static A axis(I lo, I hi, bool first) {
        check(lo <= hi && ((hi - lo) & 1) == 0, "dyadic half widths");
        I r = (hi - lo) / 2;
        return make(lo + r, first ? r : 0, first ? 0 : r);
    }
    I width() const { return mag(d) + mag(z) + e; }
    I absmax() const { return mag(c) + width(); }
    I at(I x, I y) const { return c + x * d + y * z + e; }
    friend A operator+(A l, A r) { return make(l.c + r.c, l.d + r.d, l.z + r.z, l.e + r.e); }
    friend A operator-(A l, A r) { return make(l.c - r.c, l.d - r.d, l.z - r.z, l.e + r.e); }
    friend A operator*(A l, A r) {
        return make(mul(l.c, r.c), low(W(l.d) * r.c + W(l.c) * r.d),
                    low(W(l.z) * r.c + W(l.c) * r.z),
                    up(W(mag(l.c)) * r.e + W(mag(r.c)) * l.e + W(l.width()) * r.width()) + 3);
    }
    A twice() const { return *this + *this; }
    // This operation is used only with a separate proof that x>=1.
    A inverse() const {
        check(c >= Q, "inverse centre");
        const I x = fit(W(Q) * Q / c);
        const I x2 = mul(x, x);
        I r = width(), lo = std::max(Q, c - r);
        I rem = upper(upper(x2 + 3, r), pos_div(r, lo));
        A f = make(x, -mul(x2, d), -mul(x2, z), 3 + upper(3, r) + upper(x2, e) + rem);
        I a = fit(W(Q) * Q / (c + r)), b = pos_div(Q, lo);
        A g = range(a, b);
        return f.width() <= g.width() * 2 ? f : g;
    }
    A bounded(I bound) const {
        if (width() >= bound)
            return make(0, 0, 0, bound);
        return *this;
    }
};
const A one = A::make(Q), half = A::make(Q / 2);

struct Tables {
    static constexpr int n = 10;
    std::array<std::vector<std::array<I, n + 1>>, 4> t;
    void read(std::istream &in) {
        I q, degree;
        check(bool(in >> q >> degree) && q == Q && degree == n, "Taylor header");
        for (auto &block : t) {
            int count;
            check(bool(in >> count) && count > 0 && count < 20000, "table size");
            block.resize(count);
        }
        for (auto &block : t)
            for (auto &row : block)
                for (I &x : row) {
                    check(bool(in >> x) && x >= -3 * Q && x <= 3 * Q, "Taylor data");
                }
        in >> std::ws;
        check(in.eof(), "trailing Taylor data");
    }

    // Input x in units of 1/Q. Horner rounding, coefficient enclosure
    // and Taylor remainder cost <= 40 units for values, <= 1024 for derivatives.
    std::pair<I, I> eval(int b, I x) const {
        const I h = b ? 4 * Q : Q / 4;
        check(x >= 0 && x < 2 * h * I(t[b].size()), "Taylor argument");
        int j = int(x / (2 * h));
        const auto &row = t[b][j];
        I y = x - (2 * j + 1) * h; // signed, magnitude at most h
        int bits = b ? shift + 2 : shift - 2;
        I p = row[n], dv = 0;
        for (int k = n - 1; k >= 0; --k) {
            dv = fit((W(dv) * y >> bits) + p);
            p = fit((W(p) * y >> bits) + row[k]);
        }
        return {p, b ? (dv >> 2) : fit(W(dv) * 4)};
    }
    static A tangent(A x, I value, I derivative, I ve, I de, I second) {
        I r = x.width();
        I rem = upper(upper(second, r), r);
        I err = ve + up(W(de) * r + W(mag(derivative)) * x.e) + (rem + 1) / 2 + 2;
        return A::make(value, mul(x.d, derivative), mul(x.z, derivative), err);
    }
    A phi(int b, A x) const {
        auto [p, g] = eval(b, x.c);
        I l = std::max(I(0), x.c - x.width());
        if (b == 0) {
            // exp(-x) is decreasing on nonnegative arguments.
            I v = std::min(Q, eval(0, l).first + 40);
            if (x.width() >= 2 * Q)
                return A::range(0, v);
            return tangent(x, p, g, 40, 1024, v).bounded(v);
        }
        // 4 x Phi'' + 2 b Phi' + Phi = 0.
        I a = 4 * b * (b + 2);
        I second = (Q + a - 1) / a;
        if (l > 0 && 2 * l > a * Q)
            second = pos_div(Q, 2 * l);
        if (x.width() > 8 * Q && W(upper(second, x.width())) * x.width() >= W(2) * Q * Q)
            return A::make(0, 0, 0, Q);
        return tangent(x, p, g, 40, 1024, second).bounded(Q);
    }
    std::pair<A, A> trig(A x) const {
        I a = mul(x.c, x.c);
        I c = eval(1, a).first;
        I s = mul(x.c, eval(3, a).first);
        I e = 42 + upper(mag(x.c), 42);
        if (x.width() >= 2 * Q) {
            auto B = A::make(0, 0, 0, Q);
            return {B, B};
        }
        return {tangent(x, c, -s, 42, e, Q).bounded(Q), tangent(x, s, c, e, 42, Q).bounded(Q)};
    }
};

} // namespace cert
