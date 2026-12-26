#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
using namespace std;

using I = int64_t;
using W = __int128_t;
constexpr unsigned SHIFT = 39;
constexpr I S = I(1) << SHIFT;
constexpr I CAP = I(1) << 58;
[[noreturn]] inline void fail(const char *s) {
    fprintf(stderr, "%s\n", s);
    abort();
}
inline void need(bool b, const char *s = "invariant") {
    if (!b)
        fail(s);
}
inline I fit(W n) {
    need(n > -CAP && n < CAP, "magnitude");
    return I(n);
}
inline I mag(I a) {
    return a < 0 ? -a : a;
}
inline I down(W x) {
    return fit(x >> SHIFT);
}
inline I up(W x) {
    return fit((x + S - 1) >> SHIFT);
}
inline I prod(I x, I y) {
    return down(W(x) * y);
}
inline I quot(I x, I y) {
    need(y > 0);
    return fit((W(x) * S - (x < 0 ? y - 1 : 0)) / y);
}
inline I root(I x) {
    need(x >= 0 && x < CAP);
    W a = W(x) * S;
    I k = I(sqrt((double)a));
    while (W(k) * k > a)
        --k;
    while (W(k + 1) * (k + 1) <= a)
        ++k;
    return k;
}
inline double show(I x) {
    return x / (double)S;
}
// Affine form c + sum d_i t_i around zero, t_i in [-1,1], absolute error e.
// Initial and returned values have |c| < CAP and e + sum |d_i| < CAP.
template <int N> struct Form {
    I c = 0;
    array<I, N> d{};
    I e = 0;
    I slope() const {
        I u = 0;
        for (I a : d)
            u += mag(a);
        return u;
    }
    I width() const {
        return e + slope();
    }
    I lo() const {
        return c - width();
    }
    I hi() const {
        return c + width();
    }
    void guard() const {
        need(c > -CAP && c < CAP && width() < CAP && e >= 0, "box overflow");
    }
    static Form fixed(I c, I e = 0) {
        Form f;
        f.c = c;
        f.e = e;
        f.guard();
        return f;
    }
    static Form ratio(I x, I y) {
        return fixed(quot(x, y), 1);
    }
    static Form range(I a, I b) {
        need(a <= b);
        I m = (a + b) >> 1;
        return fixed(m, b - m);
    }
    static Form variable(int i, I a, I b) {
        need(a <= b && i >= 0 && i < N);
        I w = (b - a) >> 1;
        auto f = fixed(a + w, (b - a) & 1);
        f.d[i] = w;
        f.guard();
        return f;
    }
    friend Form operator+(const Form &a, const Form &b) {
        Form v;
        v.c = a.c + b.c;
        v.e = a.e + b.e;
        for (int i = 0; i < N; i++)
            v.d[i] = a.d[i] + b.d[i];
        v.guard();
        return v;
    }
    friend Form operator-(const Form &a, const Form &b) {
        Form v;
        v.c = a.c - b.c;
        v.e = a.e + b.e;
        for (int i = 0; i < N; i++)
            v.d[i] = a.d[i] - b.d[i];
        v.guard();
        return v;
    }
    friend Form operator*(const Form &a, const Form &b) {
        Form v;
        v.c = prod(a.c, b.c);
        for (int i = 0; i < N; i++)
            v.d[i] = down(W(a.d[i]) * b.c + W(a.c) * b.d[i]);
        v.e = up(W(mag(a.c)) * b.e + W(mag(b.c)) * a.e + W(a.width()) * b.width()) + N + 1;
        v.guard();
        return v;
    }
    Form times(I n) const {
        need(mag(n) <= 256);
        Form v;
        v.c = fit(W(c) * n);
        for (int i = 0; i < N; i++)
            v.d[i] = fit(W(d[i]) * n);
        v.e = fit(W(e) * mag(n));
        v.guard();
        return v;
    }
    Form half() const {
        Form v;
        v.c = c >> 1;
        v.e = (e + 1 + N + 1) >> 1;
        for (int i = 0; i < N; i++)
            v.d[i] = d[i] >> 1;
        v.guard();
        return v;
    }
    Form inv() const {
        const I h = width();
        need(c > h && c - h >= S / 32, "reciprocal");
        // 1/(c+x) = 1/c - x/c² + x²/(c²(c+x)).
        I ic = quot(S, c), ic2 = prod(ic, ic);
        I imax = up(W(ic + 1) * (ic + 1));
        Form v;
        v.c = ic;
        for (int i = 0; i < N; i++)
            v.d[i] = prod(-d[i], ic2);
        I rem = up(W(h) * h);
        rem = up(W(rem) * (1 + quot(S, c - h)));
        v.e = up(W(imax) * (rem + e) + W(imax - ic2) * slope()) + N + 1;
        v.guard();
        return v;
    }
};
template <class A> A sq(const A &a) {
    return a * a;
}
template <class A> A cube(const A &a) {
    return sq(a) * a;
}
using Atom = Form<2>;
using Joint = Form<4>;
Joint put(const Atom &a, int offset) {
    Joint b;
    b.c = a.c;
    b.e = a.e;
    b.d[offset] = a.d[0];
    b.d[offset + 1] = a.d[1];
    return b;
}
