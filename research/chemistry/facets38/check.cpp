// Bounding the facet count of orbit Voronoi cells in three dimensions.
// Compile as C++17 with __int128 and assertions. Input from cover.py.
// The proof uses signs of integers only. Search order affects running time.
#ifdef NDEBUG
#error "The checker requires assertions."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Z = long long;
using Big = __int128;
using P = array<int, 3>;
using M = array<P, 3>;
using Op = pair<M, P>;
using Tet = array<P, 4>;
int S = 12 * 512;
constexpr M I{{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
int n, ng, dim, N, nroot;
vector<Op> group;
map<M, M> inverses;
P operator+(P x, P y) {
    for (int i = 0; i < 3; i++)
        x[i] += y[i];
    return x;
}
P operator-(P x, P y) {
    for (int i = 0; i < 3; i++)
        x[i] -= y[i];
    return x;
}
P operator*(int a, P x) {
    for (int &u : x)
        u *= a;
    return x;
}
int dot(P x, P y) {
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2];
}
P operator*(M g, P p) {
    return {dot(g[0], p), dot(g[1], p), dot(g[2], p)};
}
M operator+(M a, M b) {
    for (int i = 0; i < 3; i++)
        a[i] = a[i] + b[i];
    return a;
}
P operator*(Op g, P p) {
    return g.first * p + g.second;
}
Op inv(Op g) {
    M h = inverses.at(g.first);
    return {h, h * (-1 * g.second)};
}
bool hex() {
    return n >= 147 && n < 195;
}
Z det(P a, P b, P c) {
    return Z(a[0]) * (Z(b[1]) * c[2] - Z(b[2]) * c[1]) + Z(a[1]) * (Z(b[2]) * c[0] - Z(b[0]) * c[2]) +
           Z(a[2]) * (Z(b[0]) * c[1] - Z(b[1]) * c[0]);
}
struct Co {
    Z d, x, y, z;
    bool valid(int t) const { return t * d >= 0 && t * x >= 0 && t * y >= 0 && t * z >= 0; }
};
Co cofs(P a, P b, P c, P v) {
    return {det(a, b, c), det(v, b, c), det(a, v, c), det(a, b, v)};
}
long long nodes = 0, certs = 0, tries = 0, tests = 0, miss = 0, limit = 200000;
constexpr int target = 38;
int depth, neighbors;
bool deep = false;
// Case selection affects the budget for the graph search only.
int graphSize(int d) {
    if (deep) {
        if (d == 10 || d >= depth)
            return d <= 10 ? 15 : 20;
    } else if (d == 9 || d == 12 || d >= depth)
        return d <= 9 ? 14 : (d <= 12 ? 20 : 23);
    return 0;
}
int hist[40]{};
// left contains indices into sites. A candidate is a group element,
// including its complete integer shift. back denotes the inverse index.
// cls and cap implement the translation parity and horizontal bounds.
struct Site {
    Op op;
    int back, cls, cap;
};
vector<Site> sites;
vector<int> bins;
// For fixed metric B and witness X, power difference equals
// b - 2 a^t B X. Both a and b are affine in the orbit parameter.
// Slots 0..3 refer to vertices. Slot 4 is their sum.
struct Form {
    P a[5]{};
    Z b[5][3]{};
    int index;
    Form(int ind, const Tet &T, const vector<M> &mats) : index(ind) {
        Op g = sites[ind].op;
        for (int i = 0; i < 4; i++) {
            P p = T[i], q = g * p;
            a[i] = q - p;
            for (int t : a[i])
                assert(abs(t) <= 3 * S);
            a[4] = a[4] + a[i];
            for (int l = 0; l < dim; l++) {
                P h = mats[l] * a[i], w = q + p;
                for (int r = 0; r < 3; r++)
                    b[i][l] += Z(h[r]) * w[r];
                b[4][l] += b[i][l];
            }
        }
    }
};
Big gap(Co e, const Form &a, const Form &b, const Form &c, const Form &v, int i, int l) {
    return Big(e.d) * v.b[i][l] - Big(e.x) * a.b[i][l] - Big(e.y) * b.b[i][l] - Big(e.z) * c.b[i][l];
}
// Cramer's rule in three dimensions. First rule out triples cheaply
// at the barycentre and at individual vertices. The definitive test
// expands homogeneous polynomials in all four barycentric weights.
using Mask = __uint128_t;
struct Req {
    Big f[105]{};
    Mask neg = 0, pos = 0;
    int i, j, k, v;
};
vector<Req> req;
bool force = false;
void storeReq(Big (&q)[3][101], int t, int i, int j, int k, int v) {
    Req a{};
    int h = 0;
    for (int l = 0; l < dim; l++)
        for (int p = 0; p <= 100; p++)
            if (p % 5 + p / 5 % 5 + p / 25 <= 4) {
                Big z = t * q[l][p];
                if (z < 0)
                    a.neg |= Mask(1) << h;
                if (z > 0)
                    a.pos |= Mask(1) << h;
                a.f[h++] = z;
            }
    assert(h == 35 * dim);
    if (!a.pos && a.neg)
        return;
    if (__builtin_popcountll((unsigned long long)a.neg) +
            __builtin_popcountll((unsigned long long)(a.neg >> 64)) >
        52)
        return;
    a.i = i;
    a.j = j;
    a.k = k;
    a.v = v;
    req.push_back(a);
}
bool larger(Big a, Big b, Big c, Big d) {
    // a / b > c / d with nonnegative numerators and positive denominators.
    Mask e, f;
    if (!__builtin_mul_overflow(Mask(a), Mask(d), &e) && !__builtin_mul_overflow(Mask(b), Mask(c), &f))
        return e > f;
    if (a / b != c / d)
        return a / b > c / d;
    a %= b;
    c %= d;
    if (!a || !c)
        return a > c;
    return larger(d, c, b, a);
}
bool conflict(const Req &a, const Req &b) {
    if ((a.neg & ~b.pos) || (b.neg & ~a.pos))
        return false;
    Big u = 0, v = 1, x = 0, y = 1;
    for (int i = 0; i < 35 * dim; i++) {
        Big z = a.f[i], w = b.f[i];
        if (z < 0 && larger(-z, w, u, v)) {
            u = -z;
            v = w;
        }
        if (w < 0 && larger(-w, z, x, y)) {
            x = -w;
            y = z;
        }
        if (u && x && larger(u, v, y, x))
            return false;
    }
    return true;
}
bool cert(const Form &a, const Form &b, const Form &c, const Form &v) {
    tries++;
    Co d = cofs(a.a[4], b.a[4], c.a[4], v.a[4]);
    int t = d.d < 0 ? -1 : 1;
    if (!d.d || !(d.x || d.y || d.z) || !d.valid(t))
        return false;
    for (int l = 0; l < dim; l++)
        if (!force && t * gap(d, a, b, c, v, 4, l) < 0)
            return false;
    for (int i = 0; i < 4; i++) {
        Co e = cofs(a.a[i], b.a[i], c.a[i], v.a[i]);
        if (!e.valid(t))
            return false;
        for (int l = 0; l < dim; l++)
            if (!force && t * gap(e, a, b, c, v, i, l) < 0)
                return false;
    }
    tests++;
    // Count occurrences of vertices 1,2,3 as base-five digits.
    // The degree determines the remaining count for vertex zero.
    constexpr int s[4] = {0, 1, 5, 25};
    Co w[76]{};
    Big q[3][101]{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++) {
                Co &e = w[s[i] + s[j] + s[k]];
                e.d += det(a.a[i], b.a[j], c.a[k]);
                e.x += det(v.a[i], b.a[j], c.a[k]);
                e.y += det(a.a[i], v.a[j], c.a[k]);
                e.z += det(a.a[i], b.a[j], v.a[k]);
            }
    for (int i = 0; i <= 75; i++) {
        Co e = w[i];
        if (!e.valid(t))
            return false;
        if (!(e.d || e.x || e.y || e.z))
            continue;
        for (int l = 0; l < dim; l++)
            for (int j = 0; j < 4; j++)
                q[l][i + s[j]] += gap(e, a, b, c, v, j, l);
    }
    if (force) {
        storeReq(q, t, a.index, b.index, c.index, v.index);
        return false;
    }
    for (int l = 0; l < dim; l++)
        for (Big r : q[l])
            if (r * t < 0)
                return false;
    certs++;
    return true;
}
vector<array<int, 8>> tests2;
int flo(int i) {
    return i >= 0 ? i / S : -1 - (-i - 1) / S;
}
int separation(int a, int b, int c, int d) {
    return max({0, flo(a) - flo(d - 1), flo(c) - flo(b - 1)});
}
bool crosses(Op g, const Tet &T) {
    for (auto [h, k, t, u, j, o, r, v] : tests2) {
        int a = 100 * S, b = -100 * S, c = 100 * S, d = -100 * S, e = 100 * S, f = -100 * S, l = 100 * S,
            m = -100 * S;
        for (P p : T) {
            P q = g * p;
            int x = h * p[0] + k * p[1] + t * p[2] - u, y = j * p[0] + o * p[1] + r * p[2] - v;
            int X = h * q[0] + k * q[1] + t * q[2] - u, Y = j * q[0] + o * q[1] + r * q[2] - v;
            a = min(a, x);
            b = max(b, x);
            c = min(c, X);
            d = max(d, X);
            e = min(e, y);
            f = max(f, y);
            l = min(l, Y);
            m = max(m, Y);
        }
        assert(a < b && c < d && e < f && l < m);
        if (separation(a, b, c, d) + separation(e, f, l, m) > 2)
            return false;
    }
    return true;
}

bool flat(Op g) {
    return n < 195 && g.first[2][2] == 1 && g.second[2] == 0;
}
// Compare against unit translations, and (1,1,0) in the triangular net.
// Equality on a facet forces exactly the corresponding translation.
bool possible(Op g, const Tet &T) {
    bool neg[4]{}, pos[4]{};
    for (P p : T) {
        P w = g * p - p;
        int r[4] = {hex() ? 2 * w[0] - w[1] : 2 * w[0], hex() ? 2 * w[1] - w[0] : 2 * w[1], 2 * w[2],
                    w[0] + w[1]};
        for (int i = 0; i < (hex() ? 4 : 3); i++) {
            neg[i] |= r[i] > -2 * S;
            pos[i] |= r[i] < 2 * S;
        }
    }
    for (int i = 0; i < (hex() ? 4 : 3); i++)
        if (!neg[i] || !pos[i]) {
            P a = i == 3 ? P{1, 1, 0} : I[i];
            if (!all_of(T.begin(), T.end(), [&](P p) { return g * p - p == S * a; }) &&
                !all_of(T.begin(), T.end(), [&](P p) { return g * p - p == (-S) * a; }))
                return false;
        }
    return crosses(g, T);
}
const M NEG{{{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}}};
// In a generic orbit each conjugacy class of central inversions
// can give only one facet. If a third operation fixes a centre,
// neither p nor its opposite can win the strict comparison.
Op inversionClass(Op g) {
    assert(g.first == NEG);
    Op lo = g;
    for (int &e : lo.second)
        e = (e % (2 * S) + 2 * S) % (2 * S);
    P orig = lo.second;
    for (auto h : group) {
        P k = h.first * orig + 2 * h.second;
        for (int &e : k)
            e = (e % (2 * S) + 2 * S) % (2 * S);
        if (k == orig && h.first != I && h.first != NEG)
            return {I, P{}};
        lo.second = min(lo.second, k);
    }
    return lo;
}
Op parity(Op g) {
    if (g.first == NEG)
        return inversionClass(g);
    P y = {3 * S, 3 * S, 3 * S};
    for (auto h : group)
        if (h.first == I) {
            P u = g.second - 2 * h.second;
            for (int &x : u)
                x = (x % (2 * S) + 2 * S) % (2 * S);
            y = min(y, u);
        }
    return {g.first, y};
}
vector<int> init(const Tet &T) {
    sites.clear();
    map<Op, int> tab, buck;
    for (auto g : group)
        for (int i = -4; i <= 4; i++)
            for (int j = -4; j <= 4; j++)
                for (int k = -4; k <= 4; k++) {
                    Op o = {g.first, g.second + S * P{i, j, k}};
                    if (!possible(o, T) || !possible(inv(o), T))
                        continue;
                    if (all_of(T.begin(), T.end(), [&](P p) { return o * p == p; }))
                        continue;
                    Op cls = parity(o);
                    if (o.first != I && o != inv(o) && cls == parity(inv(o)))
                        continue;
                    if (cls == Op{I, P{}})
                        continue;
                    if (flat(o))
                        cls = Op{};
                    if (!buck.count(cls)) {
                        int r = buck.size();
                        buck[cls] = r;
                    }
                    assert(!tab.count(o));
                    tab[o] = sites.size();
                    sites.push_back({o, -1, buck.at(cls), flat(o) ? 6 : o.first == I ? 2 : 1});
                }
    vector<int> u;
    bins.resize(buck.size());
    for (Site &s : sites) {
        s.back = tab.at(inv(s.op));
        u.push_back(u.size());
    }
    return u;
}
Z len(P x, M A) {
    P y = A * x;
    Z z = 0;
    for (int i = 0; i < 3; i++)
        z += Z(x[i]) * y[i];
    return z;
}
using Rank = pair<Z, int>;
// In the two-scale case we can also match the vertical square
// difference exactly as a fourth component. Then only the horizontal
// gap must be nonnegative. The two degrees here are four and five.
struct Four {
    P a;
    Z bh, bv;
};
struct Form4 {
    Four e[5];
    Form4(const Form &f, const Tet &T) {
        for (int i = 0; i <= 4; i++)
            e[i] = {f.a[i], 0, 0};
        for (int i = 0; i < 4; i++) {
            P a = f.a[i], r = 2 * T[i] + a;
            auto &m = e[i];
            m.bv = Z(a[2]) * r[2];
            m.bh = Z(a[0]) * r[0] + Z(a[1]) * r[1];
            if (hex())
                m.bh = 2 * m.bh - Z(a[0]) * r[1] - Z(a[1]) * r[0];
            e[4].bv += m.bv;
            e[4].bh += m.bh;
        }
    }
};
Big det4(Four a, Four b, Four c, Four h) {
    Co v = cofs(a.a, b.a, c.a, h.a);
    return Big(v.d) * h.bv - Big(v.x) * a.bv - Big(v.y) * b.bv - Big(v.z) * c.bv;
}
struct Cof4 {
    Big d, x, y, z, w;
    bool valid(int s) const {
        return d * s >= 0 && x * s >= 0 && y * s >= 0 && z * s >= 0 && w * s >= 0;
    }
    Big gap(Four a, Four b, Four c, Four h, Four v) const {
        return d * v.bh - x * a.bh - y * b.bh - z * c.bh - w * h.bh;
    }
};
long long calls4, tests4, found4;
bool cert4(const Form4 &a, const Form4 &b, const Form4 &c, const Form4 &h, const Form4 &v) {
    calls4++;
    int s = 0;
    for (int i = 4; i >= 0; i--) {
        Four A = a.e[i], B = b.e[i], C = c.e[i], H = h.e[i], V = v.e[i];
        Big D = det4(A, B, C, H);
        if (i == 4) {
            if (!D)
                return false;
            s = D < 0 ? -1 : 1;
        }
        if (D * s < 0)
            return false;
        Big x = det4(V, B, C, H);
        if (s * x < 0)
            return false;
        Big y = det4(A, V, C, H);
        if (s * y < 0)
            return false;
        Big z = det4(A, B, V, H);
        if (s * z < 0)
            return false;
        Big w = det4(A, B, C, V);
        if (s * w < 0)
            return false;
        if (i == 4 && !(x || y || z || w))
            return false;
        Cof4 e{D, x, y, z, w};
        if (s * e.gap(A, B, C, H, V) < 0)
            return false;
    }
    tests4++;
    constexpr int key[4] = {0, 1, 6, 36};
    Cof4 coeff[145]{};
    Big diff[181]{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                for (int r = 0; r < 4; r++) {
                    auto &e = coeff[key[i] + key[j] + key[k] + key[r]];
                    Four A = a.e[i], B = b.e[j], C = c.e[k], H = h.e[r];
                    e.d += det4(A, B, C, H);
                    e.x += det4(v.e[i], B, C, H);
                    e.y += det4(A, v.e[j], C, H);
                    e.z += det4(A, B, v.e[k], H);
                    e.w += det4(A, B, C, v.e[r]);
                }
    for (int i = 0; i <= 144; i++) {
        auto &e = coeff[i];
        if (!e.valid(s))
            return false;
        if (!(e.d || e.x || e.y || e.z || e.w))
            continue;
        for (int j = 0; j < 4; j++)
            diff[i + key[j]] += e.gap(a.e[j], b.e[j], c.e[j], h.e[j], v.e[j]);
    }
    for (Big d : diff)
        if (s * d < 0)
            return false;
    found4++;
    return true;
}
// Another necessary test for an open parameter tetrahedron.
// Upper/lower bounds of powers on a box of possible Voronoi witnesses.
struct Pol {
    P a;
    Z b, r;
    Pol(const Form &v, int k, int l, M A) {
        a = (-2) * (A * v.a[k]);
        b = v.b[k][l];
        r = abs(a[0]) + abs(a[1]) + abs(a[2]);
    }
    Z at(P u) const { return b + Z(a[0]) * u[0] + Z(a[1]) * u[1] + Z(a[2]) * u[2]; }
};
struct Mesh {
    vector<vector<Pol>> polys;
    vector<bool> can;
    vector<int> stack[11];
    bool accept(int i, const vector<int> &V, P u, int r) {
        for (int j : V)
            if (i != j) {
                bool good = false;
                for (int k = 0; k < 4 * dim; k++) {
                    const auto &a = polys[j][k];
                    const auto &b = polys[i][k];
                    P y = a.a - b.a;
                    if (a.at(u) - b.at(u) + Z(r) * (abs(y[0]) + abs(y[1]) + abs(y[2])) > 0) {
                        good = true;
                        break;
                    }
                }
                if (!good)
                    return false;
            }
        return true;
    }
    void visit(P u, int r, int d, const vector<int> &prev) {
        auto &active = stack[d];
        active.clear();
        bool need = false;
        for (int i : prev) {
            bool high = false, low = false, below = false, above = false;
            for (auto &p : polys[i]) {
                Z a = p.at(u), b = Z(r) * p.r;
                high |= (a + b > 0);
                low |= (a - b < 0);
                above |= (a - b > 0);
                below |= (a + b < 0);
                if (high && low)
                    break;
            }
            if (!high && below)
                return;
            if (low || !above) {
                active.push_back(i);
                if (!can[i])
                    need = true;
            }
        }
        if (!need)
            return;
        if (d == 0) {
            for (int i : active)
                if (!can[i] && accept(i, active, u, r))
                    can[i] = true;
            return;
        }
        assert(r % 2 == 0);
        r /= 2;
        for (int t = 0; t < 8; t++) {
            P v = u;
            for (int j = 0; j < 3; j++)
                v[j] += (t >> j & 1) ? r : -r;
            visit(v, r, d - 1, active);
        }
    }
    int run(const vector<int> &ids, const Tet &T, const vector<M> &H, int d) {
        can.resize(sites.size());
        polys.resize(sites.size());
        for (int i : ids) {
            Form v(i, T, H);
            assert(dim == 1 && H[0] == I && d >= 0 && d <= 10);
#ifdef AUDIT
            for (int k = 0; k < 4; k++) {
                P q = sites[i].op * T[k];
                assert(v.a[k] == q - T[k]);
                assert(v.b[k][0] == len(q, I) - len(T[k], I));
            }
#endif
            for (int l = 0; l < dim; l++)
                for (int k = 0; k < 4; k++)
                    polys[i].emplace_back(v, k, l, H[l]);
        }
        P u{};
        for (int j = 0; j < 3; j++) {
            int a = S, b = 0;
            for (P p : T) {
                a = min(a, p[j]);
                b = max(b, p[j]);
            }
            u[j] = (a + b) / 2;
            assert(max(b - u[j], u[j] - a) <= S / 3);
        }
        visit(u, S, d, ids);
        fill(bins.begin(), bins.end(), 0);
        int c = 0;
        for (int i : ids)
            if (can[i] && can[sites[i].back]) {
                auto s = sites[i];
                if (++bins[s.cls] <= s.cap)
                    c++;
            }
        return c;
    }
};

#ifdef AUDIT
#include "audit.hpp"
#endif
long long meshes = 0, basecount = 0;
long long axisReject = 0;
bool axisok(const vector<Form> &X, const Form &v, const vector<M> &H, const Tet &V) {
    (void)V;
    Op w = sites[v.index].op;
    if (w.first == NEG) {
        int s[4] = {0, 1, 5, 25};
        for (auto &f : X)
            if (f.index != v.index) {
                bool pos = false, neg = false;
                Z u[3][4]{};
                for (int l = 0; l < dim; l++) {
                    P y = H[l] * w.second;
                    for (int i = 0; i < 4; i++) {
                        Z a = f.b[i][l];
                        for (int j = 0; j < 3; j++)
                            a -= Z(y[j]) * f.a[i][j];
                        pos |= a > 0;
                        neg |= a < 0;
                        u[l][i] = a;
                    }
                }
                if (force && (neg || !pos)) {
                    Big q[3][101]{};
                    for (int l = 0; l < dim; l++)
                        for (int i = 0; i < 4; i++)
                            for (int a : s)
                                for (int b : s)
                                    for (int c : s)
                                        q[l][s[i] + a + b + c] -= u[l][i];
                    storeReq(q, 1, -3, f.index, -1, v.index);
                }
                if (!pos) {
#ifdef AUDIT
                    audit::axis(v.index, f.index, -1, V, H);
#endif
                    return false;
                }
            }
        return true;
    }
    if (inv(w) != w || w.first[0][0] + w.first[1][1] + w.first[2][2] != -1)
        return true;
    // An involution preserving two adjacent sites interchanges them.
    // Average any strict witness with its image. We need a strict
    // witness on this half-turn's axis, 2X = w.second + t*d.
    auto B = w.first + I;
    P d{};
    for (P e : I)
        if (B * e != P{})
            d = B * e;
    assert(d != P{} && w.first * d == d);
    for (P e : I) {
        P u = B * e;
        assert(dot(d, d) * u == dot(d, u) * d);
    }
    P D{};
    for (auto A : H)
        D = D + A * d;
    for (auto Q : H) {
        P u = Q * d;
        if (dot(d, u) < 0 || dot(d, D) * u != dot(d, u) * D)
            return true;
    }
    assert(dot(d, D) > 0);
    struct Row {
        Z c[4], a[4][3];
        int id;
    };
    vector<Row> pos, neg;
    // Each inequality has constant a and slope -c. For the slope a
    // common positive metric scale can be absorbed in t.
    for (auto &f : X)
        if (f.index != v.index) {
            bool up = false, down = false, can = false;
            Row r{};
            r.id = f.index;
            for (int j = 0; j < 4; j++) {
                r.c[j] = dot(D, f.a[j]);
                up |= r.c[j] > 0;
                down |= r.c[j] < 0;
            }
            if (up && down)
                continue;
            for (int k = 0; k < dim; k++) {
                P y = H[k] * w.second;
                for (int j = 0; j < 4; j++) {
                    r.a[j][k] = f.b[j][k];
                    for (int p = 0; p < 3; p++)
                        r.a[j][k] -= Z(y[p]) * f.a[j][p];
                    can |= r.a[j][k] > 0;
                }
            }
            if (!up && !down && force) {
                Big q[3][101]{};
                int s[4] = {0, 1, 5, 25};
                for (int j = 0; j < 4; j++)
                    for (int x : s)
                        for (int y : s)
                            for (int z : s)
                                for (int l = 0; l < dim; l++)
                                    q[l][s[j] + x + y + z] -= r.a[j][l];
                storeReq(q, 1, -1, f.index, -1, v.index);
            }
            if (!up && !down && !can) {
#ifdef AUDIT
                audit::axis(v.index, f.index, -1, V, H);
#endif
                return false;
            }
            if (up)
                pos.push_back(r);
            if (down)
                neg.push_back(r);
        }
    for (auto &a : pos)
        for (auto &b : neg) {
            bool any = false;
            for (int k = 0; k < dim && !any; k++) {
                auto gap = [&](int i, int j) { return a.c[i] * b.a[j][k] - b.c[i] * a.a[j][k]; };
                for (int i = 0; i < 4 && !any; i++)
                    for (int j = 0; j <= i; j++)
                        if (gap(i, j) + gap(j, i) > 0) {
                            any = true;
                            break;
                        }
            }
            if (force) {
                Big q[3][101]{};
                int s[4] = {0, 1, 5, 25};
                bool mixed = false;
                for (int k = 0; k < dim; k++)
                    for (int i = 0; i < 4; i++)
                        for (int j = 0; j <= i; j++) {
                            Big z = Big(b.c[i]) * a.a[j][k] - Big(a.c[i]) * b.a[j][k];
                            if (i != j)
                                z += Big(b.c[j]) * a.a[i][k] - Big(a.c[j]) * b.a[i][k];
                            mixed |= z > 0;
                            if (z)
                                for (int x : s)
                                    for (int y : s)
                                        q[k][s[i] + s[j] + x + y] += z;
                        }
                if (mixed || !any)
                    storeReq(q, 1, -2, a.id, b.id, v.index);
            }
            if (!any) {
#ifdef AUDIT
                audit::axis(v.index, a.id, b.id, V, H);
#endif
                return false;
            }
        }
    return true;
}
long long edgesFound = 0, finished = 0, consulted = 0;
struct Graph {
    vector<int> rep, ub;
    vector<vector<int>> dels;
    vector<char> inactive;
    vector<pair<int, int>> edges;
    vector<vector<char>> has;
    int total = 0;
    void prepare(const vector<int> &left) {
        has.assign(sites.size(), vector<char>(sites.size()));
        rep.resize(sites.size());
        inactive.resize(sites.size());
        ub.assign(bins.size(), 0);
        dels.resize(sites.size());
        for (int i : left) {
            auto s = sites[i];
            rep[i] = min(i, s.back);
            dels[rep[i]].push_back(i);
            if (++ub[s.cls] <= s.cap)
                total++;
        }
    }
    int calls = 0;
    bool prove(int k) {
        if (total <= target)
            return true;
        if (++calls > 40000)
            return false;
        for (; k < (int)edges.size(); k++) {
            auto [i, j] = edges[k];
            if (inactive[i] || inactive[j])
                continue;
            for (int a : {i, j}) {
                inactive[a] = true;
                for (int v : dels[a]) {
                    auto s = sites[v];
                    if (--ub[s.cls] < s.cap)
                        total--;
                }
                bool ok = prove(k + 1);
                for (int v : dels[a]) {
                    auto s = sites[v];
                    if (++ub[s.cls] <= s.cap)
                        total++;
                }
                inactive[a] = false;
                if (!ok)
                    return false;
                if (i == j)
                    break;
            }
            return true;
        }
        return false;
    }
#ifdef AUDIT
    // Independently verify successful branch searches, counting from
    // their original list of site indices at every node.
    bool recheck(set<int> &absent) const {
        map<int, int> used;
        int live = 0;
        for (int j = 0; j < int(dels.size()); j++) {
            if (absent.count(j))
                continue;
            for (int x : dels[j]) {
                auto site = sites[x];
                assert(j == min(x, site.back));
                if (++used[site.cls] <= site.cap)
                    live++;
            }
        }
        if (live <= target)
            return true;
        for (auto [i, j] : edges) {
            if (absent.count(i) || absent.count(j))
                continue;
            for (int v : {i, j}) {
                absent.insert(v);
                if (!recheck(absent))
                    return false;
                absent.erase(v);
                if (i == j)
                    break;
            }
            return true;
        }
        return false;
    }
#endif
    bool add(int i, int j) {
        if (has[i][j])
            return false;
        has[i][j] = has[j][i] = true;
        edges.push_back({i, j});
        edgesFound++;
        calls = 0;
        if (!prove(0))
            return false;
#ifdef AUDIT
        set<int> nothing;
        assert(recheck(nothing));
#endif
        finished++;
        return true;
    }
    bool build(const Tet &V, const vector<M> &H, const vector<int> &left, int m) {

        consulted++;
        prepare(left);
        vector<Form> X;
        vector<Rank> order, near;
        M U{};
        for (auto B : H)
            U = U + B;
        for (int i : left) {
            order.push_back({len(4 * (sites[i].op * V[0] - V[0]), U), int(X.size())});
            X.emplace_back(i, V, H);
        }
        sort(order.rbegin(), order.rend());
        req.clear();
        m = min(m, int(X.size()) - 1);
        for (auto [val, r] : order) {
            auto &v = X[r];
            int x = rep[v.index];
            if (has[x][x])
                continue;
            int b = req.size();
            near.clear();
            for (auto [t, i] : order)
                if (i != r)
                    near.push_back({len(2 * X[i].a[4] - v.a[4], U), i});
            partial_sort(near.begin(), near.begin() + m, near.end());
            force = true;
            axisok(X, v, H, V);
            for (int k = 2; k < m; k++)
                for (int j = 1; j < k; j++)
                    for (int i = 0; i < j; i++)
                        cert(X[near[i].second], X[near[j].second], X[near[k].second], v);
            force = false;
            if (req.size() >= 23000)
                return false;
            for (int i = b; i < (int)req.size() && !has[x][x]; i++) {
                auto &a = req[i];
                if (!a.neg) {
#ifdef AUDIT
                    audit::checkReq(a, V, H);
                    for (int t = 0; t < 35 * dim; t++)
                        assert(a.f[t] >= 0);
#endif
                    if (add(x, x))
                        return true;
                }
                for (int j = 0; j < i; j++) {
                    auto &c = req[j];
                    if ((a.neg & ~c.pos) || (c.neg & ~a.pos))
                        continue;
                    int y = rep[c.v];
                    if (has[x][y] || has[y][y])
                        continue;
                    if (conflict(a, c)) {
#ifdef AUDIT
                        audit::paircheck(a, c, V, H);
#endif
                        if (add(x, y))
                            return true;
                    }
                }
            }
        }
        return false;
    }
};

struct Task {
    Tet V;
    vector<M> H;
    vector<int> left;
    int count = 0;
    void validate() {
        // Recount caps from scratch. Check inversion closure and site uniqueness.

        set<int> ids(left.begin(), left.end());
        assert(ids.size() == left.size());
        map<int, pair<int, int>> classes;
        set<Op> seen;
        int c = 0;
        for (int i : left) {
            auto s = sites[i];
            assert(seen.insert(s.op).second);
            assert(ids.count(s.back) && sites[s.back].back == i && inv(s.op) == sites[s.back].op);
            auto &entry = classes[s.cls];
            if (entry.first)
                assert(entry.first == s.cap);
            entry.first = s.cap;
            entry.second++;
        }
        for (auto [k, z] : classes)
            c += min(z.first, z.second);
        assert(count == c);
    }
    void filter(int dep) {
        fill(bins.begin(), bins.end(), 0);
        vector<bool> gone(sites.size(), true);
        vector<Form> X;
        vector<Rank> order, near;
        // We only compute on open full-dimensional tetrahedra. The
        // group elements are distinct, and inversion preserves incidence.
        M met{};
        for (auto A : H)
            met = met + A;
        for (int i : left) {
            auto s = sites[i];
            int j = s.back;
            if (!possible(s.op, V) || !possible(sites[j].op, V))
                continue;
            gone[i] = false;
            if (++bins[s.cls] <= s.cap)
                count++;
            X.emplace_back(i, V, H);
            order.push_back({len(X.back().a[4], met), int(X.size()) - 1});
        }
        bool use4 = (n == 98 || n == 178 || n == 167);
        vector<Form4> multi;
        if (use4) {
            assert(dim == 2);
            for (auto &x : X)
                multi.emplace_back(x, V);
        }
        sort(order.rbegin(), order.rend());
        for (auto [val, r] : order) {
            if (count <= target)
                break;
            const Form &v = X[r];
            if (gone[v.index])
                continue;
            near.clear();
            for (auto [dist, i] : order)
                if (i != r) {
                    P w = 2 * X[i].a[4] - v.a[4];
                    near.push_back({len(w, met), i});
                }
            int m = min((n == 98 || n == 178) ? (dep >= 12 ? neighbors + 5 : (dep >= 5 ? neighbors : 15))
                                              : neighbors,
                        int(near.size()));
            partial_sort(near.begin(), near.begin() + m, near.end());
            bool ok = !axisok(X, v, H, V);
            axisReject += ok;
            for (int k = 2; k < m && !ok; k++)
                for (int j = 1; j < k && !ok; j++)
                    for (int i = 0; i < j && !ok; i++) {
                        ok = cert(X[near[i].second], X[near[j].second], X[near[k].second], v);
#ifdef AUDIT
                        if (ok)
                            audit::replay({X[near[i].second].index, X[near[j].second].index,
                                           X[near[k].second].index, v.index},
                                          V, H);
#endif
                    }
            if (!ok && use4) {
                for (int g = 3; g < min(m, n == 167 ? 17 : (dep >= 9 ? 10 : 8)) && !ok; g++)
                    for (int k = 2; k < g && !ok; k++)
                        for (int j = 1; j < k && !ok; j++)
                            for (int i = 0; i < j && !ok; i++) {
                                ok = cert4(multi[near[i].second], multi[near[j].second],
                                           multi[near[k].second], multi[near[g].second], multi[r]);
#ifdef AUDIT
                                if (ok)
                                    audit::replay({X[near[i].second].index, X[near[j].second].index,
                                                   X[near[k].second].index, X[near[g].second].index,
                                                   v.index},
                                                  V, H);
#endif
                            }
            }
            if (ok) {
                for (int i : {v.index, sites[v.index].back})
                    if (!gone[i]) {
                        gone[i] = true;
                        auto s = sites[i];
                        if (--bins[s.cls] < s.cap)
                            count--;
                    }
            }
        }
        left.clear();
        for (auto &x : X)
            if (!gone[x.index])
                left.push_back(x.index);
    }
    void solve(int d, int md) {
        if (nodes >= limit)
            return;
        nodes++;
        assert(det(V[1] - V[0], V[2] - V[0], V[3] - V[0]) != 0);
        hist[d]++;
        filter(d);
        if (count > target && d >= 10 && (n == 199 || n == 213 || n == 214 || n == 230)) {
            assert(dim == 1);
            meshes++;
            Mesh m;
            count = m.run(left, V, H, d < 14 ? 6 : 7);
            left.erase(remove_if(left.begin(), left.end(),
                                 [&](int i) { return !(m.can[i] && m.can[sites[i].back]); }),
                       left.end());
        }
        validate();
        if (count > target && graphSize(d)) {
            Graph g;
            if (g.build(V, H, left, graphSize(d)))
                count = target;
        }
        if (count <= target) {
            return;
        }
        if (n == 213 && d == 9) {
            for (P c : {P{2, 0, 4}, P{2, 0, 6}, P{1, 5, 3}, P{1, 15, 7}}) {
                P q = (S / 20) * c;
                Co u = cofs(V[1] - V[0], V[2] - V[0], V[3] - V[0], q - V[0]);
                Z r = u.d - u.x - u.y - u.z;
                int t = u.d < 0 ? -1 : 1;
                if (!u.valid(t) || t * r < 0)
                    continue;
                Z co[4] = {r * t, u.x * t, u.y * t, u.z * t};
                int x = 0;
                for (Z h : co)
                    x += h > 0;
                if (x < 2)
                    continue;
                // Coning the faces opposite positive barycentric coordinates.
                for (int k = 0; k < 4; k++)
                    if (co[k] > 0) {
                        auto W = V;
                        W[k] = q;
                        Task{W, H, left}.solve(d + 1, md);
                    }
                return;
            }
        }
        int x = 0, y = 0;
        int ll = 0;
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < i; j++) {
                P w = V[i] - V[j];
                int q = dot(w, w);
                if (q > ll) {
                    x = i;
                    y = j;
                    ll = q;
                }
            }
        if (d >= 8 && (d % 5 == 0 || d % 5 == 2) && (n == 213 || n == 214)) {
            bool pole[4]{};
            for (int i = 0; i < 4; i++) {
                for (auto g : group)
                    if (g.first != I) {
                        P w = g * V[i] - V[i];
                        if (w[0] % S == 0 && w[1] % S == 0 && w[2] % S == 0) {
                            pole[i] = true;
                            break;
                        }
                    }
                if (n == 213 && 20 * V[i][0] % S == 0 && 20 * V[i][1] % S == 0 && 20 * V[i][2] % S == 0)
                    pole[i] = true;
            }
            int best = 0;
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < i; j++)
                    if (!pole[i] && !pole[j]) {
                        P diff = V[i] - V[j];
                        int e = dot(diff, diff);
                        if (e > best && e >= ll / 8) {
                            best = e;
                            x = i;
                            y = j;
                        }
                    }
        }
        if ((n == 214 || n == 199) && d >= 12) {

            struct Edge {
                int a, b, l, h;
            };
            vector<Edge> valid;
            int nfixed[4] = {};
            for (int i = 0; i < 4; i++)
                for (auto g : group)
                    if (g.first != I) {
                        auto w = g * V[i] - V[i];
                        if (w[0] % S == 0 && w[1] % S == 0 && w[2] % S == 0)
                            nfixed[i]++;
                    }
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < i; j++) {
                    P w = V[i] - V[j];
                    int e = dot(w, w);
                    if (w[0] % 2 || w[1] % 2 || w[2] % 2)
                        continue;
                    valid.push_back({i, j, e, nfixed[i] + nfixed[j]});
                }
            int best = -999999999;
            for (auto [i, j, l, h] : valid) {
                int c = l - h * ll;
                if (c > best) {
                    best = c;
                    x = i;
                    y = j;
                }
            }
        }
        P mid = V[x] + V[y];
        bool exact = true;
        for (int &k : mid) {
            if (k % 2)
                exact = false;
            k /= 2;
        }
        if (d >= depth || !exact) {
            {
                ofstream fd("c" + to_string(n) + "." + to_string(miss));
                assert(fd);
                fd << S << " " << 1 << " " << dim << " " << left.size() << " " << count << endl;
                for (auto a : H) {
                    for (auto u : a)
                        for (int k : u)
                            fd << k << " ";
                    fd << endl;
                }
                for (auto p : V) {
                    for (int k : p)
                        fd << k << " ";
                }
                fd << endl;
                for (int i : left) {
                    Site o = sites[i];
                    fd << i << ' ' << o.back << ' ' << o.cls << ' ' << o.cap << ' ';
                    for (P p : o.op.first)
                        for (int k : p)
                            fd << k << ' ';
                    for (int k : o.op.second)
                        fd << k << ' ';
                    fd << endl;
                }
                fd.close();
                assert(fd.good());
            }
            miss++;
            return;
        }
        if (dim > 1 && ((md == 0 && d >= 2) || (md == 1 && d >= 7) || (md == 2 && d >= 12))) {
            int i = md % dim, j = (i + 1) % dim;
            for (int k : {i, j}) {
                auto a = H;
                a[k] = H[i] + H[j];
                Task{V, a, left}.solve(d + 1, md + 1);
            }
        } else {
            for (int k : {x, y}) {
                auto a = V;
                a[k] = mid;
                Task{a, H, left}.solve(d + 1, md);
            }
        }
    }
};
#include "special.hpp"
void read(P &p) {
    for (int &x : p)
        assert(cin >> x);
}
void read(M &m) {
    for (auto &p : m)
        read(p);
}
// This stage emits every cell requiring a further polynomial check.
// A successful run of this binary alone is not a proof.
int main(int argc, char **argv) {
    bool special = argc == 2;
    assert(argc == 1 || (special && string(argv[1]) == "fixed"));
    assert(cin >> n >> ng >> dim >> N >> nroot);
    deep = (n == 92 || n == 142 || n == 167 || n == 198 || n == 206 || n == 220 || n == 230 ||
            n == 213 || n == 199 || n == 122);
    depth = (deep || n == 214) ? 13 : 9;
    neighbors = (deep || n == 214 || n == 70 || n == 88 || n == 98 || n == 178 || n == 180) ? 18 : 17;
    limit = 60000;
    if (n == 213 || n == 214)
        S = 12 * 1280;
    assert(nroot > 0 && ng > 0 && ng <= 192 && dim > 0 && dim <= 3 && N > 0 && S % N == 0);
    assert(target > 0 && target <= 100 && depth > 0 && depth < 32 && neighbors >= 3 && neighbors <= 100);
    group.resize(ng);
    vector<M> met(dim);
    for (auto &g : group) {
        read(g.first);
        read(g.second);
        g.second = (S / 12) * g.second;
    }
    for (auto &h : met)
        read(h);
    int m;
    assert(cin >> m && m >= 0 && m <= 64);
    for (int j = 0; j < m; j++) {
        array<int, 8> a;
        for (int &k : a)
            assert(cin >> k);
        a[3] *= S / 12;
        a[7] *= S / 12;
        tests2.push_back(a);
    }
    for (auto &g : group)
        for (auto &h : group) {
            bool ok = true;
            for (P v : I)
                if (g.first * (h.first * v) != v)
                    ok = false;
            if (ok)
                inverses[g.first] = h.first;
        }
    for (auto &g : group) {
        assert(inv(inv(g)) == g);
        for (P e : I)
            assert(inv(g) * (g * e) == e);
    }
    for (int r = 0; r < nroot; r++) {
        int f, stab;
        assert(cin >> f >> stab);
        assert((special ? (stab >= 2 && f == 1) : (stab == 1 && f > 0 && f <= 6)));
        basecount += f;
        for (int j = 0; j < f; j++) {
            Tet T;
            for (P &p : T) {
                read(p);
                for (int t : p)
                    assert(0 <= t && t <= N);
                p = (S / N) * p;
            }
            if (special) {
                fixed_locus::solve(T, met, stab);
                continue;
            }
            assert(det(T[1] - T[0], T[2] - T[0], T[3] - T[0]));
            if (nodes < limit)
                Task{T, met, init(T)}.solve(0, 0);
        }
    }
    string extra;
    assert(!(cin >> extra) && cin.eof());
    assert(nodes < limit && !force);
#ifdef AUDIT
    assert(audit::checked == certs + found4);
#endif
    if (special) {
        cout << n << " " << basecount << " " << nodes << " " << fixed_locus::deepest << " " << certs
             << endl;
        return 0;
    }
    int deepest = 0;
    for (int i = 0; i <= depth; i++)
        if (hist[i])
            deepest = i;
    cout << n << " " << basecount << " " << nodes << " " << deepest << " " << certs << " " << found4
         << " " << axisReject << " " << meshes << " " << finished << " " << miss << endl;
}
