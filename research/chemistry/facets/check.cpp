// Bounding the facet count of orbit Voronoi cells in three dimensions.
// Compile as C++17 with __int128 and assertions. Input from domains.py.
// The proof uses signs of integers only. Search order affects running time.
#ifdef NDEBUG
#error "The checker requires assertions."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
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
constexpr int S = 12 * 128;
constexpr M I{{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
int stab = 1;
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
int dot(P x, P y) { return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]; }
P operator*(M g, P p) { return {dot(g[0], p), dot(g[1], p), dot(g[2], p)}; }
M operator+(M a, M b) {
    for (int i = 0; i < 3; i++)
        a[i] = a[i] + b[i];
    return a;
}
P operator*(Op g, P p) { return g.first * p + g.second; }
Op inv(Op g) {
    M h = inverses.at(g.first);
    return {h, h * (-1 * g.second)};
}
bool hex() { return n == 167 || n == 178 || n == 180; }
Z det(P a, P b, P c) {
    return Z(a[0]) * (Z(b[1]) * c[2] - Z(b[2]) * c[1]) +
           Z(a[1]) * (Z(b[2]) * c[0] - Z(b[0]) * c[2]) +
           Z(a[2]) * (Z(b[0]) * c[1] - Z(b[1]) * c[0]);
}
struct Co {
    Z d, x, y, z;
    bool valid(int t) const { return t * d >= 0 && t * x >= 0 && t * y >= 0 && t * z >= 0; }
};
Co cofs(P a, P b, P c, P v) { return {det(a, b, c), det(v, b, c), det(a, v, c), det(a, b, v)}; }
long long nodes = 0, certs = 0, tries = 0, tests = 0, miss = 0, limit = 200000;
int target, depth, neighbors, maximum = 0;
int hist[40]{}, peaks[40]{};
// left contains indices into sites. A candidate is a group element,
// including its complete integer shift. back denotes the inverse index.
// cls and cap implement the translation parity and horizontal bounds.
// At a nontrivial stabilizer we count elements without the caps and
// divide by the stabilizer order.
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
    return Big(e.d) * v.b[i][l] - Big(e.x) * a.b[i][l] - Big(e.y) * b.b[i][l] -
           Big(e.z) * c.b[i][l];
}
// Cramer's rule in three dimensions. First rule out triples cheaply
// at the barycentre and at individual vertices. The definitive test
// expands homogeneous polynomials in all four barycentric weights.
bool cert(const Form &a, const Form &b, const Form &c, const Form &v) {
    tries++;
    Co d = cofs(a.a[4], b.a[4], c.a[4], v.a[4]);
    int t = d.d < 0 ? -1 : 1;
    if (!d.d || !(d.x || d.y || d.z) || !d.valid(t))
        return false;
    for (int l = 0; l < dim; l++)
        if (t * gap(d, a, b, c, v, 4, l) < 0)
            return false;
    for (int i = 0; i < 4; i++) {
        Co e = cofs(a.a[i], b.a[i], c.a[i], v.a[i]);
        if (!e.valid(t))
            return false;
        for (int l = 0; l < dim; l++)
            if (t * gap(e, a, b, c, v, i, l) < 0)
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
    for (int l = 0; l < dim; l++)
        for (Big r : q[l])
            if (r * t < 0)
                return false;
    certs++;
    return true;
}
vector<array<int, 4>> tests2;
int flo(int i) { return i >= 0 ? i / S : -1 - (-i - 1) / S; }
int separation(int a, int b, int c, int d) {
    return max({0, flo(a) - flo(d - 1), flo(c) - flo(b - 1)});
}
bool crosses(Op g, const Tet &T) {
    for (auto [h, k, u, v] : tests2) {
        int a = 100 * S, b = -100 * S, c = 100 * S, d = -100 * S, e = 100 * S, f = -100 * S,
            l = 100 * S, m = -100 * S;
        for (P p : T) {
            P q = g * p;
            int x = h * p[0] + k * p[1] - u, y = 2 * p[2] - v;
            int X = h * q[0] + k * q[1] - u, Y = 2 * q[2] - v;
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

bool flat(Op g) { return n < 198 && g.first[2][2] == 1 && g.second[2] == 0; }
// Compare against unit translations, and (1,1,0) in the triangular net.
// Equality on a facet forces exactly the corresponding translation.
bool possible(Op g, const Tet &T) {
    bool neg[4]{}, pos[4]{};
    for (P p : T) {
        P w = g * p - p;
        int r[4] = {hex() ? 2 * w[0] - w[1] : 2 * w[0], hex() ? 2 * w[1] - w[0] : 2 * w[1],
                    2 * w[2], w[0] + w[1]};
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
Op parity(Op g) {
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
                    if (cls == Op{I, P{}})
                        continue;
                    if (flat(o))
                        cls = Op{};
                    if (!buck.count(cls)) {
                        int r = buck.size();
                        buck[cls] = r;
                    }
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
struct Task {
    Tet V;
    vector<M> H;
    vector<int> left;
    int count = 0;
    void filter() {
        fill(bins.begin(), bins.end(), 0);
        vector<bool> gone(sites.size(), true);
        vector<Form> X;
        vector<Rank> order, near;
        map<Tet, vector<int>> same;
        // Combine inverse operations and operations giving the same
        // site throughout this domain. Either all are neighbours or
        // none are. Representatives of one site cannot block each other.
        vector<int> root(sites.size());
        for (int i = 0; i < (int)root.size(); i++)
            root[i] = i;
        auto rep = [&](int i) {
            while (root[i] != i)
                i = root[i];
            return i;
        };
        auto key = [](const Form &x) { return Tet{x.a[0], x.a[1], x.a[2], x.a[3]}; };
        M met{};
        for (auto A : H)
            met = met + A;
        for (int i : left) {
            auto s = sites[i];
            int j = s.back;
            if (!possible(s.op, V) || !possible(sites[j].op, V))
                continue;
            gone[i] = false;
            if (stab > 1 || ++bins[s.cls] <= s.cap)
                count++;
            X.emplace_back(i, V, H);
            auto &u = same[key(X.back())];
            if (u.empty())
                order.push_back({len(X.back().a[4], met), int(X.size()) - 1});
            u.push_back(i);
            root[rep(i)] = rep(s.back);
            root[rep(i)] = rep(u[0]);
        }
        map<int, vector<int>> classes;
        for (auto &x : X)
            classes[rep(x.index)].push_back(x.index);
        bool use4 = stab == 1 && (n == 98 || n == 167);
        vector<Form4> multi;
        if (use4) {
            assert(dim == 2);
            for (auto &x : X)
                multi.emplace_back(x, V);
        }
        sort(order.rbegin(), order.rend());
        for (auto [val, r] : order) {
            if (count / stab <= target)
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
            int m = min(neighbors, int(near.size()));
            partial_sort(near.begin(), near.begin() + m, near.end());
            bool ok = false;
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
                for (int g = 3; g < min(m, 17) && !ok; g++)
                    for (int k = 2; k < g && !ok; k++)
                        for (int j = 1; j < k && !ok; j++)
                            for (int i = 0; i < j && !ok; i++) {
                                ok =
                                    cert4(multi[near[i].second], multi[near[j].second],
                                          multi[near[k].second], multi[near[g].second], multi[r]);
#ifdef AUDIT
                                if (ok)
                                    audit::replay({X[near[i].second].index,
                                                   X[near[j].second].index,
                                                   X[near[k].second].index,
                                                   X[near[g].second].index, v.index},
                                                  V, H);
#endif
                            }
            }
            if (ok) {
                for (int i : classes.at(rep(v.index)))
                    if (!gone[i]) {
                        gone[i] = true;
                        auto s = sites[i];
                        if (stab > 1 || --bins[s.cls] < s.cap)
                            count--;
                    }
            }
        }
        count /= stab;
        left.clear();
        for (auto &x : X)
            if (!gone[x.index])
                left.push_back(x.index);
    }
    void solve(int d, int md) {
        if (nodes >= limit)
            return;
        nodes++;
        hist[d]++;
        filter();
        if (count > target && d >= 10 && stab == 1 && (n == 213 || n == 230)) {
            assert(dim == 1);
            meshes++;
            Mesh m;
            count = m.run(left, V, H, 6);
            left.erase(remove_if(left.begin(), left.end(),
                                 [&](int i) { return !(m.can[i] && m.can[sites[i].back]); }),
                       left.end());
        }
        peaks[d] = max(peaks[d], count);
        if (count <= target) {
            maximum = max(maximum, count);
            return;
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
        P mid = V[x] + V[y];
        bool exact = true;
        for (int &k : mid) {
            if (k % 2)
                exact = false;
            k /= 2;
        }
        if (d >= depth || !exact || (!ll && (dim == 1 || md >= 3))) {
            maximum = max(maximum, count);
            if (++miss <= 8) {
                cout << "left " << d << ' ' << md << ' ' << count << ' ' << left.size() << " ";
                for (auto p : V)
                    cout << p[0] << "," << p[1] << "," << p[2] << " ";
                cout << endl;
            }
            return;
        }
        if (dim > 1 &&
            (!ll || (md == 0 && d >= 2) || (md == 1 && d >= 7) || (md == 2 && d >= 12))) {
            int i = md % dim, j = (i + 1) % dim;
            for (int k : {i, j}) {
                auto a = H;
                a[k] = H[i] + H[j];
                Task{V, a, left}.solve(d + 1, md + 1);
            }
        } else if (stab == 1) {
            for (int k : {x, y}) {
                auto a = V;
                a[k] = mid;
                Task{a, H, left}.solve(d + 1, md);
            }
        } else {
            assert(V[0] == V[2] && V[1] == V[3] && x == 1 && y == 0);
            for (P p : {V[0], V[1]})
                Task{{p, mid, p, mid}, H, left}.solve(d + 1, md);
        }
    }
};
void read(P &p) {
    for (int &x : p)
        assert(cin >> x);
}
void read(M &m) {
    for (auto &p : m)
        read(p);
}
int main(int argc, char **argv) {
    assert(argc == 5);
    target = stoi(argv[1]);
    depth = stoi(argv[2]);
    neighbors = stoi(argv[3]);
    limit = stoll(argv[4]);
    assert(cin >> n >> ng >> dim >> N >> nroot);
    assert(nroot > 0 && ng > 0 && ng <= 96 && dim > 0 && dim <= 3 && N > 0 && S % N == 0);
    assert(target > 0 && target <= 100 && depth > 0 && depth < 32 && neighbors >= 3 &&
           neighbors <= 100);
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
    assert(cin >> m && m >= 0 && m <= 12);
    for (int j = 0; j < m; j++) {
        int h, k, u, v;
        assert(cin >> h >> k >> u >> v);
        tests2.push_back({h, k, (S / 12) * u, (S / 12) * v});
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
    for (int r = 0; r < nroot; r++) {
        int f;
        assert(cin >> f >> stab);
        assert(stab >= 1 && f > 0 && f <= 6);
        basecount += f;
        for (int j = 0; j < f; j++) {
            Tet T;
            for (P &p : T) {
                read(p);
                for (int t : p)
                    assert(0 <= t && t <= N);
                p = (S / N) * p;
            }
            if (stab == 1)
                assert(det(T[1] - T[0], T[2] - T[0], T[3] - T[0]));
            if (nodes < limit)
                Task{T, met, init(T)}.solve(0, 0);
        }
    }
    string extra;
    assert(!(cin >> extra) && cin.eof());
    if (nodes >= limit || miss || maximum > target) {
        cerr << "Unresolved " << miss << ", nodes " << nodes << ", limit " << limit
             << ", maximum " << maximum << endl;
        return 1;
    }
#ifdef AUDIT
    assert(audit::checked == certs + found4);
#endif
    int deepest = 0;
    for (int i = 0; i <= depth; i++)
        if (hist[i])
            deepest = i;
    cout << n << " " << (stab == 1 ? "general" : "fixed") << " " << basecount << " " << nodes
         << " " << deepest << " " << certs << " " << found4 << " " << meshes << " " << maximum
         << endl;
}
