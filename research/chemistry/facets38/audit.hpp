// This optional audit does not reuse the determinant, polynomial or Form
// computations in check.cpp. It verifies each positive certificate before use.
// Evaluate full determinants at small integer points. Recover the signs of
// homogeneous coefficients by multivariate forward differences.
namespace audit {
using Index = array<int, 4>;
using Row = array<Big, 5>;
using Matrix = array<Row, 5>;
using Sample = array<Big, 6>;
long long checked = 0;
struct Diff {
    vector<Index> indices;
    vector<vector<pair<int, int>>> coeff;
    vector<int> degrees;
    explicit Diff(int d) {
        for (int s = 0; s <= d + 1; s++)
            for (int i = 0; i <= s; i++)
                for (int j = 0; j <= s - i; j++)
                    for (int k = 0; k <= s - i - j; k++) {
                        indices.push_back({i, j, k, s - i - j - k});
                        degrees.push_back(s);
                    }
        const int choose[6][6] = {{1},          {1, 1},          {1, 2, 1},
                                  {1, 3, 3, 1}, {1, 4, 6, 4, 1}, {1, 5, 10, 10, 5, 1}};
        for (size_t i = 0; i < indices.size(); i++) {
            coeff.emplace_back();
            if (degrees[i] < d)
                continue;
            for (size_t j = 0; j <= i; j++) {
                int k = (degrees[i] - degrees[j]) % 2 ? -1 : 1;
                for (int z = 0; z < 4; z++)
                    k *= choose[indices[i][z]][indices[j][z]];
                if (k)
                    coeff.back().push_back({int(j), k});
            }
        }
    }
};
Big determinant(const Matrix &A, int d) {
    // Rows in order. Use the set of columns already occupied.
    Big dp[32]{};
    dp[0] = 1;
    for (int m = 0; m < (1 << d) - 1; m++) {
        int row = __builtin_popcount(unsigned(m));
        for (int j = 0; j < d; j++)
            if (!(m & (1 << j))) {
                Big value = dp[m] * A[row][j];
                if (__builtin_parity(unsigned(m) >> (j + 1)))
                    value = -value;
                dp[m | (1 << j)] += value;
            }
    }
    return dp[(1 << d) - 1];
}
Big quad(Row p, M g) {
    Big s = 0;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            s += p[i] * p[j] * g[i][j];
    return s;
}
// Convert one packed coefficient to its value under forward differences.
// Factors of factorials are positive. The independent routines work with
// signed differences and compare both sign and magnitude.
Big extracted(const Req &req, Index alpha, int ray) {
    constexpr int fact[5] = {1, 1, 2, 6, 24};
    int p = alpha[1] + alpha[2] * 5 + alpha[3] * 25;
    int i = ray * 35;
    for (int j = 0; j < p; j++)
        i += (j % 5 + (j / 5) % 5 + j / 25 <= 4);
    Big y = req.f[i];
    for (int x : alpha)
        y *= fact[x];
    return y;
}
void one(const vector<int> &ids, const Tet &T, M metric, const Req *expect = nullptr, int ray = 0) {
    assert(set<int>(ids.begin(), ids.end()).size() == ids.size());
    int d = int(ids.size()) - 1;
    assert(d == 3 || d == 4);
    static Diff order3(3), order4(4);
    auto &P = d == 3 ? order3 : order4;
    vector<Sample> F(P.indices.size());
    for (size_t k = 1; k < P.indices.size(); k++) {
        const int mass = P.degrees[k];
        Row p{};
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 3; j++)
                p[j] += T[i][j] * P.indices[k][i];
        Matrix A{};
        for (int i = 0; i <= d; i++) {
            Row q{};
            auto &op = sites[ids[i]].op;
            for (int j = 0; j < 3; j++) {
                q[j] = mass * op.second[j];
                for (int h = 0; h < 3; h++)
                    q[j] += op.first[j][h] * p[h];
                A[i][j] = q[j] - p[j];
            }
            if (d == 4) {
                Big z = q[2] * q[2] - p[2] * p[2];
                assert(z % mass == 0);
                A[i][3] = z / mass;
            }
            Big b = quad(q, metric) - quad(p, metric);
            assert(b % mass == 0);
            A[i][d] = b / mass;
        }
        F[k][d + 1] = determinant(A, d + 1);
        if (mass <= d) {
            F[k][0] = determinant(A, d);
            for (int i = 0; i < d; i++) {
                swap(A[i], A[d]);
                F[k][i + 1] = determinant(A, d);
                swap(A[i], A[d]);
            }
        }
    }
    bool nonzero = false;
    int sign = 0;
    for (size_t i = 1; i < P.coeff.size(); i++)
        if (!P.coeff[i].empty()) {
            bool last = P.degrees[i] == d + 1;
            for (int j = last ? d + 1 : 0; j <= (last ? d + 1 : d); j++) {
                Big v = 0;
                for (auto [z, c] : P.coeff[i])
                    v += c * F[z][j];
                if (v) {
                    if (!j)
                        sign = v > 0 ? 1 : -1;
                    if (!last && j)
                        nonzero = true;
                }
            }
        }
    assert(sign && nonzero);
    for (size_t i = 1; i < P.coeff.size(); i++)
        if (!P.coeff[i].empty()) {
            bool last = P.degrees[i] == d + 1;
            for (int j = last ? d + 1 : 0; j <= (last ? d + 1 : d); j++) {
                Big v = 0;
                for (auto [z, c] : P.coeff[i])
                    v += c * F[z][j];
                if (last && expect)
                    assert(sign * v == extracted(*expect, P.indices[i], ray));
                else
                    assert(sign * v >= 0);
            }
        }
}
void replay(const vector<int> &ids, const Tet &T, const vector<M> &H) {
    if (ids.size() == 4)
        for (auto B : H)
            one(ids, T, B);
    else {
        M B = I;
        B[2][2] = 0;
        if (n == 167 || n == 178)
            B = M{{{2, -1, 0}, {-1, 2, 0}, {0, 0, 0}}};
        else
            assert(n == 98);
        one(ids, T, B);
    }
    checked++;
}
// Separate evaluation for affine involutions. Compute the actual
// norm differences, using the centre (or one point of the axis) and
// subtracting squared distances. Reconstruct the direction from H.
void axis(int v, int i, int j, const Tet &T, const vector<M> &H, const Req *expect = nullptr) {
    assert(i >= 0 && i != v && (j < 0 || (j != i && j != v)));
    auto [R, t] = sites[v].op;
    for (auto e : I)
        assert(R * (R * e) == e);
    assert(R * t == -1 * t);
    P d{}, h{};
    for (int k = 0; k < 3; k++) {
        P a = I[k] + R * I[k];
        if (a != P{})
            d = a;
    }
    for (auto e : I) {
        P a = e + R * e;
        assert(dot(a, d) * d == dot(d, d) * a);
    }
    assert((d == P{}) == (R == NEG));
    if (d != P{}) {
        assert(R * d == d);
        for (auto B : H)
            h = h + B * d;
        assert(dot(h, d) > 0);
        for (auto B : H) {
            P b = B * d;
            assert(dot(b, h) >= 0 && dot(b, h) * h == dot(h, h) * b);
        }
    }
    static Diff grid(3);
    for (int l = 0; l < dim; l++) {
        // Compare a value multiplied by a positive mass factor.
        auto point = [&](int id, P p, int mass) {
            auto g = sites[id].op;
            P q = g.first * p + mass * g.second;
            Row z{}, y{};
            Big slope = 0;
            for (int k = 0; k < 3; k++) {
                z[k] = 2 * q[k] - mass * t[k];
                y[k] = 2 * p[k] - mass * t[k];
                slope += Big(h[k]) * (q[k] - p[k]);
            }
            Big val = quad(z, H[l]) - quad(y, H[l]);
            assert(val % (4 * mass) == 0);
            return pair<Big, Big>{slope, val / (4 * mass)};
        };
        bool pos = false, neg = false;
        for (P p : T) {
            auto a = point(i, p, 1).first;
            if (j < 0) {
                assert(a == 0);
                continue;
            }
            auto b = point(j, p, 1).first;
            assert(a >= 0 && b <= 0);
            pos |= a > 0;
            neg |= b < 0;
        }
        assert(j < 0 || (pos && neg));
        vector<Big> table(grid.indices.size(), 0);
        for (size_t k = 1; k < table.size(); k++) {
            P p{};
            for (int z = 0; z < 4; z++)
                p = p + grid.indices[k][z] * T[z];
            int m = grid.degrees[k];
            auto [a, b] = point(i, p, m);
            if (j < 0)
                table[k] = -b * m * m * m;
            else {
                auto [u, w] = point(j, p, m);
                table[k] = (u * b - a * w) * m * m;
            }
        }
        for (size_t k = 1; k < table.size(); k++)
            if (grid.degrees[k] == 4) {
                Big x = 0;
                for (auto [z, w] : grid.coeff[k])
                    x += table[z] * w;
                if (expect)
                    assert(x == extracted(*expect, grid.indices[k], l));
                else
                    assert(x >= 0);
            }
    }
}
using Octets = array<unsigned, 8>;
// An independent product in base 2^32, most significant first.
Octets product256(Mask a, Mask b) {
    Octets ans{};
    for (int i = 0; i < 4; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < 4; j++) {
            uint64_t z =
                uint64_t(uint32_t(a >> (i * 32))) * uint32_t(b >> (j * 32)) + carry + ans[7 - i - j];
            ans[7 - i - j] = uint32_t(z);
            carry = z >> 32;
        }
        assert(!ans[3 - i]);
        ans[3 - i] = carry;
    }
    return ans;
}
void checkReq(const Req &r, const Tet &T, const vector<M> &H) {
    if (r.i < 0)
        axis(r.v, r.j, r.k, T, H, &r);
    else
        for (int l = 0; l < dim; l++)
            one({r.i, r.j, r.k, r.v}, T, H[l], &r, l);
}
void paircheck(const Req &a, const Req &b, const Tet &T, const vector<M> &H) {
    checkReq(a, T, H);
    checkReq(b, T, H);
    // Every lower bound on the multiplier ratio is at most every
    // upper bound. No reliance on the search's fraction comparator.
    for (int i = 0; i < 35 * dim; i++) {
        if (a.f[i] < 0)
            assert(b.f[i] > 0);
        if (b.f[i] < 0)
            assert(a.f[i] > 0);
        if (a.f[i] < 0)
            for (int j = 0; j < 35 * dim; j++)
                if (b.f[j] < 0) {
                    assert(a.f[j] > 0);
                    assert(product256(-a.f[i], -b.f[j]) <= product256(b.f[i], a.f[j]));
                }
    }
}
} // namespace audit
