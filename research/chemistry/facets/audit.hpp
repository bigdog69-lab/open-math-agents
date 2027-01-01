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
void one(const vector<int> &ids, const Tet &T, M metric) {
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
        if (n == 167)
            B = M{{{2, -1, 0}, {-1, 2, 0}, {0, 0, 0}}};
        else
            assert(n == 98);
        one(ids, T, B);
    }
    checked++;
}
} // namespace audit
