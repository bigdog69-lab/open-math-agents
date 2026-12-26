#define CONTROL18
#include "adapt.hpp"
#include "project.hpp"
#include <cmath>
#include <random>
using Point = array<int, 3>;
using Cell = pair<int, int>;
int sq(Point a) {
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2];
}
int modT(int z) {
    return (z % T + T) % T;
}
Cell polar(Point u, int orient, double start) {
    int h2 = orient * (u[0] + u[1]);
    require(-1 <= h2 && h2 <= 2);
    int p = 0;
    while (1LL * (p + 1) * (p + 1) * (2 + h2) <= 1LL * scale * scale * (2 - h2))
        p++;
    require(p < 1774);
    double a = atan2(sqrt(2.) * u[2], double(u[0] - u[1]));
    if (h2 == 2)
        a = 0;
    return {modT((int)floor(a * T / (2 * acos(-1.)) + start)), p};
}
int main() {
    Cosines cs;
    Grid g({0, 274, 740, 1024, 1162, 1774}, 4, cs);
    mt19937 rng(491708);
    int checks = 0, rounds = 0;
    for (int mask = 0; mask < 16; mask++)
        for (int rep = 0; rep < 10; rep++) {
            vector<Cell> x[2];
            int both = 0;
            double off = rep ? double(rng() % 130000) + 0.327 : 0;
            for (int i = -1; i <= 2; i++)
                for (int j = -1; j <= 2; j++)
                    for (int k = -1; k <= 1; k++) {
                        Point a{i, j, k}, b{i - 1, j - 1, k};
                        if (!sq(a) || !sq(b))
                            continue;
                        if (sq(a) != 2 && sq(b) != 2)
                            continue;
                        int side = sq(a) == 2 ? 0 : 1;
                        if (sq(a) == 2 && sq(b) == 2)
                            side = (mask >> both++) & 1;
                        x[side].push_back(polar(side ? b : a, side ? 1 : -1, off));
                    }
            require(both == 4 && x[0].size() + x[1].size() == P);
            if (x[0].size() < x[1].size())
                swap(x[0], x[1]);
            int m = x[0].size(), n = x[1].size();
            Box exact{}, loose{};
            Row b{};
            Solver sol{{g, m, n}};
            for (int side : {0, 1}) {
                auto &v = x[side];
                sort(v.begin(), v.end());
                int z = v.size(), rot = rep ? rng() % z : 0, start = side ? m : 0;
                Region a{};
                int pivot = 0;
                for (int i = 0; i < z; i++) {
                    auto [t, p] = v[(i + rot) % z];
                    int h = start + i;
                    b[h] = t + (i + rot >= z ? T : 0);
                    int j = upper_bound(g.pts.begin(), g.pts.end(), p) - g.pts.begin();
                    exact[h] = {j - 1, j};
                    a[i] = loose[h] = {max(0, j - 1 - int(rng() % 60)),
                                       min(int(g.pts.size()) - 1, j + int(rng() % 60))};
                    if (a[i].l > a[pivot].l)
                        pivot = i;
                }
                Test u{g, z};
                Projection pr;
                pr.a = a;
                require(u.initial(a, pr.d));
                Solo<6> hat;
                require(hat.refine(g, pr, z, 5));
                rounds += hat.rounds;
                for (int i = 0; i < z; i++) {
                    require(pr.a[i].l <= exact[start + i].l && pr.a[i].r >= exact[start + i].r);
                    for (int j = 0; j < z; j++)
                        require(pr.d[i][j] <= b[start + j] - b[start + i]);
                }
                if (rep == 1) {
                    require(u.contract(a, true));
                    for (int i = 0; i < z; i++)
                        require(a[i].l <= exact[start + i].l && exact[start + i].r <= a[i].r);
                }
            }
            require(sol.test(exact));
            int p = 0, q = m;
            for (int i = 0; i < P; i++) {
                int &r = i < m ? p : q;
                if (loose[i].l > loose[r].l)
                    r = i;
            }
            int offset = b[p] + modT(b[q] - b[p]) - b[q];
            for (int i = m; i < P; i++)
                b[i] += offset;
            Matrix d;
            require(sol.init(loose, d));
            Cut c;
            for (int it = 0; it < 3; it++) {
                require(sol.reduce(loose, d, c));
                require(sol.lift.improve(sol, loose, d, 8));
                require(sol.medium.improve(sol, loose, d, 8));
                require(sol.fine.improve(sol, loose, d, 8));
                for (int i = 0; i < P; i++) {
                    require(loose[i].l <= exact[i].l && loose[i].r >= exact[i].r);
                    for (int j = 0; j < P; j++)
                        require(d[i][j] <= b[j] - b[i]);
                }
            }
            Box impossible = exact;
            impossible[0] = impossible[1] = Bin{0, 1};
            require(!sol.test(impossible));
            checks++;
        }
    cout << "FCC positive and polar collision negative controls " << checks << " solo rounds "
         << rounds << endl;
}
