// Regression controls only. Floating point coordinates here are not inputs
// to the exclusions. The positive cases use eighteen external neighbours.
#define POSITIVE_TEST
#include "pair.cpp"
#include <cmath>
using V = array<double, 3>;
V operator-(V a, V b) {
    return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}
double dot(V a, V b) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
V cross(V a, V b) {
    return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
}
V unit(V a) {
    double r = sqrt(dot(a, a));
    return {a[0] / r, a[1] / r, a[2] / r};
}
V site(int hcp, int i, int j, int k) {
    int d = hcp ? 2 : 3;
    double t = ((k % d + d) % d) / 3.;
    return {i + t + (j + t) / 2, (j + t) * sqrt(3.) / 2, k * sqrt(2. / 3)};
}
bool neighbour(V a) {
    return abs(dot(a, a) - 1) < 1.e-7;
}
int mod(int p) {
    return (p % T + T) % T;
}

int main(int argc, char **argv) {
    check(argc == 2);
    G.read(argv[1]);
    check(G.step * G.top == 1776);
    int checked = 0;
    Conditional<8, 12> solo;
    for (int hcp : {0, 1})
        for (int diag : {0, 1})
            for (int mask = 0; mask < 16; mask++)
                for (int rev : {0, 1})
                    for (int rep = 0; rep < 3; rep++) {
                        V e = diag ? site(hcp, 0, 0, 1) : site(hcp, 1, 0, 0);
                        V u = unit(cross(e, {0, 1, 0})), v = cross(e, u);
                        int common = 0;
                        vector<pair<int, int>> side[2];
                        for (int i = -4; i <= 4; i++)
                            for (int j = -4; j <= 4; j++)
                                for (int h = -2; h <= 3; h++) {
                                    V a = site(hcp, i, j, h), b = a - e;
                                    if (dot(a, a) < .2 || dot(b, b) < .2)
                                        continue;
                                    bool A = neighbour(a), B = neighbour(b);
                                    if (!A && !B)
                                        continue;
                                    int k = A ? 0 : 1;
                                    if (A && B)
                                        k = (mask >> common++) & 1;
                                    V w = k ? b : a;
                                    double z = clamp((k ? 1 : -1) * dot(w, e), -1., 1.);
                                    double p = 1024 * sqrt((1 - z) / (1 + z));
                                    double turns = atan2(dot(w, v), dot(w, u)) / (2 * acos(-1.));
                                    int t = mod(int(floor(turns * T + rep * 4067.235)));
                                    if (k && rev)
                                        t = mod(-t);
                                    side[k].push_back({t, int(p / G.step)});
                                }
                        check(common == 4 && side[0].size() + side[1].size() == L);
                        State parts[2]{};
                        Row times{};
                        for (int k : {0, 1}) {
                            auto &list = side[k];
                            sort(list.begin(), list.end());
                            int n = (int)list.size();
                            State &s = parts[k];
                            s.n = n;
                            s.first = n;
                            int rot = (rep * 5 + k) % n;
                            for (int i = 0; i < n; i++) {
                                auto [t, p] = list[(i + rot) % n];
                                t += T * (i + rot >= n);
                                times[k ? L - n + (rev ? n - 1 - i : i) : i] = (k && rev) ? -t : t;
                                s.span[i] = {p, p + 1};
                            }
                            check(s.sameSideStart());
                            State broad = s;
                            for (int i = 0; i < n; i++) {
                                auto &b = broad.span[i];
                                b.lo = max(0, b.lo - 9);
                                b.hi = min(G.top, b.hi + 10);
                            }
                            check(broad.sameSideStart());
                            check(solo.improve(broad, 5));
                            for (int i = 0; i < n; i++)
                                check(broad.span[i].lo <= s.span[i].lo &&
                                      broad.span[i].hi >= s.span[i].hi);
                        }
                        auto combined = join(parts[0], parts[1], rev);
                        int m = combined.first;
                        int pi = pivot(combined, 0, m), pj = pivot(combined, m, L);
                        int shift = times[pi] + mod(times[pj] - times[pi]) - times[pj];
                        for (int j = m; j < L; j++)
                            times[j] += shift;
                        for (int i = 0; i < L; i++)
                            for (int j = 0; j < L; j++)
                                check(combined.d[i][j] <= times[j] - times[i]);
                        check(angular(combined));
                        initial = nodes;
                        check(solve(combined));
                        auto impossible = parts[0];
                        impossible.span[0] = impossible.span[1] = Band{0, 1};
                        check(!impossible.sameSideStart());
                        checked++;
                    }
    cout << "FCC and HCP controls passed: " << checked << " feasible boxes and " << checked
         << " collisions" << endl;
}
