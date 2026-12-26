#define POINT_CONTROLS
#include "check.cpp"

int main(int argc, char **argv) {
    need(argc == 2);
    D.read(argv[1]);
    I r, t, s, u, z, rhs;
    int sign;
    int cnt = 0;
    I worst = 0;
    while (cin >> r >> t >> s >> u >> sign >> z >> rhs) {
        auto at = [](I x, I y, I step) {
            int b = upper_bound(D.R.begin(), D.R.end(), x) - D.R.begin() - 1;
            need(b >= 0);
            I l = D.R[b], h = b + 1 == D.n ? 7 * S : D.R[b + 1];
            return Tile{b, max(x - step, l), min(x + step, h), max(I(0), y - step),
                        min(S, y + step)};
        };
        for (I p : {I(0), S / 512, S / 32}) {
            Site a(at(r, t, p)), b(at(s, u, p));
            Pair pair(a, b, sign);
            need(pair.low <= z && z <= pair.high, "true separation omitted");
            I v = pair.check(max(pair.low, z - p), min(pair.high, z + p));
            if (v < rhs || (!p && v - rhs > S / 100000)) {
                cerr << cnt << ' ' << show(v) << ' ' << show(rhs) << ' ' << show(p) << endl;
                fail("upper bound mismatch");
            }
            if (!p)
                worst = max(worst, v - rhs);
        }
        cnt++;
    }
    need(cin.eof() && cnt > 0);
    cout << cnt << " exact comparisons, maximum excess on a singleton " << worst << " ticks"
         << endl;
}
