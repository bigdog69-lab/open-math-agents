#include "conditional.hpp"
#include <functional>
#include <sstream>

Conditional<8, 12> small;
Conditional<12, 12> fine;
Conditional<16, 12> finalPass;
bool project(State &s, int detail) {
    if (!small.improve(s, 6))
        return false;
    if (detail >= 1) {
        for (int r = 0; r < 4; r++) {
            auto old = s.span;
            if (!fine.improve(s, 8))
                return false;
            if (old == s.span)
                break;
        }
    }
    if (detail >= 2 && !finalPass.improve(s, 10))
        return false;
    return true;
}
void run(int n, string folder, int detail) {
    ofstream out(folder + "/" + to_string(n) + ".txt");
    out.exceptions(ios::failbit | ios::badbit);
    bool large = G.step * G.top == 2240;
    const int cuts[] = {0, (large ? 272 : 276) / G.step, 740 / G.step,
                        (large ? 1360 : 1164) / G.step, G.top};
    int total = 0, coarse = 0, kept = 0;
    long long cells = 0;
    int a[12] = {};
    // Choose the first letter minimal. Test all rotations and reflections
    // on completed strings. No test of partial words is required.
    auto canonical = [&]() {
        for (int i = 0; i < n; i++)
            if (a[i] == a[0])
                for (int dir : {1, -1})
                    for (int j = 1; j < n; j++) {
                        int val = a[(i + n + j * dir) % n];
                        if (val < a[j])
                            return false;
                        if (val > a[j])
                            break;
                    }
        return true;
    };
    function<void(int)> go = [&](int i) {
        if (i < n) {
            for (int v = i ? a[0] : 0; v < 4; v++) {
                a[i] = v;
                go(i + 1);
            }
            return;
        }
        if (!canonical())
            return;
        total++;
        State s{n, n};
        for (int j = 0; j < n; j++)
            s.span[j] = {cuts[a[j]], cuts[a[j] + 1]};
        if (!s.sameSideStart())
            return;
        coarse++;
        if (!project(s, detail))
            return;
        kept++;
        for (int j = 0; j < n; j++) {
            auto b = s.span[j];
            cells += b.count();
            out << b.lo << " " << b.hi << " ";
        }
        for (int j = 0; j < n; j++)
            for (int k = 0; k < n; k++)
                out << s.d[j][k] << " ";
        out << "\n";
    };
    go(0);
    out.close();
    // Independent check on the number of strings processed before
    // applying any geometric filters, using the dihedral orbit count.
    const int counts[] = {4435, 15084, 53764, 192700, 704370};
    check(total == counts[n - 8]);
    cout << "size " << n << " bracelets " << total << " coarse " << coarse << " kept " << kept
         << " cells " << cells << " elapsed " << double(clock()) / CLOCKS_PER_SEC << endl;
    if (n == 12)
        check(kept == 0);
}
int main(int argc, char **argv) {
    check(argc >= 5);
    G.read(argv[1]);
    check(G.bond == 1001 && G.unit == 1000 && G.step == 4);
    check(stoi(argv[3]) == (G.step * G.top == 2240 ? 2 : 1));
    for (int j = 4; j < argc; j++) {
        int n = stoi(argv[j]);
        check(n >= 8 && n <= 12);
        run(n, argv[2], stoi(argv[3]));
    }
}
