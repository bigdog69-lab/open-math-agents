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
void run(int n, string file) {
    ofstream out(file);
    out.exceptions(ios::failbit | ios::badbit);
    // Grid indices are multiplied by four to give radial parameters.
    const Band cover[] = {{0, 68}, {68, 185}, {185, 340}, {340, 560}};
    const Band bands[] = {{0, 74}, {74, 136}, {136, 198}, {442, 444}};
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
        // A marked point of degree five has exactly five
        // other points in the last band.
        if (n != 12 && count(a, a + n, 3) != 5)
            return;
        State s{n};
        for (int j = 0; j < n; j++)
            s.span[j] = (n == 12 ? cover : bands)[a[j]];
        if (!s.sameSideStart())
            return;
        coarse++;
        if (!project(s, n == 12 ? 2 : 1))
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
    const int counts[] = {1300, 4435, 15084, 53764, 192700, 704370};
    const int expected[] = {16, 64, 147, 154, 38, 0};
    check(total == counts[n - 7]);
    cout << "size " << n << " bracelets " << total << " coarse " << coarse << " kept " << kept
         << " cells " << cells << endl;
    check(kept == expected[n - 7]);
}
int main(int argc, char **argv) {
    check(argc == 2);
    G.read(argv[1]);
    for (int n = 7; n <= 12; n++)
        run(n, to_string(n) + ".txt");
}
