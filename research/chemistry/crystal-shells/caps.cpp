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
// Mark equatorial vertex 0 in each template, and take the outward
// polar axis opposite that vertex. The other equatorial points at
// heights +/-1/2 have p=1024/sqrt(3) or 1024 sqrt(3).
// The antipode can be assigned any longitude.
void controls() {
    int count = 0;
    for (bool hcp : {false, true}) {
        vector<int> cells = {443, 147, 443, 147, 256, 147, 443};
        if (hcp)
            cells.insert(cells.end(), {256, 443, 147});
        else
            cells.insert(cells.end(), {147, 443, 256});
        for (int pole = 0; pole < 10; pole++) {
            auto a = cells;
            a.insert(a.begin() + pole, 0);
            for (int start = 0; start < 11; start++)
                for (int dir : {-1, 1}) {
                    State s{11};
                    for (int j = 0; j < 11; j++) {
                        int lo = a[(start + 11 + dir * j) % 11];
                        s.span[j] = {lo, lo + 1};
                    }
                    check(s.sameSideStart() && project(s, 2));
                    count++;
                }
        }
    }
    State collision{2};
    collision.span[0] = collision.span[1] = {0, 1};
    check(!collision.sameSideStart());
    cout << "FCC and HCP controls " << count << " and a polar collision passed" << endl;
}

void run(int n, string file) {
    ofstream out(file);
    out.exceptions(ios::failbit | ios::badbit);
    // Grid indices are multiplied by four to give radial parameters.
    const Band cover[] = {{0, 68}, {68, 185}, {185, 340}, {340, 560}};
    const Band link[] = {{0, 69}, {69, 185}, {185, 298}, {442, 444}};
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
        // A marked point of degree at most three has at most three
        // other points in the last band.
        if (n == 11 && count(a, a + n, 3) > 3)
            return;
        State s{n};
        for (int j = 0; j < n; j++)
            s.span[j] = (n == 12 ? cover : link)[a[j]];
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
    check(total == (n == 12 ? 704370 : 192700));
    cout << "size " << n << " bracelets " << total << " coarse " << coarse << " kept " << kept
         << " cells " << cells << endl;
    if (n == 12)
        check(kept == 0 && coarse == 57235);
    if (n == 11)
        check(kept == 4 && coarse == 22326);
}
int main(int argc, char **argv) {
    check(argc == 4);
    G.read(argv[1]);
    controls();
    run(12, argv[2]);
    run(11, argv[3]);
}
