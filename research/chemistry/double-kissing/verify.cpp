// Each job processes precisely the residues equal to offset modulo stride.
// Reversing the second cyclic word restores both relative orientations.
#include "project.hpp"
#include "adapt.hpp"
#ifndef K0
#define K0 12
#endif
int main(int argc, char **argv) {
    require(7 <= argc && argc <= 11);
    require((atoi(argv[1]) == 11 || atoi(argv[1]) == 10) && atoi(argv[2]) > 0);
    Cosines cs;
    int m = atoi(argv[1]), n = P - m, step = atoi(argv[2]), iters = atoi(argv[5]);
    Grid g({0, 274, 740, 1024, 1162, 1774}, step, cs);
    auto as = project<K0>(g, m, argv[3], iters), bs = project<K0>(g, n, argv[4], iters);
    auto rs = bs;
    for (int j = 0; j < int(bs.size()); j++)
        rs[j] = bs[j].reversed(n);
    Solver s{{g, m, n}};
    long long count = 0, hit = 0, boxes = 0, unresolved = 0, peak = 0;
    s.mode = atoi(argv[6]);
    int stride = argc > 7 ? atoi(argv[7]) : 1, offset = argc > 8 ? atoi(argv[8]) : 0;
    int begin = argc > 9 ? atoi(argv[9]) : 0, end = argc > 10 ? atoi(argv[10]) : int(as.size());
    require(0 <= begin && begin < end && end <= int(as.size()) && stride > 0 && 0 <= offset &&
            offset < stride);
    double last = double(clock()) / CLOCKS_PER_SEC;
    int row = -1;
    auto progress = [&]() {
        cout << "rows " << begin << ".." << row << " count " << count << " projected " << boxes
             << " pass " << hit << " open " << unresolved << " nodes " << s.nodes << " lifts "
             << s.tests() << " peak " << peak << " time " << double(clock()) / CLOCKS_PER_SEC
             << endl;
    };
    for (int i = begin; i < end; i++) {
        for (int j = 0; j < (int)bs.size(); j++)
            for (bool rev : {false, true}) {
                if ((2LL * (i * (long long)bs.size() + j) + rev) % stride != offset)
                    continue;
                count++;
                auto &a = as[i];
                auto &b = (rev ? rs : bs)[j];
                Matrix d;
                if (!combineD(g, m, a, b, d))
                    continue;
                boxes++;
                auto v = combine(a.a, b.a, m, false);
                Joint judge{g, m, n};
                if (!judge.visit(v, d))
                    continue;
                ++hit;
                auto prev = s.nodes;
                if (s.solve(v, d)) {
                    ++unresolved;
                    cout << "open " << i << " " << j << " " << int(rev) << " count " << count
                         << endl;
                    s.witnessOut(cout);
                }
                peak = max(peak, s.nodes - prev);
                double elapsed = double(clock()) / CLOCKS_PER_SEC;
                if (elapsed - last > 30) {
                    progress();
                    last = elapsed;
                }
            }
        row = i;
    }
    progress();
    cout << "completed " << begin << " " << end << " of " << as.size() << " rows stride " << stride
         << " offset " << offset << " unresolved " << unresolved << endl;
    return unresolved ? 1 : 0;
}
