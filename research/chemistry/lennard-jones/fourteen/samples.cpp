// Optional cross-check against direct pointwise evaluation.
#define LJ_SAMPLES
#include "check.cpp"

int main(int argc, char **argv) {
    using namespace cert;
    check(argc == 3, "samples tables packet");
    Job job;
    std::ifstream f(argv[1]), g(argv[2]);
    job.table.read(f);
    job.read(g);
    int id = 0;
    for (auto &b : job.blocks) {
        for (int i = 0; i < 5; ++i) {
            int u = std::array<int, 5>{0, 8, 4, 3, 7}[i];
            int z = std::array<int, 5>{0, 0, 4, 17, 2511}[i];
            int t = std::array<int, 5>{0, 8, 4, 5, 2}[i];
            auto p = job.eval(b, A::make(u * Q / 8), A::make(z * Q / 16));
            auto combine = [&](bool high) {
                auto w = [&](int k) { return p[k].c + (high ? p[k].e : -p[k].e); };
                if (b.site())
                    return 64 * w(0);
                return (8 - t) * (8 - t) * w(0) + 2 * t * (8 - t) * w(1) + t * t * w(2);
            };
            std::cout << id << ' ' << b.sign << ' ' << b.i << ' ' << b.j << ' ' << b.l << ' ' << b.r
                      << ' ' << u << ' ' << z << ' ' << t << ' ' << combine(false) << ' '
                      << combine(true) << '\n';
        }
        ++id;
    }
}
