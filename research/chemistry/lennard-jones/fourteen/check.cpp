#include "arith.hpp"
#include <iomanip>
#include <map>
#include <string>

namespace cert {
constexpr int maxK = 128;
struct Cylinder {
    A transverse, axial, damping;
};
struct Quadratic {
    A a, b, c;
    A eval(A u) const { return a + u * (b + u * c); }
};
struct Block {
    int sign, i, j, l, r, terms;
    std::array<std::array<Quadratic, maxK>, 3> rows;
    bool site() const { return sign == 0; }
    int count() const { return site() ? 1 : 3; }
};
struct Job {
    Tables table;
    A k, beta;
    std::vector<A> frequencies;
    std::vector<Cylinder> cyl;
    std::vector<Block> blocks;

    static A readA(std::istream &f) {
        I z;
        check(bool(f >> z) && -1024 * Q <= z && z <= 1024 * Q, "packet number");
        return A::from(z);
    }
    void read(std::istream &f) {
        I q;
        int ns, np, n;
        check(bool(f >> q >> ns >> np >> n) && q == Q && 0 < ns && ns <= 8 && np >= 0 && np <= 32 &&
                  n > 0 && n <= 5000,
              "packet header");
        k = readA(f);
        beta = readA(f);
        for (int i = 0; i < ns; ++i)
            frequencies.push_back(readA(f));
        for (int i = 0; i < np; ++i)
            cyl.push_back({readA(f), readA(f), readA(f)});
        blocks.resize(n);
        for (auto &b : blocks) {
            check(bool(f >> b.sign >> b.i >> b.j >> b.l >> b.r), "piece");
            int cut = b.site() ? 12 : 8;
            check(-1 <= b.sign && b.sign <= 1 && 0 <= b.l && b.l < b.r && b.r <= 120 &&
                      (b.r <= cut || b.l >= cut),
                  "piece domain");
            b.terms = 2 + ns * (b.site() ? 7 : 5) + np * 2;
            check(b.terms <= maxK, "too many fields");
            for (int j = 0; j < b.count(); ++j)
                for (int i = 0; i < b.terms; ++i) {
                    auto &v = b.rows[j][i];
                    v.a = readA(f);
                    v.b = readA(f);
                    v.c = readA(f);
                }
        }
        f >> std::ws;
        check(f.eof(), "trailing packet data");
    }

    std::pair<A, A> interaction(A s) const {
        auto inv = s.inverse();
        auto inv3 = (inv * inv * inv).bounded(Q);
        auto f = (inv3 * inv * (one - inv3.twice())).bounded(Q);
        auto score = ((inv3 * (one - inv3)).twice().twice()).bounded(Q);
        return {f, beta * score};
    }
    // Return the one site coefficient or the three Bernstein coefficients
    // for this axial gap and excess squared distance.
    std::array<A, 3> eval(const Block &b, A u, A z) const {
        const bool site = b.site();
        const A d = A::make(b.l * (Q / 8)) + A::make((b.r - b.l) * (Q / 8)) * u;
        const A h = site ? d - half : d;
        const bool low = b.r <= (site ? 12 : 8);
        const A s = low ? one + z : h * h + z;
        const A t = low ? s - h * h : z;
        const A rad2 = site ? s + d - A::make(Q / 4) : s;
        std::array<A, maxK> y;
        auto [f, score] = interaction(s);
        A fixed;
        if (site) {
            auto [g, score2] = interaction(s + d.twice());
            y[0] = f * h + g * (d + half);
            fixed = (g * (d + half) - f * h) * half + (f + g) * (k * t) + score + score2;
        } else {
            y[0] = f * d;
            fixed = f * (k * t) + score;
        }
        y[1] = one;
        int idx = 2;
        const int m = site ? 3 : 2;
        for (auto f2 : frequencies) {
            for (int j = -m; j <= m; ++j) {
                A a = A::make((j + (site ? 1 : 0)) * (Q / 2));
                auto arg = low ? s + a * (h.twice() + a) : (h + a) * (h + a) + z;
                y[idx++] = table.phi(3, f2 * arg);
            }
        }
        A exp{}, prev = A::make(-Q);
        for (auto g : cyl) {
            if (prev.c != g.damping.c) {
                prev = g.damping;
                exp = table.phi(0, prev * rad2);
            }
            A common = exp * table.phi(2, g.transverse * t);
            auto [c, si] = table.trig(g.axial * d);
            y[idx++] = common * c;
            y[idx++] = common * si;
        }
        check(idx == b.terms, "coefficient count");
        std::array<A, 3> out{};
        for (int j = 0; j < b.count(); ++j) {
            A r = fixed;
            const auto &row = b.rows[j];
            for (int i = 0; i < b.terms; ++i)
                r = r + row[i].eval(u) * y[i];
            out[j] = r;
        }
        return out;
    }
};

struct Proof {
    const Job &job;
    const Block &b;
    I nodes = 0, leaves = 0, deepest = 0;
    static bool negative(I a, I m, I c) {
        return a < 0 && c < 0 && (m <= 0 || W(m) * m < W(a) * c);
    }
    bool ok(const std::array<A, 3> &p) const {
        if (b.site())
            return p[0].c + p[0].width() < 0;
        for (I x : {-1, 1})
            for (I y : {-1, 1})
                if (!negative(p[0].at(x, y), p[1].at(x, y), p[2].at(x, y)))
                    return false;
        return true;
    }
    void prove(I l, I r, I a, I c, int depth) {
        ++nodes;
        deepest = std::max(deepest, I(depth));
        check((r - l) % 2 == 0 && (c - a) % 2 == 0, "subdivision limit");
        I dw = (r - l) * (b.r - b.l) / 8, zw = c - a;
        // The broad starting strips can be subdivided without evaluation.
        if (dw <= Q && zw <= 4 * Q) {
            auto q = job.eval(b, A::axis(l, r, true), A::axis(a, c, false));
            if (ok(q)) {
                ++leaves;
                return;
            }
            if (depth > 50 || (dw < Q / 100000 && zw < Q / 100000)) {
                std::cerr << "inconclusive piece " << b.sign << ' ' << b.i << ' ' << b.j
                          << " gap range " << b.l << ' ' << b.r << " normalized box " << l << ' '
                          << r << ' ' << a << ' ' << c << " coefficients ";
                for (auto v : q)
                    std::cerr << v.c << '/' << v.width() << ' ';
                std::cerr << std::endl;
                fail("unproved box");
            }
        }
        bool split = W(dw) * dw * ((W(Q) + a) >> 16) * 3 > W(zw) * zw * (Q >> 16);
        if (split) {
            I m = (l + r) / 2;
            prove(l, m, a, c, depth + 1);
            prove(m, r, a, c, depth + 1);
        } else {
            I m = (a + c) / 2;
            prove(l, r, a, m, depth + 1);
            prove(l, r, m, c, depth + 1);
        }
    }
};
} // namespace cert

#ifndef LJ_SAMPLES
int main(int argc, char **argv) {
    using namespace cert;
    check(argc >= 3 && argc <= 5, "check tables packet [start [end]]");
    Job j;
    std::ifstream f(argv[1]), g(argv[2]);
    j.table.read(f);
    j.read(g);
    int count = int(j.blocks.size());
    int first = (argc > 3 ? std::stoi(argv[3]) : 0);
    int end = (argc > 4 ? std::stoi(argv[4]) : count);
    check(first >= 0 && first < end && end <= count, "range");
    std::int64_t total = 0, nodes = 0, depth = 0;
    for (int i = first; i < end; ++i) {
        Proof p{j, j.blocks[i]};
        p.prove(0, Q, 0, 196 * Q, 0);
        check(p.nodes == 2 * p.leaves - 1, "binary tree");
        total += p.leaves;
        nodes += p.nodes;
        depth = std::max(depth, p.deepest);
        if (i % 20 == 0 || i == end - 1)
            std::cerr << i << ' ' << p.leaves << ' ' << total << ' ' << depth << std::endl;
    }
    std::cout << "checked [" << first << ", " << end << ") of " << count << " pieces, " << total
              << " leaves, " << nodes << " nodes, maximum depth " << depth << std::endl;
}

#endif
