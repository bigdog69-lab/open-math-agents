#include "conditional.hpp"

vector<State> load(string folder, int n) {
    ifstream f(folder + "/" + to_string(n) + ".txt");
    check(f.good());
    vector<State> a;
    State s{n, n};
    int v;
    while (f >> v) {
        for (int i = 0; i < n; i++) {
            auto &b = s.span[i];
            if (i)
                f >> v;
            b.lo = v;
            check(bool(f >> b.hi));
            check(0 <= b.lo && b.lo < b.hi && b.hi <= G.top);
        }
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                check(bool(f >> s.d[i][j]));
                check(-T <= s.d[i][j] && s.d[i][j] <= T);
            }
        a.push_back(s);
    }
    check(f.eof() && !a.empty());
    return a;
}
int pivot(const State &s, int l, int r) {
    int k = l;
    for (int i = l + 1; i < r; i++)
        if (s.span[i].lo > s.span[k].lo)
            k = i;
    return k;
}
State join(const State &a, const State &b, bool rev) {
    State s{a.n + b.n, a.n};
    check(s.n == L);
    int m = s.first;
    for (int i = 0; i < m; i++) {
        s.span[i] = a.span[i];
        for (int j = 0; j < m; j++)
            s.d[i][j] = a.d[i][j];
    }
    for (int i = 0; i < b.n; i++) {
        s.span[m + i] = b.span[rev ? b.n - 1 - i : i];
        for (int j = 0; j < b.n; j++)
            s.d[m + i][m + j] = rev ? b.d[b.n - 1 - j][b.n - 1 - i] : b.d[i][j];
    }
    int u = pivot(s, 0, m), v = pivot(s, m, L);
    int g = G.gap(s.span[u], s.span[v], true);
    check(g <= T / 2);
    for (int i = 0; i < m; i++)
        for (int j = m; j < L; j++) {
            s.d[i][j] = s.d[i][u] + g + s.d[v][j];
            s.d[j][i] = s.d[j][v] + g - T + s.d[u][i];
        }
    return s;
}
struct Choice {
    int i = -1, j = -1, center = 0, rad = 0;
};

bool tighten(State &s, Choice &choice) {
    bool more = true;
    while (more) {
        choice = Choice{};
        more = false;
        int best = -1;
        for (int i = 0; i < s.first; i++)
            for (int j = s.first; j < s.n; j++) {
                int w = G.gap(s.span[i], s.span[j], true);
                if (w == 0)
                    continue;
                if (w > T / 2)
                    return false;
                int l = s.d[i][j], r = s.d[j][i];
                int a = nextGap(l, w), b = nextGap(r, w);
                if (a + b > 0)
                    return false;
                if (a > l || b > r) {
                    if (!s.add(i, j, a) || !s.add(j, i, b))
                        return false;
                    more = true;
                }
                if (more)
                    continue;
                int p = ((a + 4 * T) / T - 3) * T;
                if (p + w <= -b) {
                    int score = w + min(p - a, -b - p);
                    if (score > best) {
                        best = score;
                        choice = {i, j, p, w};
                    }
                }
            }
    }
    return true;
}
bool cut(State &s, Choice c, bool right) {
    if (right)
        return s.add(c.i, c.j, c.center + c.rad);
    return s.add(c.j, c.i, c.rad - c.center);
}
bool angular(State s) {
    Choice choice;
    if (!tighten(s, choice))
        return false;
    if (choice.i < 0)
        return true;
    State first = s;
    return (cut(first, choice, false) && angular(first)) || (cut(s, choice, true) && angular(s));
}

Conditional<3, 19> start;
Conditional<6, 19> middle;
Conditional<11, 19> deep;
long long nodes, initial;
State witness{};

bool solve(State s) {
    Choice c;
    nodes++;

    if (!tighten(s, c))
        return false;
    auto work = nodes - initial;
    bool ok =
        work <= 9 ? start.improve(s, 5) : (work <= 49 ? middle.improve(s, 6) : deep.improve(s, 7));
    if (!ok || !tighten(s, c))
        return false;
    if (c.i >= 0) {
        State b = s;
        return (cut(s, c, false) && solve(s)) || (cut(b, c, true) && solve(b));
    }
    int best = -1, idx = -1;
    State child[2];
    for (int i = 0; i < s.n; i++) {
        auto z = s.span[i];
        if (z.count() <= 1)
            continue;
        int mid = (z.lo + z.hi) / 2;
        State part[2] = {s, s};
        part[0].span[i].hi = mid;
        part[1].span[i].lo = mid;
        int score[2] = {};
        bool valid[2] = {true, true};
        for (int v = 0; v < 2; v++) {
            auto &p = part[v];
            for (int j = 0; j < s.n; j++)
                if (i != j) {
                    if (!p.tightenPair(i, j)) {
                        valid[v] = false;
                        break;
                    }
                    score[v] += p.d[i][j] + p.d[j][i] - s.d[i][j] - s.d[j][i];
                }
        }
        if (!valid[0] || !valid[1]) {
            if (!valid[0] && !valid[1])
                return false;
            return solve(part[valid[1] ? 1 : 0]);
        }
        int merit = score[0] + score[1] + 4 * min(score[0], score[1]);
        if (merit > best) {
            best = merit;
            idx = i;
            child[0] = part[0];
            child[1] = part[1];
        }
    }
    if (idx < 0) {
        witness = s;
        return true;
    }
    return solve(child[0]) || solve(child[1]);
}
#ifndef POSITIVE_TEST
int main(int argc, char **argv) {
    check(argc >= 4 && argc <= 8);
    G.read(argv[1]);
    check(G.step == 4 && G.top == 444 && G.bond == 1001 && G.unit == 1000);
    int n = stoi(argv[3]);
    check(n == 10 || n == 11);
    auto a = load(argv[2], n), b = load(argv[2], L - n);
    int stride = argc > 4 ? stoi(argv[4]) : 1, offset = argc > 5 ? stoi(argv[5]) : 0;
    int begin = argc > 6 ? stoi(argv[6]) : 0, end = argc > 7 ? stoi(argv[7]) : (int)a.size();

    check(stride > 0 && offset >= 0 && offset < stride && begin >= 0 && begin < end &&
          end <= (int)a.size());
    long long count = 0, open = 0, filtered = 0, worst = 0;
    auto seconds = []() { return double(clock()) / CLOCKS_PER_SEC; };
    double last = seconds();
    auto print = [&](int i) {
        cout << "side " << n << " from " << begin << " through " << i << " stride " << stride
             << " offset " << offset << " count " << count << " angular " << filtered << " nodes "
             << nodes << " worst " << worst << " unresolved " << open << " seconds " << seconds()
             << endl;
    };
    for (int i = begin; i < end; i++) {
        for (int j = 0; j < (int)b.size(); j++)
            for (int rev : {0, 1}) {
                if ((2 * (i * (long long)b.size() + j) + rev) % stride != offset)
                    continue;
                count++;
                auto s = join(a[i], b[j], rev);
                if (!angular(s))
                    continue;
                filtered++;
                initial = nodes;
                if (solve(s)) {
                    open++;
                    cout << "open " << i << " " << j << " " << rev << " nodes " << nodes - initial
                         << endl;
                    for (auto t : witness.span)
                        cout << t.lo << "-" << t.hi << " ";
                    cout << endl;
                }
                worst = max(worst, nodes - initial);
            }
        if (seconds() - last > 30) {
            print(i);
            last = seconds();
        }
    }
    print(end - 1);
    cout << "done " << a.size() << " " << b.size() << " unresolved " << open << endl;
    return open ? 1 : 0;
}

#endif
