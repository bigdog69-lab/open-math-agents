#include "angles.hpp"
#include <sstream>
using Wide = __int128_t;
using I = int64_t;
const I U = I(1) << 50, F = 1000000000, R = 1 << 16;
const int B = 256;
I N[T / 2 + 1];
struct Bounds {
  I l, h, b, c;
};
Bounds bound(Band x) {
  I l = x.lo, r = x.hi;
  auto d = [](I p) { return p * p + R * R; };
  auto h = [&](I p) { return I(Wide(R * R - p * p) * F / d(p)); };
  auto z = [&](I p) { return I(Wide(2) * p * R * F / d(p)); };
  return {h(r) - 1, h(l) + 1, min(z(l), z(r)),
          l <= R && r >= R ? F : max(z(l), z(r)) + 1};
}
struct Interval {
  int low, high, far;
};
// If true angle alpha requires -cos(alpha) times a transverse product
// in [l,h] to be at least x, find the smallest possible circular tick count.
int ind(I x, I l, I h) {
  I den = x > 0 ? h : l;
  if (!den)
    return x > 0 ? T / 2 + 1 : 0;
  if (x > den)
    return T / 2 + 1;
  if (x <= -den)
    return 0;
  Wide num = Wide(x) * U;
  I ceil = num / den + (x > 0 && num % den != 0);
  return lower_bound(N, N + 1 + T / 2, ceil) - N;
}
// 0 for the five-member ring test. The other labels bound the number of marked
// sites including the pole.
int limit;
Interval span(Bounds p, Bounds q, bool extra) {
  // Relax each pair to its allowed dot-product ranges before considering
  // longitudes.
  auto [l, h] = minmax({p.l * q.l, p.l * q.h, p.h * q.l, p.h * q.h});
  I a = p.b * q.b, b = p.c * q.c;
  return {ind(l - 501000000 * F, a, b), T / 2 - ind(498900000 * F - h, a, b),
          ind(l - (extra ? (!limit       ? 501000000
                            : limit == 3 ? 459000000
                                         : 375000000)
                         : 149000000) *
                      F,
              a, b)};
}
using Arr = array<int, 11>;
using Mat = array<Arr, 11>;

struct Node {
  array<Band, 11> box;
  Mat d;
  Mat req{};
  int bad = 0;
  Interval a[11][11]{};
  int strict[11][11]{};
  Bounds b[11]{};
  void refresh(int i) {
    b[i] = bound(box[i]);
    for (int j = 0; j < 11; j++)
      if (j != i) {
        int u = min(i, j), v = max(i, j);
        auto g = span(b[i], b[j], true);
        strict[u][v] = span(b[i], b[j], false).far;
        if (initialized) {
          g.low = max(a[u][v].low, g.low);
          g.high = min(a[u][v].high, g.high);
        }
        a[u][v] = g;
      }
  }
  bool initialized = false;
  void initial() {
    for (int i = 0; i < 11; i++)
      b[i] = bound(box[i]);
    for (int i = 0; i < 11; i++)
      refresh(i);
    initialized = true;
  }
  bool prune() {
    for (int t = 0; t < 12; t++) {
      bool change = false;
      Arr present{}, absent{};
      for (int i = 0; i < 11; i++)
        for (int j = i + 1; j < 11; j++) {
          auto [lo, hi, k] = a[i][j];
          int l = d[i][j], h = -d[j][i], u = T + 1, v = -1;
          bool bond = false, far = false;
          auto clip = [&](int x, int y, bool &has) {
            int p = max(x, l), q = min(y, h);
            if (p <= q) {
              has = true;
              u = min(u, p);
              v = max(v, q);
            }
          };
          if (req[i][j] != -1) {
            clip(lo, hi, bond);
            clip(T - hi, T - lo, bond);
          }
          if (req[i][j] != 1) {
            if (!(bad & (1 << i)) || !(bad & (1 << j)))
              k = strict[i][j];
            clip(k, T - k, far);
          }
          if (!bond && !far)
            return true;
          if (u > l || v < h) {
            change = true;
            d[i][j] = u;
            d[j][i] = -v;
          }
          if (!far)
            present[i]++, present[j]++, req[i][j] = 1;
          if (!bond)
            absent[i]++, absent[j]++, req[i][j] = -1;
        }
      const int cap = (limit == 0 || limit == 3) ? 5 : 4;
      Arr need{};
      int sum = 0;
      for (int i = 0; i < 11; i++) {
        bool marked = bad & (1 << i);
        int raw = limit ? (marked ? 3 : 4) : (marked ? 0 : 3);
        int loss = limit && box[i].lo >= 442 * B;
        need[i] = max(present[i], raw - loss);
        sum += need[i];
        if (10 - absent[i] < need[i] || present[i] + loss > cap)
          return true;
      }
      if (sum > 40)
        return true;
      int poss = 0;
      for (int i = 0; i < 11; i++)
        poss += 10 - absent[i];
      // The eleven directions must induce between goal/2 and twenty edges.
      int goal = !limit ? 0 : limit == 9 ? 34 : limit == 6 ? 38 : 40;
      if (poss < goal)
        return true;
      for (int i = 0; i < 11; i++) {
        int mark = ((sum == 40 && present[i] == need[i]) ||
                    present[i] + (limit && box[i].lo >= 442 * B) == cap)
                       ? -1
                   : (absent[i] + need[i] == 10 || poss == goal) ? 1
                                                                 : 0;
        if (mark)
          for (int j = 0; j < 11; j++)
            if (i != j) {
              int &r = req[min(i, j)][max(i, j)];
              if (!r) {
                r = mark;
                change = true;
              }
            }
      }
      if (!change)
        break;
      for (int k = 0; k < 11; k++) {
        for (int i = 0; i < 11; i++)
          for (int j = 0; j < 11; j++)
            d[i][j] = max(d[i][j], d[i][k] + d[k][j]);
        for (int i = 0; i < 11; i++)
          if (d[i][i] > 0)
            return true;
      }
    }
    return false;
  }
};
// Latitude conditioning with known bond status.
template <int K> bool tightenLatitude(Node &p) {
  static Conditional<K, 11> f;
  auto &part = f.part;
  auto &M = f.M;
  auto &live = f.live;
  f.n = 11;
  f.count = 11 * K;
  Bounds bounds[11 * K];
  for (int i = 0; i < 11; i++) {
    auto b = p.box[i];
    int m = min(K, b.count());
    for (int j = 0; j < K; j++) {
      int u = i * K + j;
      live[u] = j < m;
      if (live[u]) {
        part[u] = {b.lo + b.count() * j / m, b.lo + b.count() * (j + 1) / m};
        bounds[u] = bound(part[u]);
      }
    }
  }
  for (int u = 0; u < f.count; u++) {
    int i = u / K;
    M[u][u] = live[u] ? 0 : BAD;
    for (int v = u + 1; v < f.count; v++) {
      int j = v / K;
      M[u][v] = M[v][u] = BAD;
      if (!live[u] || !live[v] || i == j)
        continue;
      auto [lo, hi, k] =
          span(bounds[u], bounds[v], (p.bad >> i & 1) && (p.bad >> j & 1));
      int l = p.d[i][j], h = -p.d[j][i], a = T + 1, b = -1;
      auto clip = [&](int x, int y) {
        int r = max(x, l), s = min(y, h);
        if (r <= s) {
          a = min(a, r);
          b = max(b, s);
        }
      };
      if (p.req[i][j] != -1) {
        clip(lo, hi);
        clip(T - hi, T - lo);
      }
      if (p.req[i][j] != 1)
        clip(k, T - k);
      if (a <= b) {
        M[u][v] = a;
        M[v][u] = -b;
      }
    }
  }
  if (!f.consistent())
    return false;
  for (int n = 0; n < 6; n++) {
    if (!f.sweep())
      break;
    if (!f.consistent())
      return false;
  }
  for (int i = 0; i < 11; i++) {
    int l = i * K, r = (i + 1) * K - 1;
    while (!live[l])
      l++;
    while (!live[r])
      r--;
    Band g{part[l].lo, part[r].hi};
    if (g != p.box[i]) {
      p.box[i] = g;
      p.refresh(i);
    }
    for (int j = 0; j < 11; j++)
      if (i != j) {
        int d = BAD;
        for (int u = l; u <= r; u++)
          for (int v = j * K; v < (j + 1) * K; v++)
            d = min(d, M[u][v]);
        if (d > T)
          return false;
        p.d[i][j] = max(p.d[i][j], d);
      }
  }
  return true;
}

long long nodes = 0;

bool exclude(Node &p) {
  nodes++;
  if (p.prune() || !tightenLatitude<5>(p) || p.prune())
    return true;
  int size = 1, m = -1;
  for (int i = 0; i < 11; i++) {
    auto b = p.box[i];
    if (b.count() > size) {
      m = i;
      size = b.count();
    }
  }
  if (m < 0) {
    cout << "open " << nodes << " ";
    for (auto b : p.box)
      cout << b.lo << " ";
    cout << endl;
    return false;
  }
  auto q = p;
  p.box[m].hi = q.box[m].lo = (p.box[m].lo + p.box[m].hi) / 2;
  p.refresh(m);
  q.refresh(m);
  return exclude(p) && exclude(q);
}

void run(int label) {
  limit = label;
  ifstream in("case" + to_string(label));
  check(in.good());
  string line;
  long long cases = 0, count = 0, peak = 0;
  int boxes = 0;
  while (getline(in, line)) {
    Node p{};
    stringstream ss(line);
    for (auto &b : p.box) {
      check(bool(ss >> b.lo >> b.hi));
      check(b.lo >= 0 && b.lo < b.hi && b.hi <= 444 &&
            (b.lo >= 442 || b.hi <= 420));
      b.lo *= B;
      b.hi *= B;
    }
    for (auto &a : p.d)
      for (auto &v : a) {
        check(bool(ss >> v));
        check(-T <= v && v <= T);
      }
    check(bool(ss >> p.bad));
    string s;
    check(!(ss >> s) && ss.eof());
    check(0 <= p.bad && p.bad < 2048 && __builtin_popcount(p.bad) < limit);
    // Fill the remaining marks in all ways, permitting unneeded marks.
    for (int mask = 0; mask < 2048; mask++) {
      if (__builtin_popcount(mask) != limit - 1 || (mask & p.bad) != p.bad)
        continue;
      cases++;
      nodes = 0;
      Node r = p;
      r.bad = mask;
      r.initial();
      check(exclude(r));
      count += nodes;
      peak = max(peak, nodes);
    }
    boxes++;
  }
  check(in.eof() && boxes > 0 && cases >= boxes);
  cout << "masks " << limit << " boxes " << boxes << " assignments " << cases
       << " nodes " << count << " peak " << peak << endl;
}
void loadCosines() {
  ifstream nn("cosines");
  for (auto &v : N) {
    check(bool(nn >> v));
    check(-U <= v && v <= U);
  }
  check(is_sorted(N, N + T / 2 + 1));
}
#ifndef LOCAL_LIBRARY
int main() {
  loadCosines();
  for (int label : {3, 6, 9})
    run(label);
}
#endif
