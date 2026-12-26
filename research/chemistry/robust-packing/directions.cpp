#include "angles.hpp"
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
// A centre with eleven neighbours cannot have two further sites out to 1.12.
// Mark the first extra direction as axis. In cyclic order put the second at
// zero.
void partner() {
  twoExtra = true;
  const Band link[] = {{0, 69}, {69, 185}, {185, 298}, {298, 484}, {0, 514}};
  const int n = 12;
  int total = 0, coarse = 0;

  int a[12] = {4};
  function<void(int)> go = [&](int i) {
    if (i < n) {
      for (int v = 0; v < 4; v++) {
        a[i] = v;
        go(i + 1);
      }
      return;
    }
    for (int j = 1; j < 6; j++)
      if (a[j] != a[n - j]) {
        if (a[j] > a[n - j])
          return;
        break;
      }

    total++;
    State s{n};
    for (int j = 0; j < n; j++)
      s.span[j] = link[a[j]];
    if (!s.sameSideStart())
      return;
    coarse++;
    if (!project(s, 2))
      return;
    check(false);
  };
  go(1);
  cout << "partners " << total << " coarse " << coarse << " remain 0" << endl;
  check(total == 2099200 && coarse == 509851);
}

// After marking one deficient site, choose a dihedral representative of the
// remaining eleven.
void shells(int degree, int limit, int high, string file) {
  twoExtra = false;
  int n = 11;
  ofstream out(file);
  out.exceptions(ios::failbit | ios::badbit);
  const Band link[] = {{0, 69}, {69, 185}, {185, 298}, {442, 444}, {297, high}};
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
      for (int v = i ? a[0] : 0; v < 5; v++) {
        a[i] = v;
        go(i + 1);
      }
      return;
    }
    if (!canonical())
      return;
    if (count(a, a + n, 3) != degree || count(a, a + n, 4) >= limit)
      return;
    total++;
    State s{n};
    for (int j = 0; j < n; j++)
      s.span[j] = link[a[j]];
    if (!s.sameSideStart())
      return;
    coarse++;
    if (!project(s, 2))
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
    int mask = 0;
    for (int i = 0; i < n; i++)
      if (a[i] == 4)
        mask |= 1 << i;
    out << mask << "\n";
  };
  go(0);
  out.close();
  cout << "test " << limit << " words " << total << " coarse " << coarse
       << " kept " << kept << " widths " << cells << endl;
}

#ifndef LOCAL_LIBRARY
int main(int argc, char **argv) {
  check(argc == 2);
  string which = argv[1];
  G.read("ordinary");
  if (which == "pair") {
    H.read("special");
    partner();
  } else if (which == "shell") {
    shells(3, 3, 420, "case3");
    shells(2, 6, 380, "case6");
    shells(3, 9, 380, "case9");
  } else
    check(false);
}
#endif
