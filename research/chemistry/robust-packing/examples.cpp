// Positive controls for the local tests. The two exclusions use no floating
// point data.
#define LOCAL_LIBRARY
#include "directions.cpp"
#include "refine.cpp"
#include <cmath>
using V = array<double, 3>;
V operator-(V a, V b) { return {a[0] - b[0], a[1] - b[1], a[2] - b[2]}; }
double dot(V a, V b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
V cross(V a, V b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}
V unit(V a) {
  double r = sqrt(dot(a, a));
  return {a[0] / r, a[1] / r, a[2] / r};
}
V site(int hcp, int i, int j, int k) {
  int d = hcp ? 2 : 3;
  double t = ((k % d + d) % d) / 3.;
  return {i + t + (j + t) / 2, (j + t) * sqrt(3.) / 2, k * sqrt(2. / 3)};
}
bool neighbour(V a) { return abs(dot(a, a) - 1) < 1.e-7; }
int mod(int p) { return (p % T + T) % T; }

int main() {
  G.read("ordinary");
  H.read("special");
  ifstream nn("cosines");
  for (auto &v : N)
    check(bool(nn >> v));
  int count = 0;
  for (int hcp : {0, 1}) {
    vector<V> sphere;
    for (int i = -3; i <= 3; i++)
      for (int j = -3; j <= 3; j++)
        for (int k = -1; k <= 1; k++) {
          V a = site(hcp, i, j, k);
          if (neighbour(a))
            sphere.push_back(a);
        }
    check(sphere.size() == 12);
    for (int pole = 0; pole < 12; pole++)
      for (int rev : {-1, 1})
        for (int offset : {0, 42869, 128049}) {
          V w = sphere[pole];
          V u = unit(cross(w, {.7, 1., .3})), v = cross(w, u);
          vector<pair<int, double>> coords;
          for (int k = 0; k < 12; k++) {
            if (k == pole)
              continue;
            V a = sphere[k];
            double z = clamp(-dot(w, a), -1., 1.);
            double r = 256 * sqrt((1 - z) / (1 + z));
            double phase = atan2(dot(a, v), dot(a, u)) / (2 * acos(-1.));
            coords.push_back({mod(offset + floor(rev * T * phase)), r});
          }
          sort(coords.begin(), coords.end());
          for (int which = 0; which < 2; which++) {
            twoExtra = which;
            State s{11};
            for (int i = 0; i < 11; i++) {
              int x = int(coords[i].second);
              s.span[i] = {max(0, x - 4), min(444, x + 5)};
            }
            check(s.sameSideStart() && project(s, 2));
            for (int i = 0; i < 11; i++) {
              auto [phi, r] = coords[i];
              check(s.span[i].lo <= r && r <= s.span[i].hi);
              for (int j = 0; j < 11; j++)
                check(s.d[i][j] <= coords[j].first - phi);
            }
          }
          for (int label : {3, 6, 9}) {
            limit = label;
            Node a{};
            for (int i = 0; i < 11; i++) {
              int x = int(coords[i].second * B);
              a.box[i] = {x, x + 1};
              for (int j = 0; j < 11; j++)
                a.d[i][j] = coords[j].first - coords[i].first;
            }
            a.bad = (1 << (limit - 1)) - 1;
            a.initial();
            check(!a.prune());
            count++;
          }
        }
  }
  check(count == 432);
  cout << "Positive checks on eleven directions " << count << endl;
}
