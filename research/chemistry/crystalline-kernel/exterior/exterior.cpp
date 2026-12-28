// Delone sets and the crystalline kernel. Exterior-contact exclusion.
// bigdog69-lab with OpenAI Codex, 2026. See exterior.pdf for the proof.
// g++ -std=c++20 -O3 exterior.cpp -o exterior && ./exterior
//
// K=26 means [l/S,h/S], S=2^26. All arithmetic affecting an inequality
// uses integers. A square root estimate must pass two integer tests.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Z = long long;
constexpr int K = 26;
constexpr Z S = Z(1) << K;
Z isq(Z a) {
  if (a < 0 || a > 512 * S) abort();
  Z n = a * S;
  double g = sqrt(double(n));
  if (!(0 <= g && g <= 24 * S)) abort();
  Z r = Z(g);
  if (r * r > n) --r;
  if (r < 0 || r * r > n || (r + 1) * (r + 1) <= n) abort();
  return r;
}
struct I {
  Z l, h;
  I(int k = 0) : l(Z(k) * S), h(l) {
    if (k < -2048 || k > 2048) abort();
  }
  I(Z a, Z b) : l(a), h(b) {
    if (a > b || a < -2048 * S || b > 2048 * S) abort();
  }
  Z width() const { return h - l; }
};
I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }
I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }
I operator-(I a) { return {-a.h, -a.l}; }
Z ab(I x) { return max(-x.l, x.h); }
Z low(I x) { return max(Z(0), max(x.l, -x.h)); }
I mid(I a) {
  Z t = (a.l + a.h) >> 1;
  return {t, t};
}
I absI(I a) { return {low(a), ab(a)}; }
// C++20 signed right shifts round down, including for negative inputs.
I operator*(I a, I b) {
  if (ab(a) > 42 * S || ab(b) > 42 * S) abort();
  Z p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
  return {min(min(p, q), min(r, s)) >> K, (max(max(p, q), max(r, s)) + S - 1) >> K};
}
I sq(I a) {
  if (ab(a) > 42 * S) abort();
  Z x = low(a), y = ab(a);
  return {x * x >> K, (y * y + S - 1) >> K};
}
I rt(I a) { return {isq(max(Z(0), a.l)), isq(a.h) + 1}; }
I inv(I a) {
  if (a.l <= 0) abort();
  return {S * S / a.h, (S * S + a.l - 1) / a.l};
}
I operator/(I a, I b) { return a * inv(b); }
I meet(I a, I b) { return {max(a.l, b.l), min(a.h, b.h)}; }
I rat(int n, int d) {
  if (n < 0 || d <= 0) abort();
  return I{n * S / d, (n * S + d - 1) / d};
}
struct V {
  I x, y, z;
  V operator+(V o) const { return {x + o.x, y + o.y, z + o.z}; }
  V operator-(V o) const { return {x - o.x, y - o.y, z - o.z}; }
  V operator-() const { return {-x, -y, -z}; }
  V operator*(I k) const { return {x * k, y * k, z * k}; }
  I dot(V o) const { return x * o.x + y * o.y + z * o.z; }
  V cross(V o) const { return {y * o.z - z * o.y, z * o.x - x * o.z, x * o.y - y * o.x}; }
  I sqn() const { return sq(x) + sq(y) + sq(z); }
  V turn(V axis, I c, I s) const {
    return (*this) * c + axis * ((1 - c) * axis.dot(*this)) + axis.cross(*this) * s;
  }
  // R(axis)-identity applied to this vector.
  V minusTurn(V axis, I c, I s) const {
    return axis.cross(axis.cross(*this)) * (1 - c) + axis.cross(*this) * s;
  }
  V cyc() const { return {z, x, y}; }
};
const I half = rat(1, 2), sq5 = rt(5), kap = inv(sq5), A = rt((1 + 2 * kap) / 3),
        B = rt(1 - sq(A)), d = 2 * kap, co = (1 + sq5) / 4, si = rt(1 - sq(co)),
        c = (sq5 - 1) / 4, s = rt(1 - sq(c)), f = B / A;
const V e{0, 0, 1}, u{B, 0, A};
// Vertex and face lists. The contact is on face (0,1,2).
V vs[12], us[20];
int inc[3][5], cn[3];
void setup() {
  vs[0] = e;
  vs[1] = {d * co, d * si, kap};
  vs[2] = {d * co, -d * si, kap};
  vs[3] = vs[1].turn(e, c, s);
  vs[4] = vs[2].turn(e, c, -s);
  vs[5] = {-d, 0, kap};
  for (int j = 0; j < 6; j++)
    vs[j + 6] = -vs[j];
  int w = 0;
  for (int i = 0; i < 12; i++)
    for (int j = i + 1; j < 12; j++)
      for (int k = j + 1; k < 12; k++) {
        if (vs[i].dot(vs[j]).h < 0 || vs[j].dot(vs[k]).h < 0 || vs[k].dot(vs[i]).h < 0) continue;
        if (w >= 20 || vs[i].dot(vs[j]).l <= 0 || vs[j].dot(vs[k]).l <= 0 ||
            vs[k].dot(vs[i]).l <= 0)
          abort();
        V n = (vs[i] + vs[j] + vs[k]) * inv(3 * A);
        us[w] = n;
        for (int t : {i, j, k})
          if (t < 3) {
            if (cn[t] >= 5) abort();
            inc[t][cn[t]++] = w;
          }

        w++;
      }
  if (w != 20) abort();
  for (int n : cn)
    if (n != 5) abort();
}
struct Box {
  int domain, chart, order, depth;
  I t[5]; // p, x, k, j, l
};
struct Region {
  I p, x, k, h2, h, zeta;
  V n, z;
  I C;
  int ord;
  bool cent;
  // Sufficient exclusion for all rotations with short turn bound.
  bool fail(I b, I a, I g = 0) const {
    if (g.h < 0) abort();
    if (g.h == 0) return b.h < (C * absI(a)).l;
    if (ord == 5)
      return ((1 - c) * b + g).h < (s * absI(a)).l || ((1 + co) * b + g).h < (si * absI(a)).l;
    if ((b + g).h < 0) return true;
    return (b + g).h < (rat(9009, 10000) * rt(sq(b) + sq(a))).l;
  }
  bool tight(V T, V D) const {
    V t = T.cross(n);
    return fail(t.dot(D.cross(n)), t.dot(D));
  }
  // An inner site p*v and all twenty exclusion balls.
  bool from(I p0, V v, V T) const {
    V t = T.cross(n);
    for (V w : us) {
      I g0 = p0 * (A - v.dot(w));
      if (fail(t.dot((w - z).cross(n)), t.dot(w - z), g0)) return true;
    }
    return false;
  }
  // An outer site Y, initially on the sphere centered at W.
  bool outer(V Y, V T, V W) const {
    V t = T.cross(n);
    for (V w : us) {
      I g0 = Y.dot(W - w);
      if (fail(t.dot((w - z).cross(n)), t.dot(w - z), g0)) return true;
    }
    return false;
  }

  // A second enclosure of the same order-five tests, centered at
  // reference parameters. dy bounds displacement from reference site Y.
  V zm, nm;
  I dz, dn, dp;
  bool collide(V Y, I dy) const {
    V T = Y - zm;
    I d0 = rt(T.sqn());
    I E = h - (dy + rat(1176, 1000) * dz + dn * d0 * (1 - c + s));
    if (E.l <= 0) return false;
    Z E2 = sq(E).l;
    for (I t : {s, -s}) {
      V w = zm + T.turn(nm, c, t);
      for (V q : us) {
        V R = q - w;
        if (low(R.x) > E.l || low(R.y) > E.l || low(R.z) > E.l) continue;
        if (R.sqn().h < E2) return true;
      }
    }
    return false;
  }
  bool exclude(const Box &box) {
    p = box.t[0];
    x = box.t[1];
    k = box.t[2];
    ord = box.order;
    // Unit axis on one of three charts; its sign does not matter.
    V w = {box.t[3], box.t[4], 1};
    for (int j = 0; j < box.chart; j++)
      w = w.cyc();
    n = w * inv(rt(w.sqn()));
    C = (ord == 5 ? co / si : rat(2076, 1000));
    I ap = p - A;
    h2 = sq(B) + sq(ap);
    h = rt(h2);
    cent = box.domain == 2;
    bool pole = box.domain == 0;
    // Two parameter triangles in the chamber, and the exact center.
    const I b0 = f * sq(co), b1 = f * sq(si);
    I ay = f * co * si * k;
    I b = pole ? b0 * x : f - b1 * x, y = ay * x;
    I c0 = 1 + sq(b) + sq(y);
    I U = A + B * b;
    I delta = c0 * sq(ap) + b * (2 * A * B + b * (sq(B) - sq(A))) - sq(y) * sq(A);
    if (pole) delta = c0 * sq(ap) + b * (2 * A * B + b * (sq(B) - sq(A) * (1 + sq(si / co * k))));
    zeta = (U + rt(delta)) / c0;
    if (cent) {
      zeta = (1 + h) * A;
      z = u * (1 + h);
    } else {
      zeta = meet(zeta, I(A.l, 2 * S));
      z = V{b, y, 1} * zeta;
    }
    // Sharpen zeta by differencing the two quadratic equations.
    // The reference b,y need not lie in the same chamber.
    if (!cent && box.depth >= 9) {
      I bm = mid(b), ym = mid(y), pm = mid(p);
      I cm = 1 + sq(bm) + sq(ym), um = A + B * bm;
      I rad = sq(um) - cm * (2 * A - pm) * pm;
      if (rad.l < 0) abort();
      I dm = rt(rad);
      I xm = (um + dm) / cm;
      I den = rt(delta) + dm;
      if (den.l >= S / 22) {
        I eps = ((b - bm) * (B * (zeta + xm) - xm * zeta * (b + bm)) -
                 (y - ym) * (y + ym) * xm * zeta + (p - pm) * (p + pm - 2 * A)) /
                den;
        zeta = meet(zeta, xm + eps);
        z = V{b, y, 1} * zeta;
      }
      zm = V{bm, ym, 1} * xm;
      dz = rt((z - zm).sqn());
      dp = absI(p - pm);
      V wm{mid(w.x), mid(w.y), mid(w.z)};
      nm = wm * inv(rt(wm.sqn()));
      dn = rt((wm - w).sqn()) / rt(w.sqn());
      I dn0{0, dn.h};
      auto crop = [&](I a, I b) { return meet(a, b + I{-dn0.h, dn0.h}); };
      n = {crop(n.x, nm.x), crop(n.y, nm.y), crop(n.z, nm.z)};
    }
    // For small p the two closest directions cannot both be fixed.
    if (p.h <= rat(48, 100).l) {
      I up = ord == 5 ? rat(1176, 1000) : rat(87, 100);
      if ((sq(up) * z.cross(n).sqn()).h < (4 * sq(ap)).l) return true;
    }
    if (!cent) {
      // Two face neighbors and two vertex neighbors. Cancel vanishing
      // factors in T near a chamber endpoint before testing.
      V R0 = pole ? V{b, y, 1} : V{-b1, ay, 0};
      for (I turn : {rt(3) * half, -rt(3) * half})
        if (tight(R0.minusTurn(u, -half, turn), u - z)) return true;
      V R1 = pole ? V{b0, ay, 0} : V{b, y, 0};
      for (I turn : {s, -s})
        if (tight(R1.minusTurn(e, c, turn), u.turn(e, c, turn) - z)) return true;
    }
    for (int i = 0; i < 3; i++) {
      // Five tight centers for each inner site. Near the vertex use
      // the sphere equation before dividing the displacement by z.x.
      V t = vs[i] * p - z;
      if (pole && i == 0) {
        I r = si / co * k, a1 = (1 + sq(r)) * z.x - 2 * B;
        if (a1.h < 0) {
          I H = zeta + p - 2 * A;
          H = meet(H, I(0, 4 * S));
          t = V{-H, -r * H, a1};
        }
      }
      for (int j = 0; j < 5; j++)
        if (tight(t, us[inc[i][j]] - z)) return true;
    }
    // The two exact exceptions proved separately in the text.
    if (ord == 5 && h.h < rat(64, 100).l) {
      if (cent || (z - u * (1 + h)).sqn().h < sq(rat(6, 1000)).l) {
        for (V m : vs)
          if ((n - m).sqn().h < sq(rat(cent ? 31 : 23, 1000)).l) return true;
      }
    }
    // Additional tests need not run on coarse boxes. A negative
    // return means subdivide, never that the box has passed.
    if (!cent && ord == 5 && box.depth >= 12) {
      for (I turn : {rt(3) * half, -rt(3) * half})
        if (collide(zm.turn(u, -half, turn), dz)) return true;
      for (int i = 0; i < 3; i++)
        if (collide(vs[i] * mid(p), dp)) return true;
      for (I turn : {s, -s})
        if (collide(zm.turn(e, c, turn), dz)) return true;
    }
    if (box.depth < 14) return false;
    for (int i = 0; i < 3; i++)
      if (from(p, vs[i], vs[i] * p - z)) return true;
    if (!cent) {
      for (I turn : {rt(3) * half, -rt(3) * half}) {
        V T = z.minusTurn(u, -half, turn);
        if (outer(z + T, T, u)) return true;
      }
    }
    for (int i = 0; i < 3; i++) {
      for (I turn : {s, -s}) {
        V T = z.minusTurn(vs[i], c, turn);
        if (i > 0 && !cent && T.sqn().h > (4 * h2).l) continue;
        V W = u.turn(vs[i], c, turn);
        if (tight(T, W - z) || outer(z + T, T, W)) return true;
      }
    }
    if (!cent && ord == 5 && box.depth >= 17) {
      // Images under R0^k R1 R0^j, with a separate visibility test.
      V P = zm;
      for (int j = 0; j < 5; j++) {
        V Y = P.turn(vs[1], c, s);
        for (int k = 0; k < 5; k++) {
          if ((rt((Y - zm).sqn()) + 2 * dz).h <= (2 * h).l && collide(Y, dz)) return true;
          Y = Y.turn(e, c, s);
        }
        P = P.turn(e, c, s);
      }
    }
    // Additional sites, only when the entire box guarantees visibility.
    if (!cent && box.depth >= 19) {
      for (int i = 0; i < 3; i++)
        for (I a : {s, -s})
          for (I b : {rt(3) * half, -rt(3) * half}) {
            V Y = z.turn(u, -half, b).turn(vs[i], c, a), W = u.turn(vs[i], c, a), T = Y - z;
            if (T.sqn().h <= (4 * h2).l && (tight(T, W - z) || outer(Y, T, W))) return true;
          }
      for (int i = 3; i < 12; i++) {
        V t = vs[i] * p - z;
        if (t.sqn().h <= (4 * h2).l && from(p, vs[i], t)) return true;
      }
    }
    return false;
  }
};

// A split duplicates its boundary. Only successful exclusions count.
Z visit(Box box) {
  Region r;
  if (r.exclude(box)) return 1;
  int wt[5] = {100, 86, 50, 135, 135};
  int j = 0;
  for (int i = 1; i < 5; i++)
    if (wt[i] * box.t[i].width() > wt[j] * box.t[j].width()) j = i;
  I a = box.t[j];
  Z m = (a.l + a.h) >> 1;
  if (m <= a.l || m >= a.h || box.depth >= 72) abort();
  box.depth++;
  box.t[j].h = m;
  Z left = visit(box);
  box.t[j] = I(m, a.h);
  Z right = visit(box);
  if (left > 100000000 || right > 100000000) abort();
  return left + right;
}

int main() {
  setup();
  Z total = 0;
  for (int domain = 0; domain < 3; domain++) {
    for (int chart = 0; chart < 3; chart++) {
      for (int order : {5, 7}) {
        Box b{domain, chart, order, 0, {{0, 2 * A.h}, {0, S}, {0, S}, {-S, S}, {-S, S}}};
        if (domain == 2) b.t[1] = b.t[2] = I(0);
        Z leaves = visit(b);
        printf("domain %d chart %d order %s  %lld leaves\n", domain, chart,
               order == 5 ? "5" : ">=7", leaves);
        fflush(stdout);
        total += leaves;
      }
    }
  }
  printf("PASS  %lld leaves across 18 charts\n", total);
}
