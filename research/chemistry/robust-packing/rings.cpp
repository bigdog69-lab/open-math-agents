// Five full common neighbours of a non-bonded pair p,q are cyclically ordered
// about their axis. At p, test for four further full neighbours.
#define LOCAL_LIBRARY
#include "directions.cpp"
#include "refine.cpp"
const Band bands[] = {{0, 69}, {69, 130}, {130, 180}, {180, 216}, {456, 462}};
int word[11];
int words = 0, coarse = 0, kept = 0, markedSets = 0;
long long visits = 0, peak = 0;
void enumerate(int t, int cnt) {
  if (cnt > 5 || t - cnt > 6)
    return;
  if (t < 11) {
    // Rotate so that position zero is one of the four additional full
    // neighbours.
    for (int k = 0; k < (t == 0 ? 4 : 5); k++) {
      word[t] = k;
      enumerate(t + 1, cnt + (k == 4));
    }
    return;
  }
  words++;
  State s{11};
  for (int i = 0; i < 11; i++)
    s.span[i] = bands[word[i]];
  if (!s.sameSideStart())
    return;
  coarse++;
  if (!project(s, 1))
    return;
  kept++;
  Node p{};
  vector<int> ring;
  int extra = 0;
  for (int i = 0; i < 11; i++) {
    p.box[i] = {s.span[i].lo * B, s.span[i].hi * B};
    if (word[i] == 4)
      ring.push_back(i);
    else if (i != 0)
      extra |= 1 << i;
    for (int j = 0; j < 11; j++)
      p.d[i][j] = s.d[i][j];
  }
  check(ring.size() == 5 && __builtin_popcount(extra) == 5);
  for (int i = 0; i < 5; i++)
    for (int j = i + 1; j < 5; j++)
      p.req[ring[i]][ring[j]] = (j == i + 1 || j == i + 4) ? 1 : -1;
  // Choose the other three full neighbours. Only the two unspecified sites
  // may form a pair with arbitrary dot product up to 0.501.
  for (int mask = 0; mask < 2048; mask++) {
    if (__builtin_popcount(mask) != 3 || (mask & extra) != mask)
      continue;
    markedSets++;
    auto q = p;
    q.bad = extra ^ mask;
    q.initial();
    nodes = 0;
    check(exclude(q));
    visits += nodes;
    peak = max(peak, nodes);
  }
}
int main() {
  limit = 0;
  G.read("ordinary");
  loadCosines();
  enumerate(0, 0);
  check(words == 1032192 && markedSets == 10 * kept);
  cout << "rings words " << words << " coarse " << coarse << " kept " << kept
       << " assignments " << markedSets << " nodes " << visits << " peak "
       << peak << endl;
}
