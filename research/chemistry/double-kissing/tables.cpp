// Export exactly the bounds used by the C++ search for an independent check.
#include "single.hpp"
int main() {
    Cosines cs;
    Grid g({0, 274, 740, 1024, 1162, 1774}, 4, cs);
    for (auto c : cs.lo)
        cout << c << "\n";
    int n = int(g.pts.size());
    cout << n << "\n";
    for (int i = 0; i < n; i++)
        for (int j = 0; j <= i; j++)
            cout << g.pts[i] << " " << g.pts[j] << " " << g.g[i][j] << " " << g.cross[i][j] << "\n";
    return cout ? 0 : 1;
}
