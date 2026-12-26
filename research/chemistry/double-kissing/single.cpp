// Contract each canonical word by excluding impossible prefixes and suffixes of cells.
#include "single.hpp"
int main(int argc, char **argv) {
    require(argc == 6);
    int n = atoi(argv[1]), step = atoi(argv[2]), mode = atoi(argv[3]);
    require(8 <= n && n <= 11 && step > 0 && mode == 2);
    stringstream ss(argv[4]);
    vector<int> xs;
    int v;
    while (ss >> v)
        xs.push_back(v);
    require(xs.size() == 5 && xs.front() == 0 && xs.back() <= 1774);
    for (int i = 0; i < 4; i++)
        require(xs[i] < xs[i + 1]);
    Cosines cs;
    Side s(n, xs, cs);
    s.fill();
    Grid g(xs, step, cs);
    Test test{g, n};
    ofstream file(argv[5]);
    file.exceptions(ios::badbit | ios::failbit);
    long long count = 0, index = 0;
    vector<int> h(n + 1);
    I radii{};
    radii.fill(1774);
    for (auto &w : s.feasible) {
        index++;
        Region a = g.region(s, w);
        if (!(mode ? test.contract(a, mode == 2) : test.exists(a)))
            continue;
        count++;
        I sortp{};
        for (int i = 0; i < n; i++) {
            file << g.pts[a[i].l] << " " << g.pts[a[i].r] << " ";
            sortp[i] = g.pts[a[i].l];
        }
        file << "\n";
        h[std::count(w.begin(), w.begin() + n, s.bandCount - 1)]++;
        sort(sortp.begin(), sortp.begin() + n, greater<int>());
        for (int i = 0; i < n; i++)
            radii[i] = min(radii[i], sortp[i]);
    }
    file.close();
    cout << n << " step " << step << " coarse " << index << " remain " << count << " visits "
         << test.visits << " time " << double(clock()) / CLOCKS_PER_SEC << "s\nmax label ";
    for (int i : h)
        cout << i << " ";
    cout << "\nradial minima ";
    for (int i = 0; i < n; i++)
        cout << radii[i] << " ";
    cout << endl;
}
