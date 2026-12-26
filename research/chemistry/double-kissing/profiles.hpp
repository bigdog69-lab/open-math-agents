#pragma once
// Only one representative of each dihedral orbit is required at a single centre.
#include "nat.hpp"
#include <fstream>
#include <sstream>
#include <string>
#include <numeric>
#include <algorithm>
using namespace std;
using namespace caps;
constexpr int M = 12, T = turn;
using I = array<int, M>;
using D = array<I, M>;
struct Side {
    int n;
    vector<int> xs;
    vector<vector<int>> gap;
    vector<I> feasible;
    vector<long long> hist;
    long long visits = 0;
    int bandCount;
    Side(int n, vector<int> pts, const Cosines &cs) : n(n), xs(pts) {
        bandCount = xs.size() - 1;
        gap.assign(bandCount, vector<int>(bandCount, T));
        hist.assign(n + 1, 0);
        for (int i = 0; i < bandCount; i++)
            for (int j = 0; j < bandCount; j++) {
                for (int x : {xs[i], xs[i + 1]})
                    for (int y : {xs[j], xs[j + 1]})
                        gap[i][j] = min(gap[i][j], cs.at(x, y));
            }
    }
    bool allowable(const I &a, int k) const {
        D d{};
        for (int i = 0; i < k; i++)
            for (int j = 0; j < i; j++) {
                int g = gap[a[i]][a[j]];
                if (g > T / 2)
                    return false;
                d[i][j] = g - T;
                d[j][i] = g;
            }
        for (int i = 0; i < k; i++)
            for (int j = 0; j < k; j++)
                if (j != i) {
                    int g = d[j][i];
                    if (g + d[i][j] > 0)
                        return false;
                    for (int l = 0; l < k; l++)
                        d[j][l] = max(d[j][l], g + d[i][l]);
                }
        return true;
    }
    bool rep(const I &a, int k) const {
        for (int i = 0; i < k; i++)
            if (a[i] == a[0])
                for (int dir : {-1, 1}) {
                    if (i == 0 && dir == 1)
                        continue;
                    for (int j = 1; j < k; j++) {
                        int z = i + j * dir;
                        if (z < 0 || z >= k) {
                            if (k < n)
                                break;
                            z = (z + k) % k;
                        }
                        if (a[z] < a[j])
                            return false;
                        if (a[z] > a[j])
                            break;
                    }
                }
        return true;
    }
    void fill(I a = {}, int k = 0) {
        for (int x = k ? a[0] : 0; x < bandCount; x++) {
            a[k] = x;
            visits++;
            if (!rep(a, k + 1) || !allowable(a, k + 1))
                continue;
            if (k + 1 == n) {
                feasible.push_back(a);
                hist[count(a.begin(), a.begin() + n, bandCount - 1)]++;
            } else
                fill(a, k + 1);
        }
    }
};
