// Integer lower bounds on necessary angles. All division here is on nonnegative integers.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace caps {
using std::array;
using std::max;
using std::min;
using std::pair;
using std::vector;
using i64 = std::int64_t;
using wide = __int128_t;

constexpr int turn = 131072, half = turn / 2, scale = 1024;
constexpr i64 one = i64(1) << 48;
inline void require(bool b) {
    if (!b)
        throw std::runtime_error("verification failed");
}
struct Cosines {
    array<i64, half + 1> lo{};
    Cosines() {
        for (i64 k = 0; k <= half; k++) {
            i64 w = one - (986961 * k * k / 6400000 + 1);
            require(w >= 0);
            for (int i = 0; i < 10; i++) {
                i64 a = max(i64(0), 2 * w - one);
                w = wide(a) * a / one;
            }
            lo[k] = 2 * max(i64(0), w - i64(8589934592LL)) - one;
            require(k == 0 || lo[k] <= lo[k - 1]);
        }
        require(lo[half] == -one);
    }
    int at(int p, int q) const {
        require(0 <= p && p <= 3 * scale && 0 <= q && q <= 3 * scale);
        i64 x = i64(p) * p, y = i64(q) * q, s = i64(scale) * scale;
        i64 num = (3 * (x + y) - s) * s - x * y, den = 8 * s * p * q;
        if (num < -den)
            return turn; // infeasible at this corner
        if (num >= den)
            return 0; // includes a feasible pole
        int a = -1, b = half;
        while (b - a > 1) {
            int k = (a + b) / 2;
            if (wide(num) * one < wide(den) * lo[k])
                a = k;
            else
                b = k;
        }
        return b;
    }
};

} // namespace caps
