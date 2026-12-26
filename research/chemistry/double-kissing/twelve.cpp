// A hypothetical centre with thirteen neighbours would permit twelve
// assigned neighbours in the cap after setting the thirteenth on the axis.
#include "project.hpp"
int main() {
    const int n = 12;
    Cosines cs;
    Grid grid({0, 274, 740, 1162, 1774}, 4, cs);
    Side side(n, {0, 274, 740, 1162, 1774}, cs);
    side.fill();
    Test t{grid, n};
    Solo<8> refine;
    int open = 0;
    for (const auto &word : side.feasible) {
        Projection bound;
        bound.a = grid.region(side, word);
        bool valid = t.initial(bound.a, bound.d);
        for (int pass = 0; valid && pass < 3; pass++) {
            auto old = bound.d;
            valid = refine.refine(grid, bound, n, 9);
            if (old == bound.d)
                break;
        }
        if (valid)
            open++;
    }
    cout << "cap size " << n << " coarse " << side.feasible.size() << " remaining " << open
         << " rounds " << refine.rounds << endl;
    require(side.feasible.size() == 21108 && open == 0);
}
