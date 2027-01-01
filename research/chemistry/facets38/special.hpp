// Independent treatment of points with nontrivial stabilizer.
// On a point or on an open stratum of a line, group labels for one
// site are exactly the labels with equal endpoint values. Keep all
// of them in the count, using only one representative as a blocker.
namespace fixed_locus {
int deepest = 0;
void prove(Tet V, const vector<M> &H, const vector<int> &pool, int stabilizer, int d) {
    assert(V[0] == V[2] && V[1] == V[3] && stabilizer >= 2 && tests2.empty());
    assert(d <= 10 && nodes < limit);
    deepest = max(deepest, d);
    nodes++;
    vector<int> parent(sites.size());
    vector<bool> live(sites.size());
    for (int i = 0; i < int(sites.size()); i++)
        parent[i] = i;
    auto root = [&](int i) {
        while (parent[i] != i)
            i = parent[i];
        return i;
    };
    map<pair<P, P>, int> same;
    vector<Rank> order, near;
    vector<Form> X;
    M M0{};
    for (auto h : H)
        M0 = M0 + h;
    int keep = 0;
    for (int i : pool) {
        Site s = sites[i];
        if (!possible(s.op, V) || !possible(sites[s.back].op, V))
            continue;
        live[i] = true;
        keep++;
        parent[root(i)] = root(s.back);
        auto key = make_pair(s.op * V[0], s.op * V[1]);
        if (same.count(key))
            parent[root(i)] = root(same.at(key));
        else {
            same.emplace(key, i);
            X.emplace_back(i, V, H);
            order.emplace_back(len(X.back().a[4], M0), int(X.size()) - 1);
        }
    }
    if (keep / stabilizer <= target)
        return;
    map<int, vector<int>> members;
    for (int i : pool)
        if (live[i]) {
            assert(live[sites[i].back]);
            members[root(i)].push_back(i);
        }
    sort(order.rbegin(), order.rend());
    for (auto [_, v] : order) {
        int j = X[v].index;
        if (!live[j])
            continue;
        near.clear();
        for (auto [weight, i] : order)
            if (i != v)
                near.emplace_back(len(2 * X[i].a[4] - X[v].a[4], M0), i);
        int m = min(17, int(near.size()));
        partial_sort(near.begin(), near.begin() + m, near.end());
        bool found = false;
        for (int l = 2; l < m && !found; l++)
            for (int k = 1; k < l && !found; k++)
                for (int h = 0; h < k && !found; h++) {
                    const Form &a = X[near[h].second], &b = X[near[k].second], &c = X[near[l].second];
                    found = cert(a, b, c, X[v]);
#ifdef AUDIT
                    if (found)
                        audit::replay({a.index, b.index, c.index, j}, V, H);
#endif
                }
        if (found) {
            for (int z : members.at(root(j))) {
                assert(live[z]);
                live[z] = false;
                keep--;
            }
            if (keep / stabilizer <= target)
                return;
        }
    }
    assert(d < 10);
    vector<int> left;
    for (int i : pool)
        if (live[i])
            left.push_back(i);
    assert(int(left.size()) == keep);
    if (dim == 2 && (V[0] == V[1] || d == 2 || d == 7)) {
        for (int k : {0, 1}) {
            auto B = H;
            B[k] = H[0] + H[1];
            prove(V, B, left, stabilizer, d + 1);
        }
    } else {
        assert(V[0] != V[1]);
        P mid = V[0] + V[1];
        for (int &x : mid) {
            assert(x % 2 == 0);
            x /= 2;
        }
        for (P p : {V[0], V[1]})
            prove({p, mid, p, mid}, H, left, stabilizer, d + 1);
    }
}
void solve(const Tet &V, const vector<M> &H, int stabilizer) {
    // The identity is included. Non-identity integral translations
    // that are even in the translation lattice are never neighbours.
    int fixed = 0;
    map<Op, int> idx;
    sites.clear();
    for (auto g : group) {
        P a = g * V[0] - V[0], b = g * V[1] - V[1];
        if (a == b && a[0] % S == 0 && a[1] % S == 0 && a[2] % S == 0)
            fixed++;
        for (int i = -4; i <= 4; i++)
            for (int j = -4; j <= 4; j++)
                for (int k = -4; k <= 4; k++) {
                    Op op = {g.first, g.second + S * P{i, j, k}};
                    if (!possible(op, V) || !possible(inv(op), V))
                        continue;
                    if (op * V[0] == V[0] && op * V[1] == V[1])
                        continue;
                    if (op.first == I && parity(op) == Op{I, P{}})
                        continue;
                    assert(!idx.count(op));
                    idx[op] = int(sites.size());
                    sites.push_back({op, -1, 0, 0});
                }
    }
    assert(fixed == stabilizer);
    vector<int> ids;
    for (auto &site : sites) {
        site.back = idx.at(inv(site.op));
        ids.push_back(int(ids.size()));
    }
    prove(V, H, ids, stabilizer, 0);
}
} // namespace fixed_locus
