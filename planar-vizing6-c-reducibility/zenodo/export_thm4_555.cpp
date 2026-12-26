// export_thm4_555.cpp
// Exports minimal standard-Kempe certificate for Theorem 4:
//   T_56_r1 (555: v0=v6=v8=5, v1=v2=v3=v4=v5=v7=6; b=(2,3,3,2,2,3,2))
//   under Red1 = 7-gon with diagonals (0,3),(0,4),(1,3),(4,6) -> (2,5),(2,6),(3,5),(6,8).
// Compile: g++ -O3 -std=c++17 -o export_thm4_555 export_thm4_555.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

struct CanonKey {
    array<uint16_t, 6> cols;
    bool operator==(const CanonKey& o) const { return cols == o.cols; }
};

struct CanonKeyHash {
    size_t operator()(const CanonKey& k) const noexcept {
        uint64_t h1 = (uint64_t)k.cols[0] | ((uint64_t)k.cols[1] << 16) |
                      ((uint64_t)k.cols[2] << 32) | ((uint64_t)k.cols[3] << 48);
        uint64_t h2 = (uint64_t)k.cols[4] | ((uint64_t)k.cols[5] << 16);
        uint64_t x = h1 ^ (h2 * 0x9e3779b97f4a7c15ULL);
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return (size_t)(x ^ (x >> 31));
    }
};

static inline void key_to_vmasks(const CanonKey& k, int nb, uint8_t* vmask) {
    for (int i = 0; i < nb; ++i) {
        uint8_t m = 0; uint16_t bit = (uint16_t)(1U << i);
        for (int c = 0; c < 6; ++c) if (k.cols[c] & bit) m |= (uint8_t)(1U << c);
        vmask[i] = m;
    }
}

struct ColorSolver {
    int n, m; const pair<int, int>* edges; uint8_t used[64]; uint8_t allowed_mask;
    bool dfs(uint64_t rem_edges) {
        if (rem_edges == 0) return true;
        int best_e = -1, best_cnt = 7; uint8_t best_avail = 0;
        uint64_t tmp = rem_edges;
        while (tmp) {
            int e = __builtin_ctzll(tmp); tmp &= tmp - 1;
            int u = edges[e].first, v = edges[e].second;
            uint8_t avail = allowed_mask & ~(used[u] | used[v]);
            int cnt = __builtin_popcount(avail);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_e = e; best_avail = avail; if (cnt == 1) break; }
        }
        uint64_t next_rem = rem_edges & ~(1ULL << best_e);
        int u = edges[best_e].first, v = edges[best_e].second;
        uint8_t av = best_avail;
        while (av) {
            int c = __builtin_ctz(av); av &= av - 1;
            uint8_t bit = (uint8_t)(1U << c);
            used[u] |= bit; used[v] |= bit;
            if (dfs(next_rem)) return true;
            used[u] &= ~bit; used[v] &= ~bit;
        }
        return false;
    }
    bool can_color(int nv, int ne, const pair<int, int>* elist, const uint8_t* init_used, uint8_t allow_mask = 0x3F) {
        if (ne == 0) return true;
        n = nv; m = ne; edges = elist; allowed_mask = allow_mask;
        memcpy(used, init_used, nv);
        return dfs((ne == 64) ? ~0ULL : ((1ULL << ne) - 1ULL));
    }
};

static void enumerate_canon_states_rec(int idx, int nb, const vector<int>& b_sizes,
    array<uint16_t, 6>& cols, vector<CanonKey>& out) {
    if (idx == nb) { CanonKey k; k.cols = cols; sort(k.cols.begin(), k.cols.end()); out.push_back(k); return; }
    int g_cnt = 0; uint16_t g_val[6]; int g_members[6][6], g_sz[6];
    for (int c = 0; c < 6; ++c) {
        int found = -1;
        for (int g = 0; g < g_cnt; ++g) if (g_val[g] == cols[c]) { found = g; break; }
        if (found < 0) { found = g_cnt++; g_val[found] = cols[c]; g_sz[found] = 0; }
        g_members[found][g_sz[found]++] = c;
    }
    int need = b_sizes[idx]; uint16_t bit = (uint16_t)(1U << idx);
    auto choose_groups = [&](auto& self, int g, int rem) -> void {
        if (g == g_cnt) { if (rem == 0) enumerate_canon_states_rec(idx + 1, nb, b_sizes, cols, out); return; }
        int cap_after = 0; for (int j = g + 1; j < g_cnt; ++j) cap_after += g_sz[j];
        int r_min = max(0, rem - cap_after), r_max = min(rem, g_sz[g]);
        for (int r = r_min; r <= r_max; ++r) {
            for (int k = 0; k < r; ++k) cols[g_members[g][k]] |= bit;
            self(self, g + 1, rem - r);
            for (int k = 0; k < r; ++k) cols[g_members[g][k]] &= ~bit;
        }
    };
    choose_groups(choose_groups, 0, need);
}

struct AdvChecker {
    int m; vector<uint32_t> cuts;
    bool adv_wins(uint32_t avail_verts, const vector<int>& uncrossed) {
        if (uncrossed.empty()) return true;
        if (__builtin_popcount(avail_verts) < 2) return false;
        int best_c = -1, best_edges = 1e9;
        for (int ci : uncrossed) {
            uint32_t c_in = cuts[ci] & avail_verts, c_out = (~cuts[ci]) & avail_verts;
            int cnt = __builtin_popcount(c_in) * __builtin_popcount(c_out);
            if (cnt == 0) return false;
            if (cnt < best_edges) { best_edges = cnt; best_c = ci; if (cnt == 1) break; }
        }
        uint32_t c_in = cuts[best_c] & avail_verts, c_out = (~cuts[best_c]) & avail_verts;
        uint32_t t1 = c_in;
        while (t1) {
            int u = __builtin_ctz(t1); t1 &= t1 - 1;
            uint32_t t2 = c_out;
            while (t2) {
                int v = __builtin_ctz(t2); t2 &= t2 - 1;
                uint32_t edge_mask = (1U << u) | (1U << v);
                vector<int> next_uncrossed; next_uncrossed.reserve(uncrossed.size());
                for (int ci : uncrossed) {
                    uint32_t x = cuts[ci] & edge_mask;
                    if (x == 0 || x == edge_mask) next_uncrossed.push_back(ci);
                }
                if (adv_wins(avail_verts & ~edge_mask, next_uncrossed)) return true;
            }
        }
        return false;
    }
};

static pair<int,int> find_witness_std(const CanonKey& k,
                                      const unordered_map<CanonKey, uint32_t, CanonKeyHash>& s2i,
                                      const vector<uint8_t>& good,
                                      int nb) {
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            uint16_t sym = k.cols[a] ^ k.cols[b];
            int sz = __builtin_popcount((unsigned)sym);
            if (sz < 2) continue;
            int verts[8]; int m = 0;
            for (int i = 0; i < nb; ++i) if (sym & (1U << i)) verts[m++] = i;
            AdvChecker ac;
            ac.m = m;
            uint32_t full = (1U << m) - 1U;
            for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
                uint16_t flip = 0;
                for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
                auto nc = k.cols;
                nc[a] ^= flip; nc[b] ^= flip;
                sort(nc.begin(), nc.end());
                auto it = s2i.find(CanonKey{nc});
                if (it != s2i.end() && good[it->second]) {
                    ac.cuts.push_back(mask);
                }
            }
            if (ac.cuts.empty()) continue;
            vector<int> all_cuts(ac.cuts.size());
            for (size_t i = 0; i < ac.cuts.size(); ++i) all_cuts[i] = (int)i;
            if (!ac.adv_wins(full, all_cuts)) return {a, b};
        }
    }
    return {-1, -1};
}

int main() {
    vector<int> b_sizes = {2,3,3,2,2,3,2};
    vector<pair<int,int>> red1 = {
        {0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0},
        {0,3},{0,4},{1,3},{4,6}
    };
    vector<pair<int,int>> t56_e = {
        {0,1},
        {0,2}, {0,3}, {0,4}, {0,5},
        {1,5}, {1,6}, {1,7}, {1,8}, {1,2},
        {2,3}, {3,4}, {4,5}, {5,6}, {6,7}, {7,8}, {8,2}
    };
    int bv[7] = {2,3,4,5,6,7,8};

    vector<CanonKey> all_canon;
    array<uint16_t, 6> ic; ic.fill(0);
    enumerate_canon_states_rec(0, 7, b_sizes, ic, all_canon);
    size_t N = all_canon.size();
    unordered_map<CanonKey, uint32_t, CanonKeyHash> s2i;
    s2i.reserve(N * 2);
    for (size_t i = 0; i < N; ++i) s2i.emplace(all_canon[i], (uint32_t)i);

    ColorSolver solver;
    vector<uint8_t> in_G0C(N, 0), in_G0Cp(N, 0);
    size_t cnt_G0C = 0, cnt_G0Cp = 0, cnt_hit0 = 0;
    for (size_t i = 0; i < N; ++i) {
        uint8_t bm[7];
        key_to_vmasks(all_canon[i], 7, bm);
        uint8_t init_cp[7]; memcpy(init_cp, bm, 7);
        if (solver.can_color(7, (int)red1.size(), red1.data(), init_cp)) {
            in_G0Cp[i] = 1; cnt_G0Cp++;
        }
        uint8_t init_c[9] = {0};
        for (int j = 0; j < 7; ++j) init_c[bv[j]] = bm[j];
        if (solver.can_color(9, (int)t56_e.size(), t56_e.data(), init_c)) {
            in_G0C[i] = 1; cnt_G0C++;
            if (in_G0Cp[i]) cnt_hit0++;
        }
    }

    vector<uint8_t> lev(N, 255);
    vector<pair<int,int>> wit(N, {-1, -1});
    for (size_t i = 0; i < N; ++i) if (in_G0C[i]) lev[i] = 0;

    vector<uint8_t> good = in_G0C;
    vector<uint32_t> l1_nodes;
    for (size_t i = 0; i < N; ++i) {
        if (good[i]) continue;
        auto w = find_witness_std(all_canon[i], s2i, good, 7);
        if (w.first >= 0) {
            lev[i] = 1; wit[i] = w;
            l1_nodes.push_back((uint32_t)i);
        }
    }
    for (uint32_t idx : l1_nodes) good[idx] = 1;

    vector<uint32_t> l2_cp_nodes;
    for (size_t i = 0; i < N; ++i) {
        if (!in_G0Cp[i] || good[i]) continue;
        auto w = find_witness_std(all_canon[i], s2i, good, 7);
        if (w.first < 0) { cerr << "ERROR: uncertified state " << i << endl; return 1; }
        lev[i] = 2; wit[i] = w;
        l2_cp_nodes.push_back((uint32_t)i);
    }

    vector<uint8_t> need_l1(N, 0);
    for (size_t i = 0; i < N; ++i) if (in_G0Cp[i] && lev[i] == 1) need_l1[i] = 1;
    for (uint32_t idx : l2_cp_nodes) {
        auto [a, b] = wit[idx];
        const auto& k = all_canon[idx];
        uint16_t sym = k.cols[a] ^ k.cols[b];
        int verts[8]; int m = 0;
        for (int j = 0; j < 7; ++j) if (sym & (1U << j)) verts[m++] = j;
        for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
            uint16_t flip = 0;
            for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
            auto nc = k.cols;
            nc[a] ^= flip; nc[b] ^= flip;
            sort(nc.begin(), nc.end());
            auto it = s2i.find(CanonKey{nc});
            if (it != s2i.end() && lev[it->second] == 1) need_l1[it->second] = 1;
        }
    }

    ofstream fout("cert_thm4_555.txt");
    size_t n_l1_exp = 0, n_l2_exp = l2_cp_nodes.size();
    for (size_t i = 0; i < N; ++i) {
        if (need_l1[i]) {
            n_l1_exp++;
            fout << "L1 " << wit[i].first << " " << wit[i].second;
            for (int c = 0; c < 6; ++c) fout << " " << all_canon[i].cols[c];
            fout << "\n";
        }
    }
    for (uint32_t i : l2_cp_nodes) {
        fout << "L2 " << wit[i].first << " " << wit[i].second;
        for (int c = 0; c < 6; ++c) fout << " " << all_canon[i].cols[c];
        fout << "\n";
    }
    fout.close();

    cout << "Theorem 4 exported: G0(C)=" << cnt_G0C << ", G0(C')=" << cnt_G0Cp
         << ", L0_hit=" << cnt_hit0 << ", L1_exported=" << n_l1_exp
         << ", L2_exported=" << n_l2_exp << endl;
    return 0;
}
