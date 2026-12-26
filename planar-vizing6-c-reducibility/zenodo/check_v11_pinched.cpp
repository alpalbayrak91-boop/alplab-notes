// check_v11_pinched.cpp
// Verifies the sole non-3-cycle boundary coincidence (e == h) for Theorem 5:
//   C_pinched (V=10, E=22, Bv=6) -> Cp_pinched (V'=8, E'=16, Bv=6): 4,603/4,603 at L0.
// Compile: g++ -O3 -std=c++17 -o check_v11_pinched check_v11_pinched.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

struct CanonKey {
    array<uint16_t, 6> cols;
    bool operator==(const CanonKey& o) const { return cols == o.cols; }
};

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

int main() {
    vector<pair<int,int>> C_edges = {
        {0,1},{1,2},{0,8},{0,5},{0,9},{0,3},{1,3},{1,6},{1,7},{1,8},
        {2,3},{2,4},{2,5},{2,6},{3,4},{4,5},{5,6},{6,7},{7,8},{8,5},{5,9},{9,3}
    };
    int C_bv[6] = {3,4,6,7,8,9};
    vector<pair<int,int>> Cp_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,5},{5,2},{2,6},{6,0},
        {7,0},{7,1},{7,2},{7,3},{7,4},{7,5},{0,5},{0,2}
    };
    int Cp_bv[6] = {0,1,3,4,5,6};
    vector<int> b_sizes = {1,3,2,3,2,3};

    vector<CanonKey> all_canon; array<uint16_t, 6> ic; ic.fill(0);
    enumerate_canon_states_rec(0, 6, b_sizes, ic, all_canon);
    ColorSolver solver;
    size_t cnt_C = 0, cnt_Cp = 0, cnt_l0 = 0;
    for (const auto& k : all_canon) {
        uint8_t bm[6];
        for (int j = 0; j < 6; ++j) {
            uint8_t m = 0; uint16_t bit = (uint16_t)(1U << j);
            for (int c = 0; c < 6; ++c) if (k.cols[c] & bit) m |= (uint8_t)(1U << c);
            bm[j] = m;
        }
        uint8_t icp[8] = {0}; for (int j = 0; j < 6; ++j) icp[Cp_bv[j]] = bm[j];
        bool ok_cp = solver.can_color(8, (int)Cp_edges.size(), Cp_edges.data(), icp);
        uint8_t icc[10] = {0}; for (int j = 0; j < 6; ++j) icc[C_bv[j]] = bm[j];
        bool ok_c = solver.can_color(10, (int)C_edges.size(), C_edges.data(), icc);
        if (ok_c) cnt_C++;
        if (ok_cp) { cnt_Cp++; if (ok_c) cnt_l0++; }
    }
    cout << "Pinched (e==h): N=" << all_canon.size() << " G0(C)=" << cnt_C
         << " G0(C')=" << cnt_Cp << " L0=" << cnt_l0 << "/" << cnt_Cp << endl;
    return (cnt_l0 == cnt_Cp) ? 0 : 1;
}
