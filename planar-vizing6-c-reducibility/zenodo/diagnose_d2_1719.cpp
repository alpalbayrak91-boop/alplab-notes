// diagnose_d2_1719.cpp
// Diagnoses the 1,719 uncertified states of T_56_r1 (d2 5-6-5) -> Red1
// and confirms Lemma 2 (Boundary 5-Vertex Parity Lock): 1,719/1,719 lie in L(v6),
// while 25,287/25,287 states outside L(v6) close 100%.
// Compile: g++ -O3 -std=c++17 -o diagnose_d2_1719 diagnose_d2_1719.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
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

static bool can_close_std(const CanonKey& k,
                          const unordered_map<CanonKey, uint32_t, CanonKeyHash>& s2i,
                          const vector<uint8_t>& good, int nb) {
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            uint16_t sym = k.cols[a] ^ k.cols[b];
            int sz = __builtin_popcount((unsigned)sym);
            if (sz < 2) continue;
            int verts[8]; int m = 0;
            for (int i = 0; i < nb; ++i) if (sym & (1U << i)) verts[m++] = i;
            AdvChecker ac; ac.m = m;
            uint32_t full = (1U << m) - 1U;
            for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
                uint16_t flip = 0;
                for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
                auto nc = k.cols;
                nc[a] ^= flip; nc[b] ^= flip;
                sort(nc.begin(), nc.end());
                auto it = s2i.find(CanonKey{nc});
                if (it != s2i.end() && good[it->second]) ac.cuts.push_back(mask);
            }
            if (ac.cuts.empty()) continue;
            vector<int> all_cuts(ac.cuts.size());
            for (size_t i = 0; i < ac.cuts.size(); ++i) all_cuts[i] = (int)i;
            if (!ac.adv_wins(full, all_cuts)) return true;
        }
    }
    return false;
}

int main() {
    vector<int> b_sizes = {2,3,3,2,2,3,3};
    vector<pair<int,int>> red1 = {{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0},{0,3},{0,4},{1,3},{4,6}};
    vector<pair<int,int>> t56_e = {
        {0,1},{0,2},{0,3},{0,4},{0,5},{1,5},{1,6},{1,7},{1,8},{1,2},
        {2,3},{3,4},{4,5},{5,6},{6,7},{7,8},{8,2}
    };
    int bv[7] = {2,3,4,5,6,7,8};

    vector<CanonKey> all_canon; array<uint16_t, 6> ic; ic.fill(0);
    enumerate_canon_states_rec(0, 7, b_sizes, ic, all_canon);
    size_t N = all_canon.size();
    unordered_map<CanonKey, uint32_t, CanonKeyHash> s2i; s2i.reserve(N * 2);
    for (size_t i = 0; i < N; ++i) s2i.emplace(all_canon[i], (uint32_t)i);

    ColorSolver solver;
    vector<uint8_t> in_G0C(N, 0), in_G0Cp(N, 0);
    for (size_t i = 0; i < N; ++i) {
        uint8_t bm[7]; key_to_vmasks(all_canon[i], 7, bm);
        uint8_t init_cp[7]; memcpy(init_cp, bm, 7);
        if (solver.can_color(7, (int)red1.size(), red1.data(), init_cp)) in_G0Cp[i] = 1;
        uint8_t init_c[9] = {0};
        for (int j = 0; j < 7; ++j) init_c[bv[j]] = bm[j];
        if (solver.can_color(9, (int)t56_e.size(), t56_e.data(), init_c)) in_G0C[i] = 1;
    }

    vector<uint8_t> good = in_G0C;
    for (int iter = 1; iter <= 10; ++iter) {
        vector<uint32_t> newly_good;
        for (size_t i = 0; i < N; ++i) if (!good[i] && can_close_std(all_canon[i], s2i, good, 7)) newly_good.push_back((uint32_t)i);
        if (newly_good.empty()) break;
        for (uint32_t idx : newly_good) good[idx] = 1;
    }

    int g0cp_total = 0, outside_total = 0, outside_closed = 0;
    int missed = 0, missed_in_Lv6 = 0, g0c_in_Lv6 = 0;
    for (size_t i = 0; i < N; ++i) {
        int mm = 0, has4 = 0;
        for (int c = 0; c < 6; ++c) {
            if ((__builtin_popcount((unsigned)all_canon[i].cols[c]) & 1) == 0) {
                mm++;
                if (all_canon[i].cols[c] & (1U << 4)) has4++;
            }
        }
        bool in_Lv6 = (mm == 2 && has4 == 2);
        if (in_G0C[i] && in_Lv6) g0c_in_Lv6++;
        if (in_G0Cp[i]) {
            g0cp_total++;
            if (!in_Lv6) {
                outside_total++;
                if (good[i]) outside_closed++;
            }
            if (!good[i]) {
                missed++;
                if (in_Lv6) missed_in_Lv6++;
            }
        }
    }
    cout << "|G0(Cp)|             = " << g0cp_total << endl;
    cout << "G0(C) in L(v6)       = " << g0c_in_Lv6 << endl;
    cout << "missed in L(v6)      = " << missed_in_Lv6 << " / " << missed << endl;
    cout << "outside L(v6) closed = " << outside_closed << " / " << outside_total << endl;
    return 0;
}
