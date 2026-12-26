// export_thm5_d2.cpp
// Exports minimal standard-Kempe certificate for Theorem 5:
//   C  = T_565_d2_3int (V=11, E=22, Bv=8, b=(1,3,3,2,3,2,3,3))
//   C' = Red_d2_A      (V'=9, E'=16, S=(0,1,2,3,4,5), chords=(0,5),(0,6))
// Compile: g++ -O3 -std=c++17 -o export_thm5_d2 export_thm5_d2.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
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

int main() {
    vector<pair<int,int>> C_edges = {
        {0,1},{1,2},
        {0,8},{0,9},{0,10},{0,3},
        {1,3},{1,6},{1,7},{1,8},
        {2,3},{2,4},{2,5},{2,6},
        {3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,3}
    };
    int bverts[8] = {3,4,5,6,7,8,9,10};
    vector<pair<int,int>> Cp_edges = {
        {8,0},{8,1},{8,2},{8,3},{8,4},{8,5},
        {0,1},{1,2},{2,3},{3,4},{4,5},
        {0,5},{0,6},{5,6},{6,7},{7,0}
    };

    unordered_set<CanonKey, CanonKeyHash> g0_cp_set;
    g0_cp_set.reserve(1 << 20);
    uint8_t used[9] = {0};
    for (int i = 0; i < 6; ++i) { used[8] |= (1U << i); used[i] |= (1U << i); }

    auto enum_cp = [&](auto& self, int idx) -> void {
        if (idx == 16) {
            uint8_t av[8];
            for (int i = 0; i < 8; ++i) av[i] = (uint8_t)(0x3F ^ used[i]);
            array<uint16_t, 6> base = {0,0,0,0,0,0};
            for (int i = 0; i < 8; ++i) {
                if (i == 3 || i == 7) continue;
                uint16_t bit = (uint16_t)(1U << i);
                for (int c = 0; c < 6; ++c) if (av[i] & (1U << c)) base[c] |= bit;
            }
            for (int d3 = 0; d3 < 6; ++d3) {
                if (!(av[3] & (1U << d3))) continue;
                uint8_t a3 = (uint8_t)(av[3] ^ (1U << d3));
                for (int d7 = 0; d7 < 6; ++d7) {
                    if (!(av[7] & (1U << d7))) continue;
                    uint8_t a7 = (uint8_t)(av[7] ^ (1U << d7));
                    auto cols = base;
                    for (int c = 0; c < 6; ++c) {
                        if (a3 & (1U << c)) cols[c] |= (1U << 3);
                        if (a7 & (1U << c)) cols[c] |= (1U << 7);
                    }
                    sort(cols.begin(), cols.end());
                    g0_cp_set.insert(CanonKey{cols});
                }
            }
            return;
        }
        auto [u, v] = Cp_edges[idx];
        uint8_t av = (uint8_t)(0x3F & ~(used[u] | used[v]));
        while (av) {
            int c = __builtin_ctz(av); av &= av - 1;
            uint8_t bit = (uint8_t)(1U << c);
            used[u] |= bit; used[v] |= bit;
            self(self, idx + 1);
            used[u] ^= bit; used[v] ^= bit;
        }
    };
    enum_cp(enum_cp, 6);

    ColorSolver solver;
    unordered_map<CanonKey, uint8_t, CanonKeyHash> g0c_cache;
    g0c_cache.reserve(1 << 20);
    auto is_in_G0C = [&](const CanonKey& k) -> bool {
        auto it = g0c_cache.find(k);
        if (it != g0c_cache.end()) return it->second != 0;
        uint8_t init[11] = {0};
        for (int i = 0; i < 8; ++i) {
            uint8_t m = 0; uint16_t bit = (uint16_t)(1U << i);
            for (int c = 0; c < 6; ++c) if (k.cols[c] & bit) m |= (uint8_t)(1U << c);
            init[bverts[i]] = m;
        }
        bool ok = solver.can_color(11, (int)C_edges.size(), C_edges.data(), init);
        g0c_cache.emplace(k, ok ? 1 : 0);
        return ok;
    };

    unordered_map<CanonKey, pair<int,int>, CanonKeyHash> l1_wit;
    l1_wit.reserve(1 << 19);
    auto find_L1 = [&](const CanonKey& k) -> pair<int,int> {
        auto it = l1_wit.find(k);
        if (it != l1_wit.end()) return it->second;
        for (int a = 0; a < 6; ++a) {
            for (int b = a + 1; b < 6; ++b) {
                uint16_t sym = k.cols[a] ^ k.cols[b];
                int sz = __builtin_popcount((unsigned)sym);
                if (sz < 2) continue;
                int verts[8], m = 0;
                for (int i = 0; i < 8; ++i) if (sym & (1U << i)) verts[m++] = i;
                AdvChecker ac; ac.m = m;
                uint32_t full = (1U << m) - 1U;
                for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
                    uint16_t flip = 0;
                    for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
                    auto nc = k.cols;
                    nc[a] ^= flip; nc[b] ^= flip;
                    sort(nc.begin(), nc.end());
                    if (is_in_G0C(CanonKey{nc})) ac.cuts.push_back(mask);
                }
                if (ac.cuts.empty()) continue;
                vector<int> all_cuts(ac.cuts.size());
                for (size_t i = 0; i < ac.cuts.size(); ++i) all_cuts[i] = (int)i;
                if (!ac.adv_wins(full, all_cuts)) { l1_wit.emplace(k, make_pair(a,b)); return {a,b}; }
            }
        }
        l1_wit.emplace(k, make_pair(-1,-1));
        return {-1,-1};
    };

    unordered_map<CanonKey, pair<int,int>, CanonKeyHash> need_l1;
    vector<pair<CanonKey, pair<int,int>>> l2_list;
    size_t cnt_l0 = 0, cnt_l1 = 0, cnt_l2 = 0;

    for (const auto& k : g0_cp_set) {
        if (is_in_G0C(k)) { cnt_l0++; continue; }
        auto w1 = find_L1(k);
        if (w1.first >= 0) { cnt_l1++; need_l1.emplace(k, w1); continue; }
        pair<int,int> w2 = {-1,-1};
        for (int a = 0; a < 6 && w2.first < 0; ++a) {
            for (int b = a + 1; b < 6 && w2.first < 0; ++b) {
                uint16_t sym = k.cols[a] ^ k.cols[b];
                int sz = __builtin_popcount((unsigned)sym);
                if (sz < 2) continue;
                int verts[8], m = 0;
                for (int i = 0; i < 8; ++i) if (sym & (1U << i)) verts[m++] = i;
                AdvChecker ac; ac.m = m;
                uint32_t full = (1U << m) - 1U;
                vector<pair<CanonKey, pair<int,int>>> used_step;
                for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
                    uint16_t flip = 0;
                    for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
                    auto nc = k.cols;
                    nc[a] ^= flip; nc[b] ^= flip;
                    sort(nc.begin(), nc.end());
                    CanonKey nck{nc};
                    if (is_in_G0C(nck)) ac.cuts.push_back(mask);
                    else {
                        auto wn = find_L1(nck);
                        if (wn.first >= 0) { ac.cuts.push_back(mask); used_step.push_back({nck, wn}); }
                    }
                }
                if (ac.cuts.empty()) continue;
                vector<int> all_cuts(ac.cuts.size());
                for (size_t i = 0; i < ac.cuts.size(); ++i) all_cuts[i] = (int)i;
                if (!ac.adv_wins(full, all_cuts)) {
                    w2 = {a, b};
                    for (auto& p : used_step) need_l1.emplace(p.first, p.second);
                }
            }
        }
        if (w2.first < 0) { cerr << "ERROR: uncertified state!" << endl; return 1; }
        cnt_l2++;
        l2_list.push_back({k, w2});
    }

    ofstream fout("cert_thm5_d2.txt");
    for (const auto& kv : need_l1) {
        fout << "L1 " << kv.second.first << " " << kv.second.second;
        for (int c = 0; c < 6; ++c) fout << " " << kv.first.cols[c];
        fout << "\n";
    }
    for (const auto& kv : l2_list) {
        fout << "L2 " << kv.second.first << " " << kv.second.second;
        for (int c = 0; c < 6; ++c) fout << " " << kv.first.cols[c];
        fout << "\n";
    }
    fout.close();
    cout << "Exported cert_thm5_d2.txt: total=" << g0_cp_set.size()
         << " L0=" << cnt_l0 << " L1_in_Cp=" << cnt_l1
         << " L1_exported=" << need_l1.size() << " L2_exported=" << cnt_l2 << endl;
    return 0;
}
