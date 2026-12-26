// export_ipr_24.cpp
// Exports minimal Kempe certificates for all 24 non-isomorphic boundary-degree
// patterns (64/64 degree assignments in {5,6}^6) of an adjacent 5-5 pair
// under the single 6-gon triangulation reducer C'_{24,25,57} (chords 0-2, 0-3, 3-5).
// Compile: g++ -O3 -std=c++17 -o export_ipr_24 export_ipr_24.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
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

int main() {
    int perms[4][6] = {{0,1,2,3,4,5},{0,5,4,3,2,1},{3,2,1,0,5,4},{3,4,5,0,1,2}};
    set<array<int,6>> unique_pats;
    for (int mask = 0; mask < 64; ++mask) {
        array<int,6> d; for (int i = 0; i < 6; ++i) d[i] = ((mask >> i) & 1) ? 5 : 6;
        array<int,6> best = d;
        for (int p = 1; p < 4; ++p) {
            array<int,6> pd; for (int i = 0; i < 6; ++i) pd[i] = d[perms[p][i]];
            if (pd < best) best = pd;
        }
        unique_pats.insert(best);
    }
    vector<pair<int,int>> adj_e = {{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,5},{1,6},{1,7},
                                   {2,3},{3,4},{4,5},{5,6},{6,7},{7,2}};
    vector<int> adj_bv = {2,3,4,5,6,7};
    int d_int[6] = {4,3,3,4,3,3};
    pair<int,int> red_A[9] = {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,2},{0,3},{3,5}};
    ColorSolver solver;

    ofstream fout("cert_ipr_all24.txt");
    int total_l1 = 0, total_l2 = 0;
    for (const auto& pat : unique_pats) {
        vector<int> b_sizes(6); for (int i = 0; i < 6; ++i) b_sizes[i] = pat[i] - d_int[i];
        vector<CanonKey> all_canon; array<uint16_t,6> ic; ic.fill(0);
        enumerate_canon_states_rec(0, 6, b_sizes, ic, all_canon);
        unordered_map<CanonKey, uint32_t, CanonKeyHash> s2i;
        for (uint32_t i = 0; i < all_canon.size(); ++i) s2i[all_canon[i]] = i;

        vector<int> level(all_canon.size(), -1);
        vector<pair<int,int>> wp(all_canon.size(), {-1,-1});
        vector<uint32_t> uncert;
        uint8_t vmask[16], full_used[64];
        for (uint32_t i = 0; i < all_canon.size(); ++i) {
            key_to_vmasks(all_canon[i], 6, vmask);
            memset(full_used, 0, 8); for (int j = 0; j < 6; ++j) full_used[adj_bv[j]] = vmask[j];
            if (solver.can_color(8, 15, adj_e.data(), full_used)) level[i] = 0;
            else uncert.push_back(i);
        }
        int r = 0;
        while (!uncert.empty()) {
            vector<uint32_t> nc, su; vector<pair<int,int>> np;
            for (uint32_t id : uncert) {
                const CanonKey& k = all_canon[id];
                bool won = false; pair<int,int> best_ab = {-1,-1};
                for (int a = 0; a < 6 && !won; ++a)
                for (int b = a + 1; b < 6 && !won; ++b) {
                    if (k.cols[a] == k.cols[b]) continue;
                    uint16_t diff = k.cols[a] ^ k.cols[b];
                    int m_ex = __builtin_popcount(diff);
                    if (m_ex <= 1) continue;
                    int ex_bidx[16], pos = 0; uint16_t tmp = diff;
                    while (tmp) { int bi = __builtin_ctz(tmp); tmp &= tmp - 1; ex_bidx[pos++] = bi; }
                    uint32_t hl = 1U << (m_ex - 1);
                    vector<uint32_t> cc;
                    for (uint32_t xm = 1; xm < hl; ++xm) {
                        uint16_t fb = 0; uint32_t t = xm;
                        while (t) { int ei = __builtin_ctz(t); t &= t - 1; fb |= (uint16_t)(1U << ex_bidx[ei]); }
                        CanonKey nk = k; nk.cols[a] ^= fb; nk.cols[b] ^= fb; sort(nk.cols.begin(), nk.cols.end());
                        auto it = s2i.find(nk);
                        if (it != s2i.end() && level[it->second] != -1) cc.push_back(xm);
                    }
                    if (cc.empty()) continue;
                    AdvChecker adv; adv.m = m_ex; adv.cuts = move(cc);
                    vector<int> idx(adv.cuts.size()); iota(idx.begin(), idx.end(), 0);
                    if (!adv.adv_wins((1U << m_ex) - 1U, idx)) { won = true; best_ab = {a, b}; }
                }
                if (won) { nc.push_back(id); np.push_back(best_ab); } else su.push_back(id);
            }
            if (nc.empty()) break;
            r++;
            for (size_t i = 0; i < nc.size(); ++i) { level[nc[i]] = r; wp[nc[i]] = np[i]; }
            uncert.swap(su);
        }
        for (size_t i = 0; i < all_canon.size(); ++i) {
            key_to_vmasks(all_canon[i], 6, vmask);
            if (!solver.can_color(6, 9, red_A, vmask)) continue;
            if (level[i] < 0) { cerr << "ERROR: uncertified!\n"; return 1; }
            if (level[i] >= 1) {
                for (int j = 0; j < 6; ++j) fout << b_sizes[j] << (j < 5 ? "," : "");
                fout << " | ";
                for (int c = 0; c < 6; ++c) fout << all_canon[i].cols[c] << (c < 5 ? "," : "");
                fout << " | lev=" << level[i] << " | ab=" << wp[i].first << "," << wp[i].second << "\n";
                if (level[i] == 1) total_l1++;
                if (level[i] == 2) total_l2++;
            }
        }
    }
    cout << "Exported all 24 patterns: total L1=" << total_l1 << " total L2=" << total_l2 << "\n";
    return 0;
}
