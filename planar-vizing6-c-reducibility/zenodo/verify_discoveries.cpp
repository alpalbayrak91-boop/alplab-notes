// verify_discoveries.cpp
// Detailed round breakdown & certificate export for:
//   Theorem 1: T_tri555_r1 (V=9,E=18) -> T_555_wheel (V=7,E=12) [unconditional simple planar C-reducer]
//   Theorem 2: T_adj55_r1 (V=8,E=15) -> 6-gon triangulation (V=6,E=9) [chord-free / 4-connected planar C-reducer]
// Compile: g++ -O3 -std=c++17 -o verify_discoveries verify_discoveries.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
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
        uint8_t m = 0;
        uint16_t bit = (uint16_t)(1U << i);
        for (int c = 0; c < 6; ++c) if (k.cols[c] & bit) m |= (uint8_t)(1U << c);
        vmask[i] = m;
    }
}

struct ColorSolver {
    int n, m;
    const pair<int, int>* edges;
    uint8_t used[64];
    uint8_t allowed_mask;

    bool dfs(uint64_t rem_edges) {
        if (rem_edges == 0) return true;
        int best_e = -1, best_cnt = 7;
        uint8_t best_avail = 0;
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

    bool can_color(int nv, int ne, const pair<int, int>* elist,
                   const uint8_t* init_used, uint8_t allow_mask = 0x3F) {
        if (ne == 0) return true;
        n = nv; m = ne; edges = elist; allowed_mask = allow_mask;
        memcpy(used, init_used, nv);
        uint64_t rem = (ne == 64) ? ~0ULL : ((1ULL << ne) - 1ULL);
        return dfs(rem);
    }
};

static void enumerate_canon_states_rec(
    int idx, int nb, const vector<int>& b_sizes,
    array<uint16_t, 6>& cols, vector<CanonKey>& out) {
    if (idx == nb) {
        CanonKey k; k.cols = cols;
        sort(k.cols.begin(), k.cols.end());
        out.push_back(k);
        return;
    }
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
        int cap_after = 0;
        for (int j = g + 1; j < g_cnt; ++j) cap_after += g_sz[j];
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
    int m; bool planar = false;
    vector<uint32_t> cuts;
    vector<pair<int,int>> chosen_edges;

    static inline bool crosses(int a, int b, int c, int d) {
        if (a > b) swap(a, b); if (c > d) swap(c, d);
        return (a < c && c < b && b < d) || (c < a && a < d && d < b);
    }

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
                if (planar) {
                    bool bad = false;
                    for (auto& pe : chosen_edges) if (crosses(u, v, pe.first, pe.second)) { bad = true; break; }
                    if (bad) continue;
                }
                uint32_t edge_mask = (1U << u) | (1U << v);
                vector<int> next_uncrossed; next_uncrossed.reserve(uncrossed.size());
                for (int ci : uncrossed) {
                    uint32_t x = cuts[ci] & edge_mask;
                    if (x == 0 || x == edge_mask) next_uncrossed.push_back(ci);
                }
                chosen_edges.push_back({u, v});
                bool ok_adv = adv_wins(avail_verts & ~edge_mask, next_uncrossed);
                chosen_edges.pop_back();
                if (ok_adv) return true;
            }
        }
        return false;
    }
};

struct ClosureResult {
    vector<int> level;
    vector<pair<int,int>> witness_pair;
    int rounds = 0;
};

static ClosureResult compute_closure_with_witness(
    const vector<CanonKey>& all_canon,
    const unordered_map<CanonKey, uint32_t, CanonKeyHash>& state_to_id,
    const vector<uint8_t>& in_g0,
    bool planar) {
    size_t N = all_canon.size();
    ClosureResult res;
    res.level.assign(N, -1);
    res.witness_pair.assign(N, {-1, -1});
    vector<uint32_t> uncert;
    for (uint32_t i = 0; i < N; ++i) {
        if (in_g0[i]) res.level[i] = 0;
        else uncert.push_back(i);
    }
    while (!uncert.empty()) {
        vector<uint32_t> newly_cert, still_uncert;
        vector<pair<int,int>> newly_pair;
        for (uint32_t id : uncert) {
            const CanonKey& k = all_canon[id];
            bool won = false; pair<int,int> wp = {-1, -1};
            for (int alpha = 0; alpha < 6 && !won; ++alpha) {
                for (int beta = alpha + 1; beta < 6 && !won; ++beta) {
                    if (k.cols[alpha] == k.cols[beta]) continue;
                    uint16_t diff_mask = k.cols[alpha] ^ k.cols[beta];
                    int m_ex = __builtin_popcount(diff_mask);
                    if (m_ex <= 1) continue;
                    int ex_bidx[16], pos = 0; uint16_t tmp = diff_mask;
                    while (tmp) { int bi = __builtin_ctz(tmp); tmp &= tmp - 1; ex_bidx[pos++] = bi; }
                    uint32_t half_lim = 1U << (m_ex - 1);
                    vector<uint32_t> cand_cuts;
                    for (uint32_t xmask = 1; xmask < half_lim; ++xmask) {
                        uint16_t flip_bits = 0; uint32_t xm = xmask;
                        while (xm) { int ei = __builtin_ctz(xm); xm &= xm - 1; flip_bits |= (uint16_t)(1U << ex_bidx[ei]); }
                        CanonKey nk = k; nk.cols[alpha] ^= flip_bits; nk.cols[beta] ^= flip_bits;
                        sort(nk.cols.begin(), nk.cols.end());
                        auto it = state_to_id.find(nk);
                        if (it != state_to_id.end() && res.level[it->second] != -1) cand_cuts.push_back(xmask);
                    }
                    if (cand_cuts.empty()) continue;
                    AdvChecker adv; adv.m = m_ex; adv.planar = planar; adv.cuts = move(cand_cuts);
                    vector<int> all_idx(adv.cuts.size());
                    iota(all_idx.begin(), all_idx.end(), 0);
                    if (!adv.adv_wins((1U << m_ex) - 1U, all_idx)) { won = true; wp = {alpha, beta}; }
                }
            }
            if (won) { newly_cert.push_back(id); newly_pair.push_back(wp); }
            else still_uncert.push_back(id);
        }
        if (newly_cert.empty()) break;
        res.rounds++;
        for (size_t i = 0; i < newly_cert.size(); ++i) {
            res.level[newly_cert[i]] = res.rounds;
            res.witness_pair[newly_cert[i]] = newly_pair[i];
        }
        uncert.swap(still_uncert);
    }
    return res;
}

int main() {
    ColorSolver solver;

    // 1. T_tri555_r1 -> T_555_wheel certificate export
    {
        vector<pair<int,int>> tri_e = {{0,1},{1,2},{2,0},{0,3},{0,8},{0,7},{1,3},{1,4},{1,5},{2,5},{2,6},{2,7},
                                       {3,4},{4,5},{5,6},{6,7},{7,8},{8,3}};
        vector<int> tri_bv = {3,4,5,6,7,8};
        vector<pair<int,int>> whl_e = {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{2,3},{3,4},{4,5},{5,6},{6,1}};
        vector<int> whl_bv = {1,2,3,4,5,6};
        vector<int> b_sizes = {2,3,2,3,2,3};
        vector<CanonKey> all_canon; array<uint16_t,6> ic; ic.fill(0);
        enumerate_canon_states_rec(0, 6, b_sizes, ic, all_canon);
        unordered_map<CanonKey, uint32_t, CanonKeyHash> s2i;
        for (uint32_t i = 0; i < all_canon.size(); ++i) s2i[all_canon[i]] = i;

        vector<uint8_t> g0_tri(all_canon.size(), 0), g0_whl(all_canon.size(), 0);
        uint8_t vmask[16], full_used[64];
        for (size_t i = 0; i < all_canon.size(); ++i) {
            key_to_vmasks(all_canon[i], 6, vmask);
            memset(full_used, 0, 9); for (int j = 0; j < 6; ++j) full_used[tri_bv[j]] = vmask[j];
            if (solver.can_color(9, (int)tri_e.size(), tri_e.data(), full_used)) g0_tri[i] = 1;
            memset(full_used, 0, 7); for (int j = 0; j < 6; ++j) full_used[whl_bv[j]] = vmask[j];
            if (solver.can_color(7, (int)whl_e.size(), whl_e.data(), full_used)) g0_whl[i] = 1;
        }
        auto cl = compute_closure_with_witness(all_canon, s2i, g0_tri, false);
        int hist[10] = {0};
        ofstream fout("cert_tri555_to_555wheel.txt");
        for (size_t i = 0; i < all_canon.size(); ++i) {
            if (!g0_whl[i]) continue;
            int lv = cl.level[i];
            hist[lv]++;
            if (lv >= 1) {
                for (int c = 0; c < 6; ++c) fout << all_canon[i].cols[c] << (c < 5 ? "," : "");
                fout << " | lev=" << lv << " | ab=" << cl.witness_pair[i].first << "," << cl.witness_pair[i].second << "\n";
            }
        }
        fout.close();
        cout << "=== THEOREM 1: T_tri555_r1 -> T_555_wheel (K_std) ===\n";
        cout << "  lev=0 (direct G0): " << hist[0] << " | lev=1: " << hist[1] << " | lev=2: " << hist[2] << "\n";
    }

    // 2. T_adj55_r1 -> 6-gon triangulation (0-2, 0-3, 3-5) certificate export (K_std)
    {
        vector<pair<int,int>> adj_e = {{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,5},{1,6},{1,7},
                                       {2,3},{3,4},{4,5},{5,6},{6,7},{7,2}};
        vector<int> adj_bv = {2,3,4,5,6,7};
        pair<int,int> red_e[9] = {{0,1},{1,2},{2,3},{3,4},{4,5},{5,0},{0,2},{0,3},{3,5}};
        vector<int> b_sizes = {2,3,3,2,3,3};
        vector<CanonKey> all_canon; array<uint16_t,6> ic; ic.fill(0);
        enumerate_canon_states_rec(0, 6, b_sizes, ic, all_canon);
        unordered_map<CanonKey, uint32_t, CanonKeyHash> s2i;
        for (uint32_t i = 0; i < all_canon.size(); ++i) s2i[all_canon[i]] = i;

        vector<uint8_t> g0_adj(all_canon.size(), 0), g0_red(all_canon.size(), 0);
        uint8_t vmask[16], full_used[64];
        for (size_t i = 0; i < all_canon.size(); ++i) {
            key_to_vmasks(all_canon[i], 6, vmask);
            memset(full_used, 0, 8); for (int j = 0; j < 6; ++j) full_used[adj_bv[j]] = vmask[j];
            if (solver.can_color(8, (int)adj_e.size(), adj_e.data(), full_used)) g0_adj[i] = 1;
            if (solver.can_color(6, 9, red_e, vmask)) g0_red[i] = 1;
        }
        auto cl = compute_closure_with_witness(all_canon, s2i, g0_adj, false);
        int hist[10] = {0}, fail = 0;
        ofstream fout("cert_adj55_to_tri6.txt");
        for (size_t i = 0; i < all_canon.size(); ++i) {
            if (!g0_red[i]) continue;
            int lv = cl.level[i];
            if (lv < 0) fail++;
            else {
                hist[lv]++;
                if (lv >= 1) {
                    for (int c = 0; c < 6; ++c) fout << all_canon[i].cols[c] << (c < 5 ? "," : "");
                    fout << " | lev=" << lv << " | ab=" << cl.witness_pair[i].first << "," << cl.witness_pair[i].second << "\n";
                }
            }
        }
        fout.close();
        cout << "=== THEOREM 2: T_adj55_r1 -> 6-gon triangulation (0-2,0-3,3-5) (K_std) ===\n";
        cout << "  fail=" << fail << " | lev=0: " << hist[0] << " | lev=1: " << hist[1]
             << " | lev=2: " << hist[2] << " | lev=3: " << hist[3] << "\n";
    }
    return 0;
}
