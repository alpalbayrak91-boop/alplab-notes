// t565_int_c_reducibility_scan.cpp
// Exhaustive S_6 orbit census, Mode A / Mode B Kempe-closure fixed point,
// and unmerged V'=8,E'=13 (2 graphs) + V'=9,E'=15 (30 graphs) canonical orbit scanner
// for T_565_int (V=11, E=22, Bv=8, b=(2,2,3,3,2,2,3,3), D(C)=2).
//
// Compile: g++ -O3 -std=c++17 -pthread -o t565_int_c_reducibility_scan t565_int_c_reducibility_scan.cpp
// Usage:
//   ./t565_int_c_reducibility_scan          (full 11,456,256 census + Mode A/B Kempe closure + 2 V8_E13 + 30 V9_E15 scan)
//   ./t565_int_c_reducibility_scan --quick  (fast 11.46M census + G0(C) + V9_E16=0 / 2 V8_E13 / 30 V9_E15 orbit audit)

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using namespace std;

static const int B_SIZES[8] = {2, 2, 3, 3, 2, 2, 3, 3};
static const int CAP[8]     = {4, 4, 3, 3, 4, 4, 3, 3};

static inline uint64_t pack_cols(array<uint8_t, 6> c) {
    // 12-comparator optimal sorting network for 6 bytes
    #define CMP_SWAP(i, j) if (c[i] > c[j]) { uint8_t t = c[i]; c[i] = c[j]; c[j] = t; }
    CMP_SWAP(1, 2); CMP_SWAP(4, 5);
    CMP_SWAP(0, 2); CMP_SWAP(3, 5);
    CMP_SWAP(0, 1); CMP_SWAP(3, 4);
    CMP_SWAP(2, 5); CMP_SWAP(0, 3);
    CMP_SWAP(1, 4); CMP_SWAP(2, 4);
    CMP_SWAP(1, 3); CMP_SWAP(2, 3);
    #undef CMP_SWAP
    return (uint64_t)c[0] | ((uint64_t)c[1] << 8) | ((uint64_t)c[2] << 16) |
           ((uint64_t)c[3] << 24) | ((uint64_t)c[4] << 32) | ((uint64_t)c[5] << 40);
}

static inline void unpack_cols(uint64_t k, array<uint8_t, 6>& c) {
    for (int i = 0; i < 6; ++i) c[i] = (uint8_t)((k >> (8 * i)) & 0xFF);
}

static inline int orbit_mm(uint64_t k) {
    int mm = 0;
    for (int i = 0; i < 6; ++i) {
        uint8_t b = (uint8_t)((k >> (8 * i)) & 0xFF);
        if ((__builtin_popcount((unsigned)b) & 1) == 0) mm++;
    }
    return mm;
}

static string hex_key(uint64_t k) {
    ostringstream oss;
    oss << "0x" << hex << setw(12) << setfill('0') << k;
    return oss.str();
}

// 24-bit prefix-bucketed index over sorted 48-bit little-endian packed keys (~0.7 items/bucket)
struct FastOrbitIndex {
    static constexpr size_t NBUCKETS = 1ULL << 24;
    const vector<uint64_t>* vec = nullptr;
    vector<uint32_t> bucket;
    void build(const vector<uint64_t>& v) {
        vec = &v;
        bucket.assign(NBUCKETS + 1, 0);
        for (uint64_t k : v) bucket[(size_t)(k >> 24) + 1]++;
        for (size_t i = 1; i <= NBUCKETS; ++i) bucket[i] += bucket[i - 1];
    }
    inline int64_t find(uint64_t key) const {
        size_t hi = (size_t)(key >> 24);
        if (hi >= NBUCKETS) return -1;
        uint32_t lo_idx = bucket[hi], hi_idx = bucket[hi + 1];
        const uint64_t* data = vec->data();
        while (lo_idx < hi_idx) {
            uint32_t mid = (lo_idx + hi_idx) >> 1;
            uint64_t mv = data[mid];
            if (mv == key) return (int64_t)mid;
            if (mv < key) lo_idx = mid + 1;
            else hi_idx = mid;
        }
        return -1;
    }
};

static void enum_all_orbits_rec(int idx, array<uint8_t, 6>& cols, vector<uint64_t>& out_all) {
    if (idx == 8) {
        out_all.push_back(pack_cols(cols));
        return;
    }
    int g_cnt = 0; uint8_t g_val[6]; int g_members[6][6], g_sz[6];
    for (int c = 0; c < 6; ++c) {
        int found = -1;
        for (int g = 0; g < g_cnt; ++g) if (g_val[g] == cols[c]) { found = g; break; }
        if (found < 0) { found = g_cnt++; g_val[found] = cols[c]; g_sz[found] = 0; }
        g_members[found][g_sz[found]++] = c;
    }
    int need = B_SIZES[idx]; uint8_t bit = (uint8_t)(1U << idx);
    auto choose = [&](auto& self, int g, int rem) -> void {
        if (g >= g_cnt || g >= 6) {
            if (rem == 0) enum_all_orbits_rec(idx + 1, cols, out_all);
            return;
        }
        int cap_after = 0; for (int j = g + 1; j < g_cnt; ++j) cap_after += g_sz[j];
        int r_min = max(0, rem - cap_after), r_max = min(rem, g_sz[g]);
        for (int r = r_min; r <= r_max; ++r) {
            for (int k = 0; k < r; ++k) cols[g_members[g][k]] |= bit;
            self(self, g + 1, rem - r);
            for (int k = 0; k < r; ++k) cols[g_members[g][k]] &= ~bit;
        }
    };
    choose(choose, 0, need);
}

struct ColorSolver {
    int n, m; const pair<int, int>* edges; uint8_t used[16];
    bool dfs(uint64_t rem) {
        if (rem == 0) return true;
        int best_e = -1, best_cnt = 7; uint8_t best_av = 0;
        uint64_t tmp = rem;
        while (tmp) {
            int e = __builtin_ctzll(tmp); tmp &= tmp - 1;
            uint8_t av = (uint8_t)(0x3F & ~(used[edges[e].first] | used[edges[e].second]));
            int cnt = __builtin_popcount((unsigned)av);
            if (cnt == 0) return false;
            if (cnt < best_cnt) { best_cnt = cnt; best_e = e; best_av = av; if (cnt == 1) break; }
        }
        uint64_t nrem = rem & ~(1ULL << best_e);
        int u = edges[best_e].first, v = edges[best_e].second;
        while (best_av) {
            int c = __builtin_ctz((unsigned)best_av); best_av &= (uint8_t)(best_av - 1);
            uint8_t bit = (uint8_t)(1U << c);
            used[u] |= bit; used[v] |= bit;
            if (dfs(nrem)) return true;
            used[u] ^= bit; used[v] ^= bit;
        }
        return false;
    }
    bool can_color(int nv, int ne, const pair<int, int>* el, const uint8_t* init_u) {
        n = nv; m = ne; edges = el;
        memcpy(used, init_u, (size_t)nv);
        return dfs((1ULL << ne) - 1ULL);
    }
};

struct MatchingSet {
    vector<vector<uint8_t>> matchings;
};

static void gen_matchings(int s, bool planar_only, MatchingSet& ms) {
    vector<uint8_t> cur;
    auto rec = [&](auto& self, uint8_t rem) -> void {
        int cnt = __builtin_popcount((unsigned)rem);
        if (cnt == 0) { ms.matchings.push_back(cur); return; }
        if (cnt == 1) { cur.push_back(rem); ms.matchings.push_back(cur); cur.pop_back(); return; }
        int first = __builtin_ctz((unsigned)rem);
        if (cnt & 1) {
            cur.push_back((uint8_t)(1U << first));
            auto rec_even = [&](auto& se, uint8_t erem) -> void {
                if (!erem) { ms.matchings.push_back(cur); return; }
                int u = __builtin_ctz((unsigned)erem);
                uint8_t rest = (uint8_t)(erem ^ (1U << u));
                for (int v = u + 1; v < s; ++v) {
                    if (!(rest & (1U << v))) continue;
                    if (planar_only) {
                        uint8_t between = 0;
                        for (int w = u + 1; w < v; ++w) if (erem & (1U << w)) between |= (uint8_t)(1U << w);
                        if (__builtin_popcount((unsigned)between) & 1) continue;
                        bool cross = false;
                        for (uint8_t cm : cur) {
                            if (__builtin_popcount((unsigned)cm) == 2) {
                                int a = __builtin_ctz((unsigned)cm), b = 31 - __builtin_clz((unsigned)cm);
                                if ((a < u && u < b && b < v) || (u < a && a < v && v < b)) { cross = true; break; }
                            }
                        }
                        if (cross) continue;
                    }
                    cur.push_back((uint8_t)((1U << u) | (1U << v)));
                    se(se, (uint8_t)(rest ^ (1U << v)));
                    cur.pop_back();
                }
            };
            rec_even(rec_even, (uint8_t)(rem ^ (1U << first)));
            cur.pop_back();
        }
        uint8_t rest = (uint8_t)(rem ^ (1U << first));
        for (int v = first + 1; v < s; ++v) {
            if (!(rest & (1U << v))) continue;
            if (planar_only) {
                bool cross = false;
                for (uint8_t cm : cur) {
                    if (__builtin_popcount((unsigned)cm) == 2) {
                        int a = __builtin_ctz((unsigned)cm), b = 31 - __builtin_clz((unsigned)cm);
                        if ((a < first && first < b && b < v) || (first < a && a < v && v < b)) { cross = true; break; }
                    }
                }
                if (cross) continue;
            }
            cur.push_back((uint8_t)((1U << first) | (1U << v)));
            self(self, (uint8_t)(rest ^ (1U << v)));
            cur.pop_back();
        }
    };
    if (s >= 2) rec(rec, (uint8_t)((1U << s) - 1U));
}

struct ReducerGraph {
    string name;
    int nv = 0;
    int ne = 0;
    int spoke_count = 0;
    int smask = 0;
    bool consecutive_spokes = false;
    vector<pair<int,int>> edges;
    vector<uint32_t> mm2_ids;
    size_t count_mm_le_2 = 0;
    size_t count_mm_gt_2 = 0;
    uint64_t min_mm_gt_2_key = ~0ULL;
};

// Constant-memory (1.43 MB bitset) deduplicated canonical S_6 orbit scan over all_orbits
static void scan_reducer_orbits(
    ReducerGraph& r,
    const vector<uint64_t>& all_orbits,
    const FastOrbitIndex& idx_all,
    const FastOrbitIndex& idx_mm2
) {
    vector<int> deg(r.nv, 0);
    for (auto [u, v] : r.edges) { deg[u]++; deg[v]++; }
    int fk = 0;
    for (int v = 1; v < r.nv; ++v) if (deg[v] > deg[fk]) fk = v;
    vector<pair<int,int>> ord;
    for (auto e : r.edges) if (e.first == fk || e.second == fk) ord.push_back(e);
    int pinned = (int)ord.size();
    vector<pair<int,int>> rest;
    for (auto e : r.edges) if (e.first != fk && e.second != fk) rest.push_back(e);
    sort(rest.begin(), rest.end(), [&](auto a, auto b) {
        return deg[a.first] + deg[a.second] > deg[b.first] + deg[b.second];
    });
    for (auto e : rest) ord.push_back(e);

    uint8_t ucol[12] = {0};
    for (int i = 0; i < pinned; ++i) {
        ucol[ord[i].first] |= (uint8_t)(1U << i);
        ucol[ord[i].second] |= (uint8_t)(1U << i);
    }

    vector<uint8_t> subs[8][64];
    for (int i = 0; i < 8; ++i) {
        for (int um = 0; um < 64; ++um) {
            uint8_t free_m = (uint8_t)(0x3F ^ um);
            if (__builtin_popcount((unsigned)free_m) < B_SIZES[i]) continue;
            for (int s = 0; s < 64; ++s) {
                if ((s & ~free_m) == 0 && __builtin_popcount((unsigned)s) == B_SIZES[i])
                    subs[i][um].push_back((uint8_t)s);
            }
        }
    }

    const size_t n_words = (all_orbits.size() + 63) / 64;
    vector<uint64_t> seen_bits(n_words, 0ULL);

    auto enum_B = [&](auto& bself, int bi, array<uint8_t, 6>& cols) -> void {
        if (bi == 8) {
            uint64_t k = pack_cols(cols);
            int64_t id = idx_all.find(k);
            if (id >= 0) {
                seen_bits[(size_t)id >> 6] |= (1ULL << ((size_t)id & 63U));
            }
            return;
        }
        uint8_t bit = (uint8_t)(1U << bi);
        for (uint8_t sm : subs[bi][ucol[bi]]) {
            for (int c = 0; c < 6; ++c) if (sm & (1U << c)) cols[c] |= bit;
            bself(bself, bi + 1, cols);
            for (int c = 0; c < 6; ++c) if (sm & (1U << c)) cols[c] &= ~bit;
        }
    };

    auto dfs_e = [&](auto& eself, int eidx, int maxc) -> void {
        if (eidx == r.ne) {
            array<uint8_t, 6> cols = {0,0,0,0,0,0};
            enum_B(enum_B, 0, cols);
            return;
        }
        auto [u, v] = ord[eidx];
        uint8_t av = (uint8_t)(0x3F & ~(ucol[u] | ucol[v]));
        int lim = (maxc >= 4) ? 5 : (maxc + 1);
        for (int c = 0; c <= lim; ++c) {
            uint8_t bit = (uint8_t)(1U << c);
            if (!(av & bit)) continue;
            ucol[u] |= bit; ucol[v] |= bit;
            eself(eself, eidx + 1, c > maxc ? c : maxc);
            ucol[u] ^= bit; ucol[v] ^= bit;
        }
    };
    dfs_e(dfs_e, pinned, pinned - 1);

    size_t c_le2 = 0, c_gt2 = 0;
    uint64_t min_gt2 = ~0ULL;
    vector<uint32_t> mm2_list;
    for (size_t w = 0; w < n_words; ++w) {
        uint64_t word = seen_bits[w];
        while (word) {
            unsigned b = (unsigned)__builtin_ctzll(word);
            word &= word - 1ULL;
            size_t id = (w << 6) | b;
            uint64_t k = all_orbits[id];
            if (orbit_mm(k) <= 2) {
                c_le2++;
                int64_t mid = idx_mm2.find(k);
                if (mid >= 0) mm2_list.push_back((uint32_t)mid);
            } else {
                c_gt2++;
                if (min_gt2 == ~0ULL) min_gt2 = k;
            }
        }
    }
    r.count_mm_le_2 = c_le2;
    r.count_mm_gt_2 = c_gt2;
    r.min_mm_gt_2_key = min_gt2;
    r.mm2_ids = move(mm2_list);
}

int main(int argc, char** argv) {
    bool quick = (argc > 1 && string(argv[1]) == "--quick");
    auto t0 = chrono::steady_clock::now();
    unsigned nth = max(2U, min(16U, thread::hardware_concurrency()));

    // [1] Full S_6 orbit enumeration, sort+unique deduplication, and post-unique mm histogram
    vector<uint64_t> all_orbits;
    all_orbits.reserve(11460000);
    array<uint8_t, 6> ic = {0,0,0,0,0,0};
    enum_all_orbits_rec(0, ic, all_orbits);
    size_t raw_all = all_orbits.size();
    sort(all_orbits.begin(), all_orbits.end());
    all_orbits.erase(unique(all_orbits.begin(), all_orbits.end()), all_orbits.end());
    size_t unique_all = all_orbits.size();
    if (raw_all != unique_all || unique_all != 11456256ULL) {
        cerr << "[FAIL] S_6 orbit deduplication mismatch: raw_all=" << raw_all
             << " unique_all=" << unique_all << "\n";
        return 1;
    }

    array<size_t, 7> mm_hist = {0,0,0,0,0,0,0};
    vector<uint64_t> orbits_mm2, orbits_mm_gt2;
    orbits_mm2.reserve(5730000);
    orbits_mm_gt2.reserve(5730000);
    for (uint64_t k : all_orbits) {
        int mm = orbit_mm(k);
        mm_hist[mm]++;
        if (mm <= 2) orbits_mm2.push_back(k);
        else orbits_mm_gt2.push_back(k);
    }
    if (mm_hist[0] != 364544ULL || mm_hist[1] != 0ULL || mm_hist[2] != 5363584ULL ||
        mm_hist[3] != 0ULL || mm_hist[4] != 5363584ULL || mm_hist[5] != 0ULL ||
        mm_hist[6] != 364544ULL || orbits_mm2.size() != 5728128ULL || orbits_mm_gt2.size() != 5728128ULL) {
        cerr << "[FAIL] Unexpected post-unique mm histogram!\n";
        return 1;
    }

    FastOrbitIndex idx_all, idx_mm2;
    idx_all.build(all_orbits);
    idx_mm2.build(orbits_mm2);

    cout << "[1] Canonical S_6 orbits (post-unique): raw_all=" << raw_all
         << " == unique_all=" << unique_all
         << " (mm=0:" << mm_hist[0] << ", mm=2:" << mm_hist[2]
         << ", mm=4:" << mm_hist[4] << ", mm=6:" << mm_hist[6]
         << "; parity-valid mm<=2: " << orbits_mm2.size() << ") in "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s" << endl;

    // [2] T_565_int internal extendability G_0(C)
    vector<pair<int,int>> C_edges = {
        {1,0},{1,3},{1,4},{1,2},{1,7},{1,8},
        {2,4},{2,5},{2,6},{2,7},
        {0,8},{0,9},{0,10},{0,3},
        {3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,3}
    };
    int bverts[8] = {3,4,5,6,7,8,9,10};
    vector<uint8_t> in_g0(orbits_mm2.size(), 0);
    uint8_t used[11] = {0};
    for (int i = 0; i < 6; ++i) {
        auto [u, v] = C_edges[i];
        used[u] |= (uint8_t)(1U << i); used[v] |= (uint8_t)(1U << i);
    }
    size_t canon_colorings = 0, g0_mm_gt2 = 0;
    auto dfs_c = [&](auto& self, int eidx) -> void {
        if (eidx == 22) {
            canon_colorings++;
            array<uint8_t, 6> cols = {0,0,0,0,0,0};
            for (int i = 0; i < 8; ++i) {
                uint8_t ext = (uint8_t)(0x3F ^ used[bverts[i]]);
                uint8_t bit = (uint8_t)(1U << i);
                for (int c = 0; c < 6; ++c) if (ext & (1U << c)) cols[c] |= bit;
            }
            int64_t id = idx_mm2.find(pack_cols(cols));
            if (id >= 0) in_g0[(size_t)id] = 1;
            else g0_mm_gt2++;
            return;
        }
        auto [u, v] = C_edges[eidx];
        uint8_t av = (uint8_t)(0x3F & ~(used[u] | used[v]));
        while (av) {
            int c = __builtin_ctz((unsigned)av); av &= (uint8_t)(av - 1);
            uint8_t bit = (uint8_t)(1U << c);
            used[u] |= bit; used[v] |= bit;
            self(self, eidx + 1);
            used[u] ^= bit; used[v] ^= bit;
        }
    };
    dfs_c(dfs_c, 6);
    size_t g0_cnt = 0;
    for (uint8_t x : in_g0) g0_cnt += x;
    if (canon_colorings != 9741968ULL || g0_cnt != 2897219ULL || g0_mm_gt2 != 0ULL) {
        cerr << "[FAIL] G_0(C) mismatch: canon=" << canon_colorings << " g0=" << g0_cnt << " mm>2=" << g0_mm_gt2 << "\n";
        return 1;
    }
    cout << "[2] Canonical 6-colorings of T_565_int: " << canon_colorings
         << ", |G_0(C)| = " << g0_cnt << " (mm>2 realized = " << g0_mm_gt2 << ")" << endl;

    // [3] Independent ColorSolver cross-check on 2,000 random parity-valid orbits
    ColorSolver cs;
    mt19937 rng(20261225);
    int mismatches = 0;
    for (int t = 0; t < 2000; ++t) {
        size_t id = rng() % orbits_mm2.size();
        array<uint8_t, 6> cols; unpack_cols(orbits_mm2[id], cols);
        uint8_t init_u[11] = {0};
        for (int i = 0; i < 8; ++i) {
            uint8_t m = 0;
            for (int c = 0; c < 6; ++c) if (cols[c] & (1U << i)) m |= (uint8_t)(1U << c);
            init_u[bverts[i]] = m;
        }
        bool ok = cs.can_color(11, 22, C_edges.data(), init_u);
        if (ok != (in_g0[id] != 0)) mismatches++;
    }
    if (mismatches != 0) {
        cerr << "[FAIL] ColorSolver cross-check found " << mismatches << " mismatches!\n";
        return 1;
    }
    cout << "[3] Independent ColorSolver random cross-check (2000 samples): 0 mismatches" << endl;

    // [4] Enumerate unmerged V'=8,E'=13 (D=2) and V'=9,E'=16 (D=2) / V'=9,E'=15 (D=4) reducers
    vector<pair<int,int>> all_chords;
    for (int i = 0; i < 8; ++i)
        for (int j = i + 2; j < 8; ++j)
            if (!(i == 0 && j == 7)) all_chords.push_back({i, j});

    vector<ReducerGraph> v8_e13_list, v9_e15_list;
    {
        int deg8[8]; for (int i = 0; i < 8; ++i) deg8[i] = 2;
        vector<pair<int,int>> chosen;
        auto bt8 = [&](auto& self, int idx) -> void {
            if (idx == (int)all_chords.size()) {
                if ((int)chosen.size() == 5) {
                    ReducerGraph r;
                    r.name = "V8_E13_" + to_string(v8_e13_list.size() + 1);
                    r.nv = 8; r.ne = 13;
                    for (int i = 0; i < 8; ++i) r.edges.push_back({i, (i + 1) % 8});
                    for (auto e : chosen) r.edges.push_back(e);
                    v8_e13_list.push_back(move(r));
                }
                return;
            }
            auto [a, b] = all_chords[idx];
            if ((int)chosen.size() < 5 && deg8[a] < CAP[a] && deg8[b] < CAP[b]) {
                bool cross = false;
                for (auto [c, d] : chosen)
                    if ((a < c && c < b && b < d) || (c < a && a < d && d < b)) { cross = true; break; }
                if (!cross) {
                    deg8[a]++; deg8[b]++; chosen.push_back({a, b});
                    self(self, idx + 1);
                    chosen.pop_back(); deg8[a]--; deg8[b]--;
                }
            }
            self(self, idx + 1);
        };
        bt8(bt8, 0);
    }

    int v9_e16 = 0, v9_e15_consec = 0;
    for (int smask = 0; smask < 256; ++smask) {
        int k = __builtin_popcount((unsigned)smask);
        if (k > 6) continue;
        vector<int> sverts;
        for (int i = 0; i < 8; ++i) if (smask & (1 << i)) sverts.push_back(i);
        vector<pair<int,int>> elig_chords;
        for (auto [a, b] : all_chords) {
            bool side1 = false, side2 = false;
            for (int s : sverts) {
                if (s == a || s == b) continue;
                if (a < s && s < b) side1 = true; else side2 = true;
            }
            if (!(side1 && side2)) elig_chords.push_back({a, b});
        }
        int deg9[8];
        bool deg_ok = true;
        for (int i = 0; i < 8; ++i) {
            deg9[i] = 2 + ((smask >> i) & 1);
            if (deg9[i] > CAP[i]) deg_ok = false;
        }
        if (!deg_ok) continue;

        vector<pair<int,int>> chosen;
        auto bt_ch = [&](auto& self, int idx) -> void {
            int tot_e = 8 + k + (int)chosen.size();
            if (idx == (int)elig_chords.size()) {
                if (tot_e == 16) {
                    v9_e16++;
                } else if (tot_e == 15) {
                    bool consec = true;
                    if (k >= 2 && k < 8) {
                        int gaps_gt1 = 0;
                        for (int i = 0; i < k; ++i) {
                            int nxt = sverts[(i + 1) % k];
                            if ((nxt - sverts[i] + 8) % 8 > 1) gaps_gt1++;
                        }
                        consec = (gaps_gt1 <= 1);
                    }
                    if (consec) v9_e15_consec++;
                    ReducerGraph r;
                    size_t gidx = v9_e15_list.size() + 1;
                    r.name = "V9_E15_k" + to_string(k) + "_s" + to_string(smask) + "_" + to_string(gidx);
                    r.nv = 9; r.ne = 15; r.spoke_count = k; r.smask = smask; r.consecutive_spokes = consec;
                    for (int i = 0; i < 8; ++i) r.edges.push_back({i, (i + 1) % 8});
                    for (int s : sverts) r.edges.push_back({8, s});
                    for (auto e : chosen) r.edges.push_back(e);
                    v9_e15_list.push_back(move(r));
                }
                return;
            }
            if (tot_e >= 16) return;
            auto [a, b] = elig_chords[idx];
            if (deg9[a] < CAP[a] && deg9[b] < CAP[b]) {
                bool cross = false;
                for (auto [c, d] : chosen)
                    if ((a < c && c < b && b < d) || (c < a && a < d && d < b)) { cross = true; break; }
                if (!cross) {
                    deg9[a]++; deg9[b]++; chosen.push_back({a, b});
                    self(self, idx + 1);
                    chosen.pop_back(); deg9[a]--; deg9[b]--;
                }
            }
            self(self, idx + 1);
        };
        bt_ch(bt_ch, 0);
    }

    if (v8_e13_list.size() != 2ULL || v9_e16 != 0 || v9_e15_list.size() != 30ULL || v9_e15_consec != 30) {
        cerr << "[FAIL] Unexpected unmerged reducer graph counts: V8_E13=" << v8_e13_list.size()
             << " V9_E16=" << v9_e16 << " V9_E15=" << v9_e15_list.size() << " consec=" << v9_e15_consec << "\n";
        return 1;
    }

    // Parallel exact canonical S_6 orbit scan across all 2 V8_E13 and 30 V9_E15 graphs (1.43 MB/thread)
    for (auto& r : v8_e13_list) scan_reducer_orbits(r, all_orbits, idx_all, idx_mm2);
    {
        atomic<size_t> next_r{0};
        vector<thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    size_t i = next_r.fetch_add(1, memory_order_relaxed);
                    if (i >= v9_e15_list.size()) break;
                    scan_reducer_orbits(v9_e15_list[i], all_orbits, idx_all, idx_mm2);
                }
            });
        }
        for (auto& th : pool) th.join();
    }

    for (const auto& r : v8_e13_list) {
        if (r.count_mm_le_2 != 0ULL || r.count_mm_gt_2 != 250194ULL) {
            cerr << "[FAIL] " << r.name << " orbit count mismatch: mm<=2=" << r.count_mm_le_2
                 << " mm>2=" << r.count_mm_gt_2 << "\n";
            return 1;
        }
    }
    size_t min_v9_gt2 = ~0ULL, max_v9_gt2 = 0;
    const ReducerGraph* s28_ptr = nullptr;
    for (const auto& r : v9_e15_list) {
        min_v9_gt2 = min(min_v9_gt2, r.count_mm_gt_2);
        max_v9_gt2 = max(max_v9_gt2, r.count_mm_gt_2);
        if (r.name == "V9_E15_k3_s28_2") s28_ptr = &r;
    }
    if (!s28_ptr || s28_ptr->count_mm_le_2 != 393912ULL || s28_ptr->count_mm_gt_2 != 391122ULL ||
        s28_ptr->min_mm_gt_2_key != 0xc080806f5c3fULL || min_v9_gt2 != 391122ULL || max_v9_gt2 != 987948ULL) {
        cerr << "[FAIL] V9_E15 canonical orbit range or V9_E15_k3_s28_2 mismatch!\n";
        return 1;
    }

    cout << "[4] Unmerged reducer census & canonical S_6 orbit scan:\n"
         << "    V'=9, E'=16 (D=2): " << v9_e16 << " graphs\n"
         << "    V'=8, E'=13 (D=2): " << v8_e13_list.size() << " graphs -> canonical mm<=2 = 0, canonical mm in {4,6} = 250194 each\n"
         << "    V'=9, E'=15 (D=4): " << v9_e15_list.size() << " graphs (" << v9_e15_consec << "/30 consecutive-spoke)"
         << " -> canonical mm in {4,6} range = [" << min_v9_gt2 << ", " << max_v9_gt2 << "]\n"
         << "    V9_E15_k3_s28_2: canonical mm<=2 = " << s28_ptr->count_mm_le_2
         << ", canonical mm in {4,6} = " << s28_ptr->count_mm_gt_2
         << ", minimal mm=4 key = " << hex_key(s28_ptr->min_mm_gt_2_key) << endl;

    if (quick) return 0;

    // [5] Full fixed-point Kempe closure (Mode A standard and Mode B planar)
    vector<uint8_t> cur_mode[2];
    MatchingSet std_msets[9];
    for (int mode = 0; mode < 2; ++mode) {
        bool planar = (mode == 1);
        MatchingSet msets[9];
        for (int s = 2; s <= 8; ++s) {
            gen_matchings(s, planar, msets[s]);
            if (mode == 0) std_msets[s] = msets[s];
        }
        for (int s = 2; s <= 8; s += 2) {
            for (const auto& P : msets[s].matchings) {
                int k = (int)P.size();
                for (int sub = 1; sub < (1 << k); ++sub) {
                    uint8_t um = 0;
                    for (int j = 0; j < k; ++j) if (sub & (1 << j)) um |= P[j];
                    if (__builtin_popcount((unsigned)um) & 1) {
                        cerr << "[FAIL] Odd allowed component union on even s=" << s << "\n";
                        return 1;
                    }
                }
            }
        }

        vector<uint8_t> cur = in_g0;
        cout << "[5." << (planar ? "B Planar" : "A Standard") << "] L_0=" << g0_cnt << flush;
        for (int lv = 1; lv <= 10; ++lv) {
            vector<uint8_t> nxt = cur;
            atomic<size_t> next_chunk{0};
            atomic<size_t> added_tot{0};
            const size_t CHUNK = 16384;
            vector<thread> pool;
            for (unsigned t = 0; t < nth; ++t) {
                pool.emplace_back([&]() {
                    size_t loc_add = 0;
                    while (true) {
                        size_t start = next_chunk.fetch_add(CHUNK, memory_order_relaxed);
                        if (start >= orbits_mm2.size()) break;
                        size_t end = min(orbits_mm2.size(), start + CHUNK);
                        for (size_t id = start; id < end; ++id) {
                            if (cur[id]) continue;
                            array<uint8_t, 6> cols; unpack_cols(orbits_mm2[id], cols);
                            bool win_any = false;
                            for (int a = 0; a < 6 && !win_any; ++a) {
                                for (int b = a + 1; b < 6 && !win_any; ++b) {
                                    uint8_t sym = cols[a] ^ cols[b];
                                    int s = __builtin_popcount((unsigned)sym);
                                    if (s < 2) continue;
                                    int verts[8];
                                    for (int i = 0, p = 0; i < 8; ++i) if (sym & (1U << i)) verts[p++] = i;
                                    uint8_t good_mask[256] = {0};
                                    int limit = (s & 1) ? (1 << s) - 1 : (1 << (s - 1));
                                    bool any_good = false;
                                    for (int m = 1; m < limit; ++m) {
                                        if (!(s & 1) && (__builtin_popcount((unsigned)m) & 1)) continue;
                                        uint8_t flip = 0;
                                        for (int j = 0; j < s; ++j) if (m & (1 << j)) flip |= (uint8_t)(1U << verts[j]);
                                        auto nc = cols; nc[a] ^= flip; nc[b] ^= flip;
                                        int64_t nid = idx_mm2.find(pack_cols(nc));
                                        if (nid >= 0 && cur[(size_t)nid]) {
                                            good_mask[m] = 1;
                                            good_mask[((1 << s) - 1) ^ m] = 1;
                                            any_good = true;
                                        }
                                    }
                                    if (!any_good) continue;
                                    bool all_P_beaten = true;
                                    for (const auto& P : msets[s].matchings) {
                                        int k = (int)P.size();
                                        bool beaten = false;
                                        for (int sub = 1; sub < (1 << k) - ((s & 1) ? 0 : 1); ++sub) {
                                            uint8_t um = 0;
                                            for (int j = 0; j < k; ++j) if (sub & (1 << j)) um |= P[j];
                                            if (good_mask[um]) { beaten = true; break; }
                                        }
                                        if (!beaten) { all_P_beaten = false; break; }
                                    }
                                    if (all_P_beaten) win_any = true;
                                }
                            }
                            if (win_any) { nxt[id] = 1; loc_add++; }
                        }
                    }
                    added_tot.fetch_add(loc_add, memory_order_relaxed);
                });
            }
            for (auto& th : pool) th.join();
            cur.swap(nxt);
            size_t tot = 0; for (uint8_t x : cur) tot += x;
            size_t added = added_tot.load();
            cout << " -> L_" << lv << "=" << tot << "(+" << added << ")" << flush;
            if (added == 0) break;
        }
        cout << endl;
        cur_mode[mode] = move(cur);
    }

    // [6] Verify Mode A == Mode B set equality, mm=0/2 breakdown, 0 closing in mm in {4,6},
    //     witness keys/indices, and 30/30 V9_E15 100% mm<=2 certification
    size_t sym_diff = 0, cert_mm0 = 0, uncert_mm0 = 0, cert_mm2 = 0, uncert_mm2 = 0;
    uint64_t min_le_mm0 = ~0ULL, min_le_mm2 = ~0ULL;
    int64_t min_le_mm0_id2 = -1, min_le_mm0_idall = -1;
    int64_t min_le_mm2_id2 = -1, min_le_mm2_idall = -1;

    array<uint8_t, 6> best_lex_mm0 = {255,255,255,255,255,255}, best_lex_mm2 = {255,255,255,255,255,255};
    uint64_t lex_mm0_key = 0, lex_mm2_key = 0;
    int64_t lex_mm0_id2 = -1, lex_mm0_idall = -1, lex_mm2_id2 = -1, lex_mm2_idall = -1;

    for (size_t id = 0; id < orbits_mm2.size(); ++id) {
        if (cur_mode[0][id] != cur_mode[1][id]) sym_diff++;
        uint64_t k = orbits_mm2[id];
        int mm = orbit_mm(k);
        if (cur_mode[0][id]) {
            if (mm == 0) cert_mm0++; else cert_mm2++;
        } else {
            array<uint8_t, 6> cols; unpack_cols(k, cols);
            if (mm == 0) {
                uncert_mm0++;
                if (min_le_mm0 == ~0ULL) { min_le_mm0 = k; min_le_mm0_id2 = (int64_t)id; min_le_mm0_idall = idx_all.find(k); }
                if (cols < best_lex_mm0) { best_lex_mm0 = cols; lex_mm0_key = k; lex_mm0_id2 = (int64_t)id; lex_mm0_idall = idx_all.find(k); }
            } else {
                uncert_mm2++;
                if (min_le_mm2 == ~0ULL) { min_le_mm2 = k; min_le_mm2_id2 = (int64_t)id; min_le_mm2_idall = idx_all.find(k); }
                if (cols < best_lex_mm2) { best_lex_mm2 = cols; lex_mm2_key = k; lex_mm2_id2 = (int64_t)id; lex_mm2_idall = idx_all.find(k); }
            }
        }
    }

    // Explicitly run Mode A against L_3 across all 5,728,128 mm in {4,6} orbits to confirm 0 close
    atomic<size_t> next_gt2{0}, closed_gt2{0};
    {
        const size_t CHUNK = 32768;
        vector<thread> pool;
        for (unsigned t = 0; t < nth; ++t) {
            pool.emplace_back([&]() {
                size_t loc_closed = 0;
                while (true) {
                    size_t st = next_gt2.fetch_add(CHUNK, memory_order_relaxed);
                    if (st >= orbits_mm_gt2.size()) break;
                    size_t en = min(orbits_mm_gt2.size(), st + CHUNK);
                    for (size_t id = st; id < en; ++id) {
                        array<uint8_t, 6> cols; unpack_cols(orbits_mm_gt2[id], cols);
                        bool win_any = false;
                        for (int a = 0; a < 6 && !win_any; ++a) {
                            for (int b = a + 1; b < 6 && !win_any; ++b) {
                                uint8_t sym = cols[a] ^ cols[b];
                                int s = __builtin_popcount((unsigned)sym);
                                if (s < 2) continue;
                                int verts[8];
                                for (int i = 0, p = 0; i < 8; ++i) if (sym & (1U << i)) verts[p++] = i;
                                uint8_t good_mask[256] = {0};
                                int limit = (s & 1) ? (1 << s) - 1 : (1 << (s - 1));
                                bool any_good = false;
                                for (int m = 1; m < limit; ++m) {
                                    if (!(s & 1) && (__builtin_popcount((unsigned)m) & 1)) continue;
                                    uint8_t flip = 0;
                                    for (int j = 0; j < s; ++j) if (m & (1 << j)) flip |= (uint8_t)(1U << verts[j]);
                                    auto nc = cols; nc[a] ^= flip; nc[b] ^= flip;
                                    int64_t nid = idx_mm2.find(pack_cols(nc));
                                    if (nid >= 0 && cur_mode[0][(size_t)nid]) {
                                        good_mask[m] = 1;
                                        good_mask[((1 << s) - 1) ^ m] = 1;
                                        any_good = true;
                                    }
                                }
                                if (!any_good) continue;
                                bool all_P_beaten = true;
                                for (const auto& P : std_msets[s].matchings) {
                                    int k = (int)P.size();
                                    bool beaten = false;
                                    for (int sub = 1; sub < (1 << k) - ((s & 1) ? 0 : 1); ++sub) {
                                        uint8_t um = 0;
                                        for (int j = 0; j < k; ++j) if (sub & (1 << j)) um |= P[j];
                                        if (good_mask[um]) { beaten = true; break; }
                                    }
                                    if (!beaten) { all_P_beaten = false; break; }
                                }
                                if (all_P_beaten) win_any = true;
                            }
                        }
                        if (win_any) loc_closed++;
                    }
                }
                closed_gt2.fetch_add(loc_closed, memory_order_relaxed);
            });
        }
        for (auto& th : pool) th.join();
    }

    // Verify 0 uncertified mm<=2 orbits across all 30 V9_E15 reducers
    size_t v9_uncert_mm2_total = 0;
    for (const auto& r : v9_e15_list) {
        for (uint32_t mid : r.mm2_ids) {
            if (!cur_mode[0][mid]) v9_uncert_mm2_total++;
        }
    }

    if (sym_diff != 0ULL || cert_mm0 != 327020ULL || uncert_mm0 != 37524ULL ||
        cert_mm2 != 4827724ULL || uncert_mm2 != 535860ULL || closed_gt2.load() != 0ULL ||
        v9_uncert_mm2_total != 0ULL ||
        min_le_mm0 != 0x8080807f6d5eULL || min_le_mm0_id2 != 7 || min_le_mm0_idall != 7 ||
        min_le_mm2 != 0x8080807c6f5fULL || min_le_mm2_id2 != 0 || min_le_mm2_idall != 0 ||
        lex_mm0_key != 0xfbfbc8040404ULL || lex_mm0_id2 != 5499447 || lex_mm0_idall != 10979092 ||
        lex_mm2_key != 0xfbfac9040404ULL || lex_mm2_id2 != 5499432 || lex_mm2_idall != 10979075) {
        cerr << "[FAIL] Fixed-point set equality, breakdown, or witness verification failed!\n";
        return 1;
    }

    cout << "[6] Set equality & breakdown: |L_std ^ L_pln| = " << sym_diff
         << " | certified = " << (cert_mm0 + cert_mm2)
         << " (mm=0: " << cert_mm0 << " cert / " << uncert_mm0 << " open; mm=2: "
         << cert_mm2 << " cert / " << uncert_mm2 << " open; mm in {4,6} closed = " << closed_gt2.load() << ")" << endl;
    cout << "[7] Uncertified mm<=2 witnesses (little-endian pack_cols):\n"
         << "    min_packed_mm0 = " << hex_key(min_le_mm0) << " (mm2_id=" << min_le_mm0_id2 << ", full_id=" << min_le_mm0_idall << ")\n"
         << "    min_packed_mm2 = " << hex_key(min_le_mm2) << " (mm2_id=" << min_le_mm2_id2 << ", full_id=" << min_le_mm2_idall << ")\n"
         << "    lex_cols_mm0   = " << hex_key(lex_mm0_key) << " (mm2_id=" << lex_mm0_id2 << ", full_id=" << lex_mm0_idall << ")\n"
         << "    lex_cols_mm2   = " << hex_key(lex_mm2_key) << " (mm2_id=" << lex_mm2_id2 << ", full_id=" << lex_mm2_idall << ")" << endl;
    cout << "[8] All 30 V'=9, E'=15 reducers certified 100% on mm<=2 (total uncertified mm<=2 across 30 graphs = "
         << v9_uncert_mm2_total << "; V9_E15_k3_s28_2: 393912/393912 certified, 391122 trapped in mm in {4,6})." << endl;
    cout << "[PASS] Full T_565_int Kempe closure & reducer orbit verification completed in "
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s." << endl;
    return 0;
}
