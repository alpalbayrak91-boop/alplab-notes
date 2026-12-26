// verify_thm5_independent.cpp
// Independent second-implementation C++17 certificate verifier for Theorem 5:
//   Reads cert_thm5_d2.txt and independently verifies 100% of:
//     - G0(Red_d2_A) enumeration (425,093 canonical states, general 16-edge DFS without spoke-fixing)
//     - All 321,248 L0 states (direct 22-edge coloring of T_565_d2_3int)
//     - All 111,341 L1 witnesses (explicit partial-matching adversary check against G0(C))
//     - All 2,438 L2 witnesses (explicit partial-matching adversary check against G0(C) U L1)
// Compile: g++ -O3 -std=c++17 -o verify_thm5_independent verify_thm5_independent.cpp

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

using Key = array<uint16_t, 6>;
struct KeyHash {
    size_t operator()(const Key& k) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (int i = 0; i < 6; ++i) { h ^= k[i]; h *= 1099511628211ULL; }
        return (size_t)h;
    }
};

static const pair<int,int> C_E[22] = {
    {0,1},{1,2},{0,8},{0,9},{0,10},{0,3},{1,3},{1,6},{1,7},{1,8},
    {2,3},{2,4},{2,5},{2,6},{3,4},{4,5},{5,6},{6,7},{7,8},{8,9},{9,10},{10,3}
};
static const int BV[8] = {3,4,5,6,7,8,9,10};
static const pair<int,int> CP_E[16] = {
    {0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,7},{7,0},
    {8,0},{8,1},{8,2},{8,3},{8,4},{8,5},{0,5},{0,6}
};

static bool solve_22(uint8_t used[11], uint32_t rem) {
    if (!rem) return true;
    int be = -1, bc = 7; uint8_t bav = 0;
    for (uint32_t t = rem; t; t &= t - 1) {
        int e = __builtin_ctz(t);
        uint8_t av = (uint8_t)(0x3F & ~(used[C_E[e].first] | used[C_E[e].second]));
        int c = __builtin_popcount(av);
        if (c == 0) return false;
        if (c < bc) { bc = c; be = e; bav = av; if (c == 1) break; }
    }
    uint32_t nr = rem ^ (1U << be);
    int u = C_E[be].first, v = C_E[be].second;
    for (uint8_t av = bav; av; av &= av - 1) {
        uint8_t bit = (uint8_t)(av & -av);
        used[u] |= bit; used[v] |= bit;
        if (solve_22(used, nr)) return true;
        used[u] ^= bit; used[v] ^= bit;
    }
    return false;
}

static bool in_G0C(const Key& k, unordered_map<Key, uint8_t, KeyHash>& cache) {
    auto it = cache.find(k);
    if (it != cache.end()) return it->second != 0;
    uint8_t used[11] = {0};
    for (int i = 0; i < 8; ++i) {
        uint8_t m = 0; uint16_t b = (uint16_t)(1U << i);
        for (int c = 0; c < 6; ++c) if (k[c] & b) m |= (uint8_t)(1U << c);
        used[BV[i]] = m;
    }
    bool ok = solve_22(used, (1U << 22) - 1U);
    cache.emplace(k, ok ? 1 : 0);
    return ok;
}

static bool adv_crosses_all(uint32_t avail, const vector<uint32_t>& cuts) {
    if (cuts.empty()) return true;
    if (__builtin_popcount(avail) < 2) return false;
    int best = -1, best_prod = 1e9;
    for (size_t i = 0; i < cuts.size(); ++i) {
        int a = __builtin_popcount(cuts[i] & avail);
        int b = __builtin_popcount((~cuts[i]) & avail);
        if (a == 0 || b == 0) return false;
        if (a * b < best_prod) { best_prod = a * b; best = (int)i; if (best_prod == 1) break; }
    }
    uint32_t cin_m = cuts[best] & avail, cout_m = (~cuts[best]) & avail;
    for (uint32_t t1 = cin_m; t1; t1 &= t1 - 1) {
        uint32_t b1 = t1 & -t1;
        for (uint32_t t2 = cout_m; t2; t2 &= t2 - 1) {
            uint32_t em = b1 | (t2 & -t2);
            vector<uint32_t> nxt; nxt.reserve(cuts.size());
            for (uint32_t c : cuts) {
                uint32_t x = c & em;
                if (x == 0 || x == em) nxt.push_back(c);
            }
            if (adv_crosses_all(avail ^ em, nxt)) return true;
        }
    }
    return false;
}

template <typename Pred>
static bool check_witness(const Key& k, int a, int b, Pred&& is_good) {
    uint16_t sym = k[a] ^ k[b];
    int verts[8], m = 0;
    for (int i = 0; i < 8; ++i) if (sym & (1U << i)) verts[m++] = i;
    if (m < 2) return false;
    vector<uint32_t> cuts;
    for (uint32_t mask = 1; mask < (1U << (m - 1)); ++mask) {
        uint16_t flip = 0;
        for (int j = 0; j < m; ++j) if (mask & (1U << j)) flip |= (uint16_t)(1U << verts[j]);
        Key nk = k; nk[a] ^= flip; nk[b] ^= flip;
        sort(nk.begin(), nk.end());
        if (is_good(nk)) cuts.push_back(mask);
    }
    if (cuts.empty()) return false;
    return !adv_crosses_all((1U << m) - 1U, cuts);
}

int main() {
    auto t0 = chrono::steady_clock::now();
    unordered_set<Key, KeyHash> g0_cp;
    g0_cp.reserve(1 << 20);
    uint8_t used[9] = {0};
    auto dfs_cp = [&](auto& self, int idx, int max_c) -> void {
        if (idx == 16) {
            uint8_t av[8];
            for (int i = 0; i < 8; ++i) av[i] = (uint8_t)(0x3F ^ used[i]);
            Key base = {0,0,0,0,0,0};
            for (int i = 0; i < 8; ++i) {
                if (i == 3 || i == 7) continue;
                uint16_t bit = (uint16_t)(1U << i);
                for (int c = 0; c < 6; ++c) if (av[i] & (1U << c)) base[c] |= bit;
            }
            for (int d3 = 0; d3 < 6; ++d3) {
                if (!(av[3] & (1U << d3))) continue;
                uint8_t m3 = (uint8_t)(av[3] ^ (1U << d3));
                for (int d7 = 0; d7 < 6; ++d7) {
                    if (!(av[7] & (1U << d7))) continue;
                    uint8_t m7 = (uint8_t)(av[7] ^ (1U << d7));
                    Key k = base;
                    for (int c = 0; c < 6; ++c) {
                        if (m3 & (1U << c)) k[c] |= (1U << 3);
                        if (m7 & (1U << c)) k[c] |= (1U << 7);
                    }
                    sort(k.begin(), k.end());
                    g0_cp.insert(k);
                }
            }
            return;
        }
        int u = CP_E[idx].first, v = CP_E[idx].second;
        uint8_t um = used[u] | used[v];
        int lim = min(5, max_c + 1);
        for (int c = 0; c <= lim; ++c) {
            uint8_t bit = (uint8_t)(1U << c);
            if (um & bit) continue;
            used[u] |= bit; used[v] |= bit;
            self(self, idx + 1, max(max_c, c));
            used[u] ^= bit; used[v] ^= bit;
        }
    };
    dfs_cp(dfs_cp, 0, -1);
    if (g0_cp.size() != 425093) return 1;

    unordered_map<Key, pair<int,int>, KeyHash> l1_map;
    vector<pair<Key, pair<int,int>>> l2_list;
    unordered_set<Key, KeyHash> l2_set;
    ifstream fin("cert_thm5_d2.txt");
    string tag; int a, b; Key k;
    while (fin >> tag >> a >> b >> k[0] >> k[1] >> k[2] >> k[3] >> k[4] >> k[5]) {
        if (tag == "L1") l1_map.emplace(k, make_pair(a, b));
        else if (tag == "L2") { l2_list.push_back({k, {a, b}}); l2_set.insert(k); }
    }

    unordered_map<Key, uint8_t, KeyHash> g0c_cache;
    g0c_cache.reserve(1 << 20);
    size_t cnt_l0 = 0;
    for (const auto& st : g0_cp) {
        if (l1_map.count(st) || l2_set.count(st)) continue;
        if (!in_G0C(st, g0c_cache)) { cerr << "L0 FAIL!" << endl; return 1; }
        cnt_l0++;
    }
    for (const auto& kv : l1_map) {
        if (!check_witness(kv.first, kv.second.first, kv.second.second,
                           [&](const Key& nk) { return in_G0C(nk, g0c_cache); })) {
            cerr << "L1 FAIL!" << endl; return 1;
        }
    }
    for (const auto& kv : l2_list) {
        if (!check_witness(kv.first, kv.second.first, kv.second.second,
                           [&](const Key& nk) { return l1_map.count(nk) || in_G0C(nk, g0c_cache); })) {
            cerr << "L2 FAIL!" << endl; return 1;
        }
    }

    size_t l1_in_cp = 0, l2_in_cp = 0;
    for (const auto& st : g0_cp) {
        if (l1_map.count(st)) l1_in_cp++;
        else if (l2_set.count(st)) l2_in_cp++;
    }
    auto t4 = chrono::steady_clock::now();
    cout << "=== 100% INDEPENDENT C++17 VERIFICATION PASSED: "
         << (cnt_l0 + l1_in_cp + l2_in_cp) << "/" << g0_cp.size()
         << " (L0=" << cnt_l0 << ", L1=" << l1_in_cp << ", L2=" << l2_in_cp
         << ") in " << chrono::duration<double>(t4 - t0).count() << "s ===" << endl;
    return 0;
}
