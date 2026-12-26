// Complete, zero-external-dependency C++17 verifier for ALL cap-maximal
// internally-reduced simple disk-planar graphs with |V'| < 11 across ALL 65
// valid non-crossing boundary partitions (1 unmerged + 64 merged) and ALL
// deficits D(C') >= 0.
//
// Mathematical reduction (Theorem 1 unconditional |V'| < 11 coverage):
// 1. Any internal vertex w of degree <= 1 satisfies G_0(C' - w) = G_0(C')
//    (6 - (b_u + d_u - 1) >= 1 free color for a leaf edge).
// 2. Any purely internal connected component K (disjoint from boundary, |V(K)| <= 6)
//    has Delta(K) <= 5 => chi'(K) <= 6 by Vizing's Theorem, so G_0(C' \ K) = G_0(C').
// 3. Every internally-reduced simple disk-planar graph C'' on (P, V') within CAP
//    is a spanning subgraph of an internally-reduced cap-maximal simple disk-planar
//    graph C'_max on (P, V'), satisfying G_0(C'_max) subseteq G_0(C'').
// 4. Certifying an mm(B) in {4, 6} witness on every internally-reduced cap-maximal
//    C'_max across all 65 partitions and all V' in {k_P .. 10} proves
//    G_0(C'') not-subseteq L_3(C) unconditionally for EVERY simple disk-planar
//    configuration C'' with |V''| < 11.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <thread>
#include <tuple>
#include <vector>

using namespace std;

static const int B_PROF[8] = {2, 2, 3, 3, 2, 2, 3, 3};
static const int CAP8[8] = {4, 4, 3, 3, 4, 4, 3, 3};

static vector<uint8_t> SUBS[64][7];
static uint64_t LOW_ODD_MASK = 0;
static array<uint8_t, 64> S6_MAP[720];

void init_tables() {
    for (int av = 0; av < 64; ++av) {
        for (int sub = 0; sub < 64; ++sub) {
            if ((sub & ~av) == 0) {
                SUBS[av][__builtin_popcount((unsigned)sub)].push_back((uint8_t)sub);
            }
        }
    }
    for (int p = 0; p < 64; ++p) {
        if (__builtin_popcount((unsigned)p) <= 2) LOW_ODD_MASK |= (1ULL << p);
    }
    array<int, 6> perm = {0, 1, 2, 3, 4, 5};
    int pidx = 0;
    do {
        for (int mask = 0; mask < 64; ++mask) {
            uint8_t nm = 0;
            for (int c = 0; c < 6; ++c)
                if ((mask >> c) & 1) nm |= (uint8_t)(1U << perm[c]);
            S6_MAP[pidx][mask] = nm;
        }
        pidx++;
    } while (next_permutation(perm.begin(), perm.end()));
}

bool check_B_reach(int kP, const int* bneed, const uint8_t* used_bdry) {
    uint64_t reach = 1ULL;
    for (int u = 0; u < kP; ++u) {
        const auto& subs = SUBS[0x3F ^ used_bdry[u]][bneed[u]];
        if (subs.empty()) return false;
        uint64_t nxt = 0, r = reach;
        while (r) {
            int p = __builtin_ctzll(r);
            for (uint8_t sub : subs) nxt |= (1ULL << (p ^ sub));
            r &= r - 1;
        }
        reach = nxt;
        if (!reach) return false;
    }
    return (reach & LOW_ODD_MASK) != 0;
}

bool has_mm_ge_4_exact(int Vp, const vector<pair<int,int>>& eds, int kP, const int* bneed) {
    int m = (int)eds.size();
    vector<int> deg(Vp, 0);
    for (auto [u, v] : eds) { deg[u]++; deg[v]++; }
    vector<pair<int,int>> ord = eds;
    sort(ord.begin(), ord.end(), [&](auto a, auto b) {
        return deg[a.first] + deg[a.second] > deg[b.first] + deg[b.second];
    });
    uint8_t used[12] = {0};
    auto dfs = [&](auto& self, int eidx, int maxc) -> bool {
        if (eidx == m) return check_B_reach(kP, bneed, used);
        auto [u, v] = ord[eidx];
        uint8_t av = (uint8_t)(0x3F & ~(used[u] | used[v]));
        int lim = (maxc >= 4) ? 5 : (maxc + 1);
        for (int c = 0; c <= lim; ++c) {
            uint8_t bit = (uint8_t)(1U << c);
            if (!(av & bit)) continue;
            used[u] |= bit; used[v] |= bit;
            if (self(self, eidx + 1, c > maxc ? c : maxc)) return true;
            used[u] ^= bit; used[v] ^= bit;
        }
        return false;
    };
    return dfs(dfs, 0, -1);
}

// Zero-heap stack-allocated Tarjan biconnected-block + Demoucron-Malgrange-Pertuiset (1964) planarity (nv <= 24, ne < 64)
bool is_biconnected_planar_fast(int raw_ne, const uint8_t raw_u[64], const uint8_t raw_v[64]) {
    uint32_t vmask = 0;
    for (int i = 0; i < raw_ne; ++i) vmask |= (1U << raw_u[i]) | (1U << raw_v[i]);
    int nv = __builtin_popcount(vmask);
    if (nv <= 4) return true;
    if (raw_ne > 3 * nv - 6) return false;
    uint8_t vmap[24] = {0};
    int idx = 0;
    uint32_t tmp = vmask;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        vmap[v] = (uint8_t)idx++;
        tmp &= tmp - 1;
    }
    uint8_t eu[64], ev[64], deg[24] = {0}, adj_v[24][24], adj_e[24][24];
    for (int i = 0; i < raw_ne; ++i) {
        uint8_t u = vmap[raw_u[i]], v = vmap[raw_v[i]];
        eu[i] = u; ev[i] = v;
        adj_v[u][deg[u]] = v; adj_e[u][deg[u]] = (uint8_t)i; deg[u]++;
        adj_v[v][deg[v]] = u; adj_e[v][deg[v]] = (uint8_t)i; deg[v]++;
    }
    uint8_t state[24] = {0};
    int8_t parent[24], pedge[24];
    for (int i = 0; i < nv; ++i) { parent[i] = -1; pedge[i] = -1; }
    uint8_t cyc_v[24];
    int cyc_len = 0;
    uint64_t emb_e = 0;
    auto find_cyc = [&](auto& self, int u, int pe) -> bool {
        state[u] = 1;
        for (int k = 0; k < deg[u]; ++k) {
            int v = adj_v[u][k], ei = adj_e[u][k];
            if (ei == pe) continue;
            if (state[v] == 1) {
                cyc_v[cyc_len++] = (uint8_t)u;
                emb_e |= (1ULL << ei);
                int cur = u;
                while (cur != v) {
                    emb_e |= (1ULL << pedge[cur]);
                    cur = parent[cur];
                    cyc_v[cyc_len++] = (uint8_t)cur;
                }
                return true;
            }
            if (state[v] == 0) {
                parent[v] = (int8_t)u; pedge[v] = (int8_t)ei;
                if (self(self, v, ei)) return true;
            }
        }
        state[u] = 2;
        return false;
    };
    if (!find_cyc(find_cyc, 0, -1)) return true;
    uint32_t emb_v = 0;
    for (int i = 0; i < cyc_len; ++i) emb_v |= (1U << cyc_v[i]);
    uint8_t faces[48][24], flen[48];
    uint32_t face_masks[48];
    int nfaces = 2;
    flen[0] = flen[1] = (uint8_t)cyc_len;
    face_masks[0] = face_masks[1] = emb_v;
    for (int i = 0; i < cyc_len; ++i) {
        faces[0][i] = cyc_v[i];
        faces[1][i] = cyc_v[cyc_len - 1 - i];
    }
    while (__builtin_popcountll(emb_e) < raw_ne) {
        uint32_t f_ct[64], f_cv[64];
        int f_cei[64], nfrags = 0;
        for (int ei = 0; ei < raw_ne; ++ei) {
            if (emb_e & (1ULL << ei)) continue;
            uint32_t bu = 1U << eu[ei], bv = 1U << ev[ei];
            if ((emb_v & bu) && (emb_v & bv)) {
                f_ct[nfrags] = bu | bv; f_cv[nfrags] = 0; f_cei[nfrags] = ei; nfrags++;
            }
        }
        uint32_t rem_u = ((1U << nv) - 1U) & ~emb_v;
        while (rem_u) {
            int w = __builtin_ctz(rem_u);
            uint32_t cv = (1U << w), ct = 0;
            rem_u ^= cv;
            int q[24], qh = 0, qt = 0;
            q[qt++] = w;
            while (qh < qt) {
                int cur = q[qh++];
                for (int k = 0; k < deg[cur]; ++k) {
                    int nb = adj_v[cur][k], ei = adj_e[cur][k];
                    if (emb_e & (1ULL << ei)) continue;
                    uint32_t bnb = 1U << nb;
                    if (emb_v & bnb) ct |= bnb;
                    else if (rem_u & bnb) { rem_u ^= bnb; cv |= bnb; q[qt++] = nb; }
                }
            }
            f_ct[nfrags] = ct; f_cv[nfrags] = cv; f_cei[nfrags] = -1; nfrags++;
        }
        int best_idx = -1, best_cnt = 1000000, chosen_fi = -1;
        for (int i = 0; i < nfrags; ++i) {
            uint32_t ct = f_ct[i];
            int cnt = 0, first_f = -1;
            for (int fi = 0; fi < nfaces; ++fi) {
                if ((ct & ~face_masks[fi]) == 0) {
                    if (first_f == -1) first_f = fi;
                    cnt++;
                }
            }
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt; best_idx = i; chosen_fi = first_f;
                if (cnt == 1) break;
            }
        }
        uint32_t bct = f_ct[best_idx], bcv = f_cv[best_idx];
        int u = __builtin_ctz(bct);
        int v = __builtin_ctz(bct & ~(1U << u));
        uint8_t path_v[24];
        int plen = 0;
        if (bcv == 0) {
            emb_e |= (1ULL << f_cei[best_idx]);
            path_v[0] = (uint8_t)u; path_v[1] = (uint8_t)v; plen = 2;
        } else {
            int8_t prev_v[24], prev_e[24];
            for (int i = 0; i < nv; ++i) { prev_v[i] = -2; prev_e[i] = -1; }
            prev_v[u] = -1;
            int q[24], qh = 0, qt = 0;
            for (int k = 0; k < deg[u]; ++k) {
                int nb = adj_v[u][k], ei = adj_e[u][k];
                if (!(emb_e & (1ULL << ei)) && (bcv & (1U << nb)) && prev_v[nb] == -2) {
                    prev_v[nb] = (int8_t)u; prev_e[nb] = (int8_t)ei; q[qt++] = nb;
                }
            }
            int end_e = -1, last_int = -1;
            bool found = false;
            while (qh < qt && !found) {
                int cur = q[qh++];
                for (int k = 0; k < deg[cur]; ++k) {
                    int nb = adj_v[cur][k], ei = adj_e[cur][k];
                    if (emb_e & (1ULL << ei)) continue;
                    if (nb == v) { end_e = ei; last_int = cur; found = true; break; }
                    if ((bcv & (1U << nb)) && prev_v[nb] == -2) {
                        prev_v[nb] = (int8_t)cur; prev_e[nb] = (int8_t)ei; q[qt++] = nb;
                    }
                }
            }
            emb_e |= (1ULL << end_e);
            uint8_t rev_p[24]; int rlen = 0;
            rev_p[rlen++] = (uint8_t)v;
            int cur = last_int;
            while (cur != u) {
                rev_p[rlen++] = (uint8_t)cur;
                emb_e |= (1ULL << prev_e[cur]);
                cur = prev_v[cur];
            }
            rev_p[rlen++] = (uint8_t)u;
            plen = rlen;
            for (int i = 0; i < rlen; ++i) {
                path_v[i] = rev_p[rlen - 1 - i];
                emb_v |= (1U << path_v[i]);
            }
        }
        uint8_t old_f[24];
        int old_len = flen[chosen_fi];
        int iu = -1, iv = -1;
        for (int i = 0; i < old_len; ++i) {
            old_f[i] = faces[chosen_fi][i];
            if (old_f[i] == u) iu = i;
            if (old_f[i] == v) iv = i;
        }
        int l1 = 0, l2 = 0;
        uint8_t nf1[24], nf2[24];
        if (iu < iv) {
            for (int i = iu; i <= iv; ++i) nf1[l1++] = old_f[i];
            for (int i = iv; i < old_len; ++i) nf2[l2++] = old_f[i];
            for (int i = 0; i <= iu; ++i) nf2[l2++] = old_f[i];
        } else {
            for (int i = iu; i < old_len; ++i) nf1[l1++] = old_f[i];
            for (int i = 0; i <= iv; ++i) nf1[l1++] = old_f[i];
            for (int i = iv; i <= iu; ++i) nf2[l2++] = old_f[i];
        }
        for (int k = plen - 2; k >= 1; --k) nf1[l1++] = path_v[k];
        for (int k = 1; k + 1 < plen; ++k) nf2[l2++] = path_v[k];
        uint32_t m1 = 0, m2 = 0;
        for (int i = 0; i < l1; ++i) { faces[chosen_fi][i] = nf1[i]; m1 |= (1U << nf1[i]); }
        flen[chosen_fi] = (uint8_t)l1; face_masks[chosen_fi] = m1;
        for (int i = 0; i < l2; ++i) { faces[nfaces][i] = nf2[i]; m2 |= (1U << nf2[i]); }
        flen[nfaces] = (uint8_t)l2; face_masks[nfaces] = m2; nfaces++;
    }
    return true;
}

bool is_disk_planar_fast(int L, int md, const vector<pair<int,int>>& eds) {
    int N = L + md, tot = 2 * L + md + 1;
    uint32_t adjm[24] = {0};
    uint8_t ueu[64], uev[64], deg[24] = {0}, adj_v[24][24], adj_e[24][24];
    int ne = 0;
    auto add_e = [&](int a, int b) {
        if (a == b) return;
        if (a > b) swap(a, b);
        if (adjm[a] & (1U << b)) return;
        adjm[a] |= (1U << b);
        ueu[ne] = (uint8_t)a; uev[ne] = (uint8_t)b;
        adj_v[a][deg[a]] = (uint8_t)b; adj_e[a][deg[a]] = (uint8_t)ne; deg[a]++;
        adj_v[b][deg[b]] = (uint8_t)a; adj_e[b][deg[b]] = (uint8_t)ne; deg[b]++;
        ne++;
    };
    for (int r = 0; r < L; ++r) {
        int a = N + r, b = N + (r + 1) % L;
        add_e(a, b); add_e(a, N + L); add_e(r, a);
    }
    for (auto [u, v] : eds) add_e(u, v);
    int8_t disc[24], low[24];
    for (int i = 0; i < tot; ++i) { disc[i] = -1; low[i] = -1; }
    int timer = 0;
    uint8_t estack[64]; int esz = 0;
    bool ok_all = true;
    auto dfs = [&](auto& self, int u, int pe) -> void {
        if (!ok_all) return;
        disc[u] = low[u] = (int8_t)(timer++);
        for (int k = 0; k < deg[u]; ++k) {
            int v = adj_v[u][k], ei = adj_e[u][k];
            if (ei == pe) continue;
            if (disc[v] == -1) {
                estack[esz++] = (uint8_t)ei;
                self(self, v, ei);
                if (!ok_all) return;
                if (low[v] < low[u]) low[u] = low[v];
                if (low[v] >= disc[u]) {
                    uint8_t bu[64], bv[64]; int bne = 0;
                    while (true) {
                        int e = estack[--esz];
                        bu[bne] = ueu[e]; bv[bne] = uev[e]; bne++;
                        if (e == ei) break;
                    }
                    if (!is_biconnected_planar_fast(bne, bu, bv)) { ok_all = false; return; }
                }
            } else if (disc[v] < disc[u]) {
                estack[esz++] = (uint8_t)ei;
                if (disc[v] < low[u]) low[u] = disc[v];
            }
        }
    };
    for (int s = 0; s < tot && ok_all; ++s)
        if (disc[s] == -1 && deg[s] > 0) dfs(dfs, s, -1);
    return ok_all;
}

struct SubGraph {
    vector<int> bdeg;
    vector<pair<int,int>> leds;
    vector<uint8_t> raw_bm;
    vector<uint8_t> canon_bm;
    bool has_col;
};

vector<uint8_t> canonize_s6(int L, const vector<uint8_t>& raw_bm) {
    if (raw_bm.empty() || L == 8) return raw_bm;
    uint64_t best_k = ~0ULL;
    for (int pidx = 0; pidx < 720; ++pidx) {
        uint64_t k = 0;
        for (int j = 0; j < L; ++j) k = (k << 8) | S6_MAP[pidx][raw_bm[j]];
        if (k < best_k) best_k = k;
    }
    vector<uint8_t> best(L);
    for (int j = L - 1; j >= 0; --j) { best[j] = (uint8_t)(best_k & 0xFFU); best_k >>= 8; }
    return best;
}

vector<uint8_t> find_one_raw_bmask(int L, int md, const vector<pair<int,int>>& eds, bool& ok) {
    int N = L + md, m = (int)eds.size();
    vector<int> deg(N, 0);
    for (auto [u, v] : eds) { deg[u]++; deg[v]++; }
    vector<pair<int,int>> ord = eds;
    sort(ord.begin(), ord.end(), [&](auto a, auto b) {
        return deg[a.first] + deg[a.second] > deg[b.first] + deg[b.second];
    });
    uint8_t used[16] = {0};
    vector<uint8_t> res;
    auto dfs = [&](auto& self, int eidx, int maxc) -> bool {
        if (eidx == m) {
            res.assign(used, used + L);
            return true;
        }
        auto [u, v] = ord[eidx];
        uint8_t av = (uint8_t)(0x3F & ~(used[u] | used[v]));
        int lim = (maxc >= 4) ? 5 : (maxc + 1);
        for (int c = 0; c <= lim; ++c) {
            uint8_t bit = (uint8_t)(1U << c);
            if (!(av & bit)) continue;
            used[u] |= bit; used[v] |= bit;
            if (self(self, eidx + 1, c > maxc ? c : maxc)) return true;
            used[u] ^= bit; used[v] ^= bit;
        }
        return false;
    };
    ok = dfs(dfs, 0, -1);
    return res;
}

vector<SubGraph> compute_subdisk_capmax(int L, int md, const vector<int>& eff_cap, bool force_dmp = false) {
    vector<SubGraph> out;
    int N = L + md, MMAX = 1 << L;
    vector<int> lcap(N, 6);
    for (int i = 0; i < L; ++i) lcap[i] = eff_cap[i];

    vector<vector<bool>> compat(MMAX, vector<bool>(MMAX, true));
    for (int m1 = 0; m1 < MMAX; ++m1) {
        for (int m2 = 0; m2 < MMAX; ++m2) {
            bool ok = (__builtin_popcount((unsigned)(m1 & m2)) < 3);
            for (int i = 0; i < L && ok; ++i)
                for (int j = i + 1; j < L && ok; ++j)
                    for (int k = j + 1; k < L && ok; ++k)
                        for (int l = k + 1; l < L && ok; ++l) {
                            if (((m1>>i)&1) && ((m2>>j)&1) && ((m1>>k)&1) && ((m2>>l)&1)) ok = false;
                            if (((m2>>i)&1) && ((m1>>j)&1) && ((m2>>k)&1) && ((m1>>l)&1)) ok = false;
                        }
            compat[m1][m2] = ok;
        }
    }

    vector<pair<int,int>> bpairs;
    for (int u = 0; u < L; ++u) for (int v = u + 1; v < L; ++v) bpairs.push_back({u, v});
    int nb = (int)bpairs.size();
    vector<uint32_t> cross_m(nb, 0), arc1(nb, 0), arc2(nb, 0);
    uint32_t fullL = (1U << L) - 1U;
    for (int i = 0; i < nb; ++i) {
        auto [a, b] = bpairs[i];
        uint32_t a1 = ((1U << b) - 1U) ^ ((1U << (a + 1)) - 1U);
        uint32_t a2 = fullL ^ (1U << a) ^ (1U << b) ^ a1;
        arc1[i] = a1; arc2[i] = a2;
        for (int j = 0; j < nb; ++j) {
            auto [c, d] = bpairs[j];
            if ((a < c && c < b && b < d) || (c < a && a < d && d < b)) cross_m[i] |= (1U << j);
        }
    }
    vector<int> perim_idx;
    if (L == 2) perim_idx.push_back(0);
    else {
        for (int r = 0; r < L; ++r) {
            int a = min(r, (r + 1) % L), b = max(r, (r + 1) % L);
            perim_idx.push_back((int)(find(bpairs.begin(), bpairs.end(), make_pair(a, b)) - bpairs.begin()));
        }
    }

    struct BSet { uint32_t emask; vector<int> deg; vector<int> cids; };
    vector<BSet> bsets;
    vector<int> cur_bdeg(L, 0);
    auto bt_b = [&](auto& self, int idx, uint32_t um) -> void {
        if (idx == nb) {
            for (int pi : perim_idx) {
                if (!(um & (1U << pi))) {
                    auto [a, b] = bpairs[pi];
                    if (cur_bdeg[a] + md < lcap[a] && cur_bdeg[b] + md < lcap[b]) return;
                }
            }
            vector<int> cids;
            for (int i = 0; i < nb; ++i) if ((um & (1U << i)) && arc1[i] && arc2[i]) cids.push_back(i);
            bsets.push_back({um, cur_bdeg, move(cids)});
            return;
        }
        auto [u, v] = bpairs[idx];
        if (!(um & cross_m[idx]) && cur_bdeg[u] < lcap[u] && cur_bdeg[v] < lcap[v]) {
            cur_bdeg[u]++; cur_bdeg[v]++;
            self(self, idx + 1, um | (1U << idx));
            cur_bdeg[u]--; cur_bdeg[v]--;
        }
        self(self, idx + 1, um);
    };
    bt_b(bt_b, 0, 0);

    vector<pair<vector<int>, vector<pair<int,int>>>> raw;
    if (md == 0) {
        for (const auto& bs : bsets) {
            bool maximal = true;
            for (int i = 0; i < nb; ++i) {
                if ((bs.emask & (1U << i)) || (bs.emask & cross_m[i])) continue;
                auto [a, b] = bpairs[i];
                if (bs.deg[a] < lcap[a] && bs.deg[b] < lcap[b]) { maximal = false; break; }
            }
            if (maximal) {
                vector<pair<int,int>> leds;
                for (int i = 0; i < nb; ++i) if (bs.emask & (1U << i)) leds.push_back(bpairs[i]);
                raw.push_back({bs.deg, move(leds)});
            }
        }
    } else if (md == 1 && !force_dmp) {
        for (const auto& bs : bsets) {
            uint32_t unsat = 0;
            for (int u = 0; u < L; ++u) if (bs.deg[u] < lcap[u]) unsat |= (1U << u);
            vector<pair<int,int>> beds;
            for (int i = 0; i < nb; ++i) if (bs.emask & (1U << i)) beds.push_back(bpairs[i]);
            for (int m1 = 1; m1 < MMAX; ++m1) {
                if (m1 & ~unsat) continue;
                int d0 = __builtin_popcount((unsigned)m1);
                if (d0 < 2 || d0 > 6) continue;
                bool ok = true;
                for (int cid : bs.cids) if ((m1 & arc1[cid]) && (m1 & arc2[cid])) { ok = false; break; }
                if (!ok) continue;
                bool maximal = true;
                if (d0 < 6) {
                    for (int u = 0; u < L; ++u) {
                        if (!((m1 >> u) & 1) && bs.deg[u] < lcap[u]) {
                            int nm1 = m1 | (1 << u);
                            bool sp = true;
                            for (int cid : bs.cids) if ((nm1 & arc1[cid]) && (nm1 & arc2[cid])) { sp = false; break; }
                            if (sp) { maximal = false; break; }
                        }
                    }
                }
                if (maximal) {
                    for (int i = 0; i < nb; ++i) {
                        if ((bs.emask & (1U << i)) || (bs.emask & cross_m[i])) continue;
                        auto [a, b] = bpairs[i];
                        if (bs.deg[a] + ((m1 >> a) & 1) < lcap[a] && bs.deg[b] + ((m1 >> b) & 1) < lcap[b]) {
                            if (!((m1 & arc1[i]) && (m1 & arc2[i]))) { maximal = false; break; }
                        }
                    }
                }
                if (maximal) {
                    vector<int> ndeg(L);
                    vector<pair<int,int>> leds = beds;
                    for (int u = 0; u < L; ++u) {
                        ndeg[u] = bs.deg[u] + ((m1 >> u) & 1);
                        if ((m1 >> u) & 1) leds.push_back({u, L});
                    }
                    raw.push_back({move(ndeg), move(leds)});
                }
            }
        }
    } else if (md == 2 && !force_dmp) {
        for (const auto& bs : bsets) {
            uint32_t unsat = 0;
            for (int u = 0; u < L; ++u) if (bs.deg[u] < lcap[u]) unsat |= (1U << u);
            vector<pair<int,int>> beds;
            for (int i = 0; i < nb; ++i) if (bs.emask & (1U << i)) beds.push_back(bpairs[i]);
            vector<int> vms;
            for (int m = 1; m < MMAX; ++m) {
                if ((m & ~unsat) || __builtin_popcount((unsigned)m) > 6) continue;
                bool ok = true;
                for (int cid : bs.cids) if ((m & arc1[cid]) && (m & arc2[cid])) { ok = false; break; }
                if (ok) vms.push_back(m);
            }
            for (size_t i1 = 0; i1 < vms.size(); ++i1) {
                int m1 = vms[i1], p1 = __builtin_popcount((unsigned)m1);
                for (size_t i2 = 0; i2 <= i1; ++i2) {
                    int m2 = vms[i2], p2 = __builtin_popcount((unsigned)m2), both = m1 & m2;
                    bool cok = true;
                    for (int u = 0; u < L; ++u) if (((both >> u) & 1) && bs.deg[u] + 2 > lcap[u]) { cok = false; break; }
                    if (!cok) continue;
                    bool sep = false;
                    for (int cid : bs.cids)
                        if (((m1 & arc1[cid]) && (m2 & arc2[cid])) || ((m1 & arc2[cid]) && (m2 & arc1[cid]))) { sep = true; break; }
                    for (int e12 = 0; e12 <= 1; ++e12) {
                        int d0 = p1 + e12, d1 = p2 + e12;
                        if (d0 < 2 || d0 > 6 || d1 < 2 || d1 > 6 || make_pair(m1, d0) < make_pair(m2, d1)) continue;
                        if (sep ? (e12 != 0) : !compat[m1][m2]) continue;
                        bool maximal = true;
                        if (!e12 && d0 < 6 && d1 < 6 && !sep && compat[m1][m2]) maximal = false;
                        if (maximal && d0 < 6) {
                            for (int u = 0; u < L; ++u) {
                                if (!((m1 >> u) & 1) && bs.deg[u] + ((m2 >> u) & 1) < lcap[u]) {
                                    int nm1 = m1 | (1 << u);
                                    bool ok1 = true;
                                    for (int cid : bs.cids) if ((nm1 & arc1[cid]) && (nm1 & arc2[cid])) { ok1 = false; break; }
                                    if (!ok1) continue;
                                    bool nsep = sep;
                                    for (int cid : bs.cids) if (!nsep && (((nm1 & arc1[cid]) && (m2 & arc2[cid])) || ((nm1 & arc2[cid]) && (m2 & arc1[cid])))) nsep = true;
                                    if (nsep ? (!e12) : compat[nm1][m2]) { maximal = false; break; }
                                }
                            }
                        }
                        if (maximal && d1 < 6) {
                            for (int u = 0; u < L; ++u) {
                                if (!((m2 >> u) & 1) && bs.deg[u] + ((m1 >> u) & 1) < lcap[u]) {
                                    int nm2 = m2 | (1 << u);
                                    bool ok2 = true;
                                    for (int cid : bs.cids) if ((nm2 & arc1[cid]) && (nm2 & arc2[cid])) { ok2 = false; break; }
                                    if (!ok2) continue;
                                    bool nsep = sep;
                                    for (int cid : bs.cids) if (!nsep && (((m1 & arc1[cid]) && (nm2 & arc2[cid])) || ((m1 & arc2[cid]) && (nm2 & arc1[cid])))) nsep = true;
                                    if (nsep ? (!e12) : compat[m1][nm2]) { maximal = false; break; }
                                }
                            }
                        }
                        if (maximal) {
                            for (int i = 0; i < nb; ++i) {
                                if ((bs.emask & (1U << i)) || (bs.emask & cross_m[i])) continue;
                                auto [a, b] = bpairs[i];
                                if (bs.deg[a] + ((m1 >> a) & 1) + ((m2 >> a) & 1) >= lcap[a]) continue;
                                if (bs.deg[b] + ((m1 >> b) & 1) + ((m2 >> b) & 1) >= lcap[b]) continue;
                                if (((m1 & arc1[i]) && (m1 & arc2[i])) || ((m2 & arc1[i]) && (m2 & arc2[i]))) continue;
                                bool nsep = sep || (((m1 & arc1[i]) && (m2 & arc2[i])) || ((m1 & arc2[i]) && (m2 & arc1[i])));
                                if (nsep ? (!e12) : compat[m1][m2]) { maximal = false; break; }
                            }
                        }
                        if (maximal) {
                            vector<int> ndeg(L);
                            vector<pair<int,int>> leds = beds;
                            for (int u = 0; u < L; ++u) {
                                ndeg[u] = bs.deg[u] + ((m1 >> u) & 1) + ((m2 >> u) & 1);
                                if ((m1 >> u) & 1) leds.push_back({u, L});
                                if ((m2 >> u) & 1) leds.push_back({u, L + 1});
                            }
                            if (e12) leds.push_back({L, L + 1});
                            raw.push_back({move(ndeg), move(leds)});
                        }
                    }
                }
            }
        }
    } else {
        int disk_ub = (N <= 2) ? 1 : (3 * N - 3 - max(3, L));
        for (const auto& bs : bsets) {
            int be = __builtin_popcount(bs.emask);
            uint32_t unsat = 0;
            for (int u = 0; u < L; ++u) if (bs.deg[u] < lcap[u]) unsat |= (1U << u);
            vector<uint32_t> vmasks;
            for (int m = MMAX - 1; m >= 0; --m) {
                if ((m & ~unsat) || __builtin_popcount((unsigned)m) > 6) continue;
                bool ok = true;
                for (int cid : bs.cids) if ((m & arc1[cid]) && (m & arc2[cid])) { ok = false; break; }
                if (ok) vmasks.push_back((uint32_t)m);
            }
            vector<pair<int,int>> bed_list;
            for (int i = 0; i < nb; ++i) if (bs.emask & (1U << i)) bed_list.push_back(bpairs[i]);
            uint32_t chosen_m[6] = {0};
            vector<int> deg = bs.deg; deg.resize(N, 0);

            auto enum_ie = [&]() {
                uint32_t union_all_m = 0;
                for (int a = 0; a < md; ++a) union_all_m |= chosen_m[a];
                if (union_all_m == 0) return;
                for (int i = 0; i < nb; ++i) {
                    if ((bs.emask & (1U << i)) || (bs.emask & cross_m[i])) continue;
                    auto [u, v] = bpairs[i];
                    if (deg[u] < lcap[u] && deg[v] < lcap[v]) {
                        if (!((union_all_m & arc1[i]) && (union_all_m & arc2[i]))) return;
                    }
                }
                for (int a = 0; a < md; ++a) {
                    uint32_t ma = chosen_m[a];
                    if (ma == 0 || __builtin_popcount(ma) + (md - 1) >= 6) continue;
                    uint32_t oa = 0;
                    int pin_cnt = 0;
                    int pin_v = (__builtin_popcount(ma) == 1) ? __builtin_ctz(ma) : -1;
                    for (int b = 0; b < md; ++b) if (b != a) {
                        oa |= chosen_m[b];
                        if (pin_v >= 0 && ((chosen_m[b] >> pin_v) & 1)) pin_cnt++;
                    }
                    if (pin_cnt >= 2) continue;
                    for (int u = 0; u < L; ++u) {
                        if (deg[u] >= lcap[u] || ((ma >> u) & 1)) continue;
                        uint32_t bu = 1U << u;
                        bool can_sep = false;
                        for (int cid : bs.cids) {
                            if (((bu & arc1[cid]) && !(ma & arc1[cid])) || ((bu & arc2[cid]) && !(ma & arc2[cid]))) { can_sep = true; break; }
                        }
                        for (int pid = 0; pid < nb && !can_sep; ++pid) {
                            auto [px, py] = bpairs[pid];
                            if (!((oa >> px) & 1) || !((oa >> py) & 1)) continue;
                            if (((bu & arc1[pid]) && !(ma & arc1[pid])) || ((bu & arc2[pid]) && !(ma & arc2[pid]))) { can_sep = true; break; }
                        }
                        if (!can_sep) return;
                    }
                }
                vector<pair<int,int>> ipak;
                int rem_i[6] = {0};
                for (int a = 0; a < md; ++a) {
                    for (int b = a + 1; b < md; ++b) {
                        bool sep = false;
                        for (int cid : bs.cids)
                            if (((chosen_m[a] & arc1[cid]) && (chosen_m[b] & arc2[cid])) || ((chosen_m[a] & arc2[cid]) && (chosen_m[b] & arc1[cid]))) { sep = true; break; }
                        if (!sep) { ipak.push_back({a, b}); rem_i[a]++; rem_i[b]++; }
                    }
                }
                for (int a = 0; a < md; ++a) if (deg[L + a] + rem_i[a] < 2) return;
                int nip = (int)ipak.size();
                vector<pair<int,int>> ieds;
                uint8_t iadj[6] = {0};
                auto bt_ie = [&](auto& iself, int idx, int ce) -> void {
                    if (ce > disk_ub) return;
                    if (idx == nip) {
                        for (int a = 0; a < md; ++a) if (deg[L + a] < 2) return;
                        for (int a = 0; a + 1 < md; ++a)
                            if (make_pair(chosen_m[a], deg[L + a]) < make_pair(chosen_m[a + 1], deg[L + a + 1])) return;
                        uint8_t vis = 0;
                        uint32_t comp_bm[6]; int ncomp = 0;
                        for (int a = 0; a < md; ++a) {
                            if (vis & (1U << a)) continue;
                            uint32_t cm = 0; uint8_t q = (uint8_t)(1U << a); vis |= q;
                            while (q) {
                                int cur = __builtin_ctz((unsigned)q); q &= (uint8_t)(q - 1);
                                cm |= chosen_m[cur];
                                uint8_t nb_m = (uint8_t)(iadj[cur] & ~vis); vis |= nb_m; q |= nb_m;
                            }
                            if (cm == 0) return;
                            comp_bm[ncomp++] = cm;
                        }
                        for (int i = 0; i < nb; ++i) {
                            if ((bs.emask & (1U << i)) || (bs.emask & cross_m[i])) continue;
                            auto [u, v] = bpairs[i];
                            if (deg[u] < lcap[u] && deg[v] < lcap[v]) {
                                bool blk = false;
                                for (int c = 0; c < ncomp; ++c) if ((comp_bm[c] & arc1[i]) && (comp_bm[c] & arc2[i])) { blk = true; break; }
                                if (!blk) return;
                            }
                        }
                        vector<pair<int,int>> leds = bed_list;
                        for (int a = 0; a < md; ++a)
                            for (int u = 0; u < L; ++u) if ((chosen_m[a] >> u) & 1) leds.push_back({u, L + a});
                        for (auto [a, b] : ieds) leds.push_back({L + a, L + b});
                        if (!is_disk_planar_fast(L, md, leds)) return;
                        uint16_t emat[16] = {0};
                        for (auto [x, y] : leds) { emat[x] |= (1U << y); emat[y] |= (1U << x); }
                        for (int x = 0; x < N; ++x) {
                            if (deg[x] >= lcap[x]) continue;
                            for (int y = x + 1; y < N; ++y) {
                                if (deg[y] >= lcap[y] || (emat[x] & (1U << y))) continue;
                                if (x >= L && y >= L) {
                                    int a = x - L, b = y - L; bool sep = false;
                                    for (int cid : bs.cids) if (((chosen_m[a] & arc1[cid]) && (chosen_m[b] & arc2[cid])) || ((chosen_m[a] & arc2[cid]) && (chosen_m[b] & arc1[cid]))) { sep = true; break; }
                                    if (sep) continue;
                                } else if (x < L && y >= L) {
                                    uint32_t nm = chosen_m[y - L] | (1U << x); bool sep = false;
                                    for (int cid : bs.cids) if ((nm & arc1[cid]) && (nm & arc2[cid])) { sep = true; break; }
                                    if (sep) continue;
                                }
                                leds.push_back({x, y});
                                bool can_add = is_disk_planar_fast(L, md, leds);
                                leds.pop_back();
                                if (can_add) return;
                            }
                        }
                        raw.push_back({vector<int>(deg.begin(), deg.begin() + L), move(leds)});
                        return;
                    }
                    auto [a, b] = ipak[idx];
                    rem_i[a]--; rem_i[b]--;
                    if (deg[L + a] < 6 && deg[L + b] < 6) {
                        deg[L + a]++; deg[L + b]++; iadj[a] |= (uint8_t)(1U << b); iadj[b] |= (uint8_t)(1U << a);
                        ieds.push_back({a, b});
                        if (deg[L + a] + rem_i[a] >= 2 && deg[L + b] + rem_i[b] >= 2) iself(iself, idx + 1, ce + 1);
                        ieds.pop_back();
                        iadj[a] ^= (uint8_t)(1U << b); iadj[b] ^= (uint8_t)(1U << a); deg[L + a]--; deg[L + b]--;
                    }
                    if (deg[L + a] + rem_i[a] >= 2 && deg[L + b] + rem_i[b] >= 2) iself(iself, idx + 1, ce);
                    rem_i[a]++; rem_i[b]++;
                };
                int sp_sum = 0; for (int a = 0; a < md; ++a) sp_sum += deg[L + a];
                bt_ie(bt_ie, 0, be + sp_sum);
            };
            auto bt_m = [&](auto& mself, int w, int sidx) -> void {
                if (w == md) { enum_ie(); return; }
                for (int mi = sidx; mi < (int)vmasks.size(); ++mi) {
                    uint32_t m = vmasks[mi];
                    bool ok = true;
                    for (int u = 0; u < L; ++u) if (((m >> u) & 1) && deg[u] + 1 > lcap[u]) { ok = false; break; }
                    for (int p = 0; p < w && ok; ++p) {
                        bool sep = false;
                        for (int cid : bs.cids) if (((m & arc1[cid]) && (chosen_m[p] & arc2[cid])) || ((m & arc2[cid]) && (chosen_m[p] & arc1[cid]))) { sep = true; break; }
                        if (!sep && !compat[m][chosen_m[p]]) ok = false;
                    }
                    if (!ok) continue;
                    chosen_m[w] = m; deg[L + w] = __builtin_popcount(m);
                    for (int u = 0; u < L; ++u) if ((m >> u) & 1) deg[u]++;
                    int rem_w = md - (w + 1);
                    bool perim_ok = true;
                    for (int pi : perim_idx) {
                        if (!(bs.emask & (1U << pi))) {
                            auto [pa, pb] = bpairs[pi];
                            if (deg[pa] + rem_w < lcap[pa] && deg[pb] + rem_w < lcap[pb]) { perim_ok = false; break; }
                        }
                    }
                    if (perim_ok) mself(mself, w + 1, mi);
                    for (int u = 0; u < L; ++u) if ((m >> u) & 1) deg[u]--;
                    deg[L + w] = 0;
                }
            };
            bt_m(bt_m, 0, 0);
        }
    }
    out.reserve(raw.size());
    for (auto& [bd, le] : raw) {
        bool hc = false;
        auto rbm = find_one_raw_bmask(L, md, le, hc);
        auto cbm = canonize_s6(L, rbm);
        out.push_back({move(bd), move(le), move(rbm), move(cbm), hc});
    }
    return out;
}

using CacheKey = tuple<int, int, vector<int>>;

pair<vector<int>, array<int, 8>> dihedral_canon(int L, const vector<int>& ec) {
    if (L == 8) {
        array<int, 8> id = {0,1,2,3,4,5,6,7};
        return {ec, id};
    }
    vector<int> best_ec;
    array<int, 8> best_tau = {};
    bool first = true;
    for (int rev = 0; rev <= 1; ++rev) {
        for (int s = 0; s < L; ++s) {
            vector<int> cand(L);
            array<int, 8> tau = {};
            for (int j = 0; j < L; ++j) {
                int tj = (rev == 0) ? ((s + j) % L) : ((s - j + L) % L);
                tau[j] = tj;
                cand[j] = ec[tj];
            }
            if (first || cand < best_ec) {
                best_ec = move(cand);
                best_tau = tau;
                first = false;
            }
        }
    }
    return {best_ec, best_tau};
}

vector<SubGraph> map_subgraphs_dihedral(int L, const vector<SubGraph>& src, const array<int, 8>& tau) {
    if (L == 8) return src;
    bool is_id = true;
    for (int j = 0; j < L; ++j) if (tau[j] != j) { is_id = false; break; }
    if (is_id) return src;
    vector<SubGraph> dst;
    dst.reserve(src.size());
    for (const auto& sg : src) {
        vector<int> nbd(L);
        for (int j = 0; j < L; ++j) nbd[tau[j]] = sg.bdeg[j];
        vector<pair<int,int>> nle;
        nle.reserve(sg.leds.size());
        for (auto [x, y] : sg.leds) {
            int nx = (x < L) ? tau[x] : x;
            int ny = (y < L) ? tau[y] : y;
            nle.push_back({min(nx, ny), max(nx, ny)});
        }
        vector<uint8_t> nrbm, ncbm;
        if (sg.has_col && !sg.raw_bm.empty()) {
            nrbm.resize(L);
            for (int j = 0; j < L; ++j) nrbm[tau[j]] = sg.raw_bm[j];
            ncbm = canonize_s6(L, nrbm);
        }
        dst.push_back({move(nbd), move(nle), move(nrbm), move(ncbm), sg.has_col});
    }
    return dst;
}

int main(int argc, char** argv) {
    bool force_dmp = (argc > 1 && string(argv[1]) == "--force-dmp");
    auto t0 = chrono::steady_clock::now();
    init_tables();

    // Self-check dihedral isomorphism on a non-symmetric (4, 3) key
    {
        vector<int> ec_test = {4, 1, 3, 3};
        auto [cec, tau] = dihedral_canon(4, ec_test);
        auto c_res = compute_subdisk_capmax(4, 3, cec, force_dmp);
        auto m_res = map_subgraphs_dihedral(4, c_res, tau);
        auto d_res = compute_subdisk_capmax(4, 3, ec_test, force_dmp);
        if (m_res.size() != d_res.size()) {
            cerr << "DIHEDRAL SELF-CHECK FAILED: " << m_res.size() << " vs " << d_res.size() << endl;
            return 2;
        }
    }

    vector<vector<vector<int>>> parts;
    vector<vector<int>> cur;
    auto valid_blk = [&](const vector<int>& S) {
        int sb = 0; for (int x : S) sb += B_PROF[x];
        if (sb > 6) return false;
        for (int x : S) for (int y : S) if ((x + 1) % 8 == y) return false;
        return true;
    };
    auto noncross = [&](const vector<vector<int>>& blks) {
        for (size_t a = 0; a < blks.size(); ++a)
            for (size_t b = a + 1; b < blks.size(); ++b)
                for (int i : blks[a]) for (int j : blks[a]) if (i < j)
                    for (int u : blks[b]) for (int v : blks[b]) if (u < v)
                        if ((i < u && u < j && j < v) || (u < i && i < v && v < j)) return false;
        return true;
    };
    auto gen_p = [&](auto& self, int idx) -> void {
        if (idx == 8) {
            if ((int)cur.size() < 8 && all_of(cur.begin(), cur.end(), valid_blk) && noncross(cur)) parts.push_back(cur);
            return;
        }
        for (size_t k = 0; k < cur.size(); ++k) {
            cur[k].push_back(idx);
            int sb = 0; for (int x : cur[k]) sb += B_PROF[x];
            if (sb <= 6) self(self, idx + 1);
            cur[k].pop_back();
        }
        cur.push_back({idx}); self(self, idx + 1); cur.pop_back();
    };
    gen_p(gen_p, 0);
    if (parts.size() != 64) {
        cerr << "EXPECTED 64 MERGED PARTITIONS, GOT " << parts.size() << endl;
        return 1;
    }

    auto extract_subdisks = [](vector<int> seq) {
        vector<vector<int>> disks;
        while (true) {
            bool found = false; int L = (int)seq.size();
            for (int span = 2; span < L && !found; ++span) {
                for (int i = 0; i <= L - 1 - span; ++i) {
                    if (seq[i] == seq[i + span]) {
                        vector<int> sub(seq.begin() + i, seq.begin() + i + span);
                        set<int> st(sub.begin(), sub.end());
                        if ((int)st.size() == span) {
                            disks.push_back(sub);
                            vector<int> nseq(seq.begin(), seq.begin() + i + 1);
                            nseq.insert(nseq.end(), seq.begin() + i + span + 1, seq.end());
                            seq.swap(nseq); found = true; break;
                        }
                    }
                }
            }
            if (!found) { disks.push_back(seq); break; }
        }
        return disks;
    };

    set<CacheKey> all_raw_keys, canon_keys_set;
    vector<int> cap8_vec(CAP8, CAP8 + 8);
    for (int md = 0; md <= 2; ++md) {
        all_raw_keys.insert({8, md, cap8_vec});
        canon_keys_set.insert({8, md, cap8_vec});
    }
    for (const auto& P : parts) {
        int kP = (int)P.size();
        int blk[8], caps[8];
        for (int u = 0; u < kP; ++u) {
            int sb = 0; for (int v : P[u]) { blk[v] = u; sb += B_PROF[v]; }
            caps[u] = 6 - sb;
        }
        auto disks = extract_subdisks(vector<int>(blk, blk + 8));
        int nD = (int)disks.size();
        vector<int> mverts;
        vector<vector<pair<int,int>>> mv_occ;
        for (int u = 0; u < kP; ++u) if ((int)P[u].size() >= 2) {
            vector<pair<int,int>> occ;
            for (int d = 0; d < nD; ++d) for (int j = 0; j < (int)disks[d].size(); ++j) if (disks[d][j] == u) occ.push_back({d, j});
            mverts.push_back(u); mv_occ.push_back(move(occ));
        }
        vector<vector<vector<int>>> valid_g;
        vector<vector<int>> cur_g(nD);
        for (int d = 0; d < nD; ++d) cur_g[d].assign(disks[d].size(), -1);
        auto gen_g = [&](auto& gself, int mi) -> void {
            if (mi == (int)mverts.size()) { valid_g.push_back(cur_g); return; }
            int u = mverts[mi]; const auto& occ = mv_occ[mi];
            auto split_u = [&](auto& sself, int oi, int rem) -> void {
                if (oi == (int)occ.size()) { gself(gself, mi + 1); return; }
                auto [d, j] = occ[oi];
                for (int val = 0; val <= rem; ++val) { cur_g[d][j] = val; sself(sself, oi + 1, rem - val); }
            };
            split_u(split_u, 0, caps[u]);
        };
        gen_g(gen_g, 0);
        for (int mt = 0; kP + mt <= 10; ++mt) {
            vector<int> ms(nD, 0);
            auto rec_ms = [&](auto& rself, int di, int rem) -> void {
                if (di == nD - 1) {
                    ms[di] = rem;
                    for (const auto& ga : valid_g) {
                        for (int d = 0; d < nD; ++d) {
                            int L = (int)disks[d].size();
                            vector<int> ec(L);
                            for (int j = 0; j < L; ++j) {
                                int u = disks[d][j];
                                if (ga[d][j] == -1) ec[j] = caps[u];
                                else {
                                    int os = 0;
                                    for (int q = 0; q < nD; ++q) for (int jj = 0; jj < (int)disks[q].size(); ++jj) if (!(q == d && jj == j) && disks[q][jj] == u) os += ga[q][jj];
                                    ec[j] = caps[u] - os;
                                }
                            }
                            all_raw_keys.insert({L, ms[d], ec});
                            auto [cec, tau] = dihedral_canon(L, ec);
                            canon_keys_set.insert({L, ms[d], cec});
                        }
                    }
                    return;
                }
                for (int x = 0; x <= rem; ++x) { ms[di] = x; rself(rself, di + 1, rem - x); }
            };
            rec_ms(rec_ms, 0, mt);
        }
    }

    vector<CacheKey> canon_keys(canon_keys_set.begin(), canon_keys_set.end());
    sort(canon_keys.begin(), canon_keys.end(), [](const CacheKey& a, const CacheKey& b) {
        return get<0>(a) * 12 + get<1>(a) * 18 > get<0>(b) * 12 + get<1>(b) * 18;
    });
    vector<vector<SubGraph>> canon_res(canon_keys.size());
    atomic<size_t> next_k{0};
    unsigned nth = max(2U, min(16U, thread::hardware_concurrency()));
    vector<thread> pool;
    for (unsigned t = 0; t < nth; ++t) {
        pool.emplace_back([&]() {
            while (true) {
                size_t i = next_k.fetch_add(1, memory_order_relaxed);
                if (i >= canon_keys.size()) break;
                const auto& [L, md, cec] = canon_keys[i];
                canon_res[i] = compute_subdisk_capmax(L, md, cec, force_dmp && L < 8);
            }
        });
    }
    for (auto& th : pool) th.join();

    map<CacheKey, vector<SubGraph>> canon_map, sub_cache;
    for (size_t i = 0; i < canon_keys.size(); ++i) canon_map[canon_keys[i]] = move(canon_res[i]);
    for (const auto& rk : all_raw_keys) {
        const auto& [L, md, ec] = rk;
        auto [cec, tau] = dihedral_canon(L, ec);
        sub_cache[rk] = map_subgraphs_dihedral(L, canon_map[{L, md, cec}], tau);
    }

    struct PartStats { array<size_t, 6> by_mt = {}; size_t tot = 0, fail = 0, fb = 0; };
    vector<PartStats> pstats(parts.size());
    atomic<size_t> next_p{0};
    pool.clear();
    for (unsigned t = 0; t < nth; ++t) {
        pool.emplace_back([&]() {
            while (true) {
                size_t pidx = next_p.fetch_add(1, memory_order_relaxed);
                if (pidx >= parts.size()) break;
                const auto& P = parts[pidx];
                PartStats& st = pstats[pidx];
                int kP = (int)P.size();
                int blk[8], caps[8], bneed[8];
                for (int u = 0; u < kP; ++u) {
                    int sb = 0; for (int v : P[u]) { blk[v] = u; sb += B_PROF[v]; }
                    bneed[u] = sb; caps[u] = 6 - sb;
                }
                auto disks = extract_subdisks(vector<int>(blk, blk + 8));
                int nD = (int)disks.size();
                vector<int> mverts;
                vector<vector<pair<int,int>>> mv_occ;
                for (int u = 0; u < kP; ++u) if ((int)P[u].size() >= 2) {
                    vector<pair<int,int>> occ;
                    for (int d = 0; d < nD; ++d) for (int j = 0; j < (int)disks[d].size(); ++j) if (disks[d][j] == u) occ.push_back({d, j});
                    mverts.push_back(u); mv_occ.push_back(move(occ));
                }
                vector<vector<vector<int>>> valid_g;
                vector<vector<int>> cur_g(nD);
                for (int d = 0; d < nD; ++d) cur_g[d].assign(disks[d].size(), -1);
                auto gen_g = [&](auto& gself, int mi) -> void {
                    if (mi == (int)mverts.size()) { valid_g.push_back(cur_g); return; }
                    int u = mverts[mi]; const auto& occ = mv_occ[mi];
                    auto split_u = [&](auto& sself, int oi, int rem) -> void {
                        if (oi == (int)occ.size()) { gself(gself, mi + 1); return; }
                        auto [d, j] = occ[oi];
                        for (int val = 0; val <= rem; ++val) { cur_g[d][j] = val; sself(sself, oi + 1, rem - val); }
                    };
                    split_u(split_u, 0, caps[u]);
                };
                gen_g(gen_g, 0);

                struct Bucket {
                    vector<uint8_t> bm;
                    vector<array<uint8_t, 6>> s6_imgs;
                    vector<const SubGraph*> sgs;
                };

                for (int mt = 0; kP + mt <= 10; ++mt) {
                    int Vp = kP + mt;
                    vector<int> ms(nD, 0);
                    auto rec_ms = [&](auto& rself, int di, int rem) -> void {
                        if (di == nD - 1) {
                            ms[di] = rem;
                            vector<int> ioff(nD, 0); int off = kP;
                            for (int d = 0; d < nD; ++d) { ioff[d] = off; off += ms[d]; }
                            for (const auto& ga : valid_g) {
                                vector<vector<Bucket>> dbuckets(nD);
                                bool ok_all = true;
                                for (int d = 0; d < nD; ++d) {
                                    int L = (int)disks[d].size();
                                    vector<int> ec(L);
                                    for (int j = 0; j < L; ++j) {
                                        int u = disks[d][j];
                                        if (ga[d][j] == -1) ec[j] = caps[u];
                                        else {
                                            int os = 0;
                                            for (int q = 0; q < nD; ++q) for (int jj = 0; jj < (int)disks[q].size(); ++jj) if (!(q == d && jj == j) && disks[q][jj] == u) os += ga[q][jj];
                                            ec[j] = caps[u] - os;
                                        }
                                    }
                                    const auto& sgs = sub_cache.at({L, ms[d], ec});
                                    map<vector<uint8_t>, vector<const SubGraph*>> bmap;
                                    for (const auto& sg : sgs) {
                                        bool match = true;
                                        for (int j = 0; j < L; ++j) if (ga[d][j] != -1 && sg.bdeg[j] != ga[d][j]) { match = false; break; }
                                        if (match) bmap[sg.canon_bm].push_back(&sg);
                                    }
                                    if (bmap.empty()) { ok_all = false; break; }
                                    for (auto& kv : bmap) {
                                        Bucket bk;
                                        bk.bm = kv.first;
                                        bk.sgs = move(kv.second);
                                        if (d >= 1 && !bk.bm.empty()) {
                                            uint64_t pk[720];
                                            for (int p = 0; p < 720; ++p) {
                                                uint64_t w = 0;
                                                for (int j = 0; j < L; ++j) w = (w << 8) | S6_MAP[p][bk.bm[j]];
                                                pk[p] = w;
                                            }
                                            sort(pk, pk + 720);
                                            int un = (int)(unique(pk, pk + 720) - pk);
                                            bk.s6_imgs.resize(un);
                                            for (int ui = 0; ui < un; ++ui) {
                                                uint64_t w = pk[ui];
                                                array<uint8_t, 6> arr = {};
                                                for (int j = L - 1; j >= 0; --j) { arr[j] = (uint8_t)(w & 0xFFU); w >>= 8; }
                                                bk.s6_imgs[ui] = arr;
                                            }
                                        }
                                        dbuckets[d].push_back(move(bk));
                                    }
                                }
                                if (!ok_all) continue;

                                vector<const Bucket*> cbks(nD, nullptr);
                                auto can_glue = [&]() -> bool {
                                    for (int d = 0; d < nD; ++d) if (cbks[d]->bm.empty()) return false;
                                    uint8_t cur_u[8] = {0};
                                    auto gd = [&](auto& gself, int d) -> bool {
                                        if (d == nD) return check_B_reach(kP, bneed, cur_u);
                                        const auto& dv = disks[d]; int Ld = (int)dv.size();
                                        if (d == 0) {
                                            for (int j = 0; j < Ld; ++j) cur_u[dv[j]] = cbks[0]->bm[j];
                                            bool ok = gself(gself, 1);
                                            for (int j = 0; j < Ld; ++j) cur_u[dv[j]] = 0;
                                            return ok;
                                        }
                                        for (const auto& img : cbks[d]->s6_imgs) {
                                            bool ok_d = true;
                                            for (int j = 0; j < Ld; ++j) if (cur_u[dv[j]] & img[j]) { ok_d = false; break; }
                                            if (!ok_d) continue;
                                            for (int j = 0; j < Ld; ++j) cur_u[dv[j]] ^= img[j];
                                            if (gself(gself, d + 1)) {
                                                for (int j = 0; j < Ld; ++j) cur_u[dv[j]] ^= img[j];
                                                return true;
                                            }
                                            for (int j = 0; j < Ld; ++j) cur_u[dv[j]] ^= img[j];
                                        }
                                        return false;
                                    };
                                    return gd(gd, 0);
                                };

                                auto prod_b = [&](auto& pself, int d, size_t pcnt) -> void {
                                    if (d == nD) {
                                        st.tot += pcnt; st.by_mt[mt] += pcnt;
                                        if (can_glue()) return;
                                        vector<pair<int,int>> acc;
                                        auto prod_ind = [&](auto& iself, int qd) -> void {
                                            if (qd == nD) {
                                                st.fb++;
                                                if (!has_mm_ge_4_exact(Vp, acc, kP, bneed)) st.fail++;
                                                return;
                                            }
                                            int L = (int)disks[qd].size();
                                            for (const SubGraph* sg : cbks[qd]->sgs) {
                                                size_t old_sz = acc.size();
                                                for (auto [x, y] : sg->leds) {
                                                    int gx = (x < L) ? disks[qd][x] : (ioff[qd] + x - L);
                                                    int gy = (y < L) ? disks[qd][y] : (ioff[qd] + y - L);
                                                    acc.push_back({min(gx, gy), max(gx, gy)});
                                                }
                                                iself(iself, qd + 1);
                                                acc.resize(old_sz);
                                            }
                                        };
                                        prod_ind(prod_ind, 0);
                                        return;
                                    }
                                    for (const auto& bk : dbuckets[d]) {
                                        cbks[d] = &bk;
                                        pself(pself, d + 1, pcnt * bk.sgs.size());
                                    }
                                };
                                prod_b(prod_b, 0, 1);
                            }
                            return;
                        }
                        for (int x = 0; x <= rem; ++x) { ms[di] = x; rself(rself, di + 1, rem - x); }
                    };
                    rec_ms(rec_ms, 0, mt);
                }
            }
        });
    }
    for (auto& th : pool) th.join();

    map<int, size_t> merged_by_mt;
    size_t merged_tot = 0, merged_fail = 0, fb_calls = 0;
    for (const auto& st : pstats) {
        merged_tot += st.tot; merged_fail += st.fail; fb_calls += st.fb;
        for (int mt = 0; mt <= 5; ++mt) merged_by_mt[mt] += st.by_mt[mt];
    }

    size_t unmerged_cnt[3] = {0, 0, 0}, unmerged_fail[3] = {0, 0, 0};
    for (int md = 0; md <= 2; ++md) {
        const auto& sgs = sub_cache.at({8, md, cap8_vec});
        unmerged_cnt[md] = sgs.size();
        for (const auto& sg : sgs) {
            if (!sg.has_col || !check_B_reach(8, B_PROF, sg.canon_bm.data())) {
                if (!has_mm_ge_4_exact(8 + md, sg.leds, 8, B_PROF)) unmerged_fail[md]++;
            }
        }
    }

    size_t unmerged_tot = unmerged_cnt[0] + unmerged_cnt[1] + unmerged_cnt[2];
    size_t grand_tot = unmerged_tot + merged_tot;

    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== ALL 65 PARTITIONS |V'| < 11 CAP-MAXIMAL VERIFICATION ===\n";
    cout << "Runtime: " << sec << " s | Raw subdisk keys: " << all_raw_keys.size()
         << " | Dihedral canonical keys: " << canon_keys.size() << " | force_dmp=" << force_dmp << "\n";
    cout << "Unmerged (k_P=8): total=" << unmerged_tot << "\n";
    cout << "  V'=8  (m=0): " << unmerged_cnt[0] << " cap-maximal graphs | fails=" << unmerged_fail[0] << "\n";
    cout << "  V'=9  (m=1, deg_int>=2): " << unmerged_cnt[1] << " cap-maximal graphs | fails=" << unmerged_fail[1] << "\n";
    cout << "  V'=10 (m=2, deg_int>=2): " << unmerged_cnt[2] << " cap-maximal graphs | fails=" << unmerged_fail[2] << "\n";
    cout << "Merged (64 partitions, k_P in {5,6,7}, V' in {k_P..10}): total=" << merged_tot
         << " | fallback_dfs=" << fb_calls << " | fails=" << merged_fail << "\n";
    for (auto [mt, c] : merged_by_mt)
        cout << "  m_tot=" << mt << ": " << c << " cap-maximal graphs\n";

    size_t tot_f = unmerged_fail[0] + unmerged_fail[1] + unmerged_fail[2] + merged_fail;
    if (tot_f != 0 || unmerged_cnt[0] != 1163 || unmerged_cnt[1] != 18911 || unmerged_cnt[2] != 183655 ||
        unmerged_tot != 203729 || merged_tot != 271488 || grand_tot != 475217) {
        cerr << "VERIFICATION INVARIANT MISMATCH!\n";
        return 1;
    }
    cout << "[PASS] ZERO FAILURES across all " << grand_tot
         << " internally-reduced cap-maximal simple disk-planar graphs with |V'| < 11.\n";
    return 0;
}
