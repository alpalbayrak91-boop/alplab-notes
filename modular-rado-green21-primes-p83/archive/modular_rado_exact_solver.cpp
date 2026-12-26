// Exact independence-number and block-MRV deferral cover solver for 3-variable modular Rado
// equations a*x + b*y == z (mod p) on (Z/pZ)*, (a, b) in Omega(p).
//
// Modes:
//   modular_rado_exact_solver p a b K alpha [nodeLimit]
//       Block-by-size MRV exact cover with explicit deferral budget (slack = K*alpha - (p-1) >= 0),
//       root multiplicative symmetry break (1 in M_0 of maximum class size), and explicit LIMIT
//       exit code (0 = FOUND, 1 = NONE, 2 = LIMIT, 3 = error).
//   modular_rado_exact_solver --exact-alpha p a b [cutoff]
//       192-bit dynamic 2-section Tomita coloring-bound branch-and-bound computing exact alpha(p; a, b)
//       (or an explicit witness of size >= cutoff when cutoff is reached).
//   modular_rado_exact_solver --check-min-alpha p min_target
//       Verifies across all (p-1)(p-2)/6 canonical S_3 orbits of Omega(p) that alpha(p; a, b) >= min_target.
//   modular_rado_exact_solver --zeroslack-p89 [a b]
//       Orbit-quotiented zero-slack [11^8] exact-cover separator for p = 89 (defaults to a = 8, b = 69).

#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using u128 = unsigned __int128;

static inline int popcnt128(u128 x) {
    return __builtin_popcountll((unsigned long long)x) +
           __builtin_popcountll((unsigned long long)(x >> 64));
}
static inline int lowbit128(u128 x) {
    unsigned long long lo = (unsigned long long)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((unsigned long long)(x >> 64));
}

static void require_ok(bool cond, const char *msg) {
    if (!cond) {
        cerr << "VERIFICATION_ERROR: " << msg << "\n";
        exit(3);
    }
}

static int mod_pow(int b, int e, int m) {
    long long r = 1, a = b;
    while (e > 0) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return (int)r;
}

static vector<pair<int, int>> orbit_reps(int p) {
    set<pair<int, int>> om, seen;
    for (int a = 2; a < p; ++a)
        for (int b = 2; b < p; ++b)
            if ((a + b) % p != 0 && (a + b) % p != 1)
                om.insert({a, b});
    vector<pair<int, int>> reps;
    for (auto [a, b] : om) {
        if (seen.count({a, b})) continue;
        int arr[3] = {a, b, p - 1};
        int idx[3] = {0, 1, 2};
        set<pair<int, int>> orb;
        do {
            int x = arr[idx[0]], y = arr[idx[1]], z = arr[idx[2]];
            int inv = mod_pow((p - z) % p, p - 2, p);
            pair<int, int> pr = {(int)((1LL * x * inv) % p), (int)((1LL * y * inv) % p)};
            if (om.count(pr)) orb.insert(pr);
        } while (next_permutation(idx, idx + 3));
        for (auto pr : orb) seen.insert(pr);
        reps.push_back(*orb.begin());
    }
    return reps;
}

// --- 192-bit Dynamic 2-Section Tomita MCS for exact alpha(p; a, b) ---
struct B192 {
    uint64_t w[3];
    B192(uint64_t a = 0, uint64_t b = 0, uint64_t c = 0) { w[0] = a; w[1] = b; w[2] = c; }
    static B192 bit(int i) { B192 r; r.w[i >> 6] = 1ULL << (i & 63); return r; }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    bool any() const { return (w[0] | w[1] | w[2]) != 0; }
    int popcnt() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    int ctz() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        return 128 + __builtin_ctzll(w[2]);
    }
    B192 operator|(const B192 &o) const { return B192(w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2]); }
    B192 operator&(const B192 &o) const { return B192(w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]); }
    B192 operator~() const { return B192(~w[0], ~w[1], ~w[2]); }
    B192 &operator&=(const B192 &o) { w[0] &= o.w[0]; w[1] &= o.w[1]; w[2] &= o.w[2]; return *this; }
};

static bool valid_indep(int p, int a, int b, const vector<int> &wit) {
    vector<uint8_t> in_s(p, 0);
    for (int u : wit) {
        if (u <= 0 || u >= p || in_s[u]) return false;
        in_s[u] = 1;
    }
    for (int x : wit)
        for (int y : wit)
            if (in_s[(1LL * a * x + 1LL * b * y) % p]) return false;
    return true;
}

struct OrbitAlphaSolver {
    int cutoff;
    int best_sz;
    B192 best_mask;
    const vector<vector<pair<int, int>>> *tri_ptr;
    vector<array<B192, 192>> compat_stack;

    OrbitAlphaSolver(int cut, const vector<vector<pair<int, int>>> *tp)
        : cutoff(cut), best_sz(1), best_mask(B192::bit(0)), tri_ptr(tp), compat_stack(32) {}

    bool expand(int depth, B192 R, int sz, B192 P) {
        if (sz > best_sz) {
            best_sz = sz;
            best_mask = R;
            if (best_sz >= cutoff) return true;
        }
        if (sz + P.popcnt() <= best_sz) return false;
        const auto &cur_c = compat_stack[depth];
        int verts[192], vcol[192], nv = 0;
        B192 rem = P;
        int col = 0;
        while (rem.any()) {
            col++;
            B192 cset = rem;
            while (cset.any()) {
                int u = cset.ctz();
                rem.reset(u);
                cset.reset(u);
                cset &= ~cur_c[u];
                verts[nv] = u;
                vcol[nv] = col;
                nv++;
            }
        }
        const auto &tri = *tri_ptr;
        for (int idx = nv - 1; idx >= 0; --idx) {
            if (sz + vcol[idx] <= best_sz) return false;
            int u = verts[idx];
            P.reset(u);
            B192 nR = R;
            nR.set(u);
            B192 nP = P & cur_c[u];
            if (sz + 1 > best_sz) {
                best_sz = sz + 1;
                best_mask = nR;
                if (best_sz >= cutoff) return true;
            }
            if (sz + 1 + nP.popcnt() <= best_sz) continue;
            auto &nxt_c = compat_stack[depth + 1];
            B192 tmp = nP;
            while (tmp.any()) {
                int v = tmp.ctz();
                tmp.reset(v);
                nxt_c[v] = cur_c[v] & nP;
            }
            for (auto [v, w] : tri[u])
                if (nP.test(v) && nP.test(w)) {
                    nxt_c[v].reset(w);
                    nxt_c[w].reset(v);
                }
            if (expand(depth + 1, nR, sz + 1, nP)) return true;
        }
        return false;
    }
};

static int run_exact_alpha(int p, int a, int b, int cutoff) {
    require_ok(p >= 5 && p - 1 <= 190, "Prime p out of B192 range");
    require_ok(a > 1 && a < p && b > 1 && b < p && (a + b) % p != 0 && (a + b) % p != 1, "(a,b) not in Omega(p)");
    int m = p - 1, g = 2;
    for (int r = 2; r < p; ++r) {
        vector<int> seen(p, 0); int c = 0;
        for (int i = 0; i < m; ++i) {
            int v = mod_pow(r, i, p);
            if (!seen[v]) { seen[v] = 1; c++; }
        }
        if (c == m) { g = r; break; }
    }
    vector<int> val(m), idx_of(p, -1);
    for (int i = 0; i < m; ++i) { val[i] = mod_pow(g, i, p); idx_of[val[i]] = i; }

    B192 forced_off;
    vector<B192> forb2(m);
    vector<uint32_t> raw3;
    for (int i = 0; i < m; ++i) {
        int ax = (1LL * a * val[i]) % p;
        for (int j = 0; j < m; ++j) {
            int z = (ax + 1LL * b * val[j]) % p;
            if (z == 0) continue;
            int u = i, v = j, w = idx_of[z];
            if (u == v && v == w) forced_off.set(u);
            else if (u == v || v == w || u == w) {
                int x = u, y = (u == v) ? w : ((u == w) ? v : w);
                if (x != y) { forb2[x].set(y); forb2[y].set(x); }
            } else {
                if (u > v) swap(u, v);
                if (v > w) swap(v, w);
                if (u > v) swap(u, v);
                raw3.push_back((uint32_t)((u << 16) | (v << 8) | w));
            }
        }
    }
    sort(raw3.begin(), raw3.end());
    raw3.erase(unique(raw3.begin(), raw3.end()), raw3.end());
    vector<vector<pair<int, int>>> tri(m);
    for (uint32_t code : raw3) {
        int u = (code >> 16) & 255, v = (code >> 8) & 255, w = code & 255;
        tri[u].push_back({v, w}); tri[v].push_back({u, w}); tri[w].push_back({u, v});
    }
    require_ok(!forced_off.test(0), "Unexpected self-loop in Omega(p)");

    OrbitAlphaSolver slv(cutoff, &tri);
    for (int d = 1; d <= m / 2; ++d) {
        if (d * (slv.best_sz + 1) > m || slv.best_sz >= cutoff) break;
        if (forced_off.test(d) || forb2[0].test(d)) continue;
        B192 dom;
        for (int u = 2 * d; u <= m - d; ++u) if (!forced_off.test(u)) dom.set(u);
        dom &= ~(forb2[0] | forb2[d]);
        for (auto [v, w] : tri[0]) {
            if (v == d) dom.reset(w);
            else if (w == d) dom.reset(v);
        }
        auto &c0 = slv.compat_stack[0];
        for (int u = 0; u < m; ++u) c0[u] = B192();
        for (int u = 2 * d; u <= m - d; ++u) {
            if (!dom.test(u)) continue;
            B192 f = forb2[u] | B192::bit(u);
            for (int s = 1; s < d; ++s) {
                if (u + s <= m - d) f.set(u + s);
                if (u - s >= 2 * d) f.set(u - s);
            }
            c0[u] = dom & ~f;
        }
        for (auto [v, w] : tri[0])
            if (dom.test(v) && dom.test(w)) { c0[v].reset(w); c0[w].reset(v); }
        for (auto [v, w] : tri[d])
            if (dom.test(v) && dom.test(w)) { c0[v].reset(w); c0[w].reset(v); }

        if (2 > slv.best_sz) { slv.best_sz = 2; slv.best_mask = B192::bit(0) | B192::bit(d); }
        if (slv.best_sz >= cutoff) break;
        slv.expand(0, B192::bit(0) | B192::bit(d), 2, dom);
    }
    vector<int> wit;
    for (int i = 0; i < m; ++i) if (slv.best_mask.test(i)) wit.push_back(val[i]);
    sort(wit.begin(), wit.end());
    require_ok(valid_indep(p, a, b, wit), "Invalid independence witness");
    cout << "EXACT_ALPHA p=" << p << " a=" << a << " b=" << b
         << " alpha=" << slv.best_sz << " exact=" << (slv.best_sz < cutoff ? 1 : 0)
         << " witness=";
    for (size_t i = 0; i < wit.size(); ++i) cout << (i ? "," : "") << wit[i];
    cout << "\n";
    return 0;
}

// --- Sound Block-by-Size MRV Exact Cover Solver ---
struct SoundCover {
    int p, a, b, n, K, alpha, slack, T0;
    long long nodes = 0, nodeLimit = 3000000000LL;
    bool limit_hit = false;
    vector<vector<u128>> addmask;
    vector<vector<u128>> with1;
    vector<vector<u128>> pre;
    vector<vector<vector<int>>> byv;
    vector<u128> sol;
    vector<pair<int, int>> blocks;

    SoundCover(int p_, int a_, int b_, int K_, int alpha_, long long nlim = 3000000000LL)
        : p(p_), a(a_), b(b_), n(p_ - 1), K(K_), alpha(alpha_), slack(K_ * alpha_ - (p_ - 1)), nodeLimit(nlim) {
        require_ok(p >= 5 && n <= 126, "Prime p out of u128 range");
        require_ok(a > 1 && a < p && b > 1 && b < p && (a + b) % p != 0 && (a + b) % p != 1, "(a,b) not in Omega(p)");
        addmask.assign(p, vector<u128>(p, 0));
        for (int v = 1; v <= n; ++v)
            for (int x = 1; x <= n; ++x) {
                int z = (1LL * a * x + 1LL * b * v) % p;
                if (z) addmask[v][x] = ((u128)1) << (z - 1);
            }
    }

    bool isFreeSet(u128 S) const {
        u128 T = 0, t = S;
        while (t) {
            int x = lowbit128(t) + 1; t &= t - 1;
            u128 u = S;
            while (u) {
                int y = lowbit128(u) + 1; u &= u - 1;
                T |= addmask[y][x];
            }
        }
        return (T & S) == 0;
    }

    u128 scaleMask(u128 mask, int c) const {
        u128 sm = 0;
        while (mask) {
            int x = lowbit128(mask) + 1; mask &= mask - 1;
            sm |= ((u128)1) << (((1LL * c * x) % p) - 1);
        }
        return sm;
    }

    void enumWith1(int lv, u128 m, u128 sums, int sz) {
        if (sz < (int)with1.size()) with1[sz].push_back(m);
        if (sz >= alpha + 1) return;
        for (int v = lv + 1; v <= n; ++v) {
            u128 vb = ((u128)1) << (v - 1);
            if ((sums & vb) || (addmask[v][v] & (m | vb))) continue;
            u128 ns = addmask[v][v], nm = m | vb;
            bool ok = true;
            u128 mm = m;
            while (mm) {
                int x = lowbit128(mm) + 1; mm &= mm - 1;
                u128 u = addmask[v][x] | addmask[x][v];
                if (u & nm) { ok = false; break; }
                ns |= u;
            }
            if (ok) enumWith1(v, nm, sums | ns, sz + 1);
        }
    }

    template <class F>
    void enumExactContainingV(int v0, u128 pool, int s, F cb) {
        u128 bit0 = ((u128)1) << (v0 - 1);
        if ((addmask[v0][v0] & bit0) != 0) return;
        u128 avail = pool ^ bit0;
        function<void(u128, u128, u128, int)> dfs = [&](u128 base, u128 sums, u128 av, int sz) {
            if (limit_hit) return;
            if (sz == s) { cb(base); return; }
            if (sz + popcnt128(av) < s) return;
            while (av) {
                int v = lowbit128(av) + 1; av &= av - 1;
                if (sz + popcnt128(av) + 1 < s) break;
                u128 vb = ((u128)1) << (v - 1);
                if ((sums & vb) || (addmask[v][v] & (base | vb))) continue;
                u128 ns = addmask[v][v], nm = base | vb;
                bool ok = true;
                u128 mm = base;
                while (mm) {
                    int x = lowbit128(mm) + 1; mm &= mm - 1;
                    u128 u = addmask[v][x] | addmask[x][v];
                    if (u & nm) { ok = false; break; }
                    ns |= u;
                }
                if (ok) dfs(nm, sums | ns, av, sz + 1);
            }
        };
        dfs(bit0, addmask[v0][v0], avail, 1);
    }

    void buildPre(int min_pre_size) {
        with1.assign(alpha + 2, {});
        if ((addmask[1][1] & 1) == 0) enumWith1(1, (u128)1, addmask[1][1], 1);
        T0 = max(1, min_pre_size);
        pre.assign(alpha + 1, {});
        byv.assign(alpha + 1, vector<vector<int>>(n));
        for (int s = T0; s <= alpha; ++s) {
            auto &vec = pre[s];
            for (u128 m : with1[s])
                for (int c = 1; c <= n; ++c)
                    vec.push_back(scaleMask(m, c));
            sort(vec.begin(), vec.end());
            vec.erase(unique(vec.begin(), vec.end()), vec.end());
            for (int i = 0; i < (int)vec.size(); ++i) {
                u128 t = vec[i];
                while (t) {
                    int v = lowbit128(t) + 1; t &= t - 1;
                    byv[s][v - 1].push_back(i);
                }
            }
        }
    }

    bool solveBlock(int b_idx, int m_left, u128 remaining, u128 pool, int skip_allow) {
        if (++nodes > nodeLimit) { limit_hit = true; return false; }
        if (b_idx == (int)blocks.size()) return remaining == 0;
        if (m_left == 0) {
            int next_b = b_idx + 1;
            if (next_b == (int)blocks.size()) return remaining == 0;
            int next_s = blocks[next_b].first, next_m = blocks[next_b].second;
            int rem_cnt = popcnt128(remaining);
            return solveBlock(next_b, next_m, remaining, remaining, rem_cnt - next_s * next_m);
        }
        if (b_idx == (int)blocks.size() - 1 && m_left == 1 && skip_allow == 0) {
            if (popcnt128(remaining) == blocks[b_idx].first && isFreeSet(remaining)) {
                sol.push_back(remaining);
                return true;
            }
            return false;
        }
        int s = blocks[b_idx].first;
        if (popcnt128(pool) < m_left * s) return false;
        if (s >= T0) {
            int bestv = -1;
            long long bestc = LLONG_MAX;
            u128 t = pool;
            while (t) {
                int v = lowbit128(t) + 1; t &= t - 1;
                long long c = 0;
                for (int id : byv[s][v - 1]) {
                    if ((pre[s][id] & ~pool) == 0) {
                        if (++c >= bestc) break;
                    }
                }
                if (c < bestc) { bestc = c; bestv = v; if (c == 0) break; }
            }
            if (bestc > 0) {
                for (int id : byv[s][bestv - 1]) {
                    u128 M = pre[s][id];
                    if ((M & ~pool) != 0) continue;
                    sol.push_back(M);
                    if (solveBlock(b_idx, m_left - 1, remaining ^ M, pool ^ M, skip_allow)) return true;
                    sol.pop_back();
                    if (limit_hit) return false;
                }
            }
            if (skip_allow > 0) {
                u128 vbit = ((u128)1) << (bestv - 1);
                if (solveBlock(b_idx, m_left, remaining, pool ^ vbit, skip_allow - 1)) return true;
            }
            return false;
        } else {
            int bestv = lowbit128(pool) + 1;
            bool ok = false;
            enumExactContainingV(bestv, pool, s, [&](u128 M) {
                if (ok || limit_hit) return;
                sol.push_back(M);
                if (solveBlock(b_idx, m_left - 1, remaining ^ M, pool ^ M, skip_allow)) ok = true;
                else sol.pop_back();
            });
            if (ok || limit_hit) return ok;
            if (skip_allow > 0) {
                u128 vbit = ((u128)1) << (bestv - 1);
                return solveBlock(b_idx, m_left, remaining, pool ^ vbit, skip_allow - 1);
            }
            return false;
        }
    }

    static void genDefPartitions(int sl, int k, int maxd, int cur, vector<int> &curd, vector<vector<int>> &out) {
        if (k == 0) { if (sl == 0) out.push_back(curd); return; }
        if (sl < 0) return;
        for (int d = cur; d <= min(maxd, sl); ++d) {
            if (1LL * d * (k - 1) > sl - d) break;
            curd.push_back(d);
            genDefPartitions(sl - d, k - 1, maxd, d, curd, out);
            curd.pop_back();
        }
    }

    int run() {
        auto t0 = chrono::steady_clock::now();
        if (slack < 0) {
            cout << "p=" << p << " a=" << a << " b=" << b << " K=" << K << " alpha=" << alpha
                 << " -> NONE (pigeonhole) nodes=0\n";
            return 1;
        }
        int min_pre = (slack == 0) ? alpha : max(1, alpha - 1);
        buildPre(min_pre);
        require_ok(with1[alpha + 1].empty(), "Supplied alpha upper bound violated");
        int true_alpha = 0;
        for (int s = 1; s <= alpha; ++s) if (!with1[s].empty()) true_alpha = s;

        vector<vector<int>> parts; vector<int> curd;
        genDefPartitions(slack, K, alpha - 1, 0, curd, parts);
        u128 FULL = (((u128)1) << n) - 1;
        bool found = false;
        nodes = 0; limit_hit = false;

        for (auto &ds : parts) {
            vector<int> sizes;
            for (int d : ds) sizes.push_back(alpha - d);
            sort(sizes.rbegin(), sizes.rend());
            int s0 = sizes[0];
            if (s0 > true_alpha) continue;
            blocks.clear();
            for (size_t i = 1; i < sizes.size(); ++i) {
                if (blocks.empty() || blocks.back().first != sizes[i])
                    blocks.push_back({sizes[i], 1});
                else
                    blocks.back().second++;
            }
            for (u128 M0 : with1[s0]) {
                sol.clear(); sol.push_back(M0);
                u128 rem0 = FULL ^ M0;
                bool ok = blocks.empty()
                              ? (rem0 == 0)
                              : solveBlock(0, blocks[0].second, rem0, rem0,
                                           popcnt128(rem0) - blocks[0].first * blocks[0].second);
                if (ok) { found = true; break; }
                if (limit_hit) break;
            }
            if (found || limit_hit) break;
        }

        if (found) {
            u128 uni = 0;
            require_ok((int)sol.size() == K, "Solution class count mismatch");
            for (u128 S : sol) {
                require_ok((uni & S) == 0, "Overlapping classes in solution");
                require_ok(isFreeSet(S), "Non-free class in solution");
                uni |= S;
            }
            require_ok(uni == FULL, "Incomplete partition in solution");
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        string status = found ? "FOUND" : (limit_hit ? "LIMIT" : "NONE");
        cout << "p=" << p << " a=" << a << " b=" << b << " K=" << K << " alpha=" << true_alpha
             << " -> " << status << " nodes=" << nodes << " total=" << dt << "\n";
        if (found) {
            string cstr(n, '0');
            for (int c = 0; c < K; ++c) {
                u128 t = sol[c];
                while (t) { int v = lowbit128(t); t &= t - 1; cstr[v] = char('0' + c); }
            }
            cout << "COLORING_STR: " << cstr << "\n";
            return 0;
        }
        return limit_hit ? 2 : 1;
    }
};

static int check_min_alpha_all_orbits(int p, int target) {
    auto t0 = chrono::steady_clock::now();
    int n = p - 1;
    auto reps = orbit_reps(p);
    int ge_cnt = 0;
    for (auto [a, b] : reps) {
        u128 addmask[128][128] = {};
        for (int v = 1; v <= n; ++v)
            for (int x = 1; x <= n; ++x) {
                int z = (1LL * a * x + 1LL * b * v) % p;
                if (z) addmask[v][x] = ((u128)1) << (z - 1);
            }
        bool hit = false;
        function<void(int, u128, u128, int)> dfs = [&](int lv, u128 m, u128 sums, int sz) {
            if (hit) return;
            if (sz >= target) { hit = true; return; }
            if (sz + (n - lv) < target) return;
            for (int v = lv + 1; v <= n; ++v) {
                u128 vb = ((u128)1) << (v - 1);
                if ((sums & vb) || (addmask[v][v] & (m | vb))) continue;
                u128 ns = addmask[v][v], nm = m | vb;
                bool ok = true;
                u128 mm = m;
                while (mm) {
                    int x = lowbit128(mm) + 1; mm &= mm - 1;
                    u128 u = addmask[v][x] | addmask[x][v];
                    if (u & nm) { ok = false; break; }
                    ns |= u;
                }
                if (ok) { dfs(v, nm, sums | ns, sz + 1); if (hit) return; }
            }
        };
        if ((addmask[1][1] & 1) == 0) dfs(1, (u128)1, addmask[1][1], 1);
        require_ok(hit, "Found orbit with alpha < target");
        ge_cnt++;
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "MIN_ALPHA_LOWER_BOUND p=" << p << " target=" << target
         << " verified_orbits=" << ge_cnt << "/" << reps.size() << " time=" << dt << "s\n";
    return 0;
}

static int run_zeroslack_p89(int A, int B) {
    const int P = 89, N = 88, S_pack = 11;
    require_ok(A >= 2 && A < P && B >= 2 && B < P && (A + B) % P != 0 && (A + B) % P != 1, "(a,b) not in Omega(89)");
    u128 ALL_MASK = (((u128)1 << N) - 1);
    u128 forb2[96] = {};
    u128 pair_kill[96][96] = {};
    for (int x = 1; x <= N; ++x)
        for (int y = 1; y <= N; ++y) {
            int z = (1LL * A * x + 1LL * B * y) % P;
            if (!z) continue;
            if (x == y) {
                forb2[x] |= ((u128)1 << (z - 1)); forb2[z] |= ((u128)1 << (x - 1));
            } else if (x == z || y == z) {
                int other = (x == z) ? y : x;
                forb2[z] |= ((u128)1 << (other - 1)); forb2[other] |= ((u128)1 << (z - 1));
            } else {
                pair_kill[x][y] |= ((u128)1 << (z - 1)); pair_kill[y][x] |= ((u128)1 << (z - 1));
                pair_kill[x][z] |= ((u128)1 << (y - 1)); pair_kill[z][x] |= ((u128)1 << (y - 1));
                pair_kill[y][z] |= ((u128)1 << (x - 1)); pair_kill[z][y] |= ((u128)1 << (x - 1));
            }
        }
    auto scaleMask = [&](u128 m, int g) {
        u128 res = 0;
        while (m) { int v = lowbit128(m) + 1; m &= m - 1; res |= ((u128)1 << (((1LL * v * g) % P) - 1)); }
        return res;
    };
    auto isFreeSet = [&](u128 m) {
        u128 t1 = m;
        while (t1) {
            int x = lowbit128(t1) + 1; t1 &= t1 - 1;
            if (forb2[x] & m) return false;
            u128 t2 = t1;
            while (t2) { int y = lowbit128(t2) + 1; t2 &= t2 - 1; if (pair_kill[x][y] & m) return false; }
        }
        return true;
    };
    vector<u128> w11;
    bool has12 = false;
    u128 base_av = (ALL_MASK ^ (u128)1) & ~forb2[1];
    auto enumWith1 = [&](auto &self, int lv, u128 ch, u128 av, int sz) -> void {
        if (sz == S_pack) {
            w11.push_back(ch);
            if (av & ~((((u128)1) << lv) - 1)) has12 = true;
            return;
        }
        u128 mask_after = av & ~((((u128)1) << lv) - 1);
        if (sz + popcnt128(mask_after) < S_pack) return;
        while (mask_after) {
            int u = lowbit128(mask_after) + 1;
            u128 ub = ((u128)1) << (u - 1);
            mask_after ^= ub;
            if (sz + 1 + popcnt128(mask_after) < S_pack) break;
            u128 nav = (av & ~((((u128)1) << u) - 1)) & ~forb2[u];
            u128 mm = ch;
            while (mm) { int x = lowbit128(mm) + 1; mm &= mm - 1; nav &= ~pair_kill[u][x]; }
            self(self, u, ch | ub, nav, sz + 1);
        }
    };
    enumWith1(enumWith1, 1, (u128)1, base_av, 1);
    require_ok(!has12 && !w11.empty(), "Expected exact alpha(89; a, b) == 11");
    vector<u128> pre11;
    for (u128 m : w11) for (int g = 1; g < P; ++g) pre11.push_back(scaleMask(m, g));
    sort(pre11.begin(), pre11.end());
    pre11.erase(unique(pre11.begin(), pre11.end()), pre11.end());
    int M = (int)pre11.size();
    vector<int> vis(M, 0);
    struct OrbInfo { u128 rep; vector<u128> members; };
    vector<OrbInfo> orbits;
    for (int i = 0; i < M; ++i) {
        if (vis[i]) continue;
        vector<u128> mem; u128 rep1 = 0;
        for (int g = 1; g < P; ++g) {
            u128 sm = scaleMask(pre11[i], g);
            int idx = (int)(lower_bound(pre11.begin(), pre11.end(), sm) - pre11.begin());
            if (!vis[idx]) { vis[idx] = 1; mem.push_back(sm); if ((sm & 1) && rep1 == 0) rep1 = sm; }
        }
        orbits.push_back({rep1, move(mem)});
    }
    sort(orbits.begin(), orbits.end(), [](const OrbInfo &x, const OrbInfo &y) {
        return x.members.size() != y.members.size() ? x.members.size() < y.members.size() : x.rep < y.rep;
    });
    vector<u128> cur_sol, win_sol;
    int win_root = -1;
    function<bool(int, u128, const vector<u128>&)> dfs_exact =
        [&](int m_left, u128 rem, const vector<u128> &cand) -> bool {
        if (m_left == 0) return rem == 0;
        if ((int)cand.size() < m_left || popcnt128(rem) != m_left * S_pack) return false;
        if (m_left == 1) {
            if (isFreeSet(rem)) { cur_sol.push_back(rem); return true; }
            return false;
        }
        int deg[96] = {}; u128 u_cand = 0;
        for (u128 S : cand) { u_cand |= S; u128 t = S; while (t) { deg[lowbit128(t)]++; t &= t - 1; } }
        if ((rem & ~u_cand) != 0) return false;
        int bestv = -1, bestd = INT_MAX;
        u128 t = rem;
        while (t) { int v = lowbit128(t); t &= t - 1; if (deg[v] < bestd) { bestd = deg[v]; bestv = v; if (bestd <= 1) break; } }
        if (bestd == 0) return false;
        u128 vbit = ((u128)1) << bestv;
        vector<u128> ncand;
        for (u128 S0 : cand) {
            if ((S0 & vbit) == 0) continue;
            ncand.clear();
            for (u128 S : cand) if ((S & S0) == 0) ncand.push_back(S);
            cur_sol.push_back(S0);
            if (dfs_exact(m_left - 1, rem ^ S0, ncand)) return true;
            cur_sol.pop_back();
        }
        return false;
    };
    for (int r = 0; r < (int)orbits.size(); ++r) {
        u128 M0 = orbits[r].rep;
        vector<u128> cand0;
        for (int oid = r; oid < (int)orbits.size(); ++oid)
            for (u128 S : orbits[oid].members) if ((S & M0) == 0) cand0.push_back(S);
        cur_sol = {M0};
        if (dfs_exact(7, ALL_MASK ^ M0, cand0)) { win_sol = cur_sol; win_root = r; break; }
    }
    cout << "ZERO_SLACK_P89 a=" << A << " b=" << B << " -> " << (win_root >= 0 ? "FOUND" : "NONE") << "\n";
    if (win_root < 0) return 1;
    string cstr(N, '0');
    for (int c = 0; c < 8; ++c) {
        u128 t = win_sol[c];
        while (t) { int v = lowbit128(t); t &= t - 1; cstr[v] = char('0' + c); }
    }
    cout << "COLORING_STR: " << cstr << "\n";
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 5 && string(argv[1]) == "--exact-alpha") {
        int cut = (argc >= 6) ? atoi(argv[5]) : 190;
        return run_exact_alpha(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), cut);
    }
    if (argc == 4 && string(argv[1]) == "--check-min-alpha") {
        return check_min_alpha_all_orbits(atoi(argv[2]), atoi(argv[3]));
    }
    if (argc >= 2 && string(argv[1]) == "--zeroslack-p89") {
        int A = (argc >= 4) ? atoi(argv[2]) : 8;
        int B = (argc >= 4) ? atoi(argv[3]) : 69;
        return run_zeroslack_p89(A, B);
    }
    if (argc < 6) {
        cerr << "Usage:\n"
             << "  modular_rado_exact_solver p a b K alpha [nodeLimit]\n"
             << "  modular_rado_exact_solver --exact-alpha p a b [cutoff]\n"
             << "  modular_rado_exact_solver --check-min-alpha p min_target\n"
             << "  modular_rado_exact_solver --zeroslack-p89 [a b]\n";
        return 3;
    }
    int p = atoi(argv[1]), a = atoi(argv[2]), b = atoi(argv[3]), K = atoi(argv[4]), al = atoi(argv[5]);
    long long nlim = (argc > 6) ? atoll(argv[6]) : 3000000000LL;
    SoundCover sc(p, a, b, K, al, nlim);
    return sc.run();
}
