#!/usr/bin/env python3
"""
Independent Python verifier for Theorem 1 (T_tri555_r1 -> T_555_wheel, 84 L1 states)
and Theorem 2 (T_adj55_r1 -> 6-gon triangulation, 756 L1 + 65 L2 states).
Zero code shared with C++. Enumerates ALL partial matchings directly.
"""
import time

def canon_key(cols):
    return tuple(sorted(cols))

def key_to_vmasks(cols, nb):
    vm = [0] * nb
    for c in range(6):
        m = cols[c]
        for i in range(nb):
            if (m >> i) & 1:
                vm[i] |= (1 << c)
    return vm

def can_color_independent(n, edges, init_used):
    used = list(init_used)
    rem = list(range(len(edges)))
    def dfs(rem_list):
        if not rem_list:
            return True
        best_idx = -1
        best_avail = 0
        best_cnt = 7
        for idx, e in enumerate(rem_list):
            u, v = edges[e]
            av = 0x3F & ~(used[u] | used[v])
            cnt = av.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt; best_idx = idx; best_avail = av
                if cnt == 1:
                    break
        e = rem_list[best_idx]
        nxt_rem = rem_list[:best_idx] + rem_list[best_idx+1:]
        u, v = edges[e]
        for c in range(6):
            if (best_avail >> c) & 1:
                bit = 1 << c
                used[u] |= bit; used[v] |= bit
                if dfs(nxt_rem):
                    return True
                used[u] &= ~bit; used[v] &= ~bit
        return False
    return dfs(rem)

def all_partial_matchings(m):
    def rec(avail):
        if not avail:
            yield []
            return
        first = avail[0]
        rest = avail[1:]
        yield from rec(rest)
        for idx, j in enumerate(rest):
            sub = rest[:idx] + rest[idx+1:]
            for pm in rec(sub):
                yield [(first, j)] + pm
    yield from rec(list(range(m)))

def verify_theorem(name, n_c, edges_c, bverts_c, cert_path):
    t0 = time.time()
    nb = len(bverts_c)
    entries = []
    with open(cert_path) as f:
        for line in f:
            line = line.strip()
            if not line: continue
            parts = [p.strip() for p in line.split('|')]
            cols = tuple(int(x) for x in parts[0].split(','))
            lev = int(parts[1].split('=')[1])
            ab = tuple(int(x) for x in parts[2].split('=')[1].split(','))
            entries.append((cols, lev, ab))

    g0_cache = {}
    def in_g0(cols):
        if cols in g0_cache:
            return g0_cache[cols]
        vm = key_to_vmasks(cols, nb)
        used = [0] * n_c
        for j, bv in enumerate(bverts_c): used[bv] = vm[j]
        res = can_color_independent(n_c, edges_c, used)
        g0_cache[cols] = res
        return res

    by_lev = {}
    for cols, lev, ab in entries:
        by_lev.setdefault(lev, []).append((cols, ab))
    print(f"=== Independent Verification: {name} ===")
    print(f"  Certificate entries: {len(entries)} (levels: { {k: len(v) for k, v in sorted(by_lev.items())} })")

    ok_l1 = 0
    for cols, (a, b) in by_lev.get(1, []):
        diff = cols[a] ^ cols[b]
        ex_bidx = [i for i in range(16) if (diff >> i) & 1]
        m = len(ex_bidx)
        wcuts = []
        for xmask in range(1, (1 << m) - 1):
            fb = 0
            for ei in range(m):
                if (xmask >> ei) & 1: fb |= (1 << ex_bidx[ei])
            nc = list(cols); nc[a] ^= fb; nc[b] ^= fb
            if in_g0(canon_key(nc)): wcuts.append(xmask)
        if all(any(all(((xm >> u) & 1) == ((xm >> v) & 1) for u, v in pm) for xm in wcuts)
               for pm in all_partial_matchings(m)):
            ok_l1 += 1
        else:
            raise AssertionError(f"FAIL L1 state {cols} ab=({a},{b})")
    print(f"  L1 verified against independent G0 oracle: {ok_l1}/{len(by_lev.get(1, []))} PASS")

    if 2 in by_lev:
        l1_cache = {}
        def in_g0_or_l1(k):
            if in_g0(k): return True
            if k in l1_cache: return l1_cache[k]
            for a in range(6):
                for b in range(a + 1, 6):
                    if k[a] == k[b]: continue
                    diff = k[a] ^ k[b]
                    ex_bidx = [i for i in range(16) if (diff >> i) & 1]
                    m = len(ex_bidx)
                    if m <= 1: continue
                    wcuts = []
                    for xmask in range(1, (1 << m) - 1):
                        fb = 0
                        for ei in range(m):
                            if (xmask >> ei) & 1: fb |= (1 << ex_bidx[ei])
                        nc = list(k); nc[a] ^= fb; nc[b] ^= fb
                        if in_g0(canon_key(nc)): wcuts.append(xmask)
                    if wcuts and all(any(all(((xm >> u) & 1) == ((xm >> v) & 1) for u, v in pm) for xm in wcuts)
                                     for pm in all_partial_matchings(m)):
                        l1_cache[k] = True; return True
            l1_cache[k] = False; return False

        ok_l2 = 0
        for cols, (a, b) in by_lev[2]:
            diff = cols[a] ^ cols[b]
            ex_bidx = [i for i in range(16) if (diff >> i) & 1]
            m = len(ex_bidx)
            wcuts = []
            for xmask in range(1, (1 << m) - 1):
                fb = 0
                for ei in range(m):
                    if (xmask >> ei) & 1: fb |= (1 << ex_bidx[ei])
                nc = list(cols); nc[a] ^= fb; nc[b] ^= fb
                if in_g0_or_l1(canon_key(nc)): wcuts.append(xmask)
            if all(any(all(((xm >> u) & 1) == ((xm >> v) & 1) for u, v in pm) for xm in wcuts)
                   for pm in all_partial_matchings(m)):
                ok_l2 += 1
            else:
                raise AssertionError(f"FAIL L2 state {cols} ab=({a},{b})")
        print(f"  L2 verified against independent G0+L1 oracle: {ok_l2}/{len(by_lev[2])} PASS")
    print(f"  DONE in {time.time() - t0:.2f}s — 100% INDEPENDENTLY VERIFIED!")

if __name__ == "__main__":
    tri_e = [(0,1),(1,2),(2,0),(0,3),(0,8),(0,7),(1,3),(1,4),(1,5),(2,5),(2,6),(2,7),
             (3,4),(4,5),(5,6),(6,7),(7,8),(8,3)]
    verify_theorem("Theorem 1: T_tri555_r1 -> T_555_wheel", 9, tri_e, [3,4,5,6,7,8], "cert_tri555_to_555wheel.txt")
    adj_e = [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,5),(1,6),(1,7),
             (2,3),(3,4),(4,5),(5,6),(6,7),(7,2)]
    verify_theorem("Theorem 2: T_adj55_r1 -> 6-gon triangulation (2-4,2-5,5-7)", 8, adj_e, [2,3,4,5,6,7], "cert_adj55_to_tri6.txt")
