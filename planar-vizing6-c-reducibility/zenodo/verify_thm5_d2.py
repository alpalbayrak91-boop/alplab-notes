#!/usr/bin/env python3
"""
Independent zero-shared-code pure Python verifier for Theorem 5:
  T_565_d2_3int (V=11, E=22, Bv=8, b=(1,3,3,2,3,2,3,3)) -> Red_d2_A (V'=9, E'=16)
  and pinched e==h case (V=10, E=22, Bv=6 -> V'=8, E'=16).
"""
import random, time

C_EDGES = [
    (0,1),(1,2),
    (0,8),(0,9),(0,10),(0,3),
    (1,3),(1,6),(1,7),(1,8),
    (2,3),(2,4),(2,5),(2,6),
    (3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,3)
]
BVERTS = [3,4,5,6,7,8,9,10]
BNAMES = ['a','g','h','b','c','d','e','f']
BDEG = [1,3,3,2,3,2,3,3]
CP_EDGES = [
    (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
    (8,0),(8,1),(8,2),(8,3),(8,4),(8,5),
    (0,5),(0,6)
]

def check_geometry():
    adj = {i: set() for i in range(11)}
    for u, v in C_EDGES:
        adj[u].add(v); adj[v].add(u)
    assert len(adj[0]) == 5 and len(adj[1]) == 6 and len(adj[2]) == 5
    for i, bv in enumerate(BVERTS):
        assert len(adj[bv]) + BDEG[i] == 6
    rdeg = [0]*9
    for u, v in CP_EDGES:
        rdeg[u] += 1; rdeg[v] += 1
    assert rdeg[8] == 6
    tot = [rdeg[i] + BDEG[i] for i in range(8)]
    assert all(d <= 6 for d in tot) and sum(6 - d for d in tot) == 2
    for i, j in [(0,5),(0,6)]:
        u, v = BVERTS[i], BVERTS[j]
        assert len((adj[u] & adj[v]) & {0,1,2}) >= 1
    allowed_coinc = []
    for i in range(8):
        for j in range(i+1, 8):
            u, v = BVERTS[i], BVERTS[j]
            if v in adj[u] or (adj[u] & adj[v]): continue
            sep3 = any(q in adj[p] for p in adj[u] for q in adj[v])
            if not sep3:
                allowed_coinc.append((BNAMES[i], BNAMES[j]))
    assert allowed_coinc == [('h', 'e')]
    print(f"[GEO OK] Red_d2_A degs={tot}, both chords sep-3-cycle-protected, sole non-3-cycle coincidence={allowed_coinc}")

def can_color(nv, edges, init_used):
    used = list(init_used)
    ne = len(edges)
    def dfs(r):
        if r == 0: return True
        best_e = -1; best_cnt = 7; best_av = 0
        tmp = r
        while tmp:
            lsb = tmp & -tmp; e = lsb.bit_length() - 1; tmp ^= lsb
            u, v = edges[e]
            av = 0x3F & ~(used[u] | used[v])
            cnt = av.bit_count()
            if cnt == 0: return False
            if cnt < best_cnt:
                best_cnt = cnt; best_e = e; best_av = av
                if cnt == 1: break
        nr = r ^ (1 << best_e)
        u, v = edges[best_e]
        av = best_av
        while av:
            lsb = av & -av; av ^= lsb
            used[u] |= lsb; used[v] |= lsb
            if dfs(nr): return True
            used[u] ^= lsb; used[v] ^= lsb
        return False
    return dfs((1 << ne) - 1)

def enum_G0_Cp():
    rem_edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,6),(5,6),(6,7),(7,0)]
    used = [0]*9
    for i in range(6):
        b = 1 << i; used[8] |= b; used[i] |= b
    seen = set()
    def dfs(idx):
        if idx == 10:
            av = [0x3F ^ used[i] for i in range(8)]
            base = [0]*6
            for i in range(8):
                if i in (3, 7): continue
                bit = 1 << i; a = av[i]
                for c in range(6):
                    if a & (1 << c): base[c] |= bit
            a3, a7 = av[3], av[7]
            for d3 in range(6):
                if not (a3 & (1 << d3)): continue
                m3 = a3 ^ (1 << d3)
                for d7 in range(6):
                    if not (a7 & (1 << d7)): continue
                    m7 = a7 ^ (1 << d7)
                    cols = list(base)
                    for c in range(6):
                        if m3 & (1 << c): cols[c] |= (1 << 3)
                        if m7 & (1 << c): cols[c] |= (1 << 7)
                    seen.add(tuple(sorted(cols)))
            return
        u, v = rem_edges[idx]
        av = 0x3F & ~(used[u] | used[v])
        while av:
            lsb = av & -av; av ^= lsb
            used[u] |= lsb; used[v] |= lsb
            dfs(idx + 1)
            used[u] ^= lsb; used[v] ^= lsb
    dfs(0)
    return seen

def verify_pinched_eh():
    C_p = [
        (0,1),(1,2),
        (0,8),(0,5),(0,9),(0,3),
        (1,3),(1,6),(1,7),(1,8),
        (2,3),(2,4),(2,5),(2,6),
        (3,4),(4,5),(5,6),(6,7),(7,8),(8,5),(5,9),(9,3)
    ]
    C_bv = [3,4,6,7,8,9]
    Cp_bv = [0,1,3,4,5,6]
    rem_e = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,2),(2,6),(6,0),(0,5),(0,2)]
    used = [0]*8
    for i in range(6):
        b = 1 << i; used[7] |= b; used[i] |= b
    seen = set()
    def dfs(idx):
        if idx == 10:
            av = [0x3F ^ used[v] for v in Cp_bv]
            base = [0]*6
            for i in range(6):
                if i in (2, 5): continue
                bit = 1 << i; a = av[i]
                for c in range(6):
                    if a & (1 << c): base[c] |= bit
            for d2 in range(6):
                if not (av[2] & (1 << d2)): continue
                m2 = av[2] ^ (1 << d2)
                for d5 in range(6):
                    if not (av[5] & (1 << d5)): continue
                    m5 = av[5] ^ (1 << d5)
                    cols = list(base)
                    for c in range(6):
                        if m2 & (1 << c): cols[c] |= (1 << 2)
                        if m5 & (1 << c): cols[c] |= (1 << 5)
                    seen.add(tuple(sorted(cols)))
            return
        u, v = rem_e[idx]
        av = 0x3F & ~(used[u] | used[v])
        while av:
            lsb = av & -av; av ^= lsb
            used[u] |= lsb; used[v] |= lsb
            dfs(idx + 1)
            used[u] ^= lsb; used[v] ^= lsb
    dfs(0)
    assert len(seen) == 4603
    for k in seen:
        init = [0]*10
        for i, bv in enumerate(C_bv):
            m = 0; bit = 1 << i
            for c in range(6):
                if k[c] & bit: m |= (1 << c)
            init[bv] = m
        assert can_color(10, C_p, init)
    print("[PINCHED e==h OK] Verified 4603/4603 directly at L0 in pure Python!")

def verify_kempe(k, a, b, good_set):
    sym = k[a] ^ k[b]
    verts = [i for i in range(8) if sym & (1 << i)]
    m = len(verts)
    if m < 2: return False
    cuts = []
    for mask in range(1, 1 << (m - 1)):
        flip = 0
        for j in range(m):
            if mask & (1 << j): flip |= (1 << verts[j])
        nc = list(k); nc[a] ^= flip; nc[b] ^= flip
        if tuple(sorted(nc)) in good_set:
            cuts.append(mask)
    if not cuts: return False
    def adv_wins(avail, uncrossed):
        if not uncrossed: return True
        if avail.bit_count() < 2: return False
        best_c = None; best_cnt = 10**9
        for ci in uncrossed:
            cnt = (ci & avail).bit_count() * ((~ci) & avail).bit_count()
            if cnt == 0: return False
            if cnt < best_cnt:
                best_cnt = cnt; best_c = ci
                if cnt == 1: break
        t1 = best_c & avail; c_out = (~best_c) & avail
        while t1:
            l1 = t1 & -t1; t1 ^= l1
            t2 = c_out
            while t2:
                l2 = t2 & -t2; t2 ^= l2
                em = l1 | l2
                nxt = [ci for ci in uncrossed if (ci & em) in (0, em)]
                if adv_wins(avail ^ em, nxt): return True
        return False
    return not adv_wins((1 << m) - 1, cuts)

def main():
    t0 = time.time()
    check_geometry()
    verify_pinched_eh()
    g0_cp = enum_G0_Cp()
    assert len(g0_cp) == 425093
    print(f"[G0(Red_d2_A) OK] Enumerated {len(g0_cp)} canonical states in {time.time()-t0:.2f}s", flush=True)

    l1_map = {}
    l2_list = []
    with open("cert_thm5_d2.txt") as f:
        for line in f:
            p = line.split()
            lv, a, b = p[0], int(p[1]), int(p[2])
            k = tuple(int(x) for x in p[3:9])
            if lv == "L1": l1_map[k] = (a, b)
            elif lv == "L2": l2_list.append((k, a, b))
    l2_keys = {k for k, _, _ in l2_list}
    l0_cp = [k for k in g0_cp if k not in l1_map and k not in l2_keys]
    assert len(l0_cp) == 321248 and len(l2_list) == 2438

    g0_cache = {}
    def is_G0C(k):
        r = g0_cache.get(k)
        if r is not None: return r
        init = [0]*11
        for i, bv in enumerate(BVERTS):
            m = 0; bit = 1 << i
            for c in range(6):
                if k[c] & bit: m |= (1 << c)
            init[bv] = m
        r = can_color(11, C_EDGES, init)
        g0_cache[k] = r
        return r

    class LazyG0:
        def __contains__(self, k): return is_G0C(k)
    class LazyG0U1:
        def __contains__(self, k): return (k in l1_map) or is_G0C(k)

    for k, a, b in l2_list:
        assert verify_kempe(k, a, b, LazyG0U1())
    print(f"[L2 100% OK] Verified all 2438/2438 L2 witnesses in pure Python")
    rng = random.Random(20261225)
    for k in rng.sample(l0_cp, 2000):
        assert is_G0C(k)
    for k, (a, b) in rng.sample(list(l1_map.items()), 2000):
        assert verify_kempe(k, a, b, LazyG0())
    print(f"[STRATIFIED AUDIT OK] 2000/2000 L0 + 2000/2000 L1 verified in pure Python ({time.time()-t0:.2f}s total)")

if __name__ == "__main__":
    main()
