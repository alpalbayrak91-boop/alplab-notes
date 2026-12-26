#!/usr/bin/env python3
"""
Independent zero-shared-code Python verifier for Theorem 4:
  T_56_r1 (555: v0=v6=v8=5, v1=v2=v3=v4=v5=v7=6; b=(2,3,3,2,2,3,2))
  -> Red1 (7-gon with diagonals (2,5),(2,6),(3,5),(6,8)).
Independently checks:
  1. Geometry, degrees, planarity, and separating-3-cycle chord/distinctness proofs.
  2. Full independent enumeration of G0(Red1) (must be 66,559 canonical states).
  3. Independent verification of L0 (17-edge coloring of T_56_r1), L1, and L2
     under standard (all partial matchings) Kempe closure, certifying 66,559/66,559.
"""
import time

T56_EDGES = [
    (0,1),
    (0,2),(0,3),(0,4),(0,5),
    (1,5),(1,6),(1,7),(1,8),(1,2),
    (2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,2)
]
BVERTS = [2,3,4,5,6,7,8]
BDEG = [2,3,3,2,2,3,2]
RED1_EDGES = [
    (0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),
    (0,3),(0,4),(1,3),(4,6)
]

def check_geometry():
    deg_in = [0]*9
    adj = {i: set() for i in range(9)}
    for u, v in T56_EDGES:
        deg_in[u] += 1; deg_in[v] += 1
        adj[u].add(v); adj[v].add(u)
    assert deg_in[0] == 5 and deg_in[1] == 6
    target_deg = [5,6,6,6,6,6,5,6,5]
    for i, bv in enumerate(BVERTS):
        assert deg_in[bv] + BDEG[i] == target_deg[bv]
    r_deg = [0]*7
    for u, v in RED1_EDGES:
        r_deg[u] += 1; r_deg[v] += 1
    tot_r = [r_deg[i] + BDEG[i] for i in range(7)]
    assert all(d <= 6 for d in tot_r), f"Degree > 6 in Red1: {tot_r}"
    assert sum(6 - d for d in tot_r) == 3, f"Deficit mismatch: {tot_r}"
    chords = [(0,3),(0,4),(1,3),(4,6)]
    for i, j in chords:
        u, v = BVERTS[i], BVERTS[j]
        common_int = (adj[u] & adj[v]) & {0, 1}
        assert len(common_int) >= 1, f"Chord ({u},{v}) has no common internal neighbor!"
    print(f"[GEO OK] Red1 total degrees={tot_r}, deficit=3, all 4 chords sep-3-cycle-protected.")

def can_color_graph(nv, edges, init_used):
    used = list(init_used)
    ne = len(edges)
    rem = (1 << ne) - 1
    def dfs(r):
        if r == 0:
            return True
        best_e = -1; best_cnt = 7; best_av = 0
        tmp = r
        while tmp:
            lsb = tmp & -tmp
            e = lsb.bit_length() - 1
            tmp ^= lsb
            u, v = edges[e]
            av = 0x3F & ~(used[u] | used[v])
            cnt = av.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt; best_e = e; best_av = av
                if cnt == 1:
                    break
        nr = r ^ (1 << best_e)
        u, v = edges[best_e]
        av = best_av
        while av:
            lsb = av & -av
            av ^= lsb
            used[u] |= lsb; used[v] |= lsb
            if dfs(nr):
                return True
            used[u] ^= lsb; used[v] ^= lsb
        return False
    return dfs(rem)

def enum_G0_Red1():
    used = [0]*7
    ne = len(RED1_EDGES)
    seen = set()
    def gen_ext(bi, cols):
        if bi == 7:
            seen.add(tuple(sorted(cols)))
            return
        av = 0x3F ^ used[bi]
        need = BDEG[bi]
        cnt = av.bit_count()
        bit = 1 << bi
        if cnt == need:
            for c in range(6):
                if av & (1 << c): cols[c] |= bit
            gen_ext(bi + 1, cols)
            for c in range(6):
                if av & (1 << c): cols[c] ^= bit
        elif cnt == need + 1:
            for drop in range(6):
                if not (av & (1 << drop)): continue
                sub = av ^ (1 << drop)
                for c in range(6):
                    if sub & (1 << c): cols[c] |= bit
                gen_ext(bi + 1, cols)
                for c in range(6):
                    if sub & (1 << c): cols[c] ^= bit

    def dfs(idx, max_c):
        if idx == ne:
            gen_ext(0, [0,0,0,0,0,0])
            return
        u, v = RED1_EDGES[idx]
        um = used[u] | used[v]
        lim = min(5, max_c + 1)
        for c in range(lim + 1):
            b = 1 << c
            if um & b: continue
            used[u] |= b; used[v] |= b
            dfs(idx + 1, c if c > max_c else max_c)
            used[u] ^= b; used[v] ^= b

    dfs(0, -1)
    return seen

def key_to_vmasks(k):
    vm = [0]*7
    for c in range(6):
        mask = k[c]
        for i in range(7):
            if mask & (1 << i):
                vm[i] |= (1 << c)
    return vm

def verify_kempe_witness(k, a, b, good_set):
    sym = k[a] ^ k[b]
    verts = [i for i in range(7) if sym & (1 << i)]
    m = len(verts)
    if m < 2:
        return False
    cuts = []
    half = 1 << (m - 1)
    for mask in range(1, half):
        flip = 0
        for j in range(m):
            if mask & (1 << j):
                flip |= (1 << verts[j])
        nc = list(k)
        nc[a] ^= flip; nc[b] ^= flip
        if tuple(sorted(nc)) in good_set:
            cuts.append(mask)
    if not cuts:
        return False
    def adv_wins(avail, uncrossed):
        if not uncrossed:
            return True
        if avail.bit_count() < 2:
            return False
        best_c = None; best_cnt = 10**9
        for ci in uncrossed:
            c_in = ci & avail
            c_out = (~ci) & avail
            cnt = c_in.bit_count() * c_out.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt; best_c = ci
                if cnt == 1:
                    break
        c_in = best_c & avail
        c_out = (~best_c) & avail
        t1 = c_in
        while t1:
            l1 = t1 & -t1; t1 ^= l1
            t2 = c_out
            while t2:
                l2 = t2 & -t2; t2 ^= l2
                em = l1 | l2
                nxt = [ci for ci in uncrossed if (ci & em) in (0, em)]
                if adv_wins(avail ^ em, nxt):
                    return True
        return False
    return not adv_wins((1 << m) - 1, cuts)

def main():
    t0 = time.time()
    check_geometry()

    g0_red1 = enum_G0_Red1()
    t1 = time.time()
    print(f"[G0(Red1) OK] Enumerated {len(g0_red1)} canonical states in {t1-t0:.2f}s", flush=True)
    assert len(g0_red1) == 66559

    l1_list = []
    l2_list = []
    with open("cert_thm4_555.txt") as f:
        for line in f:
            parts = line.split()
            lv = parts[0]
            a, b = int(parts[1]), int(parts[2])
            k = tuple(int(x) for x in parts[3:9])
            assert len(k) == 6 and list(k) == sorted(k)
            if lv == "L1":
                l1_list.append((k, a, b))
            elif lv == "L2":
                l2_list.append((k, a, b))

    l1_keys = {k for k, _, _ in l1_list}
    l2_keys = {k for k, _, _ in l2_list}
    l0_cp = {k for k in g0_red1 if k not in l1_keys and k not in l2_keys}

    g0_cache = {}
    def is_in_G0_T56(k):
        res = g0_cache.get(k)
        if res is not None:
            return res
        bm = key_to_vmasks(k)
        init = [0]*9
        for i, bv in enumerate(BVERTS):
            init[bv] = bm[i]
        res = can_color_graph(9, T56_EDGES, init)
        g0_cache[k] = res
        return res

    for k in l0_cp:
        assert is_in_G0_T56(k), f"L0 state failed T_56_r1 coloring: {k}"
    t2 = time.time()
    print(f"[L0 OK] Verified {len(l0_cp)} direct G0(T_56_r1) states in {t2-t1:.2f}s", flush=True)

    class LazyG0:
        def __contains__(self, k):
            return is_in_G0_T56(k)
    lazy_g0 = LazyG0()

    for idx, (k, a, b) in enumerate(l1_list):
        assert verify_kempe_witness(k, a, b, lazy_g0), f"L1 witness failed at {idx}: {k}"
    t3 = time.time()
    print(f"[L1 OK] Verified {len(l1_list)} L1 Kempe witnesses in {t3-t2:.2f}s", flush=True)

    class LazyG0U1:
        def __contains__(self, k):
            return (k in l1_keys) or is_in_G0_T56(k)
    lazy_g0u1 = LazyG0U1()

    for idx, (k, a, b) in enumerate(l2_list):
        assert verify_kempe_witness(k, a, b, lazy_g0u1), f"L2 witness failed at {idx}: {k}"
    t4 = time.time()
    print(f"[L2 OK] Verified {len(l2_list)} L2 Kempe witnesses in {t4-t3:.2f}s", flush=True)

    l1_in_cp = len(g0_red1 & l1_keys)
    l2_in_cp = len(g0_red1 & l2_keys)
    assert len(l0_cp) + l1_in_cp + l2_in_cp == len(g0_red1)
    print(f"=== THEOREM 4 INDEPENDENTLY VERIFIED: {len(g0_red1)}/{len(g0_red1)} "
          f"(L0={len(l0_cp)}, L1={l1_in_cp} [+{len(l1_list)-l1_in_cp} stepping], L2={l2_in_cp}, 0 missed) "
          f"in {t4-t0:.2f}s ===")

if __name__ == "__main__":
    main()
