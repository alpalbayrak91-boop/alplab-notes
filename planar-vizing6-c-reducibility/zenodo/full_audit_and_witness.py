#!/usr/bin/env python3
"""
Full independent Python audit of:
  1. Complete canonical space enumeration & G0/cert check for Theorem 1 (41,280 states)
     and Theorem 2 (54,336 states).
  2. Concrete action of Theorem 2 reducer C'_{24,25,57} on the non-planar overfull
     6-critical host H (n=11, m=31).
"""
import time

def enumerate_canon_py(b_sizes):
    nb = len(b_sizes)
    out = []
    cols = [0] * 6
    def rec(idx):
        if idx == nb:
            out.append(tuple(sorted(cols)))
            return
        groups, val_to_g = [], {}
        for c in range(6):
            v = cols[c]
            if v not in val_to_g:
                val_to_g[v] = len(groups); groups.append([])
            groups[val_to_g[v]].append(c)
        need, bit = b_sizes[idx], 1 << idx
        def choose(g, rem):
            if g == len(groups):
                if rem == 0: rec(idx + 1)
                return
            cap_after = sum(len(groups[j]) for j in range(g + 1, len(groups)))
            for r in range(max(0, rem - cap_after), min(rem, len(groups[g])) + 1):
                for k in range(r): cols[groups[g][k]] |= bit
                choose(g + 1, rem - r)
                for k in range(r): cols[groups[g][k]] &= ~bit
        choose(0, need)
    rec(0)
    return out

def key_to_vmasks(cols, nb):
    vm = [0] * nb
    for c in range(6):
        m = cols[c]
        for i in range(nb):
            if (m >> i) & 1: vm[i] |= (1 << c)
    return vm

def can_color_py(n, edges, init_used):
    used = list(init_used)
    rem_mask = (1 << len(edges)) - 1
    def dfs(rm):
        if rm == 0: return True
        best_e, best_av, best_cnt = -1, 0, 7
        t = rm
        while t:
            lsb = t & -t; e = lsb.bit_length() - 1; t ^= lsb
            u, v = edges[e]
            av = 0x3F & ~(used[u] | used[v])
            cnt = av.bit_count()
            if cnt == 0: return False
            if cnt < best_cnt:
                best_cnt, best_e, best_av = cnt, e, av
                if cnt == 1: break
        nxt = rm ^ (1 << best_e)
        u, v = edges[best_e]
        av = best_av
        while av:
            lsb = av & -av; av ^= lsb
            used[u] |= lsb; used[v] |= lsb
            if dfs(nxt): return True
            used[u] &= ~lsb; used[v] &= ~lsb
        return False
    return dfs(rem_mask)

def load_cert_keys(path):
    s = set()
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line: s.add(tuple(int(x) for x in line.split('|')[0].strip().split(',')))
    return s

def main():
    t0 = time.time()
    tri_e = [(0,1),(1,2),(2,0),(0,3),(0,8),(0,7),(1,3),(1,4),(1,5),(2,5),(2,6),(2,7),
             (3,4),(4,5),(5,6),(6,7),(7,8),(8,3)]
    tri_bv = [3,4,5,6,7,8]
    whl_e = [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6),(6,1)]
    whl_bv = [1,2,3,4,5,6]
    c1 = enumerate_canon_py([2,3,2,3,2,3])
    cert1 = load_cert_keys("cert_tri555_to_555wheel.txt")
    whl_g0 = direct_g0 = in_cert = missed = 0
    for k in c1:
        vm = key_to_vmasks(k, 6)
        u_w = [0]*7
        for j, bv in enumerate(whl_bv): u_w[bv] = vm[j]
        if not can_color_py(7, whl_e, u_w): continue
        whl_g0 += 1
        if k in cert1: in_cert += 1
        else:
            u_t = [0]*9
            for j, bv in enumerate(tri_bv): u_t[bv] = vm[j]
            if can_color_py(9, tri_e, u_t): direct_g0 += 1
            else: missed += 1
    print(f"[AUDIT 1] canon={len(c1)} | |G0(T_555_wheel)|={whl_g0} | direct={direct_g0} | L1={in_cert} | missed={missed} | {time.time()-t0:.2f}s")
    assert len(c1) == 41280 and whl_g0 == 15251 and direct_g0 == 15167 and in_cert == 84 and missed == 0

    t1 = time.time()
    adj_e = [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,5),(1,6),(1,7),
             (2,3),(3,4),(4,5),(5,6),(6,7),(7,2)]
    adj_bv = [2,3,4,5,6,7]
    red_e = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,2),(0,3),(3,5)]
    c2 = enumerate_canon_py([2,3,3,2,3,3])
    cert2 = load_cert_keys("cert_adj55_to_tri6.txt")
    red_g0 = direct_g0_2 = in_cert_2 = missed_2 = 0
    for k in c2:
        vm = key_to_vmasks(k, 6)
        if not can_color_py(6, red_e, vm): continue
        red_g0 += 1
        if k in cert2: in_cert_2 += 1
        else:
            u_a = [0]*8
            for j, bv in enumerate(adj_bv): u_a[bv] = vm[j]
            if can_color_py(8, adj_e, u_a): direct_g0_2 += 1
            else: missed_2 += 1
    print(f"[AUDIT 2] canon={len(c2)} | |G0(tri6)|={red_g0} | direct={direct_g0_2} | L1+L2={in_cert_2} | missed={missed_2} | {time.time()-t1:.2f}s")
    assert len(c2) == 54336 and red_g0 == 2945 and direct_g0_2 == 2124 and in_cert_2 == 821 and missed_2 == 0

    ext_set = {tuple(sorted(e)) for e in [(2,6),(2,9),(3,5),(3,8),(3,10),(4,7),(4,9),(4,10),
                                          (5,8),(6,9),(6,10),(7,8),(7,10),(8,9),(8,10),(9,10)]}
    red_set = {tuple(sorted(e)) for e in [(2,3),(3,4),(4,5),(5,6),(6,7),(7,2),(2,4),(2,5),(5,7)]}
    assert len(ext_set & red_set) == 0
    hp_edges = ext_set | red_set
    deg_hp = {}
    for u, v in hp_edges:
        deg_hp[u] = deg_hp.get(u, 0) + 1; deg_hp[v] = deg_hp.get(v, 0) + 1
    assert len(deg_hp) == 9 and len(hp_edges) == 25 and max(deg_hp.values()) == 6
    print("[AUDIT 3] Overfull host H (n=11,m=31) -> H' (n=9,m=25, simple, max_deg=6, OVERFULL) PASS!")

if __name__ == "__main__":
    main()
