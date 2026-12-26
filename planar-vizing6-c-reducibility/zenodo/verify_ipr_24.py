#!/usr/bin/env python3
"""
Independent Python verifier for the FULL IPR Reduction Theorem (all 24/24
non-isomorphic boundary-degree patterns, 64/64 degree assignments in {5,6}^6,
under the single reducer C'_{24,25,57}). Zero code shared with C++.
"""
import time

def canon_key(cols): return tuple(sorted(cols))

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

def enumerate_canon_py(b_sizes):
    nb = len(b_sizes)
    out = []
    cols = [0] * 6
    def rec(idx):
        if idx == nb: out.append(tuple(sorted(cols))); return
        groups, val_to_g = [], {}
        for c in range(6):
            v = cols[c]
            if v not in val_to_g: val_to_g[v] = len(groups); groups.append([])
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

def all_partial_matchings(m):
    def rec(avail):
        if not avail: yield []; return
        first, rest = avail[0], avail[1:]
        yield from rec(rest)
        for idx, j in enumerate(rest):
            sub = rest[:idx] + rest[idx+1:]
            for pm in rec(sub): yield [(first, j)] + pm
    yield from rec(list(range(m)))

def main():
    t0 = time.time()
    adj_e = [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,5),(1,6),(1,7),
             (2,3),(3,4),(4,5),(5,6),(6,7),(7,2)]
    adj_bv = [2,3,4,5,6,7]
    red_e = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,2),(0,3),(3,5)]

    certs_by_b = {}
    with open("cert_ipr_all24.txt") as f:
        for line in f:
            line = line.strip()
            if not line: continue
            parts = [p.strip() for p in line.split('|')]
            bs = tuple(int(x) for x in parts[0].split(','))
            cols = tuple(int(x) for x in parts[1].split(','))
            lev = int(parts[2].split('=')[1])
            ab = tuple(int(x) for x in parts[3].split('=')[1].split(','))
            certs_by_b.setdefault(bs, {})[cols] = (lev, ab)

    perms = [(0,1,2,3,4,5),(0,5,4,3,2,1),(3,2,1,0,5,4),(3,4,5,0,1,2)]
    d_int = (4,3,3,4,3,3)
    pats = sorted({min(tuple((5 if (m >> p[i]) & 1 else 6) for i in range(6)) for p in perms) for m in range(64)})
    assert len(pats) == 24

    g0_cache = {}
    def in_g0(cols):
        if cols in g0_cache: return g0_cache[cols]
        vm = key_to_vmasks(cols, 6)
        u = [0]*8
        for j, bv in enumerate(adj_bv): u[bv] = vm[j]
        res = can_color_py(8, adj_e, u)
        g0_cache[cols] = res
        return res

    l1_cache = {}
    def in_g0_or_l1(k):
        if in_g0(k): return True
        if k in l1_cache: return l1_cache[k]
        for a in range(6):
            for b in range(a + 1, 6):
                if k[a] == k[b]: continue
                diff = k[a] ^ k[b]
                ex = [i for i in range(6) if (diff >> i) & 1]
                m = len(ex)
                if m <= 1: continue
                wcuts = []
                for xm in range(1, (1 << m) - 1):
                    fb = 0
                    for ei in range(m):
                        if (xm >> ei) & 1: fb |= (1 << ex[ei])
                    nc = list(k); nc[a] ^= fb; nc[b] ^= fb
                    if in_g0(canon_key(nc)): wcuts.append(xm)
                if wcuts and all(any(all(((xm >> u) & 1) == ((xm >> v) & 1) for u, v in pm) for xm in wcuts)
                                 for pm in all_partial_matchings(m)):
                    l1_cache[k] = True; return True
        l1_cache[k] = False; return False

    tot_canon = tot_red = tot_g0 = tot_l1 = tot_l2 = 0
    for pat in pats:
        bs = tuple(pat[i] - d_int[i] for i in range(6))
        all_c = enumerate_canon_py(bs)
        tot_canon += len(all_c)
        cdict = certs_by_b.get(bs, {})
        for k in all_c:
            vm = key_to_vmasks(k, 6)
            if not can_color_py(6, red_e, vm): continue
            tot_red += 1
            if k not in cdict:
                assert in_g0(k), f"Missed state {k} in pat {pat}"
                tot_g0 += 1
            else:
                lev, (a, b) = cdict[k]
                diff = k[a] ^ k[b]
                ex = [i for i in range(6) if (diff >> i) & 1]
                m = len(ex)
                wcuts = []
                for xm in range(1, (1 << m) - 1):
                    fb = 0
                    for ei in range(m):
                        if (xm >> ei) & 1: fb |= (1 << ex[ei])
                    nc = list(k); nc[a] ^= fb; nc[b] ^= fb
                    nk = canon_key(nc)
                    ok = in_g0(nk) if lev == 1 else in_g0_or_l1(nk)
                    if ok: wcuts.append(xm)
                assert all(any(all(((xm >> u) & 1) == ((xm >> v) & 1) for u, v in pm) for xm in wcuts)
                           for pm in all_partial_matchings(m)), f"FAIL cert {k} lev={lev} pat={pat}"
                if lev == 1: tot_l1 += 1
                elif lev == 2: tot_l2 += 1

    print(f"ALL 24/24 PATTERNS (64/64 DEGREE ASSIGNMENTS) 100% INDEPENDENTLY VERIFIED!")
    print(f"  total_canon={tot_canon} | total_|G0(redA)|={tot_red} | direct_G0={tot_g0} | L1={tot_l1} | L2={tot_l2} | missed=0 | {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
