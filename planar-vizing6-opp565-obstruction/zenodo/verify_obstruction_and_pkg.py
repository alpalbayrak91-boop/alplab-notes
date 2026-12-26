#!/usr/bin/env python3
"""
Independent zero-shared-code verifier for the Opposite 5-6-5 Obstruction and
C96*/C110* Class-1 Decomposition companion archive (python -O safe, zero assert):

1. Verifies T_565_int D(C') <= 2 topological-parity obstruction across all 64
   non-crossing boundary identification partitions (124 Euler-feasible (P, V')
   pairs, 228 Euler-feasible (P, V', m_d) sub-disk allocations, 0 real planar
   reducers for V' in {5, 7, 9}), 0 unmerged V'=9, E'=16 reducers, and the
   unique unmerged saturated-boundary V'=10, E'=18 (D=4, interior degrees 4, 4)
   disk-planar reducer admitting a shared-missing-color 6-coloring with mm in {4, 6}.
2. Verifies the minimal failing mm=4 boundary witness (0xc080806f5c3f) on
   V9_E15_k3_s28_2, all 4 uncertified mm <= 2 little-endian pack_cols witnesses
   of T_565_int (0x8080807f6d5e, 0x8080807c6f5f, 0xfbfbc8040404, 0xfbfac9040404),
   and exact 6-criticality (host UNSAT + 43/43 single-edge deletions 6-colorable)
   of the overfull host H(15, 43).
3. Verifies graph6 decoding, planarity, CW rotation systems <-> oriented triangles,
   Euler characteristic V - E + F = 2, zero separating 3-cycles, explicit planar
   duality dual(G) ~= F, IPR + Theorems 4 & 5, proper 6-edge-colorings, proper
   3-edge-colored planar bridgeless subcubic partitions E(H1) u+ E(H2) = E(G),
   O(3) Schoenflies automorphism groups (D_6d on C96*, chiral D_3 on C110*), and
   V_5 opposite-5-6-5 chain graphs in c96_c110_class1_package.json.
"""
from __future__ import annotations

import itertools
import json
import math
import os
from typing import Dict, List, Optional, Sequence, Set, Tuple

import networkx as nx
from networkx.algorithms import isomorphism

try:
    from pysat.solvers import Cadical153  # type: ignore
    HAS_CADICAL = True
except ImportError:
    Cadical153 = None  # type: ignore
    HAS_CADICAL = False

HERE = os.path.dirname(os.path.abspath(__file__))
B = [2, 2, 3, 3, 2, 2, 3, 3]
CAP = [6 - b for b in B]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def pack_cols_le(cols: Sequence[int]) -> int:
    require(len(cols) == 6, f"Expected 6 column bytes, got {len(cols)}")
    sc = sorted(int(x) for x in cols)
    for x in sc:
        require(0 <= x <= 0xFF, f"Column byte out of range: {x}")
    return sum(sc[i] << (8 * i) for i in range(6))


def solve_6_edge_coloring(
    num_vertices: int,
    edges: Sequence[Tuple[int, int]],
    preblocked_vertex_colors: Optional[Dict[int, Set[int]]] = None,
    forbidden_edge_colors: Optional[Dict[int, Set[int]]] = None,
) -> Optional[List[int]]:
    """
    Solve proper 6-edge-coloring on `edges` using matching-capacity pruning and
    Cadical153 when available (or symmetry-broken exact MRV backtracking fallback),
    returning the 6-coloring list or None.
    """
    m = len(edges)
    blocked_v = {v: set() for v in range(num_vertices)}
    if preblocked_vertex_colors:
        for v, cs in preblocked_vertex_colors.items():
            blocked_v[v].update(cs)
    forb_e = {idx: set() for idx in range(m)}
    if forbidden_edge_colors:
        for idx, cs in forbidden_edge_colors.items():
            forb_e[idx].update(cs)

    avail_v = [sum(1 for v in range(num_vertices) if c not in blocked_v[v]) for c in range(6)]
    if m > sum(a // 2 for a in avail_v):
        return None

    no_preconstraints = (
        all(len(cs) == 0 for cs in blocked_v.values())
        and all(len(cs) == 0 for cs in forb_e.values())
    )
    inc: Dict[int, List[int]] = {v: [] for v in range(num_vertices)}
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)
    if any(len(es) + len(blocked_v[v]) > 6 for v, es in inc.items()):
        return None

    pinned_edges: Dict[int, int] = {}
    if no_preconstraints and m > 0:
        v_star = max(range(num_vertices), key=lambda v: len(inc[v]))
        for c_idx, e_idx in enumerate(inc[v_star]):
            pinned_edges[e_idx] = c_idx

    if HAS_CADICAL:
        with Cadical153() as solver:
            for e in range(m):
                if e in pinned_edges:
                    allowed = [pinned_edges[e]]
                else:
                    allowed = [
                        c for c in range(6)
                        if c not in blocked_v[edges[e][0]]
                        and c not in blocked_v[edges[e][1]]
                        and c not in forb_e[e]
                    ]
                if not allowed:
                    return None
                solver.add_clause([e * 6 + c + 1 for c in allowed])
                for c in range(6):
                    if c not in allowed:
                        solver.add_clause([-(e * 6 + c + 1)])
                for c1 in range(6):
                    for c2 in range(c1 + 1, 6):
                        solver.add_clause([-(e * 6 + c1 + 1), -(e * 6 + c2 + 1)])
            for es in inc.values():
                for i in range(len(es)):
                    for j in range(i + 1, len(es)):
                        for c in range(6):
                            solver.add_clause([-(es[i] * 6 + c + 1), -(es[j] * 6 + c + 1)])
            if not solver.solve():
                return None
            model = set(solver.get_model())
            out = []
            for e in range(m):
                cs = [c for c in range(6) if (e * 6 + c + 1) in model]
                require(len(cs) == 1, f"Invalid SAT assignment on edge {e}: {cs}")
                out.append(cs[0])
            return out

    used_mask = [0] * num_vertices
    for v, cs in blocked_v.items():
        for c in cs:
            used_mask[v] |= (1 << c)
    forb_mask = [0] * m
    for e, cs in forb_e.items():
        for c in cs:
            forb_mask[e] |= (1 << c)
    assign = [-1] * m
    rem = set(range(m))
    for e_idx, c_idx in pinned_edges.items():
        u, v = edges[e_idx]
        bit = 1 << c_idx
        if (used_mask[u] | used_mask[v] | forb_mask[e_idx]) & bit:
            return None
        used_mask[u] |= bit
        used_mask[v] |= bit
        avail_v[c_idx] -= 2
        assign[e_idx] = c_idx
        rem.remove(e_idx)

    def bt() -> bool:
        if not rem:
            return True
        if len(rem) > sum(a // 2 for a in avail_v):
            return False
        best_e = -1
        best_av = 0
        best_cnt = 7
        for e in rem:
            u, v = edges[e]
            av = 0x3F & ~(used_mask[u] | used_mask[v] | forb_mask[e])
            cnt = av.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt
                best_e = e
                best_av = av
                if cnt == 1:
                    break
        rem.remove(best_e)
        u, v = edges[best_e]
        av = best_av
        while av:
            lsb = av & -av
            c = lsb.bit_length() - 1
            av ^= lsb
            used_mask[u] |= lsb
            used_mask[v] |= lsb
            avail_v[c] -= 2
            assign[best_e] = c
            if bt():
                return True
            assign[best_e] = -1
            avail_v[c] += 2
            used_mask[u] ^= lsb
            used_mask[v] ^= lsb
        rem.add(best_e)
        return False

    return assign if bt() else None


def verify_proper_edge_coloring(
    num_vertices: int,
    edges: Sequence[Tuple[int, int]],
    colors: Sequence[int],
    allowed_colors: Set[int],
    preblocked_vertex_colors: Optional[Dict[int, Set[int]]] = None,
) -> List[Set[int]]:
    require(len(edges) == len(colors), f"Edge/color length mismatch: {len(edges)} vs {len(colors)}")
    used: List[Set[int]] = [set() for _ in range(num_vertices)]
    if preblocked_vertex_colors:
        for v, cs in preblocked_vertex_colors.items():
            used[v].update(cs)
    for (u, v), c in zip(edges, colors):
        require(isinstance(c, int) and c in allowed_colors, f"Illegal edge color {c} on ({u}, {v})")
        require(c not in used[u] and c not in used[v], f"Color collision {c} at edge ({u}, {v})")
        used[u].add(c)
        used[v].add(c)
    return used


def verify_zero_d_le_2_and_even_d4_planar_reducers() -> None:
    # 1. Unmerged V'=9, E'=16 inside 8-gon disk
    ring9 = (
        [(9 + r, 9 + (r + 1) % 8) for r in range(8)]
        + [(17, 9 + r) for r in range(8)]
        + [(r, 9 + r) for r in range(8)]
    )
    c8 = [(i, (i + 1) % 8) for i in range(8)]
    all_chords = [(i, j) for i in range(8) for j in range(i + 2, 8) if not (i == 0 and j == 7)]
    e16_cnt = 0
    for smask in range(256):
        k = smask.bit_count()
        if k > 6:
            continue
        deg = [2 + ((smask >> i) & 1) for i in range(8)]
        if any(deg[i] > CAP[i] for i in range(8)):
            continue
        spokes = [(8, i) for i in range(8) if (smask >> i) & 1]

        def bt9(idx: int, chosen: List[Tuple[int, int]]) -> None:
            nonlocal e16_cnt
            tot = 8 + k + len(chosen)
            if tot == 16:
                if nx.check_planarity(nx.Graph(ring9 + c8 + spokes + chosen))[0]:
                    e16_cnt += 1
                return
            if idx == len(all_chords):
                return
            a, b = all_chords[idx]
            if deg[a] < CAP[a] and deg[b] < CAP[b]:
                if not any((a < c < b < d) or (c < a < d < b) for c, d in chosen):
                    deg[a] += 1
                    deg[b] += 1
                    chosen.append((a, b))
                    bt9(idx + 1, chosen)
                    chosen.pop()
                    deg[a] -= 1
                    deg[b] -= 1
            bt9(idx + 1, chosen)

        bt9(0, [])
    require(e16_cnt == 0, f"Expected 0 unmerged V'=9, E'=16 reducers, got {e16_cnt}")

    # 2. All 64 non-crossing boundary-identification partitions across V' in {5, 7, 9}
    def is_noncrossing(blocks: Sequence[Sequence[int]]) -> bool:
        for a in range(len(blocks)):
            for b in range(a + 1, len(blocks)):
                for i in blocks[a]:
                    for j in blocks[a]:
                        if i >= j:
                            continue
                        for u in blocks[b]:
                            for v in blocks[b]:
                                if u >= v:
                                    continue
                                if (i < u < j < v) or (u < i < v < j):
                                    return False
        return True

    def valid_block(S: Sequence[int]) -> bool:
        return sum(B[i] for i in S) <= 6 and all(((i + 1) % 8) not in S for i in S)

    parts: List[List[Tuple[int, ...]]] = []

    def gen_parts(idx: int, cur: List[List[int]]) -> None:
        if idx == 8:
            if len(cur) < 8 and all(valid_block(S) for S in cur) and is_noncrossing(cur):
                parts.append([tuple(S) for S in cur])
            return
        for k in range(len(cur)):
            cur[k].append(idx)
            if sum(B[i] for i in cur[k]) <= 6:
                gen_parts(idx + 1, cur)
            cur[k].pop()
        cur.append([idx])
        gen_parts(idx + 1, cur)
        cur.pop()

    gen_parts(0, [])
    require(len(parts) == 64, f"Expected 64 merged non-crossing partitions, got {len(parts)}")

    def extract_subdisks(blk_seq: Sequence[int]) -> List[List[int]]:
        seq = list(blk_seq)
        disks: List[List[int]] = []
        while True:
            found = False
            L = len(seq)
            for span in range(2, L):
                for i in range(L - span):
                    if seq[i] == seq[i + span]:
                        sub = seq[i : i + span]
                        if len(set(sub)) == len(sub):
                            disks.append(sub)
                            seq = seq[: i + 1] + seq[i + span + 1 :]
                            found = True
                            break
                if found:
                    break
            if not found:
                disks.append(seq)
                break
        return disks

    def max_planar_edges_in_disk(L: int, m: int) -> int:
        N = L + m
        if N <= 1:
            return 0
        if N == 2:
            return 1
        return 3 * N - 3 - max(3, L)

    def enum_disk_graphs_min_e(
        D: Sequence[int], m_d: int, max_caps: Sequence[int], min_e: int
    ) -> List[Tuple[int, Tuple[int, ...]]]:
        L = len(D)
        N = L + m_d
        loc_caps = [max_caps[u] for u in D] + [6] * m_d
        ring = (
            [(N + r, N + (r + 1) % L) for r in range(L)]
            + [(N + L, N + r) for r in range(L)]
            + [(r, N + r) for r in range(L)]
        )
        pairs = [(u, v) for u in range(N) for v in range(u + 1, N) if loc_caps[u] > 0 and loc_caps[v] > 0]
        out: List[Tuple[int, Tuple[int, ...]]] = []
        deg = [0] * N

        def bt(idx: int, chosen: List[Tuple[int, int]]) -> None:
            if len(chosen) + (len(pairs) - idx) < min_e:
                return
            if len(chosen) + sum(loc_caps[v] - deg[v] for v in range(N)) // 2 < min_e:
                return
            if idx == len(pairs):
                if len(chosen) >= min_e and nx.check_planarity(nx.Graph(ring + chosen))[0]:
                    out.append((len(chosen), tuple(deg[:L])))
                return
            u, v = pairs[idx]
            if deg[u] < loc_caps[u] and deg[v] < loc_caps[v]:
                deg[u] += 1
                deg[v] += 1
                chosen.append((u, v))
                if len(chosen) % 3 != 0 or nx.check_planarity(nx.Graph(ring + chosen))[0]:
                    bt(idx + 1, chosen)
                chosen.pop()
                deg[u] -= 1
                deg[v] -= 1
            bt(idx + 1, chosen)

        bt(0, [])
        return out

    real_merged = 0
    euler_pv_pairs = 0
    euler_subdisk_allocs = 0
    for P in parts:
        blk = [0] * 8
        for bi, S in enumerate(P):
            for v in S:
                blk[v] = bi
        caps = [6 - sum(B[i] for i in S) for S in P]
        disks = extract_subdisks(blk)
        kP = len(P)
        nD = len(disks)
        for Vp in [5, 7, 9]:
            m_tot = Vp - kP
            if m_tot < 0 or sum(caps) + 6 * m_tot < 2 * (3 * Vp - 11):
                continue
            Ep_need = 3 * Vp - 11
            pv_has_euler = False

            def test_ms(rem: int, di: int, cur_m: List[int]) -> None:
                nonlocal real_merged, euler_subdisk_allocs, pv_has_euler
                if di == nD - 1:
                    ms = cur_m + [rem]
                    ub = [max_planar_edges_in_disk(len(disks[d]), ms[d]) for d in range(nD)]
                    if sum(ub) < Ep_need:
                        return
                    euler_subdisk_allocs += 1
                    pv_has_euler = True
                    dsols = []
                    for d in range(nD):
                        s = enum_disk_graphs_min_e(disks[d], ms[d], caps, Ep_need - (sum(ub) - ub[d]))
                        if not s:
                            return
                        dsols.append(s)
                    for combo in itertools.product(*dsols):
                        if sum(c[0] for c in combo) < Ep_need:
                            continue
                        tdeg = [0] * kP
                        for d, (_, dvec) in enumerate(combo):
                            for j, u in enumerate(disks[d]):
                                tdeg[u] += dvec[j]
                        if all(tdeg[u] <= caps[u] for u in range(kP)):
                            real_merged += 1
                    return
                for x in range(rem + 1):
                    test_ms(rem - x, di + 1, cur_m + [x])

            test_ms(m_tot, 0, [])
            if pv_has_euler:
                euler_pv_pairs += 1

    require(euler_pv_pairs == 124, f"Expected 124 Euler-feasible (P, V') pairs, got {euler_pv_pairs}")
    require(
        euler_subdisk_allocs == 228,
        f"Expected 228 Euler-feasible (P, V', m_d) sub-disk allocations, got {euler_subdisk_allocs}",
    )
    require(real_merged == 0, f"Expected 0 merged D<=2 planar reducers, got {real_merged}")

    # 3. Even-order D(C')=4 unmerged saturated-boundary |V'|=10, |E'|=18 (interior degrees 4, 4):
    #    Boundary degree sum = 16 + 2*|ch| + spokes_8 + spokes_9 = 28 and |E'| = 8 + |ch| + spokes_8 + spokes_9 + e89 = 18
    #    => |ch| = 2 + e89. Verify uniqueness and shared-missing-color 6-coloring with mm(B) in {4, 6}.
    ring10 = (
        [(10 + r, 10 + (r + 1) % 8) for r in range(8)]
        + [(18, 10 + r) for r in range(8)]
        + [(r, 10 + r) for r in range(8)]
    )
    sat_v10_e18: List[List[Tuple[int, int]]] = []

    def enum_noncrossing_chords(idx: int, k_need: int, chosen: List[Tuple[int, int]], deg_b: List[int]) -> List[List[Tuple[int, int]]]:
        if len(chosen) == k_need:
            return [list(chosen)]
        if idx == len(all_chords) or len(chosen) + (len(all_chords) - idx) < k_need:
            return []
        res = []
        a, b = all_chords[idx]
        if deg_b[a] < CAP[a] and deg_b[b] < CAP[b]:
            if not any((a < c < b < d) or (c < a < d < b) for c, d in chosen):
                deg_b[a] += 1
                deg_b[b] += 1
                res.extend(enum_noncrossing_chords(idx + 1, k_need, chosen + [(a, b)], deg_b))
                deg_b[a] -= 1
                deg_b[b] -= 1
        res.extend(enum_noncrossing_chords(idx + 1, k_need, chosen, deg_b))
        return res

    for e89 in (0, 1):
        n_ch = 2 + e89
        for ch in enum_noncrossing_chords(0, n_ch, [], [2] * 8):
            rem = [CAP[i] - 2 for i in range(8)]
            for a, b in ch:
                rem[a] -= 1
                rem[b] -= 1
            if any(r < 0 or r > 2 for r in rem):
                continue
            ones = [i for i in range(8) if rem[i] == 1]
            twos = [i for i in range(8) if rem[i] == 2]
            for mask1 in range(1 << len(ones)):
                s8 = set(twos)
                s9 = set(twos)
                for bit_i, v in enumerate(ones):
                    if (mask1 >> bit_i) & 1:
                        s8.add(v)
                    else:
                        s9.add(v)
                d8 = len(s8) + e89
                d9 = len(s9) + e89
                if d8 < 2 or d9 < 2 or d8 > 6 or d9 > 6:
                    continue
                if (d8, sorted(s8)) < (d9, sorted(s9)):
                    continue
                eds = list(c8) + list(ch) + [(8, v) for v in sorted(s8)] + [(9, v) for v in sorted(s9)]
                if e89:
                    eds.append((8, 9))
                if nx.check_planarity(nx.Graph(ring10 + eds))[0]:
                    sat_v10_e18.append(eds)

    require(
        len(sat_v10_e18) == 1,
        f"Expected unique unmerged saturated-boundary V'=10, E'=18 disk-planar graph, got {len(sat_v10_e18)}",
    )
    v10_edges = sat_v10_e18[0]
    G10 = nx.Graph(v10_edges)
    require(
        sorted([G10.degree(8), G10.degree(9)]) == [4, 4],
        f"Expected interior degrees (4, 4) on unique V'=10, E'=18 graph, got {[G10.degree(8), G10.degree(9)]}",
    )
    col10 = solve_6_edge_coloring(10, v10_edges, preblocked_vertex_colors={8: {0}, 9: {0}})
    require(col10 is not None, "Unique V'=10, E'=18 (4,4) graph failed shared-missing-color 6-coloring")
    used10 = verify_proper_edge_coloring(10, v10_edges, col10, set(range(6)))
    require(0 not in used10[8] and 0 not in used10[9], "Color 0 not simultaneously missing at u_8 and u_9")
    cols10 = [0] * 6
    for i in range(8):
        free_i = set(range(6)) - used10[i]
        require(len(free_i) == B[i], f"Boundary vertex {i} free-color count {len(free_i)} != {B[i]}")
        for c in free_i:
            cols10[c] |= (1 << i)
    mm10 = sum(1 for c in range(6) if cols10[c].bit_count() % 2 == 0)
    require(mm10 in (4, 6), f"Expected mm in {{4, 6}} on V'=10, E'=18 witness, got mm={mm10}")

    print(
        "[PASS] 0 unmerged V'=9,E'=16; 0/64 merged D(C')<=2 planar reducers "
        "(124 Euler-feasible (P,V') pairs, 228 sub-disk allocations); "
        f"unique V'=10,E'=18 (4,4) D=4 witness verified (mm={mm10})."
    )


def verify_witnesses_and_class1_pkg() -> None:
    with open(os.path.join(HERE, "t565_int_witnesses.json"), encoding="utf-8") as f:
        wit = json.load(f)

    verdict = wit["c_reducer_scan_verdict"]
    require(verdict["merged_noncrossing_partitions_tested"] == 64, "JSON partitions count != 64")
    require(verdict["merged_euler_feasible_P_Vp_pairs"] == 124, "JSON Euler (P,V') count != 124")
    require(verdict["merged_euler_feasible_subdisk_allocations"] == 228, "JSON Euler allocations != 228")
    require(verdict["unmerged_V9_E15_D4_count"] == 30, "JSON V9_E15 count != 30")
    require(verdict["unmerged_V9_E15_consecutive_spoke_count"] == 30, "JSON consecutive-spoke V9_E15 count != 30")

    # 1. Verify minimal mm=4 failing witness 0xc080806f5c3f on V9_E15_k3_s28_2
    bw = wit["first_failing_witnesses"]["best_V9_E15_reducer"]
    require(bw["name"] == "V9_E15_k3_s28_2", f"Unexpected best reducer name: {bw['name']}")
    require(bw["G0_canonical_mm_gt_2_trapped_orbits"] == 391122, "Expected 391122 canonical mm>2 orbits")
    edges9 = [tuple(e) for e in bw["edges_on_0_7_and_u8"]]
    require(len(edges9) == 15, f"Expected 15 edges on V9_E15_k3_s28_2, got {len(edges9)}")
    ring9 = (
        [(9 + r, 9 + (r + 1) % 8) for r in range(8)]
        + [(17, 9 + r) for r in range(8)]
        + [(r, 9 + r) for r in range(8)]
    )
    require(nx.check_planarity(nx.Graph(ring9 + edges9))[0], "V9_E15_k3_s28_2 is not disk-planar")
    mw = bw["minimal_mm4_failing_orbit"]
    ecols = mw["reducer_15_edge_coloring"]
    used9 = verify_proper_edge_coloring(9, edges9, ecols, set(range(6)))
    B_sets = mw["realized_B_0_to_7"]
    require(len(B_sets) == 8, "Expected 8 boundary color sets")
    for i in range(8):
        bset = set(B_sets[i])
        require(len(bset) == len(B_sets[i]) == B[i], f"Invalid B_sets[{i}] size")
        require(all(isinstance(c, int) and 0 <= c < 6 for c in bset), f"Color out of range in B_sets[{i}]")
        require(used9[i].isdisjoint(bset), f"Boundary/internal color overlap at boundary index {i}")
    cols = [0] * 6
    for i in range(8):
        for c in B_sets[i]:
            cols[c] |= (1 << i)
    mm = sum(1 for c in range(6) if cols[c].bit_count() % 2 == 0)
    require(mm == 4, f"Expected mm=4, got {mm}")
    sc = sorted(cols)
    require([f"0x{x:02x}" for x in sc] == mw["canonical_cols_hex"], "canonical_cols_hex mismatch on mm=4 witness")
    key = pack_cols_le(cols)
    require(f"0x{key:012x}" == mw["packed_key_hex"] == "0xc080806f5c3f", "mm=4 witness key mismatch")

    # 2. Verify all 4 uncertified mm <= 2 little-endian pack_cols witnesses of T_565_int
    t565_edges = [tuple(e) for e in wit["edges"]]
    require(len(t565_edges) == 22, "Expected 22 edges in T_565_int")
    bverts = wit["boundary_vertices_cw"]
    require(bverts == [3, 4, 5, 6, 7, 8, 9, 10], f"Unexpected boundary_vertices_cw: {bverts}")

    uncert_groups = [
        ("minimal_uncertified_mm_le_2_orbits_by_le_packed_key", ["0x8080807f6d5e", "0x8080807c6f5f"]),
        ("lex_first_canonical_cols_uncertified_mm_le_2_orbits", ["0xfbfbc8040404", "0xfbfac9040404"]),
    ]
    for group_key, exp_hexes in uncert_groups:
        entries = wit["first_failing_witnesses"][group_key]
        require(len(entries) == 2, f"Expected 2 entries in {group_key}")
        got_hexes = [e["packed_key_hex"] for e in entries]
        require(got_hexes == exp_hexes, f"{group_key} keys {got_hexes} != {exp_hexes}")
        for ent_w in entries:
            b07 = ent_w["B_0_to_7"]
            require(len(b07) == 8, f"Invalid B_0_to_7 length in {ent_w['packed_key_hex']}")
            wcols = [0] * 6
            preblock: Dict[int, Set[int]] = {}
            for i in range(8):
                bs = set(b07[i])
                require(len(bs) == len(b07[i]) == B[i], f"Invalid B[{i}] size in {ent_w['packed_key_hex']}")
                require(all(isinstance(c, int) and 0 <= c < 6 for c in bs), "Color out of range")
                preblock[bverts[i]] = bs
                for c in bs:
                    wcols[c] |= (1 << i)
            wmm = sum(1 for c in range(6) if wcols[c].bit_count() % 2 == 0)
            require(wmm == ent_w["mm"], f"mm mismatch on {ent_w['packed_key_hex']}: {wmm} != {ent_w['mm']}")
            wsc = sorted(wcols)
            require(
                [f"0x{x:02x}" for x in wsc] == ent_w["canonical_cols_hex"],
                f"canonical_cols_hex mismatch on {ent_w['packed_key_hex']}",
            )
            wkey = pack_cols_le(wcols)
            require(
                f"0x{wkey:012x}" == ent_w["packed_key_hex"],
                f"Little-endian pack_cols mismatch on {ent_w['packed_key_hex']}: got 0x{wkey:012x}",
            )
            ext_sol = solve_6_edge_coloring(11, t565_edges, preblocked_vertex_colors=preblock)
            require(ext_sol is None, f"Uncertified witness {ent_w['packed_key_hex']} unexpectedly extended to T_565_int!")

    # 3. Verify H(15, 43) overfull 6-critical host (UNSAT itself + 43/43 edge deletions 6-colorable)
    extra_edges = [tuple(e) for e in wit["first_failing_witnesses"]["overfull_6_critical_host_H15_43"]["extra_21_edges"]]
    require(len(extra_edges) == 21, f"Expected 21 extra edges in H(15,43), got {len(extra_edges)}")
    h_edges = t565_edges + extra_edges
    H = nx.Graph(h_edges)
    require(H.number_of_nodes() == 15 and H.number_of_edges() == 43, "H(15,43) order/size mismatch")
    require(max(dict(H.degree()).values()) == 6, "H(15,43) max degree != 6")
    require(H.number_of_edges() > 6 * (H.number_of_nodes() // 2), "H(15,43) is not overfull")
    full_h_sol = solve_6_edge_coloring(15, list(H.edges()))
    require(full_h_sol is None, "Full H(15, 43) unexpectedly solved as 6-edge-colorable!")
    elist = list(H.edges())
    for skip in range(43):
        sub = [e for idx, e in enumerate(elist) if idx != skip]
        sub_sol = solve_6_edge_coloring(15, sub)
        require(sub_sol is not None, f"H(15, 43) - e_{skip} is not 6-edge-colorable")
        verify_proper_edge_coloring(15, sub, sub_sol, set(range(6)))

    print(
        "[PASS] Minimal mm=4 witness 0xc080806f5c3f, 4 little-endian uncertified mm<=2 witnesses, "
        "and H(15, 43) (UNSAT + 43/43 6-criticality) verified."
    )

    # 4. Verify C96* and C110* Class-1 package (duality, Euler=2, 3-colorings, O(3) symmetries)
    with open(os.path.join(HERE, "c96_c110_class1_package.json"), encoding="utf-8") as f:
        pkg = json.load(f)

    def perm_order(p: Dict[int, int]) -> int:
        vis: Set[int] = set()
        ord_lcm = 1
        for u in p:
            if u in vis:
                continue
            cur = u
            clen = 0
            while cur not in vis:
                vis.add(cur)
                cur = p[cur]
                clen += 1
            ord_lcm = math.lcm(ord_lcm, clen)
        return ord_lcm

    def canon_tri(tri: Sequence[int]) -> Tuple[int, int, int]:
        a, b, c = int(tri[0]), int(tri[1]), int(tri[2])
        m = min(a, b, c)
        if m == a:
            return (a, b, c)
        if m == b:
            return (b, c, a)
        return (c, a, b)

    specs = [
        (
            "C96_star_n50",
            50,
            144,
            96,
            0,
            12,
            [0, 0, 0, 2, 2, 8],
            {1: 1, 2: 7, 3: 2, 6: 2},
            {2: 6, 4: 2, 12: 4},
            (1, 24),
        ),
        (
            "C110_star_n57",
            57,
            165,
            110,
            3,
            9,
            [1, 1, 1, 3, 3, 3],
            {1: 1, 2: 3, 3: 2},
            {},
            (3, 15),
        ),
    ]

    for (
        key_name,
        exp_n,
        exp_m,
        exp_f,
        exp_d2_h1,
        exp_d2_h2,
        exp_missing,
        exp_pres_orders,
        exp_rev_orders,
        exp_v5_comp_edges,
    ) in specs:
        ent = pkg[key_name]
        G = nx.from_graph6_bytes(ent["graph6_triangulation_G"].encode("ascii"))
        F = nx.from_graph6_bytes(ent["graph6_fullerene_dual_F"].encode("ascii"))
        require(G.number_of_nodes() == exp_n == ent["n"], f"{key_name}: |V(G)| mismatch")
        require(G.number_of_edges() == exp_m == ent["m"] == 3 * exp_n - 6, f"{key_name}: |E(G)| mismatch")
        require(F.number_of_nodes() == exp_f == ent["num_faces"] == 2 * exp_n - 4, f"{key_name}: |V(F)| mismatch")
        require(F.number_of_edges() == exp_m, f"{key_name}: |E(F)| != {exp_m}")
        require(all(d == 3 for _, d in F.degree()), f"{key_name}: Fullerene dual F is not 3-regular")
        require(nx.is_connected(G) and nx.is_connected(F), f"{key_name}: G or F disconnected")
        require(nx.check_planarity(G)[0] and nx.check_planarity(F)[0], f"{key_name}: G or F non-planar")

        rot = {int(k): [int(w) for w in v] for k, v in ent["rotation_system_cw"].items()}
        require(set(rot.keys()) == set(range(exp_n)), f"{key_name}: rotation_system_cw vertex keys mismatch")
        v5_nodes = [u for u in range(exp_n) if G.degree(u) == 5]
        v6_nodes = [u for u in range(exp_n) if G.degree(u) == 6]
        require(len(v5_nodes) == 12 and len(v5_nodes) + len(v6_nodes) == exp_n, f"{key_name}: non-(5,6) degrees")

        v5_chain = nx.Graph()
        v5_chain.add_nodes_from(v5_nodes)
        rot_pos: Dict[Tuple[int, int], int] = {}
        for u in range(exp_n):
            ru = rot[u]
            require(len(ru) == G.degree(u) and set(ru) == set(G.neighbors(u)), f"{key_name}: rot[{u}] != N_G({u})")
            for idx_w, w in enumerate(ru):
                rot_pos[(u, w)] = idx_w
            if G.degree(u) == 5:
                require(all(G.degree(w) == 6 for w in ru), f"{key_name}: IPR violated at 5-vertex {u}")
            else:
                p5 = [i for i, w in enumerate(ru) if G.degree(w) == 5]
                require(
                    len(p5) <= 2 and (len(p5) < 2 or p5[1] - p5[0] == 3),
                    f"{key_name}: Theorems 4 & 5 violated at 6-vertex {u} (p5={p5})",
                )
                if len(p5) == 2:
                    v5_chain.add_edge(ru[p5[0]], ru[p5[1]])

        require(
            nx.number_connected_components(v5_chain) == exp_v5_comp_edges[0]
            and v5_chain.number_of_edges() == exp_v5_comp_edges[1],
            f"{key_name}: unexpected V5 opp-565 chain structure",
        )

        visited_darts: Set[Tuple[int, int]] = set()
        dart_to_face: Dict[Tuple[int, int], int] = {}
        extracted_tris: List[Tuple[int, int, int]] = []
        for u in range(exp_n):
            for v in rot[u]:
                if (u, v) in visited_darts:
                    continue
                cyc_verts: List[int] = []
                cu, cv = u, v
                while (cu, cv) not in visited_darts:
                    visited_darts.add((cu, cv))
                    cyc_verts.append(cu)
                    prev_idx = (rot_pos[(cv, cu)] - 1) % len(rot[cv])
                    cu, cv = cv, rot[cv][prev_idx]
                require((cu, cv) == (u, v), f"{key_name}: non-closed dart cycle starting at ({u}, {v})")
                require(len(cyc_verts) == 3, f"{key_name}: non-triangular face {cyc_verts} in rotation system")
                fid = len(extracted_tris)
                a, b, c = cyc_verts
                dart_to_face[(a, b)] = fid
                dart_to_face[(b, c)] = fid
                dart_to_face[(c, a)] = fid
                extracted_tris.append(canon_tri(cyc_verts))

        require(len(visited_darts) == 2 * exp_m, f"{key_name}: dart count {len(visited_darts)} != {2 * exp_m}")
        require(len(extracted_tris) == exp_f, f"{key_name}: extracted face count {len(extracted_tris)} != {exp_f}")
        require(exp_n - exp_m + len(extracted_tris) == 2, f"{key_name}: Euler characteristic V - E + F != 2")

        json_tris = [canon_tri(t) for t in ent["oriented_triangles_cw"]]
        require(len(json_tris) == exp_f and len(set(json_tris)) == exp_f, f"{key_name}: duplicate/missing JSON triangles")
        require(
            set(extracted_tris) == set(json_tris),
            f"{key_name}: rotation_system_cw faces do not match oriented_triangles_cw 1-to-1",
        )

        total_g_triangles = sum(nx.triangles(G).values()) // 3
        require(
            total_g_triangles == exp_f,
            f"{key_name}: separating 3-cycle detected ({total_g_triangles} triangles vs {exp_f} faces)",
        )

        dual_G = nx.Graph()
        dual_G.add_nodes_from(range(exp_f))
        for u, v in G.edges():
            f1 = dart_to_face[(u, v)]
            f2 = dart_to_face[(v, u)]
            require(f1 != f2 and not dual_G.has_edge(f1, f2), f"{key_name}: non-simple dual edge ({f1}, {f2})")
            dual_G.add_edge(f1, f2)
        require(
            dual_G.number_of_nodes() == exp_f and dual_G.number_of_edges() == exp_m,
            f"{key_name}: dual_G size mismatch",
        )
        require(nx.is_isomorphic(dual_G, F), f"{key_name}: dual(G) is NOT isomorphic to graph6_fullerene_dual_F")

        w6 = ent["witness_6_edge_coloring"]
        require(len(w6) == exp_m, f"{key_name}: witness_6_edge_coloring length {len(w6)} != {exp_m}")
        master_col: Dict[Tuple[int, int], int] = {}
        w6_edges: List[Tuple[int, int]] = []
        w6_cols: List[int] = []
        for u_raw, v_raw, c_raw in w6:
            u, v, c = int(u_raw), int(v_raw), int(c_raw)
            require(G.has_edge(u, v), f"{key_name}: colored non-edge ({u}, {v})")
            ekey = (min(u, v), max(u, v))
            require(ekey not in master_col, f"{key_name}: duplicate edge {ekey} in witness_6_edge_coloring")
            master_col[ekey] = c
            w6_edges.append(ekey)
            w6_cols.append(c)
        require(len(master_col) == exp_m, f"{key_name}: master_col does not cover all {exp_m} edges")
        used_g = verify_proper_edge_coloring(exp_n, w6_edges, w6_cols, set(range(6)))
        missing_counts = [sum(1 for u in range(exp_n) if c not in used_g[u]) for c in range(6)]
        require(
            missing_counts == exp_missing == ent["missing_color_counts_m0_m5"],
            f"{key_name}: missing_color_counts mismatch ({missing_counts} vs {exp_missing})",
        )

        sp = ent["class1_subcubic_split"]
        h1_allowed = set(sp["H1_colors"])
        h2_allowed = set(sp["H2_colors"])
        require(h1_allowed == {0, 1, 2} and h2_allowed == {3, 4, 5}, f"{key_name}: unexpected H1/H2 color partition")

        h1_edges: List[Tuple[int, int]] = []
        h1_cols: List[int] = []
        for u_raw, v_raw, c_raw in sp["H1_colored_edges"]:
            ekey = (min(int(u_raw), int(v_raw)), max(int(u_raw), int(v_raw)))
            c = int(c_raw)
            require(master_col.get(ekey) == c, f"{key_name}: H1 edge {ekey} color {c} != master {master_col.get(ekey)}")
            h1_edges.append(ekey)
            h1_cols.append(c)

        h2_edges: List[Tuple[int, int]] = []
        h2_cols: List[int] = []
        for u_raw, v_raw, c_raw in sp["H2_colored_edges"]:
            ekey = (min(int(u_raw), int(v_raw)), max(int(u_raw), int(v_raw)))
            c = int(c_raw)
            require(master_col.get(ekey) == c, f"{key_name}: H2 edge {ekey} color {c} != master {master_col.get(ekey)}")
            h2_edges.append(ekey)
            h2_cols.append(c)

        h1_set = set(h1_edges)
        h2_set = set(h2_edges)
        require(
            len(h1_set) == len(h1_edges) and len(h2_set) == len(h2_edges),
            f"{key_name}: duplicate edge inside H1 or H2",
        )
        require(
            h1_set.isdisjoint(h2_set) and (h1_set | h2_set) == set(master_col.keys()),
            f"{key_name}: H1 and H2 do not form a disjoint exact partition of E(G)",
        )
        verify_proper_edge_coloring(exp_n, h1_edges, h1_cols, h1_allowed)
        verify_proper_edge_coloring(exp_n, h2_edges, h2_cols, h2_allowed)

        H1 = nx.Graph()
        H1.add_nodes_from(range(exp_n))
        H1.add_edges_from(h1_edges)
        H2 = nx.Graph()
        H2.add_nodes_from(range(exp_n))
        H2.add_edges_from(h2_edges)

        require(nx.check_planarity(H1)[0] and nx.check_planarity(H2)[0], f"{key_name}: H1 or H2 non-planar")
        require(nx.is_connected(H1) and nx.is_connected(H2), f"{key_name}: H1 or H2 disconnected")
        require(
            max(dict(H1.degree()).values()) <= 3 and max(dict(H2.degree()).values()) <= 3,
            f"{key_name}: H1 or H2 exceeds degree 3",
        )
        require(
            len(list(nx.bridges(H1))) == 0 and len(list(nx.bridges(H2))) == 0,
            f"{key_name}: bridge detected in H1 or H2",
        )
        require(
            list(dict(H1.degree()).values()).count(2) == exp_d2_h1 == sp["H1_degree2_count"],
            f"{key_name}: H1 degree-2 count mismatch",
        )
        require(
            list(dict(H2.degree()).values()).count(2) == exp_d2_h2 == sp["H2_degree2_count"],
            f"{key_name}: H2 degree-2 count mismatch",
        )

        pres_orders: Dict[int, int] = {}
        rev_orders: Dict[int, int] = {}
        for aut in isomorphism.GraphMatcher(G, G).isomorphisms_iter():
            all_pres = True
            all_rev = True
            for u in range(exp_n):
                mapped = [aut[w] for w in rot[u]]
                target = rot[aut[u]]
                d_len = len(target)
                s0 = target.index(mapped[0])
                if any(target[(s0 + k) % d_len] != mapped[k] for k in range(d_len)):
                    all_pres = False
                if any(target[(s0 - k) % d_len] != mapped[k] for k in range(d_len)):
                    all_rev = False
            require(all_pres ^ all_rev, f"{key_name}: automorphism neither globally orientation-preserving nor reversing")
            ord_k = perm_order(aut)
            if all_pres:
                pres_orders[ord_k] = pres_orders.get(ord_k, 0) + 1
            else:
                rev_orders[ord_k] = rev_orders.get(ord_k, 0) + 1

        require(
            pres_orders == exp_pres_orders and rev_orders == exp_rev_orders,
            f"{key_name}: O(3) automorphism order spectrum mismatch (pres={pres_orders}, rev={rev_orders})",
        )

    print(
        "[PASS] C96* (n=50, D_6d, |Aut|=24, dual(G)~=F, 0-defect Tait-pair) and "
        "C110* (n=57, chiral D_3, |Aut|=6, dual(G)~=F, 3-defect Class-1 split) verified."
    )


if __name__ == "__main__":
    verify_zero_d_le_2_and_even_d4_planar_reducers()
    verify_witnesses_and_class1_pkg()
    print("=== ALL OPP565 OBSTRUCTION AND CLASS-1 VERIFIERS PASSED ===")
