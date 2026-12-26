#!/usr/bin/env python3
"""Independent brute-force verification for the X-ladder cubic graphs G_M.

For M >= 1, V(G_M) = {0, ..., M - 1} x {0, 1, 2, 3} (4M vertices, 6M edges) with:
  - block K_{2,2} edges: (i, a) -- (i, b) for a in {0, 1}, b in {2, 3}
  - inter-block wires  : (i, 2) -- (i + 1, 0) and (i, 3) -- (i + 1, 1) for 0 <= i < M - 1
  - end caps           : (0, 0) -- (0, 1) and (M - 1, 2) -- (M - 1, 3)

Checks performed (safe under `python3 -O -W error`, zero `assert` statements):
  1. For M = 1..9:
     - 3-regularity (every vertex has degree 3).
     - Exact undirected simple cycle-length set
         S_M = {3, 4, 4M} U {4d + 2, 4d + 3 : 1 <= d <= M - 1}.
     - Exact undirected simple cycle count matching OEIS A308579(M + 1):
         a(M + 1) = (9 * 2^(M + 1) - 6 * (M + 1) - 10) / 2
         -> [7, 22, 55, 124, 265, 550, 1123, 2272, 4573].
     - Connectivity of G_M and 2-connectivity (G_M - w connected for every vertex w),
       plus existence of a 2-vertex wire cut {(0, 2), (0, 3)} for every M >= 2
       (confirming G_1 = K_4 is 3-connected while G_M for M >= 2 has vertex connectivity 2).
  2. Corollary 3.1 (`XLadder.cor31`) across M = 1..40, 4 | k (0 <= k <= 48),
     4 | m (0 <= m < max(k, 8)) under Lean Nat division/modulo conventions
     (x // 0 = 0, x % 0 = x): whenever M % (k // 4) == 1 % (k // 4) and n in S_M
     satisfies n % k == m % k, we have m % k == 4 % k.
"""
from __future__ import annotations

from collections import deque
import hashlib
from pathlib import Path
import sys


EXPECTED_CYCLE_COUNTS = [7, 22, 55, 124, 265, 550, 1123, 2272, 4573]


def vid(block_idx: int, local_idx: int) -> int:
    return 4 * block_idx + local_idx


def build_graph(m_blocks: int) -> list[set[int]]:
    n_verts = 4 * m_blocks
    adj: list[set[int]] = [set() for _ in range(n_verts)]

    def add_edge(u: int, v: int) -> None:
        if u == v:
            raise RuntimeError(f"Self-loop detected at vertex {u}")
        adj[u].add(v)
        adj[v].add(u)

    for i in range(m_blocks):
        for a in (0, 1):
            for b in (2, 3):
                add_edge(vid(i, a), vid(i, b))
    for i in range(m_blocks - 1):
        add_edge(vid(i, 2), vid(i + 1, 0))
        add_edge(vid(i, 3), vid(i + 1, 1))
    add_edge(vid(0, 0), vid(0, 1))
    add_edge(vid(m_blocks - 1, 2), vid(m_blocks - 1, 3))
    return adj


def enumerate_simple_cycles(adj: list[set[int]]) -> tuple[set[int], int]:
    """Enumerate all undirected simple cycles via canonical DFS (start = min vertex,
    second vertex < last vertex to fix orientation once)."""
    n_verts = len(adj)
    sorted_adj = [sorted(nbrs) for nbrs in adj]
    lengths: set[int] = set()
    directed_twice = 0

    for start in range(n_verts):
        visited = [False] * n_verts
        visited[start] = True
        stack: list[tuple[int, int, int]] = [(start, 1, 0)]
        path: list[int] = [start]
        while stack:
            cur, length, idx = stack[-1]
            nbrs = sorted_adj[cur]
            if idx >= len(nbrs):
                stack.pop()
                visited[cur] = False
                path.pop()
                continue
            stack[-1] = (cur, length, idx + 1)
            nxt = nbrs[idx]
            if nxt == start:
                if length >= 3 and path[1] < cur:
                    lengths.add(length)
                    directed_twice += 1
            elif nxt > start and not visited[nxt]:
                visited[nxt] = True
                path.append(nxt)
                stack.append((nxt, length + 1, 0))

    return lengths, directed_twice


def expected_spectrum(m_blocks: int) -> set[int]:
    spec = {3, 4, 4 * m_blocks}
    for d in range(1, m_blocks):
        spec.add(4 * d + 2)
        spec.add(4 * d + 3)
    return spec


def a308579_formula(n_idx: int) -> int:
    return (9 * (1 << n_idx) - 6 * n_idx - 10) // 2


def is_connected_after_deleting(adj: list[set[int]], deleted: set[int]) -> bool:
    remaining = [v for v in range(len(adj)) if v not in deleted]
    if not remaining:
        return False
    seen = {remaining[0]}
    queue: deque[int] = deque([remaining[0]])
    while queue:
        u = queue.popleft()
        for w in adj[u]:
            if w not in deleted and w not in seen:
                seen.add(w)
                queue.append(w)
    return len(seen) == len(remaining)


def lean_nat_div(a: int, b: int) -> int:
    return 0 if b == 0 else a // b


def lean_nat_mod(a: int, b: int) -> int:
    return a if b == 0 else a % b


def check_corollary_3_1() -> int:
    checked = 0
    for m_blocks in range(1, 41):
        spec = expected_spectrum(m_blocks)
        for k in range(0, 49, 4):
            q = lean_nat_div(k, 4)
            if lean_nat_mod(m_blocks, q) != lean_nat_mod(1, q):
                continue
            upper_m = max(k, 8)
            for m_res in range(0, upper_m, 4):
                for n_len in spec:
                    if lean_nat_mod(n_len, k) == lean_nat_mod(m_res, k):
                        checked += 1
                        if lean_nat_mod(m_res, k) != lean_nat_mod(4, k):
                            raise RuntimeError(
                                f"Corollary 3.1 counterexample at M={m_blocks}, n={n_len}, k={k}, m={m_res}"
                            )
    return checked


def main() -> int:
    src = Path(__file__).read_bytes()
    print("verify_xladder.py SHA-256:", hashlib.sha256(src).hexdigest())

    for m_blocks in range(1, 10):
        adj = build_graph(m_blocks)
        degrees = {len(nbrs) for nbrs in adj}
        if degrees != {3}:
            print(f"FAIL M={m_blocks}: degree set {degrees} != {{3}}", file=sys.stderr)
            return 1

        edge_count = sum(len(nbrs) for nbrs in adj) // 2
        if edge_count != 6 * m_blocks:
            print(f"FAIL M={m_blocks}: edge_count={edge_count} != {6 * m_blocks}", file=sys.stderr)
            return 1

        if not is_connected_after_deleting(adj, set()):
            print(f"FAIL M={m_blocks}: G_M is disconnected", file=sys.stderr)
            return 1

        for w in range(4 * m_blocks):
            if not is_connected_after_deleting(adj, {w}):
                print(f"FAIL M={m_blocks}: G_M - {w} is disconnected", file=sys.stderr)
                return 1

        if m_blocks >= 2:
            wire_cut = {vid(0, 2), vid(0, 3)}
            if is_connected_after_deleting(adj, wire_cut):
                print(f"FAIL M={m_blocks}: expected 2-vertex wire cut {wire_cut} to disconnect G_M", file=sys.stderr)
                return 1

        actual_lengths, cycle_count = enumerate_simple_cycles(adj)
        want_lengths = expected_spectrum(m_blocks)
        want_count = a308579_formula(m_blocks + 1)
        if want_count != EXPECTED_CYCLE_COUNTS[m_blocks - 1]:
            print(f"FAIL M={m_blocks}: formula mismatch {want_count}", file=sys.stderr)
            return 1
        if actual_lengths != want_lengths:
            print(
                f"FAIL M={m_blocks}: spectrum actual={sorted(actual_lengths)} expected={sorted(want_lengths)}",
                file=sys.stderr,
            )
            return 1
        if cycle_count != want_count:
            print(f"FAIL M={m_blocks}: cycle_count={cycle_count} != {want_count}", file=sys.stderr)
            return 1

        print(
            f"M={m_blocks}: |V|={4 * m_blocks} |E|={edge_count} 3-regular=OK 2-connected=OK "
            f"|S_M|={len(actual_lengths)} cycles={cycle_count} (A308579({m_blocks + 1})) OK"
        )

    cor31_tuples = check_corollary_3_1()
    print(f"Corollary 3.1 exhaustive Nat-div/mod check (M=1..40, k=0..48): {cor31_tuples} matching tuples OK")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
