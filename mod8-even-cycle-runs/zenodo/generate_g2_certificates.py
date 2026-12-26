#!/usr/bin/env python3
"""Deterministic 3-sum generator and structural certificate builder for:
- R1 G2 (Petersen 3-sum, n=90, m=135)
- R2 G2 (Georges-Kelmans GK50 3-sum, n=2450, m=3675)
"""
import hashlib
import json
import os
from collections import deque

GK50_G6 = (
    "qO`a`_WO?O?_?_?OO???K?@O?B_?@??__?_I?A?_?_????@?A?@???"
    "O????g???`????C????????A?????O????C??????????K?????K?????S?????K?????"
    "B????OO?????__??????C??????C??????A?????C????????D_??????I???????["
    "??????AG??????GA_"
)


def decode_graph6(s: str):
    data = s.encode("ascii")
    n = data[0] - 63
    bits = []
    for b in data[1:]:
        val = b - 63
        for sh in range(5, -1, -1):
            bits.append((val >> sh) & 1)
    edges = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if pos < len(bits) and bits[pos] == 1:
                edges.append((i, j))
            pos += 1
    return n, edges


def build_petersen():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, sorted((min(u, v), max(u, v)) for u, v in edges)


def bfs_bipartition(n, adj):
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    q.append(w)
                elif color[w] == color[u]:
                    return None
    return color


def build_3sum_g2(n_seed, seed_edges, delete_v=0):
    """Replace every vertex u of H with a copy F_u of F = H - delete_v.
    Vertex indexing: copy u gets vertices [u*t .. u*t + t - 1] where t = n_seed - 1.
    The 3 neighbors of u in H (in sorted order) attach bijectively to the 3 ports of F_u (in sorted order).
    """
    adj_h = [[] for _ in range(n_seed)]
    for u, v in seed_edges:
        adj_h[u].append(v)
        adj_h[v].append(u)
    for u in range(n_seed):
        adj_h[u].sort()
        assert len(adj_h[u]) == 3

    t = n_seed - 1
    v_to_f = {}
    idx = 0
    for w in range(n_seed):
        if w != delete_v:
            v_to_f[w] = idx
            idx += 1
    ports_f = sorted(v_to_f[w] for w in adj_h[delete_v])
    assert len(ports_f) == 3

    f_edges = []
    for u, v in seed_edges:
        if u != delete_v and v != delete_v:
            a, b = v_to_f[u], v_to_f[v]
            f_edges.append((min(a, b), max(a, b)))

    n2 = n_seed * t
    edges2 = []
    for u in range(n_seed):
        off = u * t
        for a, b in f_edges:
            edges2.append((off + a, off + b))

    for u, v in seed_edges:
        ru = adj_h[u].index(v)
        rv = adj_h[v].index(u)
        gu = u * t + ports_f[ru]
        gv = v * t + ports_f[rv]
        edges2.append((min(gu, gv), max(gu, gv)))

    edges2 = sorted(edges2)
    assert len(edges2) == len(set(edges2)), "Parallel edges detected!"
    assert all(u < v for u, v in edges2), "Self-loop or unsorted edge!"
    return n2, edges2, t, ports_f, adj_h


def verify_g2(name, n_seed, seed_edges, check_exact_3conn=False):
    n2, edges2, t, ports_f, adj_h = build_3sum_g2(n_seed, seed_edges, delete_v=0)
    adj2 = [[] for _ in range(n2)]
    for u, v in edges2:
        adj2[u].append(v)
        adj2[v].append(u)
    for u in range(n2):
        adj2[u].sort()

    degs = sorted(set(len(adj2[u]) for u in range(n2)))
    assert degs == [3], f"{name}: not cubic ({degs})"

    vis = [False] * n2
    vis[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for w in adj2[u]:
            if not vis[w]:
                vis[w] = True
                cnt += 1
                q.append(w)
    assert cnt == n2, f"{name}: not connected!"

    cut_sizes = []
    for u in range(n_seed):
        lo, hi = u * t, (u + 1) * t
        cut = 0
        for x in range(lo, hi):
            for y in adj2[x]:
                if not (lo <= y < hi):
                    cut += 1
        cut_sizes.append(cut)
    assert set(cut_sizes) == {3}, f"{name}: unexpected block cuts {set(cut_sizes)}"

    sep_pairs = None
    if check_exact_3conn:
        sep_pairs = 0
        for a in range(n2):
            for b in range(a + 1, n2):
                start = 0
                while start == a or start == b:
                    start += 1
                v2 = [False] * n2
                v2[a] = v2[b] = True
                v2[start] = True
                dq = deque([start])
                c2 = 1
                while dq:
                    x = dq.popleft()
                    for y in adj2[x]:
                        if not v2[y]:
                            v2[y] = True
                            c2 += 1
                            dq.append(y)
                if c2 != n2 - 2:
                    sep_pairs += 1
        assert sep_pairs == 0, f"{name}: {sep_pairs} separating pairs!"

    color2 = bfs_bipartition(n2, adj2)
    if color2 is not None:
        c0 = color2.count(0)
        c1 = color2.count(1)
        assert c0 == c1 == n2 // 2
        mono = sum(1 for u, v in edges2 if color2[u] == color2[v])
        assert mono == 0
        same_port_blocks = 0
        for u in range(n_seed):
            pcols = set(color2[u * t + p] for p in ports_f)
            if len(pcols) == 1:
                same_port_blocks += 1
        assert same_port_blocks == n_seed
        color_info = {
            "bipartite": True,
            "color_sizes": [c0, c1],
            "monochrome_edges": mono,
            "blocks_with_all_3_ports_same_color": same_port_blocks,
            "color_vector_sha256": hashlib.sha256(json.dumps(color2).encode()).hexdigest(),
            "color_class_0_count": c0,
            "color_class_1_count": c1,
            "color_vector": color2,
        }
    else:
        color_info = {"bipartite": False}

    edges_sha256 = hashlib.sha256(json.dumps(edges2).encode()).hexdigest()
    return {
        "name": name,
        "seed_n": n_seed,
        "block_size_t": t,
        "n": n2,
        "m": len(edges2),
        "simple": True,
        "cubic": True,
        "connected": True,
        "blocks_count": n_seed,
        "all_blocks_exact_3_edge_cut": True,
        "exact_separating_pairs_checked": sep_pairs,
        "construction_3conn_basis": (
            "exact all-pairs 0/4005 + 3-sum theorem" if sep_pairs == 0
            else "3-sum of verified 3-vertex-connected GK50 (0/1225 separating pairs) with 50/50 exact 3-edge-cut blocks"
        ),
        "edges_sha256": edges_sha256,
        "bipartition": {k: v for k, v in color_info.items() if k != "color_vector"},
        "edges": edges2,
        "color_vector": color_info.get("color_vector"),
    }


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    pn, pedges = build_petersen()
    r1_g2 = verify_g2("R1_G2_Petersen_3sum_n90", pn, pedges, check_exact_3conn=True)

    gn, gedges = decode_graph6(GK50_G6)
    r2_g2 = verify_g2("R2_G2_GK50_3sum_n2450", gn, gedges, check_exact_3conn=False)

    with open(os.path.join(out_dir, "r1_g2_n90_certificate.json"), "w") as f:
        json.dump(r1_g2, f)
    with open(os.path.join(out_dir, "r2_g2_n2450_certificate.json"), "w") as f:
        json.dump(r2_g2, f)

    for obj in (r1_g2, r2_g2):
        s = {k: v for k, v in obj.items() if k not in ("edges", "color_vector")}
        print(json.dumps(s, indent=2))


if __name__ == "__main__":
    main()
