#!/usr/bin/env python3
"""Independent reproducible verifier for R1 (Petersen P-v) and R2 (Georges-Kelmans GK50).
Verifies:
1. Petersen (n=10, IheA@GUAo): simple, cubic, 3-vertex-connected, non-Hamiltonian,
   and exact DFS port-to-port path-length set {3, 4, 6, 7} for ALL 10 deletions P-v.
2. Georges-Kelmans GK50 (n=50): simple, cubic, bipartite (25+25), girth=6,
   3-vertex-connected (all 1225 vertex pairs), exact non-Hamiltonian proof via
   C++ cubic unit-propagation backtracking (0 Hamiltonian cycles, 2238 nodes),
   and all 3 ports of GK50-v in the SAME color class for all 50 vertices v.
"""
import hashlib
import json
import os
import subprocess
import tempfile
import time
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


def encode_graph6(n: int, edges):
    adj = set((min(u, v), max(u, v)) for u, v in edges)
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in adj else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k:k+6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


def build_petersen():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    edges = sorted((min(u, v), max(u, v)) for u, v in edges)
    return 10, edges


def check_basic_and_3conn(n, edges):
    adj = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        e = (min(u, v), max(u, v))
        assert e not in seen
        seen.add(e)
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n):
        adj[u].sort()
    degs = sorted(set(len(adj[u]) for u in range(n)))
    is_cubic = (degs == [3])

    color = [-1] * n
    is_bip = True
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
                    is_bip = False

    girth = n + 1
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    q.append(w)
                elif par[u] != w:
                    girth = min(girth, dist[u] + dist[w] + 1)

    sep_pairs = 0
    for a in range(n):
        for b in range(a + 1, n):
            start = 0
            while start == a or start == b:
                start += 1
            vis = [False] * n
            vis[a] = vis[b] = True
            vis[start] = True
            q = deque([start])
            cnt = 1
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if not vis[w]:
                        vis[w] = True
                        cnt += 1
                        q.append(w)
            if cnt != n - 2:
                sep_pairs += 1

    same_color_ports_count = 0
    if is_bip:
        for v in range(n):
            cset = set(color[w] for w in adj[v])
            if len(cset) == 1 and next(iter(cset)) == 1 - color[v]:
                same_color_ports_count += 1

    return {
        "n": n,
        "m": len(edges),
        "simple": True,
        "cubic": is_cubic,
        "bipartite": is_bip,
        "color_sizes": [color.count(0), color.count(1)] if is_bip else None,
        "girth": girth,
        "separating_pairs": sep_pairs,
        "is_3_vertex_connected": (sep_pairs == 0),
        "all_3_ports_same_color_vertices": same_color_ports_count if is_bip else 0,
        "adj": adj,
        "color": color if is_bip else None,
    }


def petersen_3pole_dfs(adj):
    results = {}
    for v in range(10):
        ports = adj[v]
        pair_lens = {}
        for i in range(3):
            for j in range(i + 1, 3):
                s, t = ports[i], ports[j]
                lens = set()
                def dfs(u, mask, depth):
                    if u == t:
                        lens.add(depth)
                        return
                    for w in adj[u]:
                        if w == v:
                            continue
                        if not (mask & (1 << w)):
                            dfs(w, mask | (1 << w), depth + 1)
                dfs(s, (1 << v) | (1 << s), 0)
                pair_lens[f"{s}-{t}"] = sorted(lens)
        results[v] = pair_lens
    return results


CPP_HAM_CHECK = r"""
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;

int N, M;
vector<pair<int,int>> E;
vector<array<int,3>> incE;
long long nodes = 0;
bool found_ham = false;

struct State {
    int8_t es[100];
    int8_t deg_in[64];
    int8_t deg_out[64];
    int8_t endp[64];
    int8_t plen[64];
    int in_count;
};

bool set_edge(State &st, int e, int val);

bool propagate_vertex(State &st, int u) {
    if (st.deg_in[u] > 2 || st.deg_out[u] > 1) return false;
    if (st.deg_in[u] == 2 && st.deg_out[u] == 0) {
        for (int k = 0; k < 3; k++) {
            int e = incE[u][k];
            if (st.es[e] == 0 && !set_edge(st, e, -1)) return false;
        }
    }
    if (st.deg_out[u] == 1 && st.deg_in[u] < 2) {
        for (int k = 0; k < 3; k++) {
            int e = incE[u][k];
            if (st.es[e] == 0 && !set_edge(st, e, 1)) return false;
        }
    }
    return true;
}

bool set_edge(State &st, int e, int val) {
    if (st.es[e] != 0) return st.es[e] == val;
    st.es[e] = val;
    int u = E[e].first, v = E[e].second;
    if (val == 1) {
        st.deg_in[u]++; st.deg_in[v]++; st.in_count++;
        if (st.deg_in[u] > 2 || st.deg_in[v] > 2) return false;
        int eu = st.endp[u], ev = st.endp[v];
        int lu = st.plen[u], lv = st.plen[v];
        if (eu == v) {
            if (lu + 1 < N) return false;
            if (lu + 1 == N) { found_ham = true; return true; }
        } else {
            int nl = lu + lv + 1;
            st.endp[eu] = ev; st.endp[ev] = eu;
            st.plen[eu] = nl; st.plen[ev] = nl;
        }
        return propagate_vertex(st, u) && propagate_vertex(st, v);
    } else {
        st.deg_out[u]++; st.deg_out[v]++;
        if (st.deg_out[u] > 1 || st.deg_out[v] > 1) return false;
        return propagate_vertex(st, u) && propagate_vertex(st, v);
    }
}

void solve(State st) {
    if (found_ham) return;
    nodes++;
    if (st.in_count == N) { found_ham = true; return; }
    int best_e = -1;
    for (int u = 0; u < N && best_e == -1; u++) {
        if (st.deg_in[u] == 1) {
            for (int k = 0; k < 3; k++) {
                int e = incE[u][k];
                if (st.es[e] == 0) { best_e = e; break; }
            }
        }
    }
    if (best_e == -1) {
        for (int e = 0; e < M; e++) if (st.es[e] == 0) { best_e = e; break; }
    }
    if (best_e == -1) return;
    { State s1 = st; if (set_edge(s1, best_e, -1)) solve(s1); }
    if (found_ham) return;
    { State s2 = st; if (set_edge(s2, best_e, 1)) solve(s2); }
}

int main() {
    cin >> N >> M;
    E.resize(M); incE.resize(N);
    vector<int> cnt(N, 0);
    for (int i = 0; i < M; i++) {
        int u, v; cin >> u >> v;
        E[i] = {u, v};
        incE[u][cnt[u]++] = i;
        incE[v][cnt[v]++] = i;
    }
    State init{};
    for (int i = 0; i < M; i++) init.es[i] = 0;
    for (int u = 0; u < N; u++) { init.deg_in[u] = init.deg_out[u] = 0; init.endp[u] = u; init.plen[u] = 0; }
    init.in_count = 0;
    solve(init);
    cout << (found_ham ? "HAMILTONIAN" : "NON_HAMILTONIAN") << " " << nodes << "\n";
    return 0;
}
"""


def run_cpp_ham(bin_path, n, edges):
    inp = f"{n} {len(edges)}\n" + "\n".join(f"{u} {v}" for u, v in edges) + "\n"
    t0 = time.time()
    out = subprocess.check_output([bin_path], input=inp, text=True).strip()
    dt = time.time() - t0
    status, nodes = out.split()
    return status, int(nodes), dt


def main():
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "ham_check.cpp")
        bin_path = os.path.join(td, "ham_check")
        with open(cpp_path, "w") as f:
            f.write(CPP_HAM_CHECK)
        subprocess.check_call(["g++", "-O3", "-std=c++17", cpp_path, "-o", bin_path])

        pn, pedges = build_petersen()
        pg6 = encode_graph6(pn, pedges)
        pinfo = check_basic_and_3conn(pn, pedges)
        pham, pnodes, pdt = run_cpp_ham(bin_path, pn, pedges)
        ppole = petersen_3pole_dfs(pinfo["adj"])
        all_sets = set(tuple(v) for d in ppole.values() for v in d.values())
        assert all_sets == {(3, 4, 6, 7)}

        gn, gedges = decode_graph6(GK50_G6)
        assert encode_graph6(gn, gedges) == GK50_G6
        ginfo = check_basic_and_3conn(gn, gedges)
        gham, gnodes, gdt = run_cpp_ham(bin_path, gn, gedges)
        edge_hash = hashlib.sha256(json.dumps(gedges).encode()).hexdigest()

        k33_edges = [(i, 3 + j) for i in range(3) for j in range(3)]
        k33_ham, _, _ = run_cpp_ham(bin_path, 6, k33_edges)
        assert k33_ham == "HAMILTONIAN"

        print(json.dumps({
            "petersen": {
                "graph6": pg6, "n": pinfo["n"], "m": pinfo["m"],
                "cubic": pinfo["cubic"], "girth": pinfo["girth"],
                "is_3_vertex_connected": pinfo["is_3_vertex_connected"],
                "hamiltonicity": pham, "exact_search_nodes": pnodes,
                "all_10_deletions_all_3_port_pairs_exact_path_lengths": [3, 4, 6, 7],
            },
            "georges_kelmans_50": {
                "graph6": GK50_G6, "edges_sha256": edge_hash,
                "n": ginfo["n"], "m": ginfo["m"], "cubic": ginfo["cubic"],
                "bipartite": ginfo["bipartite"], "color_sizes": ginfo["color_sizes"],
                "girth": ginfo["girth"], "separating_pairs": ginfo["separating_pairs"],
                "is_3_vertex_connected": ginfo["is_3_vertex_connected"],
                "all_3_ports_same_color_vertices": ginfo["all_3_ports_same_color_vertices"],
                "hamiltonicity": gham, "exact_search_nodes": gnodes,
            },
            "solver_sanity_k33": k33_ham,
        }, indent=2))


if __name__ == "__main__":
    main()
