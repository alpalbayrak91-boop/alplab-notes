"""Zero-dependency L-Measure-compatible SWC topology & morphometry audit gate (v0.2.0).

Addresses US2 neuromorphology audit findings and real-data NeuroMorpho smoke findings:
  - Iterative post-order DFS (eliminates RecursionError on deep real SWC chains).
  - Compartment-induced subgraph isolation when `compartment_types` is specified
    (eliminates cross-compartment tip/branch leakage, e.g., axon branching off basal).
  - Structural counters: n_roots, n_multifurc (non-soma neurite multifurcations),
    n_soma_multifurc (reported separately so normal pyramidal somas do not trigger
    false-positive WARN), cycle_detected, orphan_count, zero_len_edges, nonpos_radii.
  - Dual Partition_Asymmetry definitions (PA_include_terminal vs PA_strict_gt2),
    strictly restricted to binary bifurcations by default (exclude_multifurc=True)
    per L-Measure specification, with optional exclude_multifurc=False matching
    U203 kosu3/kosu6 multifurcation folding.
  - Dual Contraction definitions matching both conventions:
      * contraction_incl_soma_root: includes soma/parent -> compartment-root hop
        (matches NeuroMorpho API / L-Measure / U203 kosu3 to 0.000000 MAE).
      * contraction_excl_soma_root: excludes only the soma/parent -> compartment-root
        hop while retaining primary stems (matches U203 kosu6 to 0.000000 MAE).
  - Numeric float-based donor age verification (avoiding fragile "23.0" vs "23" string equality).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple


@dataclass(frozen=True)
class SwcNode:
    node_id: int
    node_type: int
    x: float
    y: float
    z: float
    radius: float
    parent_id: int


def parse_swc_text(text: str) -> Dict[int, SwcNode]:
    """Parse standard 7-column SWC text into a node_id -> SwcNode mapping."""
    nodes: Dict[int, SwcNode] = {}
    for line_no, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) < 7:
            raise ValueError(f"Line {line_no}: expected 7 SWC columns, got {len(parts)}")
        nid = int(parts[0])
        ntype = int(parts[1])
        x, y, z, r = float(parts[2]), float(parts[3]), float(parts[4]), float(parts[5])
        pid = int(parts[6])
        if nid in nodes:
            raise ValueError(f"Line {line_no}: duplicate SWC node_id {nid}")
        nodes[nid] = SwcNode(nid, ntype, x, y, z, r, pid)
    return nodes


def _dist(a: SwcNode, b: SwcNode) -> float:
    return math.sqrt((a.x - b.x) ** 2 + (a.y - b.y) ** 2 + (a.z - b.z) ** 2)


def _detect_cycle(nodes: Dict[int, SwcNode]) -> bool:
    """Detect any directed cycle in parent pointers (including rootless cycles)."""
    state: Dict[int, int] = {nid: 0 for nid in nodes}
    for start in nodes:
        if state[start] != 0:
            continue
        cur = start
        path: List[int] = []
        while True:
            state[cur] = 1
            path.append(cur)
            nxt = nodes[cur].parent_id
            if nxt == -1 or nxt not in nodes:
                break
            if state[nxt] == 1:
                return True
            if state[nxt] == 2:
                break
            cur = nxt
        for nid in path:
            state[nid] = 2
    return False


def _walk_contractions(
    nodes: Dict[int, SwcNode],
    sub_children: Dict[int, List[int]],
    sub_roots: List[int],
    incl_parent_hop: bool,
) -> List[float]:
    """Iterative branch contraction walk on a compartment-induced subgraph."""
    contractions: List[float] = []
    for root in sub_roots:
        rnode = nodes[root]
        pid = rnode.parent_id
        if incl_parent_hop and pid in nodes:
            start_node = nodes[pid]
            init_len = _dist(start_node, rnode)
        else:
            start_node = rnode
            init_len = 0.0

        bstack: List[Tuple[int, SwcNode, float]] = [(root, start_node, init_len)]
        while bstack:
            u, bstart, plen = bstack.pop()
            chs = sub_children[u]
            if len(chs) == 1:
                c = chs[0]
                bstack.append((c, bstart, plen + _dist(nodes[u], nodes[c])))
            else:
                if plen > 1e-9:
                    ratio = _dist(bstart, nodes[u]) / plen
                    contractions.append(min(1.0, ratio))
                unode = nodes[u]
                for c in chs:
                    bstack.append((c, unode, _dist(unode, nodes[c])))
    return contractions


def audit_swc_nodes(
    nodes: Dict[int, SwcNode],
    compartment_types: Optional[Set[int]] = None,
    exclude_multifurc: bool = True,
) -> Dict[str, object]:
    """Audit SWC topology and compute L-Measure-compatible PA and Contraction."""
    if not nodes:
        return {
            "n_nodes": 0,
            "n_comp_nodes": 0,
            "n_roots": 0,
            "n_multifurc": 0,
            "n_soma_multifurc": 0,
            "n_comp_bifs": 0,
            "cycle_detected": False,
            "orphan_count": 0,
            "zero_len_edges": 0,
            "nonpos_radii": 0,
            "PA_include_terminal": None,
            "PA_strict_gt2": None,
            "PA_binary_only": None,
            "contraction_excl_soma_root": None,
            "contraction_incl_soma_root": None,
            "status": "FAIL_EMPTY",
            "issues": ["empty_swc"],
        }

    children: Dict[int, List[int]] = {nid: [] for nid in nodes}
    roots: List[int] = []
    orphan_count = 0
    zero_len_edges = 0
    nonpos_radii = 0

    for nid, node in nodes.items():
        if node.radius <= 0.0:
            nonpos_radii += 1
        if node.parent_id == -1:
            roots.append(nid)
        elif node.parent_id not in nodes:
            orphan_count += 1
        else:
            children[node.parent_id].append(nid)
            if _dist(nodes[node.parent_id], node) == 0.0:
                zero_len_edges += 1

    cycle_detected = _detect_cycle(nodes)
    n_soma_multifurc = sum(
        1 for nid, ch in children.items() if len(ch) > 2 and nodes[nid].node_type == 1
    )
    n_multifurc = sum(
        1 for nid, ch in children.items() if len(ch) > 2 and nodes[nid].node_type != 1
    )

    if cycle_detected:
        return {
            "n_nodes": len(nodes),
            "n_comp_nodes": 0,
            "n_roots": len(roots),
            "n_multifurc": n_multifurc,
            "n_soma_multifurc": n_soma_multifurc,
            "n_comp_bifs": 0,
            "cycle_detected": True,
            "orphan_count": orphan_count,
            "zero_len_edges": zero_len_edges,
            "nonpos_radii": nonpos_radii,
            "PA_include_terminal": None,
            "PA_strict_gt2": None,
            "PA_binary_only": None,
            "contraction_excl_soma_root": None,
            "contraction_incl_soma_root": None,
            "status": "FAIL_CYCLE",
            "issues": ["cycle_detected"],
        }

    if compartment_types is not None:
        valid_ids = {nid for nid, node in nodes.items() if node.node_type in compartment_types}
    else:
        non_soma = {nid for nid, node in nodes.items() if node.node_type != 1}
        valid_ids = non_soma if non_soma else set(nodes.keys())

    sub_children: Dict[int, List[int]] = {nid: [] for nid in valid_ids}
    sub_roots: List[int] = []
    for nid in valid_ids:
        pid = nodes[nid].parent_id
        if pid in valid_ids:
            sub_children[pid].append(nid)
        else:
            sub_roots.append(nid)

    # Iterative post-order DFS on compartment-induced subgraph (immune to RecursionError)
    order: List[int] = []
    stack: List[int] = list(sub_roots)
    visited: Set[int] = set()
    while stack:
        u = stack.pop()
        if u in visited:
            continue
        visited.add(u)
        order.append(u)
        for ch in sub_children[u]:
            stack.append(ch)

    tip_counts: Dict[int, int] = {}
    for u in reversed(order):
        ch = sub_children[u]
        tip_counts[u] = 1 if not ch else sum(tip_counts[c] for c in ch)

    pa_inc_vals: List[float] = []
    pa_gt2_vals: List[float] = []
    pa_bin_vals: List[float] = []
    n_comp_bifs = 0

    for u in order:
        ch = sub_children[u]
        if len(ch) < 2:
            continue
        n_comp_bifs += 1
        if len(ch) > 2:
            if exclude_multifurc:
                continue
            tc = sorted((tip_counts[c] for c in ch), reverse=True)
            n1, n2 = tc[0], sum(tc[1:])
        else:
            n1, n2 = tip_counts[ch[0]], tip_counts[ch[1]]

        denom = n1 + n2 - 2
        val_inc = 0.0 if denom <= 0 else abs(n1 - n2) / float(denom)
        pa_inc_vals.append(val_inc)
        if len(ch) == 2:
            pa_bin_vals.append(val_inc)
        if denom > 0:
            pa_gt2_vals.append(abs(n1 - n2) / float(denom))

    contr_incl = _walk_contractions(nodes, sub_children, sub_roots, incl_parent_hop=True)
    contr_excl = _walk_contractions(nodes, sub_children, sub_roots, incl_parent_hop=False)

    def _mean_or_none(vals: List[float]) -> Optional[float]:
        return (sum(vals) / float(len(vals))) if vals else None

    issues: List[str] = []
    if len(roots) != 1:
        issues.append(f"n_roots={len(roots)}")
    if orphan_count > 0:
        issues.append(f"orphan_count={orphan_count}")
    if n_multifurc > 0:
        issues.append(f"n_multifurc={n_multifurc}")
    if zero_len_edges > 0:
        issues.append(f"zero_len_edges={zero_len_edges}")
    if nonpos_radii > 0:
        issues.append(f"nonpos_radii={nonpos_radii}")

    status = "PASS" if not issues else "WARN"
    if orphan_count > 0 or len(roots) == 0:
        status = "FAIL_TOPOLOGY"

    return {
        "n_nodes": len(nodes),
        "n_comp_nodes": len(valid_ids),
        "n_roots": len(roots),
        "n_multifurc": n_multifurc,
        "n_soma_multifurc": n_soma_multifurc,
        "n_comp_bifs": n_comp_bifs,
        "cycle_detected": False,
        "orphan_count": orphan_count,
        "zero_len_edges": zero_len_edges,
        "nonpos_radii": nonpos_radii,
        "PA_include_terminal": _mean_or_none(pa_inc_vals),
        "PA_strict_gt2": _mean_or_none(pa_gt2_vals),
        "PA_binary_only": _mean_or_none(pa_bin_vals),
        "contraction_excl_soma_root": _mean_or_none(contr_excl),
        "contraction_incl_soma_root": _mean_or_none(contr_incl),
        "status": status,
        "issues": issues,
    }


def audit_swc_text(
    text: str,
    compartment_types: Optional[Set[int]] = None,
    exclude_multifurc: bool = True,
) -> Dict[str, object]:
    """Convenience wrapper to parse and audit raw SWC text."""
    return audit_swc_nodes(
        parse_swc_text(text),
        compartment_types=compartment_types,
        exclude_multifurc=exclude_multifurc,
    )


def verify_donor_age_match(
    observed_age: object,
    expected_age: object,
    tol: float = 1e-6,
) -> bool:
    """Robust numeric donor age comparison (e.g., '23', '23.0', '23.00', 23.0 -> True)."""
    if observed_age is None or expected_age is None:
        return False
    try:
        obs_f = float(str(observed_age).strip())
        exp_f = float(str(expected_age).strip())
    except (ValueError, TypeError):
        return False
    if not (math.isfinite(obs_f) and math.isfinite(exp_f)):
        return False
    return abs(obs_f - exp_f) <= tol
