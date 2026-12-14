#!/usr/bin/env python3
"""Standalone stdlib-only verifier for finite witnesses, sharpness constructions,
and algebraic invariants accompanying the Lean 4 formalization of CyclesOfWeightDivisibleByK.

Checks:
1. Minimum-order complete graph K_5 (n = 5, minDegree = 4, 10 edges): exhaustively verifies
   all 3^10 = 59,049 Z/3Z edge weightings admit a zero-sum simple cycle.
2. Order-5 edge threshold (9 vs. 10 edges): verifies K_5 - e (9 edges, minDegree = 3) admits 24
   zero-cycle-free Z/3Z pure edge weightings AND directly tests both the explicit vertex-weighted
   witness (wv0 = [0,0,1,1,0], we = 0) and explicit pure-edge witness (wv = 0,
   we(uv) = 2*(wv0(u) + wv0(v)) mod 3) formalized in ExtremalAndBarriers.lean.
3. Escaping cores, allowed-root 2-path-weight invariants, and 7-edge contrast for k = 3:
   verifies K_4 - e (diamond, C^) has 72 zero-cycle-free Z/3Z edge weightings (2 escaping at
   base deficit m_0(u) = 4 - deg(u)), K_4 (C~) has 42 (6 escaping), 3-part-joined D]w = K_{2,3} + e
   has 126 (2 escaping), and non-escaping hub-joined K_2 vee bar(K_3) has 270 (0 escaping: all 270
   zero-cycle-free weightings satisfy ConfigC2 on its three degree-2 vertices), and verifies that
   every allowed root of every escaping weighting reaches each degree-3 non-root vertex via >= 2
   distinct path weights.
4. Infinite counterexample family K_{k-1} v K_{1,m} (minDegree = k, unrestricted integer weights;
   3n - 6 edges at k = 3): verifies 0 cycles divisible by k across k = 2..6 and m = 1..4.
5. Modulo-4 algebraic Case 1.3 stall counts: verifies 0 pure-edge Z/4Z stalls across the 16 pairs
   in (Z/4Z)^2 (general 2-torsion groups with a + a = 0 follow from the group identity
   -(e_x + e_y) = e_x + e_y), 48 algebraic rank-3 stalls across the 128 binary-vertex tuples in
   {0,1}^3 x (Z/4Z)^2, and 384 algebraic rank-3 stalls across all 1,024 tuples in (Z/4Z)^5.
6. Diwan Lemma 3 (2k - 2) clique-removal barrier: across three finite instances (k in {3, 4, 5},
   t = 2k - 2), verifies (K_{2k-4} + 2K_1) v tK_1 has minDegree = 2k - 2 and every clique-avoiding
   simple cycle in G - V(K) has weight 2.
"""
from __future__ import annotations

import itertools
import json
import sys
from typing import Dict, Iterable, List, Set, Tuple

Edge = Tuple[int, int]


def norm_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def simple_cycles(n: int, edges: Iterable[Edge]) -> List[Tuple[Tuple[int, ...], Tuple[Edge, ...]]]:
    adj: Dict[int, List[int]] = {i: [] for i in range(n)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in range(n):
        adj[i].sort()
    cycles: List[Tuple[Tuple[int, ...], Tuple[Edge, ...]]] = []
    for start in range(n):
        stack: List[Tuple[int, List[int]]] = [(start, [start])]
        while stack:
            curr, path = stack.pop()
            for nxt in adj[curr]:
                if nxt == start and len(path) >= 3:
                    if path[1] < path[-1]:
                        cyc_edges = tuple(
                            norm_edge(path[i], path[(i + 1) % len(path)])
                            for i in range(len(path))
                        )
                        cycles.append((tuple(path), cyc_edges))
                elif nxt > start and nxt not in path:
                    stack.append((nxt, path + [nxt]))
    return cycles


def simple_paths(n: int, edges: Iterable[Edge], src: int, dst: int) -> List[Tuple[Edge, ...]]:
    adj: Dict[int, List[int]] = {i: [] for i in range(n)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for i in range(n):
        adj[i].sort()
    paths: List[Tuple[Edge, ...]] = []
    stack: List[Tuple[int, List[int]]] = [(src, [src])]
    while stack:
        curr, path = stack.pop()
        if curr == dst:
            paths.append(tuple(norm_edge(path[i], path[i + 1]) for i in range(len(path) - 1)))
            continue
        for nxt in adj[curr]:
            if nxt not in path:
                stack.append((nxt, path + [nxt]))
    return paths


def degrees(n: int, edges: Iterable[Edge]) -> List[int]:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def min_degree(n: int, edges: Iterable[Edge]) -> int:
    deg = degrees(n, edges)
    return min(deg) if n > 0 else 0


def count_zero_free_zmod3(n: int, edges: List[Edge]) -> int:
    edge_idx = {norm_edge(u, v): idx for idx, (u, v) in enumerate(edges)}
    cyc_idx = [
        tuple(edge_idx[e] for e in cyc_edges)
        for _, cyc_edges in simple_cycles(n, edges)
    ]
    zero_free = 0
    for w in itertools.product((0, 1, 2), repeat=len(edges)):
        if all(sum(w[i] for i in c) % 3 != 0 for c in cyc_idx):
            zero_free += 1
    return zero_free


def check_k5_minus_e_explicit_witnesses(edges: List[Edge]) -> Dict[str, int]:
    cycs = simple_cycles(5, edges)
    wv0 = [0, 0, 1, 1, 0]
    we_pure = {norm_edge(u, v): (2 * (wv0[u] + wv0[v])) % 3 for u, v in edges}
    for cyc_verts, cyc_edges in cycs:
        assert sum(wv0[u] for u in cyc_verts) % 3 != 0
        assert sum(we_pure[e] for e in cyc_edges) % 3 != 0
    return {
        "cycles_checked": len(cycs),
        "vertex_weighted_div3_cycles": 0,
        "pure_edge_div3_cycles": 0,
    }


def check_core_escaping_and_roots(
    n: int, edges: List[Edge], allowed_roots: Tuple[int, ...]
) -> Dict[str, object]:
    deg = degrees(n, edges)
    m0 = [max(0, 4 - d) for d in deg]
    assert all(m < 3 for m in m0)
    edge_idx = {norm_edge(u, v): idx for idx, (u, v) in enumerate(edges)}
    cyc_idx = [
        tuple(edge_idx[e] for e in cyc_edges)
        for _, cyc_edges in simple_cycles(n, edges)
    ]
    pair_paths: Dict[Tuple[int, int], List[Tuple[int, ...]]] = {}
    for u in range(n):
        for v in range(u + 1, n):
            pair_paths[(u, v)] = [
                tuple(edge_idx[e] for e in p)
                for p in simple_paths(n, edges, u, v)
            ]

    zero_free = 0
    c2_hits = 0
    escaping = 0
    root_two_path_ok = True
    for w in itertools.product((0, 1, 2), repeat=len(edges)):
        if not all(sum(w[i] for i in c) % 3 != 0 for c in cyc_idx):
            continue
        zero_free += 1
        has_c2 = False
        has_c3 = False
        for (u, v), p_list in pair_paths.items():
            wts = {sum(w[i] for i in p) % 3 for p in p_list}
            if m0[u] >= 2 and m0[v] >= 2 and len(wts) >= 2:
                has_c2 = True
            if m0[u] >= 1 and m0[v] >= 1 and len(wts) == 3:
                has_c3 = True
        if has_c2:
            c2_hits += 1
        if not has_c2 and not has_c3:
            escaping += 1
            for r in allowed_roots:
                for u in range(n):
                    if u != r and deg[u] == 3:
                        pair = (r, u) if r < u else (u, r)
                        wts = {sum(w[i] for i in p) % 3 for p in pair_paths[pair]}
                        if len(wts) < 2:
                            root_two_path_ok = False
    if allowed_roots:
        assert root_two_path_ok
    return {
        "zero_free": zero_free,
        "zero_free_satisfying_configC2": c2_hits,
        "escaping_at_base_deficit": escaping,
        "allowed_roots_checked": len(allowed_roots),
        "allowed_roots_reach_deg3_with_two_weights": root_two_path_ok if allowed_roots else None,
    }


def check_sharpness_family() -> Dict[str, int]:
    checked = 0
    for k in range(2, 7):
        for m in range(1, 5):
            n = k + m
            # Vertices 0..k-2: clique K_{k-1}; k-1..k+m-1: star K_{1,m} with center k-1
            edges: List[Edge] = []
            for u in range(n):
                for v in range(u + 1, n):
                    if u < k - 1 or (u == k - 1 and v >= k):
                        edges.append((u, v))
            assert min_degree(n, edges) == k, f"minDegree mismatch for k={k}, m={m}"
            if k == 3:
                assert len(edges) == 3 * n - 6, f"edge count mismatch for k=3, n={n}"
            wv = [1 if u < k - 1 else 0 for u in range(n)]
            for cyc_verts, _ in simple_cycles(n, edges):
                total = sum(wv[u] for u in cyc_verts)
                assert total % k != 0, f"unexpected divisible cycle for k={k}, m={m}"
                checked += 1
    return {"pairs_checked": 20, "cycles_checked": checked}


def check_zmod4_stalls() -> Dict[str, int]:
    pure_stalls = 0
    for ex, ey in itertools.product(range(4), repeat=2):
        g0 = (-(ex + ey)) % 4
        s_xy = (ex + ey) % 4
        s_vy = (ey - ex) % 4
        s_vx = (ex - ey) % 4
        if g0 not in (s_xy, s_vy, s_vx):
            pure_stalls += 1
    assert pure_stalls == 0

    binary_vertex_r3_stalls = 0
    for wx, wy, wv in itertools.product((0, 1), repeat=3):
        for ex, ey in itertools.product(range(4), repeat=2):
            g0 = (-(wv + ex + wx + wy + ey)) % 4
            s_xy = (ex + wv + ey) % 4
            s_vy = (ey - ex - wx) % 4
            s_vx = (ex - ey - wy) % 4
            if g0 not in (s_xy, s_vy, s_vx):
                binary_vertex_r3_stalls += 1
    assert binary_vertex_r3_stalls == 48

    # Rank r = 3 algebraic stalls in Z/4Z across all 1,024 tuples in (Z/4Z)^5:
    full_r3_stalls = 0
    for wx, wy, wv, ex, ey in itertools.product(range(4), repeat=5):
        g0 = (-(wv + ex + wx + wy + ey)) % 4
        s_xy = (ex + wv + ey) % 4
        s_vy = (ey - ex - wx) % 4
        s_vx = (ex - ey - wy) % 4
        if g0 not in (s_xy, s_vy, s_vx):
            full_r3_stalls += 1
    assert full_r3_stalls == 384
    return {
        "pure_edge_zmod4_stalls": pure_stalls,
        "binary_vertex_zmod4_r3_stalls": binary_vertex_r3_stalls,
        "full_zmod4_r3_stalls": full_r3_stalls,
    }


def check_diwan_barriers() -> Dict[str, int]:
    cases = 0
    for k in (3, 4, 5):
        t = 2 * k - 2
        k_sz = 2 * k - 4
        # Obstruction: (K_{2k-4} + 2K_1) v tK_1 (hubs a=k_sz, b=k_sz+1 with no edges to K; R = k_sz+2 .. k_sz+1+t)
        n = k_sz + 2 + t
        a, b = k_sz, k_sz + 1
        edges: List[Edge] = []
        for u in range(k_sz):
            for v in range(u + 1, k_sz):
                edges.append((u, v))
            for r in range(k_sz + 2, n):
                edges.append((u, r))
        for r in range(k_sz + 2, n):
            edges.append((a, r))
            edges.append((b, r))
        assert min_degree(n, edges) == 2 * k - 2
        we = {norm_edge(u, v): (1 if a in (u, v) else 0) for u, v in edges}
        h_edges = [(u, v) for u, v in edges if u >= k_sz and v >= k_sz]
        h_cycles = simple_cycles(n, h_edges)
        assert len(h_cycles) == t * (t - 1) // 2
        for _, cyc_e in h_cycles:
            w_c = sum(we[e] for e in cyc_e)
            assert w_c == 2 and w_c % k != 0
        cases += 1
    return {"barrier_instances_checked": cases}


def main() -> int:
    k5_edges = [(u, v) for u in range(5) for v in range(u + 1, 5)]
    assert len(k5_edges) == 10 and min_degree(5, k5_edges) == 4
    k5_zero_free = count_zero_free_zmod3(5, k5_edges)
    assert k5_zero_free == 0

    k5_minus_e = [e for e in k5_edges if e != (0, 1)]
    assert len(k5_minus_e) == 9 and min_degree(5, k5_minus_e) == 3
    k5_minus_e_zero_free = count_zero_free_zmod3(5, k5_minus_e)
    assert k5_minus_e_zero_free == 24
    k5_minus_e_witnesses = check_k5_minus_e_explicit_witnesses(k5_minus_e)

    k4_edges = [(u, v) for u in range(4) for v in range(u + 1, 4)]
    k4_core = check_core_escaping_and_roots(4, k4_edges, (0, 1, 2, 3))
    assert k4_core["zero_free"] == 42 and k4_core["escaping_at_base_deficit"] == 6

    diamond_edges = [e for e in k4_edges if e != (0, 1)]
    diamond_core = check_core_escaping_and_roots(4, diamond_edges, (0, 1))
    assert diamond_core["zero_free"] == 72 and diamond_core["escaping_at_base_deficit"] == 2

    # Escaping core D]w (3-part-joined K_{2,3} + e): chord (0, 1) in Q = {0, 1, 2}, joined to H = {3, 4}; deg-2 root is 2
    dw_edges = [(0, 1)] + [(q, h) for q in (0, 1, 2) for h in (3, 4)]
    dw_core = check_core_escaping_and_roots(5, dw_edges, (2,))
    assert dw_core["zero_free"] == 126 and dw_core["escaping_at_base_deficit"] == 2

    # Non-escaping hub-joined K_{2,3} + e (K_2 v bar(K_3)): H = {3, 4} adjacent, Q = {0, 1, 2} joined to H
    k23_plus_e = [(3, 4)] + [(q, h) for q in (0, 1, 2) for h in (3, 4)]
    k23_hub_core = check_core_escaping_and_roots(5, k23_plus_e, ())
    assert (
        k23_hub_core["zero_free"] == 270
        and k23_hub_core["zero_free_satisfying_configC2"] == 270
        and k23_hub_core["escaping_at_base_deficit"] == 0
    )

    sharp = check_sharpness_family()
    zmod4 = check_zmod4_stalls()
    barriers = check_diwan_barriers()

    report = {
        "status": "pass",
        "k5_zmod3_zero_free_of_59049": k5_zero_free,
        "k5_minus_e_zmod3_zero_free_of_19683": k5_minus_e_zero_free,
        "k5_minus_e_explicit_witnesses": k5_minus_e_witnesses,
        "k4_zmod3_zero_free_of_729": k4_core["zero_free"],
        "diamond_zmod3_zero_free_of_243": diamond_core["zero_free"],
        "dw_3part_joined_zmod3_zero_free_of_2187": dw_core["zero_free"],
        "k23_plus_e_zmod3_zero_free_of_2187": k23_hub_core["zero_free"],
        "core_escaping_audit": {
            "diamond_C_hat": diamond_core,
            "complete_C_tilde": k4_core,
            "pocket_Dw": dw_core,
            "hub_joined_K2_vee_3K1": k23_hub_core,
        },
        "sharpness_family": sharp,
        "zmod4_stalls": zmod4,
        "diwan_2k_minus_2_barriers": barriers,
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
