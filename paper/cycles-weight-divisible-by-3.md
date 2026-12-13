# Cycles of Weight Divisible by 3 at Minimum Degree 4 and Parity-Constrained Abelian Group Extensions

**Author:** Lucas Daniel Flowers (Purdue University, West Lafayette, Indiana, USA; `flower58@purdue.edu`)  
**Date:** December 13, 2026  
**2020 Mathematics Subject Classification:** Primary 05C38; Secondary 05C22, 05C35, 20K01  
**Keywords:** weighted cycles, zero-sum cycles, structural graph theory, minimum degree, finite abelian groups, Lean 4, formal verification

## Abstract

We prove that every finite simple undirected graph of minimum degree δ(G) ≥ 4 with arbitrary integer weights on its vertices and edges contains a simple cycle whose total weight is divisible by 3. This resolves the k = 3 case of Question 2 of Diwan (`arXiv:2407.01198`, 2024), motivated by Alon and Krivelevich (2021), who asked whether δ(G) ≥ k + 1 forces a k-divisible simple cycle for every k ≥ 2 after proving δ(G) ≥ 2k − 1 and constructing δ(G) = k counterexamples. Combining k = 3 with Diwan's k = 2 case establishes the k + 1 bound for 2 ≤ k ≤ 3. We also prove the |A| + 1 threshold for pure edge weights in any finite elementary abelian 2-group A (|A| ≥ 2) and δ(G) ≥ 5 for k = 4 when all vertex weights are even, while showing via (K_{2k−4} ⊔ 2K₁) ∨ tK₁ that Diwan's auxiliary-clique invariant cannot drop below 2k − 1 for any k ≥ 3. All six target theorems, including Diwan's 2k − 1 baseline and δ(G) = k counterexample family, are formalized in Lean 4 (`v4.36.0`) with Mathlib.

## 1. Introduction

For a finite simple undirected graph G = (V, E) with integer vertex weights w_v : V → ℤ and integer edge weights w_e : E → ℤ, the weight of a simple cycle C is w(C) := ∑_{u ∈ V(C)} w_v(u) + ∑_{e ∈ E(C)} w_e(e). Motivated by the directed zero-sum cycle problem posed by Alon and Krivelevich (*J. Graph Theory* 98 (2021), no. 4, 623–629), Ajit A. Diwan (`arXiv:2407.01198v1`, July 1, 2024, Theorem 2) proved that minimum degree δ(G) ≥ 2k − 1 forces a simple cycle C with k ∣ w(C) for every k ≥ 2 (and more generally w(C) = 0 in any finite abelian group A of order k ≥ 2), showed via the join K_{k−1} ∨ T in Sections 1 and 4 that δ(G) = k does not suffice, and asked in Question 2 (p. 14) whether δ(G) ≥ k + 1 suffices for every k ≥ 2.

At k = 2, Diwan's bound 2k − 1 = 3 coincides with k + 1 = 3 (previously formalized in Lean 4 by `@minimumnz` in `lefttosolve2/open-math-agents`, `reductions/arxiv-2407.01198.R1.lean`, using a K-free `Finset.exists_max_image` vertex-deficit pattern that we credit and adapt). Every modulus k ≥ 3 remained open in [k + 1, 2k − 2]. We prove and formalize in Lean 4:

- **Theorem 1.1 (`Arxiv2407_01198.exists_cycle_weight_dvd_three`):** Every finite simple graph G with δ(G) ≥ 4 and arbitrary w_v : V → ℤ, w_e : E → ℤ contains a simple cycle C with 3 ∣ w(C).
- **Corollary 1.2 (`Arxiv2407_01198.exists_cycle_weight_dvd_le_three`):** For 2 ≤ k ≤ 3, every finite simple graph G with δ(G) ≥ k + 1 and arbitrary w_v : V → ℤ, w_e : E → ℤ contains a simple cycle C with k ∣ w(C).
- **Theorem 1.3 (`Arxiv2407_01198.exists_zero_edge_cycle_of_two_torsion` and `Arxiv2407_01198.exists_cycle_weight_dvd_four_of_even_vertex_weights`):** (i) For any finite abelian group A of order |A| ≥ 2 with a + a = 0 for all a ∈ A, δ(G) ≥ |A| + 1 and w_e : E → A force a simple cycle of edge-sum 0. (ii) If δ(G) ≥ 5, 2 ∣ w_v(u) for all u ∈ V, and w_e : E → ℤ is arbitrary, then G contains a simple cycle C with 4 ∣ w(C).
- **Theorem 1.4 (`Arxiv2407_01198.exists_cycle_weight_dvd_of_two_mul_sub_one` and `Arxiv2407_01198.exists_arbitrarily_large_sharpness`, Diwan 2024):** (i) For every k ≥ 2, δ(G) ≥ 2k − 1 forces a simple cycle C with k ∣ w(C). (ii) For every k ≥ 2 and N ∈ ℕ, there exists a connected simple graph G on n ≥ N vertices with δ(G) = k and weights admitting no k-divisible simple cycle.

## 2. Definitions, Gauge Reductions, and Conventions

In Mathlib (`v4.36.0`), `SimpleGraph V` is loopless and symmetric, unordered edges lie in `Sym2 V` (`s(u, v) = s(v, u)`), and `Walk.IsCycle` requires `c.edges.Nodup` and `c.support.tail.Nodup` with length ≥ 3 (`IsCircuit.three_le_length`), excluding trivial walks and backtracking 2-walks u → w → u. The definition `cycleWeight wv we c := (c.support.tail.map wv).sum + (c.edges.map we).sum` counts each cycle vertex and undirected cycle edge once. When |V| ≤ 1, `G.minDegree = 0`, so any lower bound d ≤ G.minDegree with d ≥ 3 implies |V| ≥ d + 1.

- **Lemma 2.1 (Odd-k pure-edge absorption):** For odd k = 2m − 1 ≥ 3, setting w_e'(uv) := w_e(uv) + m(w_v(u) + w_v(v)) (mod k) gives ∑_{e ∈ c.edges} w_e'(e) ≡ w(c) (mod k) on every closed walk c because 2m = k + 1 ≡ 1 (mod k). Unlike directed graphs, symmetric shifts w_e'(uv) ↦ w_e'(uv) + φ(u) + φ(v) change cycle sums by 2 ∑_{u ∈ V(C)} φ(u), which need not vanish modulo odd k, so spanning-tree zeroing is invalid for undirected odd k.
- **Lemma 2.3 (Even-vertex-weight absorption):** When w_v(u) = 2q(u) is even for all u ∈ V, setting w̃_e(uv) := w_e(uv) + q(u) + q(v) gives ∑_{e ∈ c.edges} w̃_e(e) = w(c) in ℤ. For even k with odd vertex weights allowed, vertex weights strictly generalize pure edge weights (witnessed by K_4 − e ≅ K_1 ∨ P_3 at k = 2, δ = 2).

## 3. Resolution of k = 3 at Minimum Degree 4

By connected-component reduction and Lemma 2.1 at k = 3 (m = 2), Theorem 1.1 reduces to pure edge weights w : E → ℤ/3ℤ on connected graphs G with δ(G) ≥ 4. Three finite ℤ/3ℤ-edge-weighted cores (H_0, w_0) (for c ∈ {1, 2}) govern the configurations that avoid `{ConfigA, ConfigB, ConfigC2, ConfigC3}`:

| Core | Graph6 | (`|V|`, `|E|`) | Degrees | m_0 vector | Zero-free / 3^`|E|` | Escaping | Allowed L ≥ 1 roots |
|---|---|---|---|---|---:|---:|---|
| C^ = K_4 − e | `C^` | (4, 5) | (2, 2, 3, 3) | (2, 2, 1, 1) | 72 / 243 | 2 | tips q_1, q_2 (deg = 2) |
| C~ = K_4 | `C~` | (4, 6) | (3, 3, 3, 3) | (1, 1, 1, 1) | 42 / 729 | 6 | all 4 vertices (deg = 3) |
| D]w = K_{2,3} + e | `D]w` | (5, 7) | (2, 3, 3, 3, 3) | (2, 1, 1, 1, 1) | 126 / 2,187 | 2 | root r (deg = 2) |

- **Lemma 3.3 (3-arc triad and Cauchy–Davenport cut-vertex gluing):** Assuming G has no zero-sum simple cycle: (i) Three internally disjoint simple paths P_{ab}, P_{bd}, P_{da} in G[U] among distinct vertices a, b, d ∈ U with m ≥ 2 force `ConfigC2(U, m)` because single-weight equality on all three pairs would give S = 2S in ℤ/3ℤ, forcing cycle weight S = 0. (ii) Across disjoint subsets C_1, C_2 ⊆ U ∖ {v} with no cross edges, two distinct-weight v–x_i paths in G[C_i ∪ {v}] (m(x_i) ≥ 1) glue at v via Cauchy–Davenport (|A_1 + A_2| ≥ min(3, 2 + 2 − 1) = 3) to yield `ConfigC3(U, m)` on (x_1, x_2), while 1 weight and 2 weights with m(x_i) ≥ 2 yield `ConfigC2(U, m)`.
- **Proposition 3.4 (5-state connected deficit induction):** If G has no zero-sum simple cycle under w : E → ℤ/3ℤ, then every connected nonempty U ⊆ V and m : V → ℕ satisfying deg_U(u) + m(u) ≥ 4 for all u ∈ U satisfies one of `ConfigA` (∃ x, m(x) ≥ 4), `ConfigB` (∃ x ≠ y, m ≥ 3), `ConfigC2` (∃ x ≠ y, m ≥ 2 and 2 path weights), `ConfigC3` (∃ x ≠ y, m ≥ 1 and all 3 path weights), or `ConfigCorePendant` (H_0 ∈ {C^, C~, D]w} plus a pendant path P_L = (r = p_0, ..., p_L) at an allowed root r).
  - Inducting on |U| by deleting v ∈ argmax_{u ∈ U} m(u) and restricting to a connected component C of G[U ∖ {v}] with m'(u) = m(u) + 1_{uv ∈ E} preserves deg_C(u) + m'(u) = deg_U(u) + m(u) ≥ 4.
  - `ConfigA`, `ConfigB`, and `ConfigC3` lift directly. `ConfigC2` lifts unless vx, vy ∈ E, m(x) = m(y) = 1, w(vx) = w(vy) = c ∈ {1, 2}, and S_C = {0, 2c} (`StalledC2`), which splits across cut-vertices via Lemma 3.3(ii), births C^ and C~ at |C| = 3, and closes on |C| ≥ 4 via cut-vertex splitting and virtual-edge ear smoothing into `ConfigA`, `ConfigB`, `ConfigC2`, or `ConfigC3`.
  - On `ConfigCorePendant` (H_0 + P_L), cut-vertex splits close via Lemma 3.3(ii); at L = 0, single-edge attachments at allowed roots give L = 1, joining {q_1, q_2} on C^ with weights (0, 0) gives D]w, and all other subsets close into `ConfigB/C2/C3`; at L ≥ 1, missing p_L gives `ConfigB`, hitting only p_L extends P_L to P_{L+1}, skipping p_{L−1} with another neighbor gives `ConfigC2` by Lemma 3.3(i) (for L ≥ 2) or `ConfigC2/C3` (for L = 1), and hitting both {p_L, p_{L−1}} yields `ConfigC2` or glues two weights in {v, p_L, p_{L−1}} with two core weights to produce `ConfigC3`.
- **Root discharge:** At (U, m) = (V, 0) with δ(G) ≥ 4, `ConfigA/B/C2/C3` fail since m ≡ 0, and `ConfigCorePendant` fails since deg_G(p_L) = 1 < 4 when L ≥ 1 and maxdeg(H_0) = 3 < 4 when L = 0.

## 4. Parity-Constrained Group Regimes, Sharpness, and (G, K) Barriers

- **Case 1.3 stall elimination (`NoPureEdgeStall`):** In Diwan's Case 1.3 over an abelian group A, stalling requires g_0 = −(w_v(v) + e_x + w_v(x) + w_v(y) + e_y) ∉ {e_x + w_v(v) + e_y, e_y − e_x − w_v(x), e_x − e_y − w_v(y)}. When w_v ≡ 0, g_0 = −(e_x + e_y) equals σ_{xy} = e_x + e_y for every 2-torsion group (2a = 0), and over ℤ/4ℤ equals σ_{xy} when e_x ≡ e_y (mod 2) and σ_{vx} or σ_{vy} when e_x ≢ e_y (mod 2). Thus `ConfigA`, `ConfigB`, and `ConfigC(r)` alone close at |A| + 1 without Type D, proving Theorem 1.3.
- **Counterexamples and n = 5 boundary:** K_{k−1} ∨ K_{1,m} has δ = k and 0 cycles divisible by k under w_v = 1 on K_{k−1} and 0 elsewhere. At k = 3, δ(G) ≥ 4 forces |V| ≥ 5 with K_5 (10 edges) unique at n = 5, whereas K_5 − e ≅ K_2 ∨ K_{1,2} (9 edges, δ = 3) admits both vertex-weighted and pure-edge integer weightings with no 3-divisible cycle.
- **Universal (G, K) barrier at δ = 2k − 2 (Theorem 4.3):** Joining every degree-2 vertex of H = K_{2,t} (t ≥ 2k − 2, hubs {a, b}) to a (2k − 4)-clique K gives a connected graph of minimum degree 2k − 2 where w_e(ar) = 1 (and 0 elsewhere) assigns weight 2 ≢ 0 (mod k) to every simple cycle in G − V(K) = H, showing Diwan's Lemma 3 cannot drop below 2k − 1 for any k ≥ 3.

## 5. Lean 4 Formalization

Built on `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `comparator.json` selects all six `Arxiv2407_01198.*` declarations in `Solution.lean` (`exists_cycle_weight_dvd_three`, `exists_cycle_weight_dvd_le_three`, `exists_zero_edge_cycle_of_two_torsion`, `exists_cycle_weight_dvd_four_of_even_vertex_weights`, `exists_cycle_weight_dvd_of_two_mul_sub_one`, `exists_arbitrarily_large_sharpness`), using only `{propext, Classical.choice, Quot.sound}` with zero `sorry` and zero `native_decide`. Upstream's guillemet namespace `Arxiv.«2407.01198»` is flattened to `Arxiv2407_01198` for `leanexport` and `comparator` compatibility while keeping `cycleWeight` character-for-character identical. Supporting internal modules under `CyclesMod3/` (with axiom-footprint harness `Audit.lean`) formalize `Foundations`, `WalkCycleAlgebra`, `ConnectedDeficitK3`, `PendantTailK3`, `CoreClosureK3`, `StalledC2LargeK3`, `CycleMod3MinDeg4`, `EvenParityK4`, `Diwan2kMinus1`, and `ExtremalAndBarriers`.

## 6. Computational Methods and Reproducibility

`verify/verify_cycles_div_k.py` (`verify/expected_output.json`) verifies: `0 / 59,049` zero-cycle-free ℤ/3ℤ edge weightings on K_5, `24 / 19,683` on K_5 − e, `42 / 729` on K_4, `72 / 243` on K_4 − e, `126 / 2,187` on 3-part-joined D]w = K_{2,3} + e, `270 / 2,187` on non-escaping hub-joined K_{2,3} + e, `0` divisible cycles across `160,500` cycles on K_{k−1} ∨ K_{1,m} (2 ≤ k ≤ 6, 1 ≤ m ≤ 4), `0` pure-edge vs. `384` full (ℤ/4ℤ)⁵ rank-3 stalls, and `3` instances of the 2k − 2 clique-removal barrier.

## 7. Related Work, Open Problems, and Disclosures

Upstream `FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean` (`google-deepmind/formal-conjectures` PR `#10020`, pinned commit `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`) records Diwan's Question 2; `lefttosolve2/open-math-agents` (`reductions/arxiv-2407.01198.R1.lean`, commit `92c3293a61fb1d8421e2041250bb587ccbaf4d9d`, `@minimumnz`, plus open PR `#188331`) proves |A| = 2 and leaves |A| ≥ 3 open (`H1` and `H2`); and Sivashankar (`arXiv:2608.14515v1`, August 2026) proves zero-sum directed cycles in d-regular digraphs for d ≥ e³(|Γ| − 1) while noting undirected |Γ| + 1 remains open (alongside complete-digraph bounds of Alon–Krivelevich 2021, Mészáros–Steiner 2021, Berendsohn–Boyadzhiyska–Kozma 2022, Akrami et al. 2022, Letzter–Morrison 2024, and Campbell–Gollin–Hendrey–Steiner 2025). Open problems include unrestricted k = 4 at δ(G) ≥ 5 with binary vertex weights w_v ∈ {0, 1}, odd k ≥ 5 at δ(G) ≥ k + 1, and Diwan's edge-density bound |E(G)| > kn − k(k + 1)/2.

Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code) assisted with exploration, proof construction, verification scripts, Lean 4 formalization, and manuscript drafting; and Google DeepMind `gemini-4-neon` performed independent prior-art verification and pre-submission editorial review under the direction of Lucas Daniel Flowers, who takes full responsibility as sole human author. Code and formalization: `https://github.com/lflowers01/cycles-weight-divisible-by-k`.
