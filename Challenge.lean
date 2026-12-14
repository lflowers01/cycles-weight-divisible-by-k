/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cycles of weight divisible by $k$: resolution of $k = 3$ and parity/group regimes

The definition `cycleWeight` is copied token-for-token from `google-deepmind/formal-conjectures`
at pinned commit `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`
(`FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean`, git blob
`691f5dc33cd408d1e65406c4ab35ded7f2dc4be2`, SHA-256
`4bb96ae817d2b1b1364e7750839831f92f985cdcc8eec1cb9d28a1ef5558f15f`), stating Question 2 of
Ajit A. Diwan, *Cycles of weight divisible by $k$*,
[arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1) (2024). Upstream's guillemet-escaped
namespace `Arxiv.«2407.01198»` is flattened here to `Arxiv2407_01198` so every exported
declaration uses plain Lean identifier components.

Give a finite simple graph integer weights `wv` on its vertices and `we` on its edges. Diwan
([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Theorem 2) proved that minimum degree at
least $2k - 1$ guarantees a simple cycle whose total vertex-plus-edge weight is divisible by $k$
(settling $k = 2$ at $\delta(G) \ge 3$, previously formalized in Lean 4 by `@minimumnz` in
`lefttosolve2/open-math-agents`, `reductions/arxiv-2407.01198.R1.lean`), observed in Sections 1
and 4 that $K_{k-1} \vee T$ has minimum degree $k$ and no such cycle, and asked in Question 2
whether minimum degree $k + 1$ already suffices for every $k \ge 2$ (leaving
$k = 3, \delta(G) \ge 4$ as the smallest modulus left open in the cited literature).

This challenge module records:
1. **Main results:**
   - `exists_cycle_weight_dvd_three`: full resolution of the $k = 3$ conjecture at sharp minimum
     degree $4 \le G.\mathrm{minDegree}$ for arbitrary integer vertex and edge weights;
   - `exists_cycle_weight_dvd_le_three`: unified statement for $2 \le k \le 3$ at
     $k + 1 \le G.\mathrm{minDegree}$ (combining the known $k = 2$ case of Diwan 2024 Theorem 2 /
     `@minimumnz` with the new $k = 3$ theorem);
   - `exists_zero_edge_cycle_of_two_torsion`: sufficient minimum-degree bound $|A| + 1$ for
     pure edge weights in any finite elementary abelian $2$-group $A$ ($\forall a \in A, a + a = 0$);
   - `exists_cycle_weight_dvd_four_of_even_vertex_weights`: sufficient minimum-degree bound
     $5 \le G.\mathrm{minDegree}$ for $k = 4$ whenever all vertex weights are even.
2. **Formalized companion baselines from Diwan (2024):**
   - `exists_cycle_weight_dvd_of_two_mul_sub_one`: Diwan's general $2k - 1$ bound
     ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Theorem 2) for all $k \ge 2$;
   - `exists_arbitrarily_large_sharpness`: infinite connected counterexample family at minimum
     degree $k$ for unrestricted integer vertex and edge weights for every $k \ge 2$
     ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Sections 1 and 4).
-/

@[expose] public section

open SimpleGraph

namespace Arxiv2407_01198

/-- The weight of a closed walk $c$ in a graph with vertex weights `wv` and edge weights `we`:
the sum of `wv` over `c.support.tail` plus the sum of `we` over `c.edges` (counting list
occurrences; when `c.IsCycle` holds, `c.support.tail` and `c.edges` are duplicate-free, so each
cycle vertex and undirected cycle edge is counted once). -/
def cycleWeight {V : Type*} {G : SimpleGraph V} {v : V} (wv : V → ℤ) (we : Sym2 V → ℤ)
    (c : G.Walk v v) : ℤ :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

/-- **Main theorem ($k = 3$ case of Diwan's Question 2, [arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1)):**
Every finite simple graph with minimum degree at least $4$ and any integer weights on its vertices
and edges contains a simple cycle whose weight is divisible by $3$. -/
theorem exists_cycle_weight_dvd_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 4 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- **Unified $2 \le k \le 3$ theorem:**
For $2 \le k \le 3$, every finite simple graph with minimum degree at least $k + 1$ and any integer
weights on its vertices and edges contains a simple cycle whose weight is divisible by $k$
($k = 2$ is due to Diwan 2024, Theorem 2, and previously formalized in Lean 4 by `@minimumnz`;
$k = 3$ is `exists_cycle_weight_dvd_three`). -/
theorem exists_cycle_weight_dvd_le_three (k : ℕ) (hk₂ : 2 ≤ k) (hk₃ : k ≤ 3)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : k + 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- **Elementary abelian $2$-group sufficient minimum-degree bound $|A| + 1$:**
For every finite abelian group $A$ of order $|A| \ge 2$ with $a + a = 0$ for all $a \in A$, every
finite simple graph with minimum degree at least $|A| + 1$ and pure edge weights `we : Sym2 V → A`
contains a simple cycle of edge-sum $0$ (establishing $|A| + 1$ as a sufficient minimum-degree
bound). -/
theorem exists_zero_edge_cycle_of_two_torsion {V : Type*} [Fintype V]
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (h2 : ∀ a : A, a + a = 0) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Fintype.card A + 1 ≤ G.minDegree) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 := by
  sorry

/-- **Even-vertex-weight $k = 4$ sufficient minimum-degree bound $5$:**
Every finite simple graph with minimum degree at least $5$, even integer vertex weights
(`\forall u, 2 \mid wv u`), and arbitrary integer edge weights contains a simple cycle whose weight
is divisible by $4$ (establishing $5$ as a sufficient minimum-degree bound). -/
theorem exists_cycle_weight_dvd_four_of_even_vertex_weights {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 5 ≤ G.minDegree)
    (wv : V → ℤ) (hwv : ∀ u, 2 ∣ wv u) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (4 : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- **Known baseline ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Theorem 2, Diwan 2024):**
For every $k \ge 2$, every finite simple graph with minimum degree at least $2k - 1$ and any
integer weights on its vertices and edges contains a simple cycle whose weight is divisible by $k$. -/
theorem exists_cycle_weight_dvd_of_two_mul_sub_one (k : ℕ) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 2 * k - 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  sorry

/-- **Unrestricted-weight counterexample family at minimum degree $k$ ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Sections 1 and 4):**
For every $k \ge 2$ and every size threshold $N$, there exists a connected simple graph on
$n \ge N$ vertices of minimum degree $k$ with unrestricted integer vertex and edge weights
admitting no simple cycle of weight divisible by $k$. -/
theorem exists_arbitrarily_large_sharpness (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
      G.Connected ∧
      @SimpleGraph.minDegree (Fin n) G _ inst = k ∧
      ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) := by
  sorry

end Arxiv2407_01198
