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

public import CyclesMod3.Foundations
public import CyclesMod3.WalkCycleAlgebra
public import CyclesMod3.Diwan2kMinus1
public import CyclesMod3.EvenParityK4
public import CyclesMod3.ConnectedDeficitK3
public import CyclesMod3.PendantTailK3
public import CyclesMod3.CoreClosureK3
public import CyclesMod3.StalledC2LargeK3
public import CyclesMod3.CycleMod3MinDeg4

/-!
# Top-Level Solution Module (`Arxiv2407_01198`)

Exposes the verbatim `Arxiv2407_01198.cycleWeight` definition and all six completed target theorems
in `namespace Arxiv2407_01198` with exact signature, binder, implicitness, and instance alignment
to the submission challenge specification, without importing `Challenge`.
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
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c :=
  S1Graphs.exists_cycle_weight_dvd_three G hG wv we

/-- **Unified $2 \le k \le 3$ theorem:**
For $2 \le k \le 3$, every finite simple graph with minimum degree at least $k + 1$ and any integer
weights on its vertices and edges contains a simple cycle whose weight is divisible by $k$
($k = 2$ is due to Diwan 2024, Theorem 2, and previously formalized in Lean 4 by `@minimumnz`;
$k = 3$ is `exists_cycle_weight_dvd_three`). -/
theorem exists_cycle_weight_dvd_le_three (k : ℕ) (hk₂ : 2 ≤ k) (hk₃ : k ≤ 3)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : k + 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c :=
  S1Graphs.exists_cycle_weight_dvd_le_three k hk₂ hk₃ G hG wv we

/-- **Elementary abelian $2$-group sufficient minimum-degree bound $|A| + 1$:**
For every finite abelian group $A$ of order $|A| \ge 2$ with $a + a = 0$ for all $a \in A$, every
finite simple graph with minimum degree at least $|A| + 1$ and pure edge weights `we : Sym2 V → A`
contains a simple cycle of edge-sum $0$ (establishing $|A| + 1$ as a sufficient minimum-degree
bound). -/
theorem exists_zero_edge_cycle_of_two_torsion {V : Type*} [Fintype V]
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : 2 ≤ Fintype.card A)
    (h2 : ∀ a : A, a + a = 0) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Fintype.card A + 1 ≤ G.minDegree) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 :=
  S1Graphs.exists_zero_edge_cycle_of_two_torsion hA h2 G hG we

/-- **Even-vertex-weight $k = 4$ sufficient minimum-degree bound $5$:**
Every finite simple graph with minimum degree at least $5$, even integer vertex weights
(`\forall u, 2 \mid wv u`), and arbitrary integer edge weights contains a simple cycle whose weight
is divisible by $4$ (establishing $5$ as a sufficient minimum-degree bound). -/
theorem exists_cycle_weight_dvd_four_of_even_vertex_weights {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 5 ≤ G.minDegree)
    (wv : V → ℤ) (hwv : ∀ u, 2 ∣ wv u) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (4 : ℤ) ∣ cycleWeight wv we c :=
  S1Graphs.exists_cycle_weight_dvd_four_of_even_vertex_weights G hG wv hwv we

/-- **Known baseline ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Theorem 2, Diwan 2024):**
For every $k \ge 2$, every finite simple graph with minimum degree at least $2k - 1$ and any
integer weights on its vertices and edges contains a simple cycle whose weight is divisible by $k$. -/
theorem exists_cycle_weight_dvd_of_two_mul_sub_one (k : ℕ) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 2 * k - 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c :=
  S1Graphs.exists_cycle_weight_dvd_of_two_mul_sub_one k hk G hG wv we

/-- **Unrestricted-weight counterexample family at minimum degree $k$ ([arXiv:2407.01198v1](https://arxiv.org/abs/2407.01198v1), Sections 1 and 4):**
For every $k \ge 2$ and every size threshold $N$, there exists a connected simple graph on
$n \ge N$ vertices of minimum degree $k$ with unrestricted integer vertex and edge weights
admitting no simple cycle of weight divisible by $k$. -/
theorem exists_arbitrarily_large_sharpness (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
      G.Connected ∧
      @SimpleGraph.minDegree (Fin n) G _ inst = k ∧
      ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) :=
  S1Graphs.exists_arbitrarily_large_sharpness (k := k) hk N

end Arxiv2407_01198
