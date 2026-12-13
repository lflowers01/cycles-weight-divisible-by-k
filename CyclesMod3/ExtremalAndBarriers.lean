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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import CyclesMod3.Foundations
public import CyclesMod3.WalkCycleAlgebra

/-!
# Extremal Minimum-Order Classification, `K_5 - e` Edge Sharpness, and `(G, K)` Barrier

Extremal and structural barrier results
(`Arxiv/2407.01198`, *Cycles of weight divisible by `k`*):

1. **Minimum-order classification and uniqueness of `K_5` at `k = 3, n = 5`:**
   - `card_ge_of_minDegree_ge`: any nonempty finite graph with `d ≤ G.minDegree` has
     `d + 1 ≤ Fintype.card V` (so at `4 ≤ G.minDegree`, `5 ≤ Fintype.card V`).
   - `eq_top_of_card_eq_succ_of_le_minDegree`: if `Fintype.card V = d + 1` and
     `d ≤ G.minDegree`, then `G = ⊤`.
   - `exists_cycle_weight_dvd_three_of_card_eq_five`: every graph on `5` vertices with
     `4 ≤ G.minDegree` admits a `3`-divisible simple cycle for all integer weights `(wv, we)`.
2. **Order-`5` edge threshold (`K_5 - e` at `9` edges vs. `10` edges):**
   - `k5MinusEdge`: connected `5`-vertex graph with `minDegree = 3` and `9` edges that admits
     both vertex-weighted and pure-edge-weighted (`wv = 0`) witnesses avoiding `3`-divisible
     simple cycles (`k5MinusEdge_sharpness`).
   - `exists_cycle_weight_dvd_three_of_fin5_edges_ge_ten`: every `5`-vertex simple graph with
     at least `10` edges has `4 ≤ G.minDegree` and admits a `3`-divisible simple cycle.
3. **Formal `(G, K)` clique-removal barrier at `minDegree = 2k - 2`:**
   - `diwanBarrierGraph k t`: for every `k ≥ 3` and `t ≥ 2k - 2`, a connected graph of minimum
     degree `2k - 2` containing a `(2k - 4)`-clique `K` such that under explicit pure edge
     weights (`wv = 0`), every simple cycle avoiding `K` has weight `2`, never divisible by `k`.
-/

@[expose] public section

namespace S1Graphs

open SimpleGraph

/-! ## Definitions for `K_5 - e` and the `(G, K)` Barrier Graph -/

/-- `K_5 - e` on `Fin 5`: all pairs adjacent except `{0, 1}`. -/
def k5MinusEdge : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, hno⟩ =>
    ⟨hne.symm, fun h => hno (h.elim (fun ⟨h1, h0⟩ => Or.inr ⟨h0, h1⟩)
      (fun ⟨h1, h0⟩ => Or.inl ⟨h0, h1⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem k5MinusEdge_adj {u v : Fin 5} :
    k5MinusEdge.Adj u v ↔ u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :=
  Iff.rfl

instance instDecidableRelK5MinusEdge : DecidableRel k5MinusEdge.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))))

/-- Explicit vertex weights on `k5MinusEdge`: `1` on the universal hubs `{2, 3}` and `0` on the
induced star `{0, 1, 4}`. -/
def k5MinusEdgeVertexWeight (u : Fin 5) : ℤ :=
  if u = 2 ∨ u = 3 then 1 else 0

/-- Zero edge weights paired with `k5MinusEdgeVertexWeight`. -/
def k5MinusEdgeZeroEdgeWeight (_ : Sym2 (Fin 5)) : ℤ := 0

/-- Explicit pure integer edge weights on `k5MinusEdge` (`wv = 0`) obtained by canonical lift of
`absorbedEdgeWeight 3`. -/
def k5MinusEdgePureEdgeWeight (e : Sym2 (Fin 5)) : ℤ :=
  (absorbedEdgeWeight 3 k5MinusEdgeVertexWeight k5MinusEdgeZeroEdgeWeight e).val

/-- Diwan's Lemma 3 `(G, K)` barrier graph on `Fin ((2 * k - 4) + 2 + t)`:
- `K` (`val < 2 * k - 4`): a `(2k - 4)`-clique;
- `{a, b}` (`val = 2 * k - 4` and `val = (2 * k - 4) + 1`): two non-adjacent hubs with no edges
  to `K`;
- `R` (`val ≥ (2 * k - 4) + 2`): `t` independent vertices joined completely to `K ∪ {a, b}`
  (so `G - K ≅ K_{2, t}`). -/
def diwanBarrierGraph (k t : ℕ) : SimpleGraph (Fin ((2 * k - 4) + 2 + t)) where
  Adj u v :=
    u ≠ v ∧
      ((u.val < 2 * k - 4 ∧ v.val < 2 * k - 4) ∨
        (u.val < (2 * k - 4) + 2 ∧ (2 * k - 4) + 2 ≤ v.val) ∨
        ((2 * k - 4) + 2 ≤ u.val ∧ v.val < (2 * k - 4) + 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem diwanBarrierGraph_adj {k t : ℕ} {u v : Fin ((2 * k - 4) + 2 + t)} :
    (diwanBarrierGraph k t).Adj u v ↔
      u ≠ v ∧
        ((u.val < 2 * k - 4 ∧ v.val < 2 * k - 4) ∨
          (u.val < (2 * k - 4) + 2 ∧ (2 * k - 4) + 2 ≤ v.val) ∨
          ((2 * k - 4) + 2 ≤ u.val ∧ v.val < (2 * k - 4) + 2)) :=
  Iff.rfl

instance instDecidableRelDiwanBarrierGraph (k t : ℕ) :
    DecidableRel (diwanBarrierGraph k t).Adj :=
  fun u v => inferInstanceAs (Decidable
    (u ≠ v ∧
      ((u.val < 2 * k - 4 ∧ v.val < 2 * k - 4) ∨
        (u.val < (2 * k - 4) + 2 ∧ (2 * k - 4) + 2 ≤ v.val) ∨
        ((2 * k - 4) + 2 ≤ u.val ∧ v.val < (2 * k - 4) + 2))))

/-- The `(2k - 4)`-clique `K = {u | u.val < 2 * k - 4}` in `diwanBarrierGraph k t`. -/
def diwanBarrierClique (k t : ℕ) : Finset (Fin ((2 * k - 4) + 2 + t)) :=
  Finset.univ.filter (fun u => u.val < 2 * k - 4)

@[simp]
theorem mem_diwanBarrierClique {k t : ℕ} {u : Fin ((2 * k - 4) + 2 + t)} :
    u ∈ diwanBarrierClique k t ↔ u.val < 2 * k - 4 := by
  simp [diwanBarrierClique]

/-- Zero vertex weights on `diwanBarrierGraph k t`. -/
def diwanBarrierVertexWeight (k t : ℕ) (_ : Fin ((2 * k - 4) + 2 + t)) : ℤ := 0

/-- Edge weights on `diwanBarrierGraph k t`: `1` on edges incident to hub `a` (`val = 2 * k - 4`)
and `0` elsewhere. -/
def diwanBarrierEdgeWeight (k t : ℕ) : Sym2 (Fin ((2 * k - 4) + 2 + t)) → ℤ :=
  Sym2.lift ⟨fun u w => if u.val = 2 * k - 4 ∨ w.val = 2 * k - 4 then 1 else 0,
    fun u w => by
      dsimp only
      by_cases hu : u.val = 2 * k - 4 <;> by_cases hw : w.val = 2 * k - 4 <;> simp [hu, hw]⟩

/-! ## Internal Helpers -/

namespace ExtremalAndBarriers

def k5TopEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

lemma top_fin5_edgeFinset : (⊤ : SimpleGraph (Fin 5)).edgeFinset = k5TopEdges := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, top_adj]
    revert u v
    decide

lemma k5MinusEdge_edgeFinset_eq : k5MinusEdge.edgeFinset = k5TopEdges.erase s(0, 1) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, k5MinusEdge_adj]
    revert u v
    decide

def k5MinusEdgeNeighbors (v : Fin 5) : Finset (Fin 5) :=
  if v = 0 ∨ v = 1 then {2, 3, 4} else ({0, 1, 2, 3, 4} : Finset (Fin 5)).erase v

lemma k5MinusEdge_neighborFinset_eq (v : Fin 5) :
    k5MinusEdge.neighborFinset v = k5MinusEdgeNeighbors v := by
  ext w
  rw [mem_neighborFinset, k5MinusEdge_adj]
  revert v w
  decide

def k5MinusEdgeEquiv : Fin 5 ≃ Fin (3 + 2) where
  toFun u := ⟨(u.val + 3) % 5, by omega⟩
  invFun w := ⟨(w.val + 2) % 5, by omega⟩
  left_inv := by decide
  right_inv := by decide

def k5MinusEdgeIso : k5MinusEdge ≃g sharpnessGraph 3 2 :=
  ⟨k5MinusEdgeEquiv, by
    intro u v
    rw [sharpnessGraph_adj, k5MinusEdge_adj]
    revert u v
    decide⟩

lemma list_sum_ite_one_zero {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun x => if p x then (1 : ℤ) else 0)).sum =
      ((l.filter (fun x => decide (p x))).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : p a <;> simp [ha, ih, add_comm]

lemma mem_tail_support_of_mem_support_of_ne_nil {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hne : c ≠ Walk.nil) {u : V} (hu : u ∈ c.support) :
    u ∈ c.support.tail := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons _ p =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact p.end_mem_support
    · exact hu

def hubIndicator (k t : ℕ) (u : Fin ((2 * k - 4) + 2 + t)) : ℤ :=
  if u.val = 2 * k - 4 then 1 else 0

lemma edges_map_diwanBarrierEdgeWeight {k t : ℕ} {u v : Fin ((2 * k - 4) + 2 + t)}
    (p : (diwanBarrierGraph k t).Walk u v) :
    p.edges.map (diwanBarrierEdgeWeight k t) =
      p.edges.map (Sym2.lift ⟨fun x y => hubIndicator k t x + hubIndicator k t y,
        fun x y => add_comm (hubIndicator k t x) (hubIndicator k t y)⟩) := by
  induction p with
  | nil => rfl
  | @cons x y _ hadj rest ih =>
    simp only [Walk.edges_cons, List.map_cons, ih]
    congr 1
    have hne : x.val ≠ y.val := fun h => hadj.1 (Fin.ext h)
    change (if x.val = 2 * k - 4 ∨ y.val = 2 * k - 4 then (1 : ℤ) else 0) =
      hubIndicator k t x + hubIndicator k t y
    unfold hubIndicator
    by_cases hx : x.val = 2 * k - 4 <;> by_cases hy : y.val = 2 * k - 4
    · exact absurd (hx.trans hy.symm) hne
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]

lemma exists_mem_tail_eq_hubA {k t : ℕ} {v : Fin ((2 * k - 4) + 2 + t)}
    {c : (diwanBarrierGraph k t).Walk v v} (hc : c.IsCycle)
    (havoid : ∀ z ∈ c.support, 2 * k - 4 ≤ z.val) :
    ∃ u ∈ c.support.tail, u.val = 2 * k - 4 := by
  by_contra! hall
  have hge : ∀ z ∈ c.support, (2 * k - 4) + 1 ≤ z.val := by
    intro z hz
    have h1 := havoid z hz
    have h2 := hall z (mem_tail_support_of_mem_support_of_ne_nil hc.ne_nil hz)
    omega
  have hlen : 3 ≤ c.length := hc.three_le_length
  let v0 := c.getVert 0
  let v1 := c.getVert 1
  let v2 := c.getVert 2
  let v3 := c.getVert 3
  have hv0 : (2 * k - 4) + 1 ≤ v0.val := hge v0 (c.getVert_mem_support 0)
  have hv1 : (2 * k - 4) + 1 ≤ v1.val := hge v1 (c.getVert_mem_support 1)
  have hv2 : (2 * k - 4) + 1 ≤ v2.val := hge v2 (c.getVert_mem_support 2)
  have hv3 : (2 * k - 4) + 1 ≤ v3.val := hge v3 (c.getVert_mem_support 3)
  have h01 : (diwanBarrierGraph k t).Adj v0 v1 := c.adj_getVert_succ (by omega)
  have h12 : (diwanBarrierGraph k t).Adj v1 v2 := c.adj_getVert_succ (by omega)
  have h23 : (diwanBarrierGraph k t).Adj v2 v3 := c.adj_getVert_succ (by omega)
  have hne01 : v0.val ≠ v1.val := fun h => h01.1 (Fin.ext h)
  have hne12 : v1.val ≠ v2.val := fun h => h12.1 (Fin.ext h)
  have hne23 : v2.val ≠ v3.val := fun h => h23.1 (Fin.ext h)
  have hub_or {x y : Fin ((2 * k - 4) + 2 + t)} (hx : (2 * k - 4) + 1 ≤ x.val)
      (hy : (2 * k - 4) + 1 ≤ y.val) (hadj : (diwanBarrierGraph k t).Adj x y) :
      x.val = (2 * k - 4) + 1 ∨ y.val = (2 * k - 4) + 1 := by
    rcases hadj.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  have hor01 := hub_or hv0 hv1 h01
  have hor12 := hub_or hv1 hv2 h12
  have hor23 := hub_or hv2 hv3 h23
  by_cases h1 : v1.val = (2 * k - 4) + 1
  · have hv3_eq : v3.val = (2 * k - 4) + 1 := by omega
    have heq13 : c.getVert 1 = c.getVert 3 := Fin.ext (h1.trans hv3_eq.symm)
    have hinj := hc.getVert_injOn
      (show 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      (show 3 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      heq13
    omega
  · have hv0_eq : v0.val = (2 * k - 4) + 1 := by omega
    have hv2_eq : v2.val = (2 * k - 4) + 1 := by omega
    have heq02 : c.getVert 0 = c.getVert 2 := Fin.ext (hv0_eq.trans hv2_eq.symm)
    have hinj := hc.getVert_injOn'
      (show 0 ∈ {i | i ≤ c.length - 1} by simp)
      (show 2 ∈ {i | i ≤ c.length - 1} by simp; omega)
      heq02
    omega

end ExtremalAndBarriers

/-! ## 1. Minimum-Order Classification and Uniqueness of `K_5` at `k = 3, n = 5` -/

/-- Any nonempty finite simple graph with `d ≤ G.minDegree` has at least `d + 1` vertices. -/
theorem card_ge_of_minDegree_ge {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hmin : d ≤ G.minDegree) : d + 1 ≤ Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
  have hcard_nb : (G.neighborFinset v).card ≤ Fintype.card V - 1 := by
    calc (G.neighborFinset v).card
        ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hdeg : d ≤ (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact le_trans hmin (G.minDegree_le_degree v)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- At `k = 3` (`4 ≤ G.minDegree`), any nonempty finite simple graph has at least `5` vertices. -/
theorem five_le_card_of_four_le_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 4 ≤ G.minDegree) :
    5 ≤ Fintype.card V :=
  card_ge_of_minDegree_ge G hmin

/-- No nonempty finite simple graph on `n ≤ 4` vertices satisfies `4 ≤ G.minDegree`. -/
theorem not_four_le_minDegree_of_card_le_four {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 4) :
    ¬ (4 ≤ G.minDegree) :=
  fun hmin => absurd (card_ge_of_minDegree_ge G hmin) (by omega)

/-- Unique extremal classification at minimum order `d + 1`: any finite simple graph on `d + 1`
vertices with `d ≤ G.minDegree` is the complete graph `⊤`. -/
theorem eq_top_of_card_eq_succ_of_le_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hcard : Fintype.card V = d + 1) (hmin : d ≤ G.minDegree) :
    G = ⊤ := by
  let _ : DecidableEq V := Classical.decEq V
  ext u v
  simp only [top_adj]
  refine ⟨G.ne_of_adj, fun huv => ?_⟩
  have _ : Nonempty V := ⟨u⟩
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
  have hle : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
      card_neighborFinset_eq_degree]
    have hdeg := le_trans hmin (G.minDegree_le_degree u)
    omega
  have heq : G.neighborFinset u = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hv : v ∈ G.neighborFinset u := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rwa [mem_neighborFinset] at hv

/-- **Minimum-order `k = 3` theorem (`n = 5, minDegree ≥ 4`):**
Every universe-polymorphic finite simple graph `{V : Type*} [Fintype V]` on `5` vertices with
`4 ≤ G.minDegree` is isomorphic to `K_5` and therefore admits a simple cycle of weight divisible
by `3` for all integer weights `(wv, we)`. -/
theorem exists_cycle_weight_dvd_three_of_card_eq_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hmin : 4 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  have htop : G = ⊤ := eq_top_of_card_eq_succ_of_le_minDegree G hcard hmin
  let e : Fin 5 ≃ V := ((Fintype.equivFin V).trans (finCongr hcard)).symm
  let f : completeGraph (Fin 5) →g G :=
    ⟨e, fun huv => by
      rw [htop, top_adj]
      exact e.injective.ne huv⟩
  obtain ⟨v₀, c₀, hc₀, hdvd⟩ :=
    completeGraph_fin5_exists_cycle_weight_dvd_three (wv ∘ f) (we ∘ Sym2.map f)
  refine ⟨f v₀, c₀.map f, (isCycle_map_iff_of_injective (f := f) e.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeight] using hdvd

/-! ## 2. Order-`5` Edge Threshold (`K_5 - e` at `9` Edges vs. `10` Edges) -/

theorem k5MinusEdge_connected : k5MinusEdge.Connected := by
  refine k5MinusEdge.connected_iff_exists_forall_reachable.mpr ⟨2, fun w => ?_⟩
  by_cases hw : (2 : Fin 5) = w
  · subst hw
    exact Reachable.rfl
  · refine Adj.reachable ⟨hw, ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (congrArg Fin.val h) (by decide)

theorem k5MinusEdge_minDegree : k5MinusEdge.minDegree = 3 := by
  have hdeg : ∀ v : Fin 5,
      k5MinusEdge.degree v = (ExtremalAndBarriers.k5MinusEdgeNeighbors v).card := by
    intro v
    rw [← card_neighborFinset_eq_degree, ExtremalAndBarriers.k5MinusEdge_neighborFinset_eq]
  apply le_antisymm
  · calc k5MinusEdge.minDegree
        ≤ k5MinusEdge.degree 0 := k5MinusEdge.minDegree_le_degree 0
      _ = 3 := by rw [hdeg 0]; decide
  · refine k5MinusEdge.le_minDegree_of_forall_le_degree 3 (fun v => ?_)
    rw [hdeg v]
    revert v
    decide

theorem k5MinusEdge_edgeFinset_card : k5MinusEdge.edgeFinset.card = 9 := by
  rw [ExtremalAndBarriers.k5MinusEdge_edgeFinset_eq]
  decide

/-- Every simple cycle in `k5MinusEdge` avoids divisibility by `3` under
`(k5MinusEdgeVertexWeight, k5MinusEdgeZeroEdgeWeight)`. -/
theorem k5MinusEdge_no_cycle_weight_dvd_three {v : Fin 5} {c : k5MinusEdge.Walk v v}
    (hc : c.IsCycle) :
    ¬ ((3 : ℤ) ∣ cycleWeight k5MinusEdgeVertexWeight k5MinusEdgeZeroEdgeWeight c) := by
  let iso := ExtremalAndBarriers.k5MinusEdgeIso
  have hc' : (c.map iso.toHom).IsCycle :=
    (isCycle_map_iff_of_injective (f := iso.toHom) iso.injective).mpr hc
  have hndvd := sharpnessGraph_no_cycle_weight_dvd (by decide : 2 ≤ 3) hc'
  rw [map_cycleWeight] at hndvd
  have hwv : (sharpnessVertexWeight 3 2 ∘ iso.toHom) = k5MinusEdgeVertexWeight := by
    funext u
    unfold sharpnessVertexWeight k5MinusEdgeVertexWeight
    change (if (ExtremalAndBarriers.k5MinusEdgeEquiv u).val < 3 - 1 then (1 : ℤ) else 0) =
      if u = 2 ∨ u = 3 then 1 else 0
    revert u
    decide
  have hwe : (sharpnessEdgeWeight 3 2 ∘ Sym2.map iso.toHom) = k5MinusEdgeZeroEdgeWeight := rfl
  rwa [hwv, hwe] at hndvd

/-- Every simple cycle in `k5MinusEdge` avoids divisibility by `3` under pure integer edge weights
`wv = 0` and `we = k5MinusEdgePureEdgeWeight`. -/
theorem k5MinusEdge_no_cycle_pure_edge_weight_dvd_three {v : Fin 5} {c : k5MinusEdge.Walk v v}
    (hc : c.IsCycle) :
    ¬ ((3 : ℤ) ∣ cycleWeight (fun _ => 0) k5MinusEdgePureEdgeWeight c) := by
  intro hdvd
  apply k5MinusEdge_no_cycle_weight_dvd_three hc
  rw [three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero _ _ hc] at hdvd ⊢
  have hfun :
      absorbedEdgeWeight 3 (fun _ => 0) k5MinusEdgePureEdgeWeight =
        absorbedEdgeWeight 3 k5MinusEdgeVertexWeight k5MinusEdgeZeroEdgeWeight := by
    funext e
    induction e using Sym2.ind with
    | _ u w =>
      revert u w
      decide
  rwa [← hfun]

/-- **Sharp `9`-edge obstruction at order `5` (`k5MinusEdge = K_5 - e`):**
`k5MinusEdge` is connected, has `minDegree = 3` and `9` edges, and admits both general `(wv, we)`
and pure-edge `(0, we)` integer weightings with no `3`-divisible simple cycle. -/
theorem k5MinusEdge_sharpness :
    k5MinusEdge.Connected ∧
    k5MinusEdge.minDegree = 3 ∧
    k5MinusEdge.edgeFinset.card = 9 ∧
    (∃ (wv : Fin 5 → ℤ) (we : Sym2 (Fin 5) → ℤ),
      ∀ (v : Fin 5) (c : k5MinusEdge.Walk v v),
        c.IsCycle → ¬ ((3 : ℤ) ∣ cycleWeight wv we c)) ∧
    (∃ (we : Sym2 (Fin 5) → ℤ),
      ∀ (v : Fin 5) (c : k5MinusEdge.Walk v v),
        c.IsCycle → ¬ ((3 : ℤ) ∣ cycleWeight (fun _ => 0) we c)) :=
  ⟨k5MinusEdge_connected,
   k5MinusEdge_minDegree,
   k5MinusEdge_edgeFinset_card,
   ⟨k5MinusEdgeVertexWeight, k5MinusEdgeZeroEdgeWeight,
     fun _ _ hc => k5MinusEdge_no_cycle_weight_dvd_three hc⟩,
   ⟨k5MinusEdgePureEdgeWeight,
     fun _ _ hc => k5MinusEdge_no_cycle_pure_edge_weight_dvd_three hc⟩⟩

/-- Any `5`-vertex simple graph with at least `10` edges is `completeGraph (Fin 5)` (`⊤`). -/
theorem eq_top_of_fin5_edges_ge_ten (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hedges : 10 ≤ G.edgeFinset.card) : G = ⊤ := by
  have hsub : G.edgeFinset ⊆ ExtremalAndBarriers.k5TopEdges := by
    intro e he
    rw [← ExtremalAndBarriers.top_fin5_edgeFinset, mem_edgeFinset]
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he ⊢
      exact G.ne_of_adj he
  have hcard_top : ExtremalAndBarriers.k5TopEdges.card = 10 := by decide
  have heq : G.edgeFinset = ExtremalAndBarriers.k5TopEdges :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext u v
  rw [← mem_edgeSet, ← mem_edgeFinset, heq, ← ExtremalAndBarriers.top_fin5_edgeFinset,
    mem_edgeFinset, mem_edgeSet]

/-- **Sharp `10`-edge threshold at order `5`:**
Every `G : SimpleGraph (Fin 5)` with `10 ≤ G.edgeFinset.card` satisfies `4 ≤ G.minDegree` and
admits a `3`-divisible simple cycle for all integer vertex and edge weights `(wv, we)`. -/
theorem exists_cycle_weight_dvd_three_of_fin5_edges_ge_ten
    (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (hedges : 10 ≤ G.edgeFinset.card) :
    4 ≤ G.minDegree ∧
    ∀ (wv : Fin 5 → ℤ) (we : Sym2 (Fin 5) → ℤ),
      ∃ (v : Fin 5) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  have htop : G = ⊤ := eq_top_of_fin5_edges_ge_ten G hedges
  have hmin : 4 ≤ G.minDegree := by
    refine G.le_minDegree_of_forall_le_degree 4 (fun v => ?_)
    rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [mem_neighborFinset, htop, eq_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  exact ⟨hmin, fun wv we =>
    exists_cycle_weight_dvd_three_of_card_eq_five G (Fintype.card_fin 5) hmin wv we⟩

/-! ## 3. Formal `(G, K)` Clique-Removal Barrier at `minDegree = 2k - 2` -/

theorem diwanBarrierGraph_connected {k t : ℕ} (hk : 3 ≤ k) (ht : 2 * k - 2 ≤ t) :
    (diwanBarrierGraph k t).Connected := by
  have ht1 : 1 ≤ t := by omega
  let r₀ : Fin ((2 * k - 4) + 2 + t) := ⟨(2 * k - 4) + 2, by omega⟩
  let hubA : Fin ((2 * k - 4) + 2 + t) := ⟨2 * k - 4, by omega⟩
  have hr₀a : (diwanBarrierGraph k t).Adj r₀ hubA := by
    refine ⟨fun h => ?_, Or.inr (Or.inr ⟨le_rfl, by simp [hubA]⟩)⟩
    have hval := congrArg Fin.val h
    simp only [r₀, hubA] at hval
    omega
  refine (diwanBarrierGraph k t).connected_iff_exists_forall_reachable.mpr ⟨r₀, fun w => ?_⟩
  by_cases hw : w.val < (2 * k - 4) + 2
  · refine Adj.reachable ⟨fun h => ?_, Or.inr (Or.inr ⟨le_rfl, hw⟩)⟩
    have hval := congrArg Fin.val h
    simp only [r₀] at hval
    omega
  · have hw_ge : (2 * k - 4) + 2 ≤ w.val := Nat.le_of_not_lt hw
    have haw : (diwanBarrierGraph k t).Adj hubA w := by
      refine ⟨fun h => ?_, Or.inr (Or.inl ⟨by simp [hubA], hw_ge⟩)⟩
      have hval := congrArg Fin.val h
      simp only [hubA] at hval
      omega
    exact hr₀a.reachable.trans haw.reachable

theorem diwanBarrierGraph_minDegree {k t : ℕ} (hk : 3 ≤ k) (ht : 2 * k - 2 ≤ t) :
    (diwanBarrierGraph k t).minDegree = 2 * k - 2 := by
  have hne : Nonempty (Fin ((2 * k - 4) + 2 + t)) := ⟨⟨0, by omega⟩⟩
  let embR : Fin ((2 * k - 4) + 2) ↪ Fin ((2 * k - 4) + 2 + t) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let embH : Fin t ↪ Fin ((2 * k - 4) + 2 + t) :=
    ⟨fun i => ⟨(2 * k - 4) + 2 + i.val, by omega⟩, fun i j hij => by
      ext
      have hval := congrArg Fin.val hij
      dsimp only at hval
      omega⟩
  have hdeg_R : ∀ v : Fin ((2 * k - 4) + 2 + t), (2 * k - 4) + 2 ≤ v.val →
      (diwanBarrierGraph k t).degree v = 2 * k - 2 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree]
    have hset : (diwanBarrierGraph k t).neighborFinset v = Finset.univ.map embR := by
      ext w
      rw [mem_neighborFinset, diwanBarrierGraph_adj, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, embR, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · omega
        · omega
        · exact ⟨⟨w.val, h2⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        have hi : i.val < (2 * k - 4) + 2 := i.isLt
        refine ⟨fun hvw => ?_, Or.inr (Or.inr ⟨hv, hi⟩)⟩
        have hval : v.val = i.val := congrArg Fin.val hvw
        omega
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  apply le_antisymm
  · let r₀ : Fin ((2 * k - 4) + 2 + t) := ⟨(2 * k - 4) + 2, by omega⟩
    calc (diwanBarrierGraph k t).minDegree
        ≤ (diwanBarrierGraph k t).degree r₀ := (diwanBarrierGraph k t).minDegree_le_degree r₀
      _ = 2 * k - 2 := hdeg_R r₀ le_rfl
  · refine (diwanBarrierGraph k t).le_minDegree_of_forall_le_degree (2 * k - 2) (fun v => ?_)
    by_cases hv : v.val < (2 * k - 4) + 2
    · rw [← card_neighborFinset_eq_degree]
      have hsub : Finset.univ.map embH ⊆ (diwanBarrierGraph k t).neighborFinset v := by
        intro w hw
        rw [Finset.mem_map] at hw
        obtain ⟨i, _, rfl⟩ := hw
        have hi_val : (embH i).val = (2 * k - 4) + 2 + i.val := rfl
        rw [mem_neighborFinset, diwanBarrierGraph_adj]
        refine ⟨fun hvw => ?_, Or.inr (Or.inl ⟨hv, by omega⟩)⟩
        have hval : v.val = (embH i).val := congrArg Fin.val hvw
        omega
      calc 2 * k - 2
          ≤ t := ht
        _ = (Finset.univ.map embH).card := by
            rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
        _ ≤ ((diwanBarrierGraph k t).neighborFinset v).card := Finset.card_le_card hsub
    · rw [hdeg_R v (Nat.le_of_not_lt hv)]

theorem diwanBarrierClique_card (k t : ℕ) :
    (diwanBarrierClique k t).card = 2 * k - 4 := by
  let embK : Fin (2 * k - 4) ↪ Fin ((2 * k - 4) + 2 + t) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hset : diwanBarrierClique k t = Finset.univ.map embK := by
    ext u
    rw [mem_diwanBarrierClique, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, embK, Function.Embedding.coeFn_mk]
    exact ⟨fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem diwanBarrierClique_isClique (k t : ℕ) :
    (diwanBarrierGraph k t).IsClique
      (diwanBarrierClique k t : Set (Fin ((2 * k - 4) + 2 + t))) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_diwanBarrierClique] at hu hv
  exact ⟨huv, Or.inl ⟨hu, hv⟩⟩

theorem diwanBarrierClique_isNClique (k t : ℕ) :
    (diwanBarrierGraph k t).IsNClique (2 * k - 4) (diwanBarrierClique k t) :=
  ⟨diwanBarrierClique_isClique k t, diwanBarrierClique_card k t⟩

/-- Every simple cycle `c` in `diwanBarrierGraph k t` avoiding `K` (`∀ z ∈ c.support,
2 * k - 4 ≤ z.val`) visits hub `a` (`val = 2 * k - 4`) exactly once and hence has
`cycleWeight = 2`. -/
theorem diwanBarrierGraph_cycleWeight_eq_two_of_avoid_clique {k t : ℕ}
    {v : Fin ((2 * k - 4) + 2 + t)} {c : (diwanBarrierGraph k t).Walk v v}
    (hc : c.IsCycle) (havoid : ∀ z ∈ c.support, 2 * k - 4 ≤ z.val) :
    cycleWeight (diwanBarrierVertexWeight k t) (diwanBarrierEdgeWeight k t) c = 2 := by
  let ia := ExtremalAndBarriers.hubIndicator k t
  let pred : Fin ((2 * k - 4) + 2 + t) → Bool := fun u => decide (u.val = 2 * k - 4)
  let filt := c.support.tail.filter pred
  have hv0 : (c.support.tail.map (diwanBarrierVertexWeight k t)).sum = 0 := by
    unfold diwanBarrierVertexWeight
    simp
  have hedges : (c.edges.map (diwanBarrierEdgeWeight k t)).sum =
      (c.support.tail.map ia).sum + (c.support.tail.map ia).sum := by
    rw [ExtremalAndBarriers.edges_map_diwanBarrierEdgeWeight c,
      sum_edges_endpoint_add_eq_two_nsmul]
  have hia_sum : (c.support.tail.map ia).sum = (filt.length : ℤ) :=
    ExtremalAndBarriers.list_sum_ite_one_zero c.support.tail (fun u => u.val = 2 * k - 4)
  obtain ⟨u, hu_mem, hu_eq⟩ := ExtremalAndBarriers.exists_mem_tail_eq_hubA hc havoid
  have hpos : 1 ≤ filt.length := by
    have hu_filt : u ∈ filt := List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_eq⟩
    exact List.length_pos_of_mem hu_filt
  have hle : filt.length ≤ 1 := by
    let vals : List ℕ := filt.map Fin.val
    have hnodup : vals.Nodup := (hc.support_nodup.filter pred).map Fin.val_injective
    have hsub : vals.toFinset ⊆ ({2 * k - 4} : Finset ℕ) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [List.mem_filter] at hw
      exact Finset.mem_singleton.mpr (of_decide_eq_true hw.2)
    calc filt.length
        = vals.length := (List.length_map _).symm
      _ = vals.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ ({2 * k - 4} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton (2 * k - 4)
  have hlen_eq : filt.length = 1 := le_antisymm hle hpos
  unfold cycleWeight
  rw [hv0, zero_add, hedges, hia_sum, hlen_eq]
  rfl

/-- Every simple cycle `c` in `diwanBarrierGraph k t` avoiding `K` has weight not divisible by
`k` whenever `3 ≤ k`. -/
theorem diwanBarrierGraph_no_cycle_weight_dvd_of_avoid_clique {k t : ℕ} (hk : 3 ≤ k)
    {v : Fin ((2 * k - 4) + 2 + t)} {c : (diwanBarrierGraph k t).Walk v v}
    (hc : c.IsCycle) (havoid : ∀ z ∈ c.support, 2 * k - 4 ≤ z.val) :
    ¬ ((k : ℤ) ∣ cycleWeight (diwanBarrierVertexWeight k t) (diwanBarrierEdgeWeight k t) c) := by
  rw [diwanBarrierGraph_cycleWeight_eq_two_of_avoid_clique hc havoid]
  intro hdvd
  have hdvd_nat : k ∣ 2 := Int.ofNat_dvd.mp hdvd
  have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hdvd_nat
  omega

/-- **Formal `(G, K)` Clique-Removal Barrier Theorem at `minDegree = 2k - 2`:**
For every `k ≥ 3` and `t ≥ 2k - 2`, `diwanBarrierGraph k t` is connected, has
`minDegree = 2k - 2`, contains the `(2k - 4)`-clique `diwanBarrierClique k t`, and under explicit
weights `wv = 0` and `we = diwanBarrierEdgeWeight k t` admits no `k`-divisible simple cycle
avoiding `diwanBarrierClique k t` (`∀ z ∈ c.support, 2 * k - 4 ≤ z.val`). -/
theorem diwanBarrierGraph_clique_removal_barrier {k t : ℕ} (hk : 3 ≤ k) (ht : 2 * k - 2 ≤ t) :
    (diwanBarrierGraph k t).Connected ∧
    (diwanBarrierGraph k t).minDegree = 2 * k - 2 ∧
    (diwanBarrierGraph k t).IsNClique (2 * k - 4) (diwanBarrierClique k t) ∧
    (∀ (v : Fin ((2 * k - 4) + 2 + t)) (c : (diwanBarrierGraph k t).Walk v v),
      c.IsCycle → (∀ z ∈ c.support, 2 * k - 4 ≤ z.val) →
      ¬ ((k : ℤ) ∣ cycleWeight (diwanBarrierVertexWeight k t) (diwanBarrierEdgeWeight k t) c)) :=
  ⟨diwanBarrierGraph_connected hk ht,
   diwanBarrierGraph_minDegree hk ht,
   diwanBarrierClique_isNClique k t,
   fun _ _ hc havoid => diwanBarrierGraph_no_cycle_weight_dvd_of_avoid_clique hk hc havoid⟩

end S1Graphs
