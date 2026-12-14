/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Copyright 2026 Lucas Daniel Flowers.

Portions adapted from `lefttosolve2/open-math-agents`
(`reductions/arxiv-2407.01198.R1.lean`, commit `b2932978eb761a65453e8e626dc4d79e4d92a58e`,
credited to `@minimumnz`), modified by Lucas Daniel Flowers.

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

/-!
# Walk/Cycle Closure Algebra, Known `k = 2` Base Case, and `K_5` (`k = 3`) Base Witness

Shared path-and-cycle algebraic infrastructure (`Arxiv/2407.01198`):

1. **Simple-path weight & cycle-closure algebra:**
   - `pathWeightGroup` and `edgePathWeight` over any `[AddCommGroup A]` (in particular `ZMod k`).
   - `cons_concat_isCycle_and_weight`: closing a simple `x--y` path `P` through an external vertex
     `v ∉ P.support` yields a simple cycle with exact `cycleWeightGroup` and pure-edge formulas.
   - `two_disjoint_paths_isCycle_and_weight`: concatenating two internally vertex-disjoint simple
     `x--y` paths `P₁, P₂` with `P₁.edges ≠ P₂.edges` yields a simple cycle `(P₁.append P₂.reverse)`
     of pure-edge weight `(P₁.edges.map w).sum + (P₂.edges.map w).sum`.
   - `exists_zero_of_card_eq`: `Fintype` pigeonhole (`S.card = Fintype.card A → 0 ∈ S`) and
     corollaries closing `|A|` pairwise-distinct-weight `x--y` paths through a common vertex or
     internally disjoint cap path `Q`.
2. **Known `k = 2` (`G.minDegree ≥ 3`) base case (`exists_cycle_weight_dvd_two`):**
   - Proved for any `[AddCommGroup A] [Fintype A]` with `Fintype.card A = 2` and specialized to
     `(2 : ℤ) ∣ cycleWeight wv we c` via `K`-free `Finset.exists_max_image U m` deficit induction
     and `exists_cycle_weight_dvd_of_connected_fin`.
   - *Attribution:* Known baseline case (`2 * 2 - 1 = 3`) of Ajit A. Diwan, *Cycles of weight
     divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously formalized in Lean 4
     by `@minimumnz` in `lefttosolve2/open-math-agents` (`reductions/arxiv-2407.01198.R1.lean`).
3. **Kernel-checked `K_5` witness for `k = 3, minDegree = 4`:**
   - `completeGraph_fin5_exists_cycle_weight_dvd_three`: proved via
     `three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero` and a 20-cycle kernel-checked
     (`decide +kernel`, purely kernel-reduced) cover over `ZMod 3` edge weights of `K_5`.
4. **Provenance (adapted vs. independent proof code):**
   - *Adapted from `@minimumnz`* (`lefttosolve2/open-math-agents`,
     `reductions/arxiv-2407.01198.R1.lean` at commit
     `b2932978eb761a65453e8e626dc4d79e4d92a58e`, Apache-2.0): external-vertex cycle closure
     (`cons_concat_isCycle`, `cycleWeightGroup_cons_concat`, `cons_concat_isCycle_and_weight`,
     extended here with `sum_edges_cons_concat`) and Section 2's order-`2` `K`-free
     `Finset.exists_max_image` vertex-deficit induction (`card_two_eq_zero_or_eq_zero`,
     `deficit_induction`, `exists_cycle_cycleWeightGroup_eq_zero_of_card_two`, and
     `exists_cycle_weight_dvd_two`, generalized from `Fin n` to `{V : Type*} [DecidableEq V]` and
     refactored via `exp_two_triad_contradiction`).
   - *Independently implemented here:* pure-edge and two-path concatenation/reversal algebra
     (`edgePathWeight*`, `two_disjoint_paths_isCycle_and_weight`,
     `cycleWeightGroup_append_reverse`, using standard walk-splitting and endpoint-subtraction
     identities independently of `open-math-agents` PR `#188331`), `Fintype` pigeonhole closure
     lemmas (`exists_zero_of_card_eq`, `exists_index_add_eq_zero_of_injective`,
     `exists_zero_cycle_of_distinct_paths_vertex_cap`,
     `exists_zero_edge_cycle_of_distinct_paths_cap`), and Section 3's kernel-checked 20-cycle
     `K_5` cover (`k5AllAssignments`, `completeGraph_fin5_exists_cycle_weight_dvd_three`).
-/

@[expose] public section

namespace S1Graphs

open SimpleGraph

/-! ## 1. Simple-Path Weight and Cycle-Closure Algebra -/

private lemma list_sum_map_concat {α M : Type*} [AddCommMonoid M] (l : List α) (a : α)
    (f : α → M) : ((l.concat a).map f).sum = (l.map f).sum + f a := by
  rw [List.concat_eq_append, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

private lemma list_sum_map_append_singleton {α M : Type*} [AddCommMonoid M] (l : List α) (a : α)
    (f : α → M) : ((l ++ [a]).map f).sum = (l.map f).sum + f a := by
  rw [← List.concat_eq_append]
  exact list_sum_map_concat l a f

/-- Total vertex-plus-edge weight of a walk `P : G.Walk x y` in an abelian group `A`.
Includes both endpoints `x` and `y` in `P.support`. -/
def pathWeightGroup {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (wv : V → A) (we : Sym2 V → A) (P : G.Walk x y) : A :=
  (P.support.map wv).sum + (P.edges.map we).sum

/-- Pure edge weight `(P.edges.map w).sum` of a walk `P : G.Walk x y` in an abelian group `A`
(such as `ZMod k`). -/
def edgePathWeight {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (w : Sym2 V → A) (P : G.Walk x y) : A :=
  (P.edges.map w).sum

@[simp]
theorem edgePathWeight_nil {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x : V}
    (w : Sym2 V → A) :
    edgePathWeight w (Walk.nil : G.Walk x x) = 0 :=
  rfl

@[simp]
theorem edgePathWeight_cons {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {u x y : V}
    (h : G.Adj u x) (P : G.Walk x y) (w : Sym2 V → A) :
    edgePathWeight w (Walk.cons h P) = w s(u, x) + edgePathWeight w P := by
  simp [edgePathWeight]

@[simp]
theorem edgePathWeight_concat {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y v : V}
    (P : G.Walk x y) (h : G.Adj y v) (w : Sym2 V → A) :
    edgePathWeight w (P.concat h) = edgePathWeight w P + w s(y, v) := by
  rw [edgePathWeight, Walk.edges_concat, list_sum_map_concat]
  rfl

@[simp]
theorem edgePathWeight_append {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y z : V}
    (P : G.Walk x y) (Q : G.Walk y z) (w : Sym2 V → A) :
    edgePathWeight w (P.append Q) = edgePathWeight w P + edgePathWeight w Q := by
  simp [edgePathWeight]

@[simp]
theorem edgePathWeight_reverse {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (w : Sym2 V → A) :
    edgePathWeight w P.reverse = edgePathWeight w P := by
  simp [edgePathWeight, Walk.edges_reverse]

@[simp]
theorem pathWeightGroup_nil {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x : V}
    (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.nil : G.Walk x x) = wv x := by
  simp [pathWeightGroup]

@[simp]
theorem pathWeightGroup_cons {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {u x y : V}
    (h : G.Adj u x) (P : G.Walk x y) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.cons h P) =
      wv u + we s(u, x) + pathWeightGroup wv we P := by
  simp only [pathWeightGroup, Walk.support_cons, List.map_cons, List.sum_cons, Walk.edges_cons]
  ac_rfl

@[simp]
theorem pathWeightGroup_concat {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y v : V}
    (P : G.Walk x y) (h : G.Adj y v) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (P.concat h) =
      pathWeightGroup wv we P + wv v + we s(y, v) := by
  rw [pathWeightGroup, Walk.support_concat, list_sum_map_append_singleton,
    Walk.edges_concat, list_sum_map_concat]
  unfold pathWeightGroup
  ac_rfl

theorem pathWeightGroup_toWalk {V A : Type*} [AddCommGroup A] {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) (wv : V → A) (we : Sym2 V → A) :
    pathWeightGroup wv we (Walk.cons h Walk.nil) = wv x + wv y + we s(x, y) := by
  rw [pathWeightGroup_cons, pathWeightGroup_nil]
  ac_rfl

/-- Closing a simple `x--y` path `P` (`x ≠ y`) via an external vertex `v ∉ P.support` with edges
`hvx : G.Adj v x` and `hyv : G.Adj y v` produces a simple cycle at `v`. -/
theorem cons_concat_isCycle {V : Type*} {G : SimpleGraph V} {v x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (hxy : x ≠ y) (hv : v ∉ P.support)
    (hvx : G.Adj v x) (hyv : G.Adj y v) :
    (Walk.cons hvx (P.concat hyv)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hP.concat hv hyv, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
  rintro (hmem | heq)
  · exact hv (P.fst_mem_support_of_mem_edges hmem)
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hyv.ne rfl
    · exact hxy rfl

theorem cycleWeightGroup_cons_concat {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} (P : G.Walk x y)
    (hvx : G.Adj v x) (hyv : G.Adj y v) (wv : V → A) (we : Sym2 V → A) :
    cycleWeightGroup wv we (Walk.cons hvx (P.concat hyv)) =
      pathWeightGroup wv we P + wv v + we s(v, x) + we s(y, v) := by
  rw [cycleWeightGroup, Walk.support_cons, List.tail_cons, Walk.support_concat,
    list_sum_map_append_singleton, Walk.edges_cons, List.map_cons, List.sum_cons,
    Walk.edges_concat, list_sum_map_concat]
  unfold pathWeightGroup
  ac_rfl

theorem sum_edges_cons_concat {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} (P : G.Walk x y)
    (hvx : G.Adj v x) (hyv : G.Adj y v) (w : Sym2 V → A) :
    ((Walk.cons hvx (P.concat hyv)).edges.map w).sum =
      edgePathWeight w P + w s(v, x) + w s(y, v) := by
  rw [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.edges_concat, list_sum_map_concat]
  unfold edgePathWeight
  ac_rfl

/-- Combined cycle-closure theorem through an external vertex `v ∉ P.support`: establishes
`IsCycle` together with exact `cycleWeightGroup` and pure-edge weight formulas. -/
theorem cons_concat_isCycle_and_weight {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (hxy : x ≠ y) (hv : v ∉ P.support)
    (hvx : G.Adj v x) (hyv : G.Adj y v)
    (wv : V → A) (we : Sym2 V → A) :
    (Walk.cons hvx (P.concat hyv)).IsCycle ∧
    cycleWeightGroup wv we (Walk.cons hvx (P.concat hyv)) =
      pathWeightGroup wv we P + wv v + we s(v, x) + we s(y, v) ∧
    ((Walk.cons hvx (P.concat hyv)).edges.map we).sum =
      edgePathWeight we P + we s(v, x) + we s(y, v) :=
  ⟨cons_concat_isCycle hP hxy hv hvx hyv,
   cycleWeightGroup_cons_concat P hvx hyv wv we,
   sum_edges_cons_concat P hvx hyv we⟩

/-- Two internally vertex-disjoint simple `x--y` paths `P₁, P₂` with `P₁.edges ≠ P₂.edges` form a
simple cycle `P₁.append P₂.reverse` whose pure-edge weight is the sum of their edge weights. -/
theorem two_disjoint_paths_isCycle_and_weight {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {x y : V} {P₁ P₂ : G.Walk x y}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath) (_hxy : x ≠ y)
    (hdisj : ∀ z, z ∈ P₁.support → z ∈ P₂.support → z = x ∨ z = y)
    (hne : P₁.edges ≠ P₂.edges) (w : Sym2 V → A) :
    (P₁.append P₂.reverse).IsCycle ∧
    ((P₁.append P₂.reverse).edges.map w).sum = (P₁.edges.map w).sum + (P₂.edges.map w).sum := by
  refine ⟨?_, ?_⟩
  · have htail : P₁.support.tail.Disjoint P₂.reverse.support.tail := by
      intro z hz₁ hz₂
      have h1 : x ∉ P₁.support.tail := by
        have hnd := hP₁.support_nodup
        rw [← Walk.cons_tail_support P₁, List.nodup_cons] at hnd
        exact hnd.1
      have h2 : y ∉ P₂.reverse.support.tail := by
        have hnd := hP₂.reverse.support_nodup
        rw [← Walk.cons_tail_support P₂.reverse, List.nodup_cons] at hnd
        exact hnd.1
      have hmem₁ : z ∈ P₁.support := (Walk.mem_support_iff P₁).mpr (Or.inr hz₁)
      have hmem₂ : z ∈ P₂.support := by
        have hrev : z ∈ P₂.reverse.support := (Walk.mem_support_iff P₂.reverse).mpr (Or.inr hz₂)
        simpa [Walk.support_reverse] using hrev
      rcases hdisj z hmem₁ hmem₂ with rfl | rfl
      · exact h1 hz₁
      · exact h2 hz₂
    have hlen : 1 < P₁.length ∨ 1 < P₂.reverse.length := by
      rw [Walk.length_reverse]
      by_contra! hle
      exact hne (congrArg Walk.edges (Walk.eq_of_length_le_one hle.1 hle.2))
    exact hP₁.isCycle_append hP₂.reverse htail hlen
  · simp [Walk.edges_append, Walk.edges_reverse]

/-- Group-valued vertex+edge weight of `P₁.append P₂.reverse` in terms of `pathWeightGroup`. -/
theorem cycleWeightGroup_append_reverse {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {x y : V} (P₁ P₂ : G.Walk x y) (wv : V → A) (we : Sym2 V → A) :
    cycleWeightGroup wv we (P₁.append P₂.reverse) =
      pathWeightGroup wv we P₁ + pathWeightGroup wv we P₂ - wv x - wv y := by
  have hs₁ : (P₁.support.map wv).sum = wv x + (P₁.support.tail.map wv).sum := by
    conv_lhs => rw [← Walk.cons_tail_support P₁]
    rw [List.map_cons, List.sum_cons]
  have hs₂ : (P₂.support.map wv).sum = wv y + (P₂.reverse.support.tail.map wv).sum := by
    have hrev : (P₂.support.map wv).sum = (P₂.reverse.support.map wv).sum := by
      rw [Walk.support_reverse, List.map_reverse, List.sum_reverse]
    rw [hrev]
    conv_lhs => rw [← Walk.cons_tail_support P₂.reverse]
    rw [List.map_cons, List.sum_cons]
  rw [cycleWeightGroup, Walk.tail_support_append, List.map_append, List.sum_append,
    Walk.edges_append, List.map_append, List.sum_append, Walk.edges_reverse,
    List.map_reverse, List.sum_reverse]
  unfold pathWeightGroup
  rw [hs₁, hs₂, sub_eq_add_neg, sub_eq_add_neg]
  let t1 := (P₁.support.tail.map wv).sum
  let t2 := (P₂.reverse.support.tail.map wv).sum
  let e1 := (P₁.edges.map we).sum
  let e2 := (P₂.edges.map we).sum
  change t1 + t2 + (e1 + e2) = (wv x + t1 + e1) + (wv y + t2 + e2) + -wv x + -wv y
  calc t1 + t2 + (e1 + e2)
      = (t1 + t2 + (e1 + e2)) + (wv x + -wv x) + (wv y + -wv y) := by
        rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]
    _ = (wv x + t1 + e1) + (wv y + t2 + e2) + -wv x + -wv y := by ac_rfl

/-- `Fintype` pigeonhole principle for zero: any `Finset A` of full cardinality `Fintype.card A`
contains `0 : A`. -/
theorem exists_zero_of_card_eq {A : Type*} [Fintype A] [Zero A] (S : Finset A)
    (hS : S.card = Fintype.card A) : (0 : A) ∈ S := by
  have huniv : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hS])
  rw [huniv]
  exact Finset.mem_univ 0

/-- If `|ι| = |A|` and `f : ι → A` is injective, then for any offset `c : A` there exists `i : ι`
with `f i + c = 0`. -/
theorem exists_index_add_eq_zero_of_injective {ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] (hcard : Fintype.card ι = Fintype.card A)
    {f : ι → A} (hf : Function.Injective f) (c : A) :
    ∃ i : ι, f i + c = 0 := by
  let _ : DecidableEq A := Classical.decEq A
  let g : ι → A := fun i => f i + c
  have hg : Function.Injective g := fun i j hij => hf (add_right_cancel hij)
  let S : Finset A := Finset.univ.image g
  have hScard : S.card = Fintype.card A := by
    rw [Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, hcard]
  have h0 : (0 : A) ∈ S := exists_zero_of_card_eq S hScard
  rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Closing `|A|` simple `x--y` paths with pairwise distinct `pathWeightGroup`s through a common
external vertex `v` (`v ∉ (P i).support`) yields a zero-weight simple cycle. -/
theorem exists_zero_cycle_of_distinct_paths_vertex_cap {V ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] {G : SimpleGraph V} {v x y : V} (hcard : Fintype.card ι = Fintype.card A)
    (P : ι → G.Walk x y) (hP : ∀ i, (P i).IsPath) (hxy : x ≠ y)
    (hv : ∀ i, v ∉ (P i).support) (hvx : G.Adj v x) (hyv : G.Adj y v)
    (wv : V → A) (we : Sym2 V → A)
    (hinj : Function.Injective (fun i => pathWeightGroup wv we (P i))) :
    ∃ i : ι, (Walk.cons hvx ((P i).concat hyv)).IsCycle ∧
      cycleWeightGroup wv we (Walk.cons hvx ((P i).concat hyv)) = 0 := by
  obtain ⟨i, hi⟩ := exists_index_add_eq_zero_of_injective hcard hinj
    (wv v + we s(v, x) + we s(y, v))
  refine ⟨i, cons_concat_isCycle (hP i) hxy (hv i) hvx hyv, ?_⟩
  rw [cycleWeightGroup_cons_concat]
  simpa [add_assoc] using hi

/-- Closing `|A|` simple `x--y` paths with pairwise distinct `edgePathWeight`s through a common
internally vertex-disjoint simple path `Q : G.Walk x y` (`(P i).edges ≠ Q.edges`) yields a
simple cycle of pure-edge weight `0`. -/
theorem exists_zero_edge_cycle_of_distinct_paths_cap {V ι A : Type*} [Fintype ι] [Fintype A]
    [AddCommGroup A] {G : SimpleGraph V} {x y : V} (hcard : Fintype.card ι = Fintype.card A)
    (P : ι → G.Walk x y) (Q : G.Walk x y)
    (hP : ∀ i, (P i).IsPath) (hQ : Q.IsPath) (hxy : x ≠ y)
    (hdisj : ∀ i z, z ∈ (P i).support → z ∈ Q.support → z = x ∨ z = y)
    (hne : ∀ i, (P i).edges ≠ Q.edges) (w : Sym2 V → A)
    (hinj : Function.Injective (fun i => edgePathWeight w (P i))) :
    ∃ i : ι, ((P i).append Q.reverse).IsCycle ∧
      (((P i).append Q.reverse).edges.map w).sum = 0 := by
  obtain ⟨i, hi⟩ := exists_index_add_eq_zero_of_injective hcard hinj (edgePathWeight w Q)
  obtain ⟨hcyc, hsum⟩ := two_disjoint_paths_isCycle_and_weight
    (hP i) hQ hxy (hdisj i) (hne i) w
  exact ⟨i, hcyc, hsum.trans hi⟩

/-! ## 2. Known `k = 2` (`G.minDegree ≥ 3`) Base Case via `K`-Free Deficit Induction -/

private lemma card_two_eq_zero_or_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) {a b : A} (hab : a ≠ b) : a = 0 ∨ b = 0 := by
  let _ : DecidableEq A := Classical.decEq A
  by_contra! h
  rcases h with ⟨ha, hb⟩
  let S : Finset A := {0, a, b}
  have hcard : S.card = 3 := by
    have h0 : (0 : A) ∉ ({a, b} : Finset A) := by simp [ha.symm, hb.symm]
    have hab' : a ∉ ({b} : Finset A) := by simp [hab]
    simp [S, h0, hab']
  have hle : S.card ≤ Fintype.card A := Finset.card_le_univ S
  omega

private lemma card_two_add_self_eq_zero {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) (a : A) : a + a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hne : a + a ≠ a := by
      intro h
      exact ha (add_left_cancel (h.trans (add_zero a).symm))
    rcases card_two_eq_zero_or_eq_zero hA hne with h2 | h1
    · exact h2
    · exact (ha h1).elim

private lemma exp_two_triad_contradiction {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0)
    {wP wvx wvy wx wy wv_v : A}
    (hxy : wP = wx + wv_v + wy + wvx + wvy)
    (hvy : wv_v + wy + wvy = wv_v + wvx + wP)
    (hxv : wx + wv_v + wvx = wP + wv_v + wvy) :
    wP + wv_v + wvx + wvy = 0 := by
  have eq_iff : ∀ p q : A, p = q ↔ p + q = 0 := by
    intro p q
    refine ⟨fun h => h ▸ h2 q, fun hpq => ?_⟩
    calc p = p + (q + q) := by rw [h2 q, add_zero]
      _ = (p + q) + q := by ac_rfl
      _ = 0 + q := by rw [hpq]
      _ = q := zero_add q
  have h1 : (wv_v + wy + wvy) + (wv_v + wvx + wP) = 0 := (eq_iff _ _).mp hvy
  have h3 : (wx + wv_v + wvx) + (wP + wv_v + wvy) = 0 := (eq_iff _ _).mp hxv
  have h4 : wP + (wx + wv_v + wy + wvx + wvy) = 0 := (eq_iff _ _).mp hxy
  have hsum : (wv_v + wy + wvy + (wv_v + wvx + wP)) +
      (wx + wv_v + wvx + (wP + wv_v + wvy)) +
      (wP + (wx + wv_v + wy + wvx + wvy)) = 0 := by
    rw [h1, h3, h4, add_zero, add_zero]
  have hrearr : (wv_v + wy + wvy + (wv_v + wvx + wP)) +
      (wx + wv_v + wvx + (wP + wv_v + wvy)) +
      (wP + (wx + wv_v + wy + wvx + wvy)) =
      (wP + wv_v + wvx + wvy) + (wP + wP) + (wx + wx) + (wy + wy) +
      (wv_v + wv_v) + (wv_v + wv_v) + (wvx + wvx) + (wvy + wvy) := by
    ac_rfl
  rw [hrearr, h2 wP, h2 wx, h2 wy, h2 wv_v, h2 wvx, h2 wvy] at hsum
  simpa using hsum

/-- Degree of `u` inside a vertex subset `U : Finset V`. -/
private def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (u : V) : ℕ :=
  (U.filter (G.Adj u)).card

private lemma deficit_induction {V A : Type*} [DecidableEq V] [AddCommGroup A] [Fintype A]
    (hA : Fintype.card A = 2) (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A)
    (hno : ∀ (v : V) (c : G.Walk v v), c.IsCycle → cycleWeightGroup wv we c ≠ 0) :
    ∀ (n : ℕ) (U : Finset V) (m : V → ℕ),
      U.card = n → U.Nonempty → (∀ u ∈ U, 3 ≤ degIn G U u + m u) →
      ((∃ x ∈ U, 3 ≤ m x) ∨
       (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧
         ∃ P : G.Walk x y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ U) ∨
       (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧
         ∃ P₁ P₂ : G.Walk x y, P₁.IsPath ∧ P₂.IsPath ∧
           (∀ z ∈ P₁.support, z ∈ U) ∧ (∀ z ∈ P₂.support, z ∈ U) ∧
           pathWeightGroup wv we P₁ ≠ pathWeightGroup wv we P₂)) := by
  intro n
  induction n with
  | zero =>
    intro U _ hcard hne
    exact absurd hcard (Finset.Nonempty.card_pos hne).ne'
  | succ n ih =>
    intro U m hcard hne hdeg
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U m hne
    by_cases hmv3 : 3 ≤ m v
    · exact Or.inl ⟨v, hvU, hmv3⟩
    have hmv_le : m v ≤ 2 := by omega
    have hU'_ne : (U.erase v).Nonempty := by
      have hvdeg : 1 ≤ degIn G U v := by
        have := hdeg v hvU
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hvdeg
      rw [Finset.mem_filter] at hw
      exact ⟨w, Finset.mem_erase.mpr ⟨hw.2.ne', hw.1⟩⟩
    let U' : Finset V := U.erase v
    let m' : V → ℕ := fun u => if G.Adj v u then m u + 1 else m u
    have hcard' : U'.card = n := by
      dsimp only [U']
      rw [Finset.card_erase_of_mem hvU, hcard]
      omega
    have hdeg' : ∀ u ∈ U', 3 ≤ degIn G U' u + m' u := by
      intro u hu
      have huU : u ∈ U := Finset.mem_of_mem_erase hu
      have hbase := hdeg u huU
      dsimp only [degIn] at hbase
      have hfilt : U'.filter (G.Adj u) = (U.filter (G.Adj u)).erase v := Finset.filter_erase _ _ _
      dsimp only [degIn, m']
      rw [hfilt]
      by_cases hvu : G.Adj v u
      · have hvmem : v ∈ U.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvU, hvu.symm⟩
        have hpos : 1 ≤ (U.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
        rw [Finset.card_erase_of_mem hvmem]
        simp only [hvu, ↓reduceIte]
        omega
      · have hvnot : v ∉ U.filter (G.Adj u) := by
          rw [Finset.mem_filter]
          exact fun h => hvu h.2.symm
        rw [Finset.erase_eq_of_notMem hvnot]
        simp only [hvu, ↓reduceIte]
        exact hbase
    rcases ih U' m' hcard' hU'_ne hdeg' with hA' | hB' | hC'
    · rcases hA' with ⟨x, hxU', hx3⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hmx_le : m x ≤ m v := hvmax x hxU
      dsimp only [m'] at hx3
      by_cases hvx : G.Adj v x
      · simp only [hvx, ↓reduceIte] at hx3
        refine Or.inr (Or.inl ⟨v, hvU, x, hxU, hxv.symm, by omega, by omega,
          Walk.cons hvx Walk.nil, hvx.isPath_toWalk, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hvU
        · exact hxU
      · simp only [hvx, ↓reduceIte] at hx3
        omega
    · rcases hB' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP, hPsupp⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP : v ∉ P.support := fun hvmem => (Finset.mem_erase.mp (hPsupp v hvmem)).1 rfl
      have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hPsupp z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmx1 : 1 ≤ m x := by omega
        have hmy1 : 1 ≤ m y := by omega
        have hmv1 : 1 ≤ m v := le_trans hmx1 (hvmax x hxU)
        let C : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
        have hC_cyc : C.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
        have hC_nz : cycleWeightGroup wv we C ≠ 0 := hno v C hC_cyc
        rw [cycleWeightGroup_cons_concat] at hC_nz
        let P₂ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
        have hP₂_path : P₂.IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hvy.isPath_toWalk, ?_⟩
          simp [hxv, hxy]
        have hP₂_U : ∀ z ∈ P₂.support, z ∈ U := by
          intro z hz
          simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hxU
          · exact hvU
          · exact hyU
        let Q₁ : G.Walk v y := Walk.cons hvy Walk.nil
        let Q₂ : G.Walk v y := Walk.cons hvx P
        have hQ₁_path : Q₁.IsPath := hvy.isPath_toWalk
        have hQ₂_path : Q₂.IsPath := (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩
        have hQ₁_U : ∀ z ∈ Q₁.support, z ∈ U := by
          intro z hz
          simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hvU
          · exact hyU
        have hQ₂_U : ∀ z ∈ Q₂.support, z ∈ U := by
          intro z hz
          simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hPU z hz
        let R₁ : G.Walk x v := Walk.cons hvx.symm Walk.nil
        let R₂ : G.Walk x v := P.concat hvy.symm
        have hR₁_path : R₁.IsPath := hvx.symm.isPath_toWalk
        have hR₂_path : R₂.IsPath := hP.concat hvP hvy.symm
        have hR₁_U : ∀ z ∈ R₁.support, z ∈ U := by
          intro z hz
          simp only [R₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hxU
          · exact hvU
        have hR₂_U : ∀ z ∈ R₂.support, z ∈ U := by
          intro z hz
          simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hPU z hz
          · exact hvU
        by_cases hne1 : pathWeightGroup wv we P ≠ pathWeightGroup wv we P₂
        · exact Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx1, hmy1,
            P, P₂, hP, hP₂_path, hPU, hP₂_U, hne1⟩)
        by_cases hne2 : pathWeightGroup wv we Q₁ ≠ pathWeightGroup wv we Q₂
        · exact Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy1,
            Q₁, Q₂, hQ₁_path, hQ₂_path, hQ₁_U, hQ₂_U, hne2⟩)
        by_cases hne3 : pathWeightGroup wv we R₁ ≠ pathWeightGroup wv we R₂
        · exact Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx1, hmv1,
            R₁, R₂, hR₁_path, hR₂_path, hR₁_U, hR₂_U, hne3⟩)
        rw [not_ne_iff] at hne1 hne2 hne3
        have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
        have hsy : s(v, y) = s(y, v) := Sym2.eq_swap
        have eq1 : pathWeightGroup wv we P =
            wv x + wv v + wv y + we s(v, x) + we s(y, v) := by
          rw [hne1]
          dsimp only [P₂]
          rw [pathWeightGroup_cons, pathWeightGroup_cons, pathWeightGroup_nil, hsx, hsy]
          ac_rfl
        have eq2 : wv v + wv y + we s(y, v) =
            wv v + we s(v, x) + pathWeightGroup wv we P := by
          calc wv v + wv y + we s(y, v)
              = wv v + we s(v, y) + wv y := by rw [hsy]; ac_rfl
            _ = pathWeightGroup wv we Q₁ := by
                dsimp only [Q₁]; rw [pathWeightGroup_cons, pathWeightGroup_nil]
            _ = pathWeightGroup wv we Q₂ := hne2
            _ = wv v + we s(v, x) + pathWeightGroup wv we P := by
                dsimp only [Q₂]; rw [pathWeightGroup_cons]
        have eq3 : wv x + wv v + we s(v, x) =
            pathWeightGroup wv we P + wv v + we s(y, v) := by
          calc wv x + wv v + we s(v, x)
              = wv x + we s(x, v) + wv v := by rw [hsx]; ac_rfl
            _ = pathWeightGroup wv we R₁ := by
                dsimp only [R₁]; rw [pathWeightGroup_cons, pathWeightGroup_nil]
            _ = pathWeightGroup wv we R₂ := hne3
            _ = pathWeightGroup wv we P + wv v + we s(y, v) := by
                dsimp only [R₂]; rw [pathWeightGroup_concat]
        have hzero := exp_two_triad_contradiction (card_two_add_self_eq_zero hA)
          eq1 eq2 eq3
        exact (hC_nz hzero).elim
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv2 : 2 ≤ m v := le_trans hmy' (hvmax y hyU)
        refine Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy',
          Walk.cons hvx P, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hvU
        · exact hPU z hz
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv2 : 2 ≤ m v := le_trans hmx' (hvmax x hxU)
        refine Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2,
          P.concat hvy.symm, hP.concat hvP hvy.symm, ?_⟩)
        intro z hz
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hPU z hz
        · exact hvU
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP, hPU⟩)
    · rcases hC' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁s, hP₂s, hneP⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP₁ : v ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hP₁s v hm)).1 rfl
      have hvP₂ : v ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hP₂s v hm)).1 rfl
      have hP₁U : ∀ z ∈ P₁.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hP₁s z hz)
      have hP₂U : ∀ z ∈ P₂.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hP₂s z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · let C₁ : G.Walk v v := Walk.cons hvx (P₁.concat hvy.symm)
        let C₂ : G.Walk v v := Walk.cons hvx (P₂.concat hvy.symm)
        have hC₁ : C₁.IsCycle := cons_concat_isCycle hP₁ hxy hvP₁ hvx hvy.symm
        have hC₂ : C₂.IsCycle := cons_concat_isCycle hP₂ hxy hvP₂ hvx hvy.symm
        have hneC : cycleWeightGroup wv we C₁ ≠ cycleWeightGroup wv we C₂ := by
          rw [cycleWeightGroup_cons_concat, cycleWeightGroup_cons_concat]
          intro heq
          have heq' : pathWeightGroup wv we P₁ + (wv v + we s(v, x) + we s(y, v)) =
              pathWeightGroup wv we P₂ + (wv v + we s(v, x) + we s(y, v)) := by
            simpa only [add_assoc] using heq
          exact hneP (add_right_cancel heq')
        rcases card_two_eq_zero_or_eq_zero hA hneC with hz₁ | hz₂
        · exact (hno v C₁ hC₁ hz₁).elim
        · exact (hno v C₂ hC₂ hz₂).elim
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv1 : 1 ≤ m v := le_trans hmy' (hvmax y hyU)
        let Q₁ : G.Walk v y := Walk.cons hvx P₁
        let Q₂ : G.Walk v y := Walk.cons hvx P₂
        refine Or.inr (Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy',
          Q₁, Q₂,
          (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩,
          (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩,
          ?_, ?_, ?_⟩)
        · intro z hz
          simp only [Q₁, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hP₁U z hz
        · intro z hz
          simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hP₂U z hz
        · simp only [Q₁, Q₂, pathWeightGroup_cons]
          exact fun heq => hneP (add_left_cancel heq)
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv1 : 1 ≤ m v := le_trans hmx' (hvmax x hxU)
        let Q₁ : G.Walk x v := P₁.concat hvy.symm
        let Q₂ : G.Walk x v := P₂.concat hvy.symm
        refine Or.inr (Or.inr ⟨x, hxU, v, hvU, hxv, hmx', hmv1,
          Q₁, Q₂,
          hP₁.concat hvP₁ hvy.symm,
          hP₂.concat hvP₂ hvy.symm,
          ?_, ?_, ?_⟩)
        · intro z hz
          simp only [Q₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hP₁U z hz
          · exact hvU
        · intro z hz
          simp only [Q₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hP₂U z hz
          · exact hvU
        · simp only [Q₁, Q₂, pathWeightGroup_concat]
          intro heq
          have heq' : pathWeightGroup wv we P₁ + (wv v + we s(y, v)) =
              pathWeightGroup wv we P₂ + (wv v + we s(y, v)) := by
            simpa only [add_assoc] using heq
          exact hneP (add_right_cancel heq')
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inr ⟨x, hxU, y, hyU, hxy, hmx', hmy',
          P₁, P₂, hP₁, hP₂, hP₁U, hP₂U, hneP⟩)

/-- **Known `|A| = 2` (`G.minDegree ≥ 3`) abelian-group base case:**
For any finite abelian group `A` of cardinality `2` and any finite simple graph `G` with
`G.minDegree ≥ 3`, every vertex/edge weighting `(wv, we)` in `A` admits a simple cycle of
zero `cycleWeightGroup`.

*Attribution:* Special case `|A| = 2` (`2|A| - 1 = 3`) of Ajit A. Diwan, *Cycles of weight
divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously formalized in Lean 4 by
`@minimumnz` (`lefttosolve2/open-math-agents`, `reductions/arxiv-2407.01198.R1.lean`). -/
theorem exists_cycle_cycleWeightGroup_eq_zero_of_card_two
    {V A : Type*} [Fintype V] [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree)
    (wv : V → A) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ cycleWeightGroup wv we c = 0 := by
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G (by omega)
  let _ := inst
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hmin3 : 3 ≤ G₂.minDegree := le_trans hG hmin
  have hfin : ∃ (v₀ : Fin n) (c₀ : G₂.Walk v₀ v₀),
      c₀.IsCycle ∧ cycleWeightGroup (wv ∘ f) (we ∘ Sym2.map f) c₀ = 0 := by
    by_contra! hno
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
        3 ≤ degIn G₂ Finset.univ u + (fun _ : Fin n => 0) u := by
      intro u _
      have heq : degIn G₂ Finset.univ u = G₂.degree u := by
        rw [degIn, ← G₂.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
      rw [heq, add_zero]
      exact le_trans hmin3 (G₂.minDegree_le_degree u)
    have hcfg := deficit_induction hA G₂ (wv ∘ f) (we ∘ Sym2.map f) hno
      n Finset.univ (fun _ => 0) (Finset.card_fin n) hU hdeg
    rcases hcfg with ⟨x, _, hx⟩ | ⟨x, _, _, _, _, hx, _⟩ | ⟨x, _, _, _, _, hx, _⟩ <;> cases hx
  obtain ⟨v₀, c₀, hc₀, hz₀⟩ := hfin
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeightGroup] using hz₀

/-- **Known `k = 2` (`G.minDegree ≥ 3`) integer divisibility base case:**
Every finite simple graph with `G.minDegree ≥ 3` and integer weights `(wv, we)` has a simple
cycle whose weight is divisible by `2`.

*Attribution:* Known baseline case `k = 2` (`2k - 1 = 3 = k + 1`) of Ajit A. Diwan,
*Cycles of weight divisible by k* (`arXiv:2407.01198v1`, 2024, Theorem 2); also previously
formalized in Lean 4 by `@minimumnz` (`lefttosolve2/open-math-agents`,
`reductions/arxiv-2407.01198.R1.lean`). Included here as the self-contained `k = 2` base
case via `exists_cycle_weight_dvd_of_connected_fin` and `K`-free `Finset.exists_max_image` deficit
induction. -/
theorem exists_cycle_weight_dvd_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (2 : ℤ) ∣ cycleWeight wv we c := by
  refine exists_cycle_weight_dvd_of_connected_fin (k := 2) (d := 3) (by decide) ?_ G hG wv we
  intro n G₂ _ _ hmin3 wv₂ we₂
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨v, c, hc, hz⟩ := exists_cycle_cycleWeightGroup_eq_zero_of_card_two hcard2 G₂ hmin3
    (fun x => (wv₂ x : ZMod 2)) (fun e => (we₂ e : ZMod 2))
  exact ⟨v, c, hc, (dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero 2 wv₂ we₂ c).mpr hz⟩

/-! ## 3. Kernel-Checked `K_5` Base Witness (`k = 3, minDegree = 4`) -/

/-- Non-vacuity check: `completeGraph (Fin 5)` has `minDegree = 4 = 3 + 1`. -/
theorem completeGraph_fin5_minDegree : (completeGraph (Fin 5)).minDegree = 4 := by
  simp [minDegree_top]

private def allNat3 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2

private lemma allNat3_iff (f : ℕ → Bool) :
    allNat3 f = true ↔ ∀ x : ℕ, x < 3 → f x = true := by
  simp only [allNat3, Bool.and_eq_true]
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ x hx => ?_,
    fun h => ⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩⟩
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

/-- Level-pruned 20-cycle hitting-set check on the 10 edge values `e_{ij} ∈ {0, 1, 2}` of `K_5`
(10 triangles, 3 four-cycles, and 7 five-cycles; prunes `K_4` to its 42 zero-free states). -/
private def k5AllAssignments : Bool :=
  allNat3 fun e01 => allNat3 fun e02 => allNat3 fun e12 =>
    ((e01 + e12 + e02) % 3 == 0) ||
    allNat3 fun e03 => allNat3 fun e13 =>
      ((e01 + e13 + e03) % 3 == 0) ||
      allNat3 fun e23 =>
        ((e02 + e23 + e03) % 3 == 0) ||
        ((e12 + e23 + e13) % 3 == 0) ||
        ((e01 + e12 + e23 + e03) % 3 == 0) ||
        ((e02 + e12 + e13 + e03) % 3 == 0) ||
        ((e01 + e13 + e23 + e02) % 3 == 0) ||
        allNat3 fun e04 => allNat3 fun e14 =>
          ((e01 + e14 + e04) % 3 == 0) ||
          ((e03 + e23 + e12 + e14 + e04) % 3 == 0) ||
          allNat3 fun e24 =>
            ((e02 + e24 + e04) % 3 == 0) ||
            ((e12 + e24 + e14) % 3 == 0) ||
            ((e01 + e14 + e24 + e23 + e03) % 3 == 0) ||
            ((e01 + e13 + e23 + e24 + e04) % 3 == 0) ||
            ((e02 + e24 + e14 + e13 + e03) % 3 == 0) ||
            allNat3 fun e34 =>
              ((e03 + e34 + e04) % 3 == 0) ||
              ((e13 + e34 + e14) % 3 == 0) ||
              ((e23 + e34 + e24) % 3 == 0) ||
              ((e02 + e12 + e13 + e34 + e04) % 3 == 0) ||
              ((e01 + e14 + e34 + e23 + e02) % 3 == 0) ||
              ((e01 + e12 + e24 + e34 + e03) % 3 == 0)

private theorem k5AllAssignments_true : k5AllAssignments = true := by
  decide +kernel

private lemma zmod3_natCast_sum_val (l : List (ZMod 3)) :
    (((l.map ZMod.val).sum : ℕ) : ZMod 3) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ZMod.natCast_zmod_val, ih]

private lemma zmod3_list_sum_eq_zero (l : List (ZMod 3))
    (h : (l.map ZMod.val).sum % 3 = 0) : l.sum = 0 := by
  have hcast : (((l.map ZMod.val).sum : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero h)
  exact zmod3_natCast_sum_val l ▸ hcast

private lemma cons_isCycle_of_nodup_and_len {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (p : G.Walk v u) (hnd : p.support.Nodup) (hlen : 2 ≤ p.length) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.length_cons]
  exact ⟨hnd, by omega⟩

private def k5Tri (a b c : Fin 5) (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 Walk.nil))

private def k5Quad (a b c d : Fin 5) (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))

private def k5Pent (a b c d e : Fin 5)
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ e) (h4 : e ≠ a) :
    (completeGraph (Fin 5)).Walk a a :=
  Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))))

private lemma k5Tri_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ a) (hnd : ([b, c, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(a, c)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Tri a b c h0 h1 h2, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(c, a) = s(a, c) := Sym2.eq_swap
  simp only [k5Tri, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

private lemma k5Quad_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c d : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ a)
    (hnd : ([b, c, d, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(c, d)).val + (w s(a, d)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Quad a b c d h0 h1 h2 h3, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(d, a) = s(a, d) := Sym2.eq_swap
  simp only [k5Quad, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

private lemma k5Pent_zero {w : Sym2 (Fin 5) → ZMod 3} {a b c d e : Fin 5}
    (h0 : a ≠ b) (h1 : b ≠ c) (h2 : c ≠ d) (h3 : d ≠ e) (h4 : e ≠ a)
    (hnd : ([b, c, d, e, a] : List (Fin 5)).Nodup)
    (hsum : ((w s(a, b)).val + (w s(b, c)).val + (w s(c, d)).val +
      (w s(d, e)).val + (w s(a, e)).val) % 3 = 0) :
    ∃ (v : Fin 5) (cyc : (completeGraph (Fin 5)).Walk v v),
      cyc.IsCycle ∧ (cyc.edges.map w).sum = 0 := by
  refine ⟨a, k5Pent a b c d e h0 h1 h2 h3 h4, cons_isCycle_of_nodup_and_len h0 _ hnd (by simp),
    zmod3_list_sum_eq_zero _ ?_⟩
  have hswap : s(e, a) = s(a, e) := Sym2.eq_swap
  simp only [k5Pent, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hswap]
  omega

/-- Every `ZMod 3` edge-weighting of `completeGraph (Fin 5)` has a simple cycle of edge-sum `0`. -/
theorem completeGraph_fin5_exists_zero_edge_cycle (w : Sym2 (Fin 5) → ZMod 3) :
    ∃ (v : Fin 5) (c : (completeGraph (Fin 5)).Walk v v),
      c.IsCycle ∧ (c.edges.map w).sum = 0 := by
  have s21 : s((2 : Fin 5), 1) = s(1, 2) := Sym2.eq_swap
  have s32 : s((3 : Fin 5), 2) = s(2, 3) := Sym2.eq_swap
  have s41 : s((4 : Fin 5), 1) = s(1, 4) := Sym2.eq_swap
  have s42 : s((4 : Fin 5), 2) = s(2, 4) := Sym2.eq_swap
  have s43 : s((4 : Fin 5), 3) = s(3, 4) := Sym2.eq_swap
  have h0 := k5AllAssignments_true
  unfold k5AllAssignments at h0
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 1)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 2)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 2)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with h | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide) h
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 3)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 3)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with h | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  rw [allNat3_iff] at h0; specialize h0 (w s(2, 3)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h0
  · exact k5Tri_zero (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Quad_zero (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Quad_zero (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s21]; exact h)
  · exact k5Quad_zero (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s32]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(0, 4)).val (ZMod.val_lt _)
  rw [allNat3_iff] at h0; specialize h0 (w s(1, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with (h | h) | h0
  · exact k5Tri_zero (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 3) (c := 2) (d := 1) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [s32, s21]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(2, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h0
  · exact k5Tri_zero (a := 0) (b := 2) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 1) (c := 4) (d := 2) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s42]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 3) (d := 2) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s32]; exact h)
  · exact k5Pent_zero (a := 0) (b := 2) (c := 4) (d := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s41]; exact h)
  rw [allNat3_iff] at h0; specialize h0 (w s(3, 4)).val (ZMod.val_lt _)
  simp only [Bool.or_eq_true, beq_iff_eq] at h0
  rcases h0 with ((((h | h) | h) | h) | h) | h
  · exact k5Tri_zero (a := 0) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 1) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Tri_zero (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide) h
  · exact k5Pent_zero (a := 0) (b := 2) (c := 1) (d := 3) (e := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s21]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 4) (d := 3) (e := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [s43, s32]; exact h)
  · exact k5Pent_zero (a := 0) (b := 1) (c := 2) (d := 4) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [s43]; exact h)

/-- **Kernel-checked `K_5` base witness (`k = 3, minDegree = 4`):**
Every integer vertex and edge weighting `(wv, we)` of `completeGraph (Fin 5)` admits a simple
cycle whose weight is divisible by `3`.
(Improves Diwan's Corollary 1 complete-graph threshold `k + 1 + 2Ω(k) = 6` down to `5` at `k = 3`,
and provides a concrete kernel-checked non-vacuity and base-case witness.) -/
theorem completeGraph_fin5_exists_cycle_weight_dvd_three
    (wv : Fin 5 → ℤ) (we : Sym2 (Fin 5) → ℤ) :
    ∃ (v : Fin 5) (c : (completeGraph (Fin 5)).Walk v v),
      c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  obtain ⟨v, c, hc, hz⟩ := completeGraph_fin5_exists_zero_edge_cycle (absorbedEdgeWeight 3 wv we)
  exact ⟨v, c, hc,
    (three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero wv we hc).mpr hz⟩

end S1Graphs
