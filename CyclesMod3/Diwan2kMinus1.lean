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
public import Mathlib.Data.Finset.Max

/-!
# `K`-Free Vertex-Deficit Proof of Diwan's Theorem 2 (`minDegree ≥ 2|A| - 1`)

Kernel-verified formalization of **Theorem 2** from Ajit A. Diwan,
*Cycles of weight divisible by `k`* (`arXiv:2407.01198v1`, Section 3, 2024):

Every finite undirected graph `G` with vertex weights `wv : V → A` and edge weights
`we : Sym2 V → A` in a finite abelian group `A` of order `|A| ≥ 2` and minimum degree
`G.minDegree ≥ 2 * |A| - 1` contains a simple cycle of zero total weight
(`cycleWeightGroup wv we c = 0`). Specializing `A = ZMod k` yields the integer divisibility
corollary `(k : ℤ) ∣ cycleWeight wv we c` for `2 * k - 1 ≤ G.minDegree`, serving as the
known companion baseline (Diwan `arXiv:2407.01198v1`, Theorem 2) to Diwan's Question 2
(`k + 1 ≤ G.minDegree`).

The proof adapts Diwan's Lemma 3 (`Types A, B, C(r), D(r)`) via `@minimumnz`'s `K`-free
maximum-deficit vertex induction (`Finset.exists_max_image U m`), completely eliminating
Diwan's auxiliary complete subgraph `K` and Case 2 graph surgery.
-/

@[expose] public section

namespace S1Graphs

open SimpleGraph

namespace Diwan2kMinus1

/-! ## 1. Walk and Path-Weight Algebra -/

/-- Endpoint-inclusive weight of a walk `P`: sum of vertex weights on `P.support` plus sum of
edge weights on `P.edges`. -/
def pathWeight {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {x y : V} (P : G.Walk x y) : A :=
  (P.support.map wv).sum + (P.edges.map we).sum

@[simp]
theorem pathWeight_nil {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) (x : V) :
    pathWeight wv we (Walk.nil : G.Walk x x) = wv x := by
  simp [pathWeight]

@[simp]
theorem pathWeight_cons {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u x y : V} (h : G.Adj u x) (P : G.Walk x y) :
    pathWeight wv we (Walk.cons h P) = wv u + we s(u, x) + pathWeight wv we P := by
  simp only [pathWeight, Walk.support_cons, Walk.edges_cons, List.map_cons, List.sum_cons]
  ac_rfl

@[simp]
theorem pathWeight_concat {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {x y u : V} (P : G.Walk x y) (h : G.Adj y u) :
    pathWeight wv we (P.concat h) = pathWeight wv we P + wv u + we s(y, u) := by
  simp only [pathWeight, Walk.support_concat, Walk.edges_concat, List.concat_eq_append,
    List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    add_zero]
  ac_rfl

@[simp]
theorem pathWeight_reverse {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {x y : V} (P : G.Walk x y) :
    pathWeight wv we P.reverse = pathWeight wv we P := by
  simp only [pathWeight, Walk.support_reverse, Walk.edges_reverse,
    List.map_reverse, List.sum_reverse]

theorem pathWeight_append {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {x y z : V} (P₁ : G.Walk x y) (P₂ : G.Walk y z) :
    pathWeight wv we (P₁.append P₂) = pathWeight wv we P₁ + pathWeight wv we P₂ - wv y := by
  induction P₁ with
  | nil =>
    simp only [Walk.nil_append, pathWeight_nil]
    exact (add_sub_cancel_left _ _).symm
  | cons h tail ih =>
    simp only [Walk.cons_append, pathWeight_cons, ih, sub_eq_add_neg]
    ac_rfl

theorem mem_support_append_iff {V : Type*} {G : SimpleGraph V} {x y z : V}
    (P₁ : G.Walk x y) (P₂ : G.Walk y z) (w : V) :
    w ∈ (P₁.append P₂).support ↔ w ∈ P₁.support ∨ w ∈ P₂.support := by
  induction P₁ with
  | nil =>
    simp only [Walk.nil_append, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun hw => hw ▸ P₂.start_mem_support) id⟩
  | cons h tail ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons, ih, or_assoc]

theorem append_isPath {V : Type*} {G : SimpleGraph V} {x y z : V}
    {P₁ : G.Walk x y} (h₁ : P₁.IsPath) :
    ∀ {P₂ : G.Walk y z}, P₂.IsPath →
      (∀ w, w ∈ P₁.support → w ∈ P₂.support → w = y) → (P₁.append P₂).IsPath := by
  induction P₁ with
  | nil =>
    intro P₂ h₂ _
    simpa using h₂
  | @cons a _ c hadj tail ih =>
    intro P₂ h₂ hinter
    rw [Walk.cons_isPath_iff] at h₁
    rcases h₁ with ⟨htail, ha_not⟩
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih htail h₂ (fun w hw₁ hw₂ => hinter w (List.mem_cons_of_mem a hw₁) hw₂), ?_⟩
    rw [mem_support_append_iff]
    rintro (ha_tail | ha_P₂)
    · exact ha_not ha_tail
    · have hay : a = c := hinter a List.mem_cons_self ha_P₂
      exact ha_not (hay ▸ tail.end_mem_support)

theorem cons_concat_isCycle_and_weight {V A : Type*} [AddCommGroup A] [DecidableEq V]
    {G : SimpleGraph V} (wv : V → A) (we : Sym2 V → A)
    {v x y : V} (P : G.Walk x y) (hP : P.IsPath)
    (hxy : x ≠ y) (hv_not : v ∉ P.support) (hvx : G.Adj v x) (hyv : G.Adj y v) :
    (Walk.cons hvx (P.concat hyv)).IsCycle ∧
      cycleWeightGroup wv we (Walk.cons hvx (P.concat hyv)) =
        pathWeight wv we P + wv v + we s(v, x) + we s(y, v) := by
  constructor
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hP.concat hv_not hyv, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (heP | he_eq)
    · exact hv_not (Walk.fst_mem_support_of_mem_edges P heP)
    · rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, hx_eq⟩ | ⟨_, hxy_eq⟩
      · exact hvx.ne hx_eq.symm
      · exact hxy hxy_eq
  · unfold cycleWeightGroup pathWeight
    rw [Walk.support_cons, List.tail_cons, Walk.support_concat,
      Walk.edges_cons, Walk.edges_concat]
    simp only [List.concat_eq_append, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    ac_rfl

/-! ## 2. Finite Abelian Group `Finset` Shift Lemmas -/

private def shiftFinset {A : Type*} [AddCommGroup A] [DecidableEq A]
    (W : Finset A) (c : A) : Finset A :=
  W.image (fun a => a + c)

private theorem card_shiftFinset {A : Type*} [AddCommGroup A] [DecidableEq A]
    (W : Finset A) (c : A) : (shiftFinset W c).card = W.card :=
  Finset.card_image_of_injective W (add_left_injective c)

private theorem mem_shiftFinset_iff {A : Type*} [AddCommGroup A] [DecidableEq A]
    {W : Finset A} {c b : A} : b ∈ shiftFinset W c ↔ ∃ a ∈ W, a + c = b :=
  Finset.mem_image

private theorem sub_mem_of_two_union_card_le {A : Type*} [AddCommGroup A] [DecidableEq A]
    {W : Finset A} {r : ℕ} (hcard : W.card = r) {c₁ c₂ d₁ d₂ : A}
    (hQ : (shiftFinset W c₁ ∪ shiftFinset W c₂).card ≤ r)
    (hS : (shiftFinset W (c₁ + d₁) ∪ shiftFinset W (c₂ - d₂)).card ≤ r)
    {y : A} (hy : y ∈ W) : y - (d₁ + d₂) ∈ W := by
  have hQ₁ : shiftFinset W c₁ = shiftFinset W c₁ ∪ shiftFinset W c₂ :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [card_shiftFinset, hcard]; exact hQ)
  have hQ₂ : shiftFinset W c₂ = shiftFinset W c₁ ∪ shiftFinset W c₂ :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [card_shiftFinset, hcard]; exact hQ)
  have hQ_eq : shiftFinset W c₁ = shiftFinset W c₂ := hQ₁.trans hQ₂.symm
  have hS₁ : shiftFinset W (c₁ + d₁) = shiftFinset W (c₁ + d₁) ∪ shiftFinset W (c₂ - d₂) :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [card_shiftFinset, hcard]; exact hS)
  have hS₂ : shiftFinset W (c₂ - d₂) = shiftFinset W (c₁ + d₁) ∪ shiftFinset W (c₂ - d₂) :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [card_shiftFinset, hcard]; exact hS)
  have hS_eq : shiftFinset W (c₁ + d₁) = shiftFinset W (c₂ - d₂) := hS₁.trans hS₂.symm
  have hy_mem : y + (c₂ - d₂) ∈ shiftFinset W (c₁ + d₁) := by
    rw [hS_eq, mem_shiftFinset_iff]
    exact ⟨y, hy, rfl⟩
  rw [mem_shiftFinset_iff] at hy_mem
  rcases hy_mem with ⟨j, hjW, hj_eq⟩
  have hj_mem : j + c₁ ∈ shiftFinset W c₂ := by
    rw [← hQ_eq, mem_shiftFinset_iff]
    exact ⟨j, hjW, rfl⟩
  rw [mem_shiftFinset_iff] at hj_mem
  rcases hj_mem with ⟨i, hiW, hi_eq⟩
  have hi_val : i = y - (d₁ + d₂) := by
    have hsum : (i + c₂) + d₁ = y + (c₂ - d₂) := by
      rw [hi_eq]
      simpa [add_assoc] using hj_eq
    refine eq_sub_iff_add_eq.mpr (add_right_cancel (b := c₂) ?_)
    calc i + (d₁ + d₂) + c₂ = (i + c₂ + d₁) + d₂ := by ac_rfl
      _ = (y + (c₂ - d₂)) + d₂ := by rw [hsum]
      _ = y + (c₂ - d₂ + d₂) := by ac_rfl
      _ = y + c₂ := by rw [sub_add_cancel]
  exact hi_val ▸ hiW

/-! ## 3. `K`-Free Configurations `ConfigA`, `ConfigB`, `ConfigC`, `ConfigD` -/

/-- Configuration of Type **A** (`K`-free deficit form): a vertex `x ∈ U` with deficit
`2 * k - 1 ≤ m x`. -/
def ConfigA {n : ℕ} (k : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, 2 * k - 1 ≤ m x

/-- Configuration of Type **B** (`K`-free deficit form): distinct `x, y ∈ U` with
`2 * k - 2 ≤ m x`, `2 * k - 2 ≤ m y`, joined by a simple path inside `U`. -/
def ConfigB {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 * k - 2 ≤ m x ∧ 2 * k - 2 ≤ m y ∧
    ∃ P : G.Walk x y, P.IsPath ∧ ∀ w ∈ P.support, w ∈ U

/-- Configuration of Type **C** of rank `r` (`2 ≤ r ≤ k`, `K`-free deficit form): distinct
`x, y ∈ U` with `2 * (k - r) + 1 ≤ m x`, `2 * (k - r) + 1 ≤ m y`, and `r` distinct path weights
achieved by simple `x`–`y` paths inside `U`. -/
def ConfigC {n : ℕ} {A : Type*} [AddCommGroup A] (G : SimpleGraph (Fin n))
    (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (k r : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ W : Finset A,
    x ≠ y ∧ 2 * (k - r) + 1 ≤ m x ∧ 2 * (k - r) + 1 ≤ m y ∧ W.card = r ∧
    ∀ a ∈ W, ∃ P : G.Walk x y, P.IsPath ∧ (∀ w ∈ P.support, w ∈ U) ∧ pathWeight wv we P = a

/-- Configuration of Type **D** of rank `r` (`2 ≤ r < k`, `K`-free deficit form): vertices
`x, y, z` with edges `xz, yz`, pairwise vertex-disjoint simple leg paths `Px : x ↝ x'`,
`Py : y ↝ y'`, `Pz : z ↝ z'` in `U` satisfying `2 * (k - r) - 1 ≤ m x'`, `2 * (k - r) ≤ m y'`,
`2 * (k - r) ≤ m z'`, and `r` distinct weights of simple `x`–`y` paths in `U` internally
vertex-disjoint from `Px, Py, Pz`. -/
def ConfigD {n : ℕ} {A : Type*} [AddCommGroup A] (G : SimpleGraph (Fin n))
    (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (k r : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ) : Prop :=
  ∃ (x y z x' y' z' : Fin n) (_ : G.Adj x z) (_ : G.Adj y z)
    (Px : G.Walk x x') (Py : G.Walk y y') (Pz : G.Walk z z') (W : Finset A),
    Px.IsPath ∧ Py.IsPath ∧ Pz.IsPath ∧
    (∀ w ∈ Px.support, w ∈ U) ∧ (∀ w ∈ Py.support, w ∈ U) ∧ (∀ w ∈ Pz.support, w ∈ U) ∧
    List.Disjoint Px.support Py.support ∧
    List.Disjoint Px.support Pz.support ∧
    List.Disjoint Py.support Pz.support ∧
    2 * (k - r) - 1 ≤ m x' ∧ 2 * (k - r) ≤ m y' ∧ 2 * (k - r) ≤ m z' ∧
    W.card = r ∧
    ∀ a ∈ W, ∃ P : G.Walk x y, P.IsPath ∧ (∀ w ∈ P.support, w ∈ U) ∧ pathWeight wv we P = a ∧
      (∀ w ∈ P.support, w ∈ Px.support → w = x) ∧
      (∀ w ∈ P.support, w ∈ Py.support → w = y) ∧
      (∀ w ∈ P.support, w ∉ Pz.support)

/-! ## 4. Case 1.4 Core Transition and `K`-Free Deficit Induction -/

private theorem configD_step_xz {n : ℕ} {A : Type*} [AddCommGroup A] [DecidableEq A]
    {G : SimpleGraph (Fin n)} {wv : Fin n → A} {we : Sym2 (Fin n) → A}
    {k r : ℕ} {U : Finset (Fin n)} {m : Fin n → ℕ} {v : Fin n} (hvU : v ∈ U)
    {x y z x' y' z' : Fin n} (hxz : G.Adj x z) (hyz : G.Adj y z)
    {Px : G.Walk x x'} {Py : G.Walk y y'} {Pz : G.Walk z z'} {W : Finset A}
    (hPx : Px.IsPath) (hPy : Py.IsPath) (hPz : Pz.IsPath)
    (hPx_U' : ∀ w ∈ Px.support, w ∈ U.erase v)
    (hPy_U' : ∀ w ∈ Py.support, w ∈ U.erase v)
    (hPz_U' : ∀ w ∈ Pz.support, w ∈ U.erase v)
    (hd_xy : List.Disjoint Px.support Py.support)
    (hd_xz : List.Disjoint Px.support Pz.support)
    (hd_yz : List.Disjoint Py.support Pz.support)
    (hW_card : W.card = r)
    (hW_paths : ∀ a ∈ W, ∃ P : G.Walk x y, P.IsPath ∧ (∀ w ∈ P.support, w ∈ U.erase v) ∧
      pathWeight wv we P = a ∧
      (∀ w ∈ P.support, w ∈ Px.support → w = x) ∧
      (∀ w ∈ P.support, w ∈ Py.support → w = y) ∧
      (∀ w ∈ P.support, w ∉ Pz.support))
    (hvx' : G.Adj v x') (hvz' : G.Adj v z')
    (hmy' : 2 * (k - (r + 1)) + 1 ≤ m y')
    (hmz' : 2 * (k - (r + 1)) + 1 ≤ m z')
    (hmv : 2 * (k - (r + 1)) + 1 ≤ m v) :
    (∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ cycleWeightGroup wv we c = 0) ∨
      ConfigC G wv we k (r + 1) U m := by
  have hy'U' : y' ∈ U.erase v := hPy_U' y' Py.end_mem_support
  have hz'U' : z' ∈ U.erase v := hPz_U' z' Pz.end_mem_support
  have hy'U : y' ∈ U := Finset.mem_of_mem_erase hy'U'
  have hz'U : z' ∈ U := Finset.mem_of_mem_erase hz'U'
  have hvy'_ne : v ≠ y' := fun h => (Finset.mem_erase.mp (h ▸ hy'U')).1 rfl
  have hvz'_ne : v ≠ z' := fun h => (Finset.mem_erase.mp (h ▸ hz'U')).1 rfl
  have hz'y'_ne : z' ≠ y' := fun h => hd_yz (h ▸ Py.end_mem_support) Pz.end_mem_support
  have hx'z'_ne : x' ≠ z' := fun h => hd_xz Px.end_mem_support (h ▸ Pz.end_mem_support)
  let L_vx : G.Walk v x := Walk.cons hvx' Px.reverse
  have hv_not_Px : v ∉ Px.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact fun hv => (Finset.mem_erase.mp (hPx_U' v hv)).1 rfl
  have hL_vx_path : L_vx.IsPath := hPx.reverse.cons hv_not_Px
  have hx_not_Pz : x ∉ Pz.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact fun hx => hd_xz Px.start_mem_support hx
  let L_z'x : G.Walk z' x := Pz.reverse.concat hxz.symm
  have hL_z'x_path : L_z'x.IsPath := hPz.reverse.concat hx_not_Pz hxz.symm
  let c₁ : A := pathWeight wv we L_vx + pathWeight wv we Py - wv y - wv x
  let c₂ : A := wv v + we s(v, z') + (pathWeight wv we L_z'x + pathWeight wv we Py - wv y - wv x)
  let d₁ : A := wv z' + we s(v, z')
  let d₂ : A := wv v + we s(v, z')
  have hQS_build : ∀ a ∈ W,
      (∃ Q : G.Walk v y', Q.IsPath ∧ (∀ w ∈ Q.support, w ∈ U) ∧ pathWeight wv we Q = a + c₁) ∧
      (∃ Q' : G.Walk v y', Q'.IsPath ∧ (∀ w ∈ Q'.support, w ∈ U) ∧ pathWeight wv we Q' = a + c₂) ∧
      (∃ S : G.Walk z' y',
        S.IsPath ∧ (∀ w ∈ S.support, w ∈ U) ∧ pathWeight wv we S = a + (c₁ + d₁)) ∧
      (∃ S' : G.Walk z' y',
        S'.IsPath ∧ (∀ w ∈ S'.support, w ∈ U) ∧ pathWeight wv we S' = a + (c₂ - d₂)) := by
    intro a haW
    obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
    let P_Py : G.Walk x y' := P.append Py
    have hP_Py_path : P_Py.IsPath := append_isPath hP_path hPy hP_Py
    have hP_Py_U' : ∀ w ∈ P_Py.support, w ∈ U.erase v := by
      intro w hw
      rw [mem_support_append_iff] at hw
      exact hw.elim (hP_U' w) (hPy_U' w)
    let Q : G.Walk v y' := L_vx.append P_Py
    have hQ_path : Q.IsPath := by
      refine append_isPath hL_vx_path hP_Py_path (fun w hw₁ hw₂ => ?_)
      simp only [L_vx, Walk.support_cons, Walk.support_reverse,
        List.mem_cons, List.mem_reverse] at hw₁
      rcases hw₁ with hw_eq | hw_Px
      · exact False.elim ((Finset.mem_erase.mp (hP_Py_U' w hw₂)).1 hw_eq)
      · rw [mem_support_append_iff] at hw₂
        rcases hw₂ with hw_P | hw_Py
        · exact hP_Px w hw_P hw_Px
        · exact False.elim (hd_xy hw_Px hw_Py)
    have hQ_U : ∀ w ∈ Q.support, w ∈ U := by
      intro w hw
      rw [mem_support_append_iff] at hw
      rcases hw with hw₁ | hw₂
      · simp only [L_vx, Walk.support_cons, Walk.support_reverse,
          List.mem_cons, List.mem_reverse] at hw₁
        exact hw₁.elim (fun h => h ▸ hvU) (fun h => Finset.mem_of_mem_erase (hPx_U' w h))
      · exact Finset.mem_of_mem_erase (hP_Py_U' w hw₂)
    have hQ_w : pathWeight wv we Q = a + c₁ := by
      simp only [Q, P_Py, c₁, pathWeight_append, hP_w, sub_eq_add_neg]
      ac_rfl
    have hz'_not_Q : z' ∉ Q.support := by
      rw [mem_support_append_iff]
      rintro (hw₁ | hw₂)
      · simp only [L_vx, Walk.support_cons, Walk.support_reverse,
          List.mem_cons, List.mem_reverse] at hw₁
        rcases hw₁ with h_eq | hz_Px
        · exact hvz'_ne h_eq.symm
        · exact hd_xz hz_Px Pz.end_mem_support
      · rw [mem_support_append_iff] at hw₂
        rcases hw₂ with hz_P | hz_Py
        · exact hP_Pz z' hz_P Pz.end_mem_support
        · exact hd_yz hz_Py Pz.end_mem_support
    let S : G.Walk z' y' := Walk.cons hvz'.symm Q
    have hS_path : S.IsPath := hQ_path.cons hz'_not_Q
    have hS_U : ∀ w ∈ S.support, w ∈ U := by
      intro w hw
      simp only [S, Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun h => h ▸ hz'U) (hQ_U w)
    have hS_w : pathWeight wv we S = a + (c₁ + d₁) := by
      have hs_swap : s(z', v) = s(v, z') := Sym2.eq_swap
      simp only [S, d₁, pathWeight_cons, hs_swap, hQ_w]
      ac_rfl
    let S' : G.Walk z' y' := L_z'x.append P_Py
    have hS'_path : S'.IsPath := by
      refine append_isPath hL_z'x_path hP_Py_path (fun w hw₁ hw₂ => ?_)
      simp only [L_z'x, Walk.support_concat, Walk.support_reverse,
        List.mem_append, List.mem_reverse, List.mem_singleton] at hw₁
      rcases hw₁ with hw_Pz | rfl
      · rw [mem_support_append_iff] at hw₂
        rcases hw₂ with hw_P | hw_Py
        · exact False.elim (hP_Pz w hw_P hw_Pz)
        · exact False.elim (hd_yz hw_Py hw_Pz)
      · rfl
    have hS'_U' : ∀ w ∈ S'.support, w ∈ U.erase v := by
      intro w hw
      rw [mem_support_append_iff] at hw
      rcases hw with hw₁ | hw₂
      · simp only [L_z'x, Walk.support_concat, Walk.support_reverse,
          List.mem_append, List.mem_reverse, List.mem_singleton] at hw₁
        exact hw₁.elim (hPz_U' w) (fun h => h ▸ hPx_U' x Px.start_mem_support)
      · exact hP_Py_U' w hw₂
    have hS'_U : ∀ w ∈ S'.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hS'_U' w hw)
    have hv_not_S' : v ∉ S'.support := fun hv => (Finset.mem_erase.mp (hS'_U' v hv)).1 rfl
    let Q' : G.Walk v y' := Walk.cons hvz' S'
    have hQ'_path : Q'.IsPath := hS'_path.cons hv_not_S'
    have hQ'_U : ∀ w ∈ Q'.support, w ∈ U := by
      intro w hw
      simp only [Q', Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun h => h ▸ hvU) (hS'_U w)
    have hS'_w_raw : pathWeight wv we S' =
        a + (pathWeight wv we L_z'x + pathWeight wv we Py - wv y - wv x) := by
      simp only [S', P_Py, pathWeight_append, hP_w, sub_eq_add_neg]
      ac_rfl
    have hQ'_w : pathWeight wv we Q' = a + c₂ := by
      simp only [Q', c₂, pathWeight_cons, hS'_w_raw]
      ac_rfl
    have hS'_w : pathWeight wv we S' = a + (c₂ - d₂) := by
      rw [hS'_w_raw]
      dsimp only [c₂, d₂]
      rw [add_sub_cancel_left]
    exact ⟨⟨Q, hQ_path, hQ_U, hQ_w⟩, ⟨Q', hQ'_path, hQ'_U, hQ'_w⟩,
      ⟨S, hS_path, hS_U, hS_w⟩, ⟨S', hS'_path, hS'_U, hS'_w⟩⟩
  let Qset : Finset A := shiftFinset W c₁ ∪ shiftFinset W c₂
  by_cases hQ_big : r + 1 ≤ Qset.card
  · obtain ⟨W', hW'_sub, hW'_card⟩ := Finset.exists_subset_card_eq hQ_big
    refine Or.inr ⟨v, hvU, y', hy'U, W', hvy'_ne, hmv, hmy', hW'_card, ?_⟩
    intro b hb
    have hbQ : b ∈ Qset := hW'_sub hb
    rw [Finset.mem_union, mem_shiftFinset_iff, mem_shiftFinset_iff] at hbQ
    rcases hbQ with ⟨a, haW, rfl⟩ | ⟨a, haW, rfl⟩
    · exact (hQS_build a haW).1
    · exact (hQS_build a haW).2.1
  · let Sset : Finset A := shiftFinset W (c₁ + d₁) ∪ shiftFinset W (c₂ - d₂)
    by_cases hS_big : r + 1 ≤ Sset.card
    · obtain ⟨W', hW'_sub, hW'_card⟩ := Finset.exists_subset_card_eq hS_big
      refine Or.inr ⟨z', hz'U, y', hy'U, W', hz'y'_ne, hmz', hmy', hW'_card, ?_⟩
      intro b hb
      have hbS : b ∈ Sset := hW'_sub hb
      rw [Finset.mem_union, mem_shiftFinset_iff, mem_shiftFinset_iff] at hbS
      rcases hbS with ⟨a, haW, rfl⟩ | ⟨a, haW, rfl⟩
      · exact (hQS_build a haW).2.2.1
      · exact (hQS_build a haW).2.2.2
    · have hQ_le : Qset.card ≤ r := by omega
      have hS_le : Sset.card ≤ r := by omega
      have hy_not_Pz : y ∉ Pz.support := fun hy => hd_yz Py.start_mem_support hy
      let L_yz' : G.Walk y z' := Walk.cons hyz Pz
      have hL_yz'_path : L_yz'.IsPath := hPz.cons hy_not_Pz
      let c₃ : A := wv v + we s(v, x') + pathWeight wv we Px - wv x + pathWeight wv we L_yz' - wv y
      have hT_build : ∀ a ∈ W, ∃ R : G.Walk x' z',
          R.IsPath ∧ (∀ w ∈ R.support, w ∈ U.erase v) ∧
          pathWeight wv we (Walk.cons hvx' R) = a + c₃ := by
        intro a haW
        obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, _, hP_Pz⟩ := hW_paths a haW
        let P_Pz : G.Walk x z' := P.append L_yz'
        have hP_Pz_path : P_Pz.IsPath := by
          refine append_isPath hP_path hL_yz'_path (fun w hw₁ hw₂ => ?_)
          simp only [L_yz', Walk.support_cons, List.mem_cons] at hw₂
          exact hw₂.elim id (fun hw_Pz => False.elim (hP_Pz w hw₁ hw_Pz))
        let R : G.Walk x' z' := Px.reverse.append P_Pz
        have hR_path : R.IsPath := by
          refine append_isPath hPx.reverse hP_Pz_path (fun w hw₁ hw₂ => ?_)
          rw [Walk.support_reverse, List.mem_reverse] at hw₁
          rw [mem_support_append_iff] at hw₂
          rcases hw₂ with hw_P | hw_L
          · exact hP_Px w hw_P hw₁
          · simp only [L_yz', Walk.support_cons, List.mem_cons] at hw_L
            rcases hw_L with rfl | hw_Pz
            · exact False.elim (hd_xy hw₁ Py.start_mem_support)
            · exact False.elim (hd_xz hw₁ hw_Pz)
        have hR_U' : ∀ w ∈ R.support, w ∈ U.erase v := by
          intro w hw
          rw [mem_support_append_iff] at hw
          rcases hw with hw_Px | hw_PPz
          · rw [Walk.support_reverse, List.mem_reverse] at hw_Px
            exact hPx_U' w hw_Px
          · rw [mem_support_append_iff] at hw_PPz
            rcases hw_PPz with hw_P | hw_L
            · exact hP_U' w hw_P
            · simp only [L_yz', Walk.support_cons, List.mem_cons] at hw_L
              exact hw_L.elim (fun h => h ▸ hPy_U' y Py.start_mem_support) (hPz_U' w)
        have hT_w : pathWeight wv we (Walk.cons hvx' R) = a + c₃ := by
          simp only [R, P_Pz, c₃, pathWeight_cons, pathWeight_append, pathWeight_reverse,
            hP_w, sub_eq_add_neg]
          ac_rfl
        exact ⟨R, hR_path, hR_U', hT_w⟩
      let w_edge : A := wv v + wv z' + we s(v, z')
      let Tset : Finset A := shiftFinset W c₃
      by_cases hmem_edge : w_edge ∈ Tset
      · rw [mem_shiftFinset_iff] at hmem_edge
        rcases hmem_edge with ⟨a₁, ha₁W, ha₁_eq⟩
        have ha_iW : a₁ - (d₁ + d₂) ∈ W :=
          sub_mem_of_two_union_card_le hW_card hQ_le hS_le ha₁W
        obtain ⟨R_i, hR_i_path, hR_i_U', hT_i_w⟩ := hT_build (a₁ - (d₁ + d₂)) ha_iW
        have hv_not_Ri : v ∉ R_i.support := fun hv => (Finset.mem_erase.mp (hR_i_U' v hv)).1 rfl
        obtain ⟨hCyc, hCyc_w⟩ :=
          cons_concat_isCycle_and_weight wv we R_i hR_i_path hx'z'_ne hv_not_Ri hvx' hvz'.symm
        refine Or.inl ⟨v, Walk.cons hvx' (R_i.concat hvz'.symm), hCyc, ?_⟩
        have hs_swap : s(z', v) = s(v, z') := Sym2.eq_swap
        rw [hCyc_w, hs_swap]
        simp only [pathWeight_cons] at hT_i_w
        have hd12 : d₁ + d₂ = w_edge + we s(v, z') := by
          dsimp only [w_edge, d₁, d₂]; ac_rfl
        calc pathWeight wv we R_i + wv v + we s(v, x') + we s(v, z')
            = (wv v + we s(v, x') + pathWeight wv we R_i) + we s(v, z') := by ac_rfl
          _ = (a₁ - (d₁ + d₂) + c₃) + we s(v, z') := by rw [hT_i_w]
          _ = (a₁ + c₃) - (d₁ + d₂) + we s(v, z') := by simp only [sub_eq_add_neg]; ac_rfl
          _ = w_edge - (d₁ + d₂) + we s(v, z') := by rw [ha₁_eq]
          _ = 0 := by rw [hd12, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel]
      · let W_full : Finset A := insert w_edge Tset
        have hW_full_card : W_full.card = r + 1 := by
          rw [Finset.card_insert_of_notMem hmem_edge, card_shiftFinset, hW_card]
        refine Or.inr ⟨v, hvU, z', hz'U, W_full, hvz'_ne, hmv, hmz', hW_full_card, ?_⟩
        intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hbT
        · let P_direct : G.Walk v z' := Walk.cons hvz' Walk.nil
          have hPd_path : P_direct.IsPath := by simp [P_direct, hvz'_ne]
          have hPd_U : ∀ w ∈ P_direct.support, w ∈ U := by
            intro w hw
            simp only [P_direct, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            exact hw.elim (fun h => h ▸ hvU) (fun h => h ▸ hz'U)
          have hPd_w : pathWeight wv we P_direct = w_edge := by
            simp only [P_direct, w_edge, pathWeight_cons, pathWeight_nil]
            ac_rfl
          exact ⟨P_direct, hPd_path, hPd_U, hPd_w⟩
        · rw [mem_shiftFinset_iff] at hbT
          rcases hbT with ⟨a, haW, rfl⟩
          obtain ⟨R, hR_path, hR_U', hT_w⟩ := hT_build a haW
          have hv_not_R : v ∉ R.support := fun hv => (Finset.mem_erase.mp (hR_U' v hv)).1 rfl
          let T : G.Walk v z' := Walk.cons hvx' R
          have hT_U : ∀ w ∈ T.support, w ∈ U := by
            intro w hw
            simp only [T, Walk.support_cons, List.mem_cons] at hw
            exact hw.elim (fun h => h ▸ hvU) (fun h => Finset.mem_of_mem_erase (hR_U' w h))
          exact ⟨T, hR_path.cons hv_not_R, hT_U, hT_w⟩

/-- **`K`-free vertex-deficit induction for Diwan's Lemma 3 (`Types A, B, C(r), D(r)`):**
Over any finite abelian group `A` with `2 ≤ Fintype.card A`, if `U` is a nonempty subset of
`Fin n` and `m : Fin n → ℕ` satisfies `2 * |A| - 1 ≤ deg_U(u) + m(u)` for every `u ∈ U`, then
either `G` contains a zero-weight simple cycle, or `(U, m)` contains one of `ConfigA`, `ConfigB`,
`ConfigC r` (`2 ≤ r ≤ |A|`), or `ConfigD r` (`2 ≤ r < |A|`).

Selecting `v ∈ U` maximizing `m(v)` via `Finset.exists_max_image` eliminates Diwan's auxiliary
clique `K` and Case 2 graph surgery completely. -/
theorem deficit_induction_general {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A) :
    ∀ (s : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ),
      U.card = s → U.Nonempty →
      (∀ u ∈ U, 2 * Fintype.card A - 1 ≤ (U.filter (fun w => G.Adj u w)).card + m u) →
      (∃ (u : Fin n) (c : G.Walk u u), c.IsCycle ∧ cycleWeightGroup wv we c = 0) ∨
        ConfigA (Fintype.card A) U m ∨
        ConfigB (Fintype.card A) G U m ∨
        (∃ r, 2 ≤ r ∧ r ≤ Fintype.card A ∧ ConfigC G wv we (Fintype.card A) r U m) ∨
        (∃ r, 2 ≤ r ∧ r < Fintype.card A ∧ ConfigD G wv we (Fintype.card A) r U m) := by
  let _ : DecidableEq A := Classical.decEq A
  set k : ℕ := Fintype.card A with hk_def
  intro s
  induction s with
  | zero =>
    intro U _ hcard hne _
    exact False.elim (Finset.card_ne_zero.mpr hne hcard)
  | succ s ih =>
    intro U m hcard hne hdeg
    obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U m hne
    by_cases hs0 : s = 0
    · subst hs0
      have hU_eq : U = {v} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
        rw [hz] at hvU ⊢
        rw [Finset.mem_singleton.mp hvU]
      have hfilt_empty : U.filter (fun w => G.Adj v w) = ∅ := by
        rw [hU_eq]
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hadj⟩
        exact G.loopless.irrefl w hadj
      have hmv : 2 * k - 1 ≤ m v := by
        have hd := hdeg v hvU
        rw [hfilt_empty, Finset.card_empty, zero_add] at hd
        exact hd
      exact Or.inr (Or.inl ⟨v, hvU, hmv⟩)
    · let U' : Finset (Fin n) := U.erase v
      have hcard' : U'.card = s := by
        rw [Finset.card_erase_of_mem hvU, hcard]
        omega
      have hne' : U'.Nonempty := Finset.card_pos.mp (by omega)
      let m' : Fin n → ℕ := fun u => if G.Adj v u then m u + 1 else m u
      have hdeg' : ∀ u ∈ U', 2 * k - 1 ≤ (U'.filter (fun w => G.Adj u w)).card + m' u := by
        intro u hu'
        have huU : u ∈ U := Finset.mem_of_mem_erase hu'
        have hd := hdeg u huU
        by_cases hadj : G.Adj v u
        · have hv_in : v ∈ U.filter (fun w => G.Adj u w) :=
            Finset.mem_filter.mpr ⟨hvU, hadj.symm⟩
          have hfeq : U'.filter (fun w => G.Adj u w) =
              (U.filter (fun w => G.Adj u w)).erase v := by
            ext w
            simp only [U', Finset.mem_filter, Finset.mem_erase, and_assoc]
          have hfc : (U'.filter (fun w => G.Adj u w)).card + 1 =
              (U.filter (fun w => G.Adj u w)).card := by
            rw [hfeq]
            exact Finset.card_erase_add_one hv_in
          simp only [m', ite_eq_left hadj]
          omega
        · have hadj' : ¬ G.Adj u v := fun h => hadj h.symm
          have hfeq : U'.filter (fun w => G.Adj u w) = U.filter (fun w => G.Adj u w) := by
            ext w
            simp only [U', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hwU⟩, hwu⟩; exact ⟨hwU, hwu⟩
            · rintro ⟨hwU, hwu⟩
              refine ⟨⟨?_, hwU⟩, hwu⟩
              rintro rfl
              exact hadj' hwu
          simp only [m', ite_eq_right hadj, hfeq]
          exact hd
      rcases ih U' m' hcard' hne' hdeg' with hCyc | hA' | hB' | hC' | hD'
      · exact Or.inl hCyc
      -- Case 1.1: ConfigA in U'
      · rcases hA' with ⟨x, hxU', hmx'⟩
        have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
        have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
        by_cases hadj : G.Adj v x
        · simp only [m', ite_eq_left hadj] at hmx'
          have hmx : 2 * k - 2 ≤ m x := by omega
          have hmv : 2 * k - 2 ≤ m v := le_trans hmx (hv_max x hxU)
          let P : G.Walk x v := Walk.cons hadj.symm Walk.nil
          have hP_path : P.IsPath := by simp [P, hxv]
          have hP_U : ∀ w ∈ P.support, w ∈ U := by
            intro w hw
            simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hw
            exact hw.elim (fun h => h ▸ hxU) (fun h => h ▸ hvU)
          exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx, hmv, P, hP_path, hP_U⟩))
        · simp only [m', ite_eq_right hadj] at hmx'
          exact Or.inr (Or.inl ⟨x, hxU, hmx'⟩)
      -- Case 1.2: ConfigB in U'
      · rcases hB' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP_path, hP_U'⟩
        have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
        have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
        have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
        have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
        have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
        have hP_U : ∀ w ∈ P.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hP_U' w hw)
        by_cases hvx : G.Adj v x
        · by_cases hvy : G.Adj v y
          · simp only [m', ite_eq_left hvx] at hmx'
            simp only [m', ite_eq_left hvy] at hmy'
            have hmx : 2 * (k - 2) + 1 ≤ m x := by omega
            have hmy : 2 * (k - 2) + 1 ≤ m y := by omega
            have hmv : 2 * (k - 2) + 1 ≤ m v := le_trans hmx (hv_max x hxU)
            let P_vxvy : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
            have hP_vxvy_path : P_vxvy.IsPath := by
              rw [Walk.cons_isPath_iff]
              exact ⟨by simp [hvy.ne], by simp [hxv, hxy]⟩
            have hP_vxvy_U : ∀ w ∈ P_vxvy.support, w ∈ U := by
              intro w hw
              simp only [P_vxvy, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · exact hxU
              · exact hvU
              · exact hyU
            let P_vxP : G.Walk v y := Walk.cons hvx P
            have hP_vxP_path : P_vxP.IsPath := hP_path.cons hv_not_P
            have hP_vxP_U : ∀ w ∈ P_vxP.support, w ∈ U := by
              intro w hw
              simp only [P_vxP, Walk.support_cons, List.mem_cons] at hw
              exact hw.elim (fun h => h ▸ hvU) (hP_U w)
            let P_vy : G.Walk v y := Walk.cons hvy Walk.nil
            have hP_vy_path : P_vy.IsPath := by simp [P_vy, hvy.ne]
            have hP_vy_U : ∀ w ∈ P_vy.support, w ∈ U := by
              intro w hw
              simp only [P_vy, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              exact hw.elim (fun h => h ▸ hvU) (fun h => h ▸ hyU)
            let P_Pyv : G.Walk x v := P.concat hvy.symm
            have hP_Pyv_path : P_Pyv.IsPath := hP_path.concat hv_not_P hvy.symm
            have hP_Pyv_U : ∀ w ∈ P_Pyv.support, w ∈ U := by
              intro w hw
              simp only [P_Pyv, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
              exact hw.elim (hP_U w) (fun h => h ▸ hvU)
            let P_xv : G.Walk x v := Walk.cons hvx.symm Walk.nil
            have hP_xv_path : P_xv.IsPath := by simp [P_xv, hxv]
            have hP_xv_U : ∀ w ∈ P_xv.support, w ∈ U := by
              intro w hw
              simp only [P_xv, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hw
              exact hw.elim (fun h => h ▸ hxU) (fun h => h ▸ hvU)
            by_cases heq1 : pathWeight wv we P = pathWeight wv we P_vxvy
            · by_cases heq2 : pathWeight wv we P_vxP = pathWeight wv we P_vy
              · by_cases heq3 : pathWeight wv we P_Pyv = pathWeight wv we P_xv
                · obtain ⟨hCyc, hCyc_w⟩ :=
                    cons_concat_isCycle_and_weight wv we P hP_path hxy hv_not_P hvx hvy.symm
                  refine Or.inl ⟨v, Walk.cons hvx (P.concat hvy.symm), hCyc, ?_⟩
                  rw [hCyc_w]
                  have hs_xv : s(x, v) = s(v, x) := Sym2.eq_swap
                  have hs_vy : s(v, y) = s(y, v) := Sym2.eq_swap
                  simp only [P_vxvy, P_vxP, P_vy, P_Pyv, P_xv, pathWeight_cons,
                    pathWeight_concat, pathWeight_nil, hs_xv, hs_vy] at heq1 heq2 heq3
                  have h23 := congrArg₂ (· + ·) heq2 heq3
                  refine add_right_cancel (b := pathWeight wv we P + wv v) ?_
                  calc pathWeight wv we P + wv v + we s(v, x) + we s(y, v) +
                        (pathWeight wv we P + wv v)
                      = (wv v + we s(v, x) + pathWeight wv we P) +
                        (pathWeight wv we P + wv v + we s(y, v)) := by ac_rfl
                    _ = (wv v + we s(y, v) + wv y) +
                        (wv x + we s(v, x) + wv v) := h23
                    _ = (wv x + we s(v, x) + (wv v + we s(y, v) + wv y)) + wv v := by ac_rfl
                    _ = pathWeight wv we P + wv v := by rw [← heq1]
                    _ = 0 + (pathWeight wv we P + wv v) := (zero_add _).symm
                · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, hA, x, hxU, v, hvU,
                    {pathWeight wv we P_Pyv, pathWeight wv we P_xv}, hxv, hmx, hmv,
                    Finset.card_pair heq3, ?_⟩)))
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  exact ha.elim (fun h => ⟨P_Pyv, hP_Pyv_path, hP_Pyv_U, h.symm⟩)
                    (fun h => ⟨P_xv, hP_xv_path, hP_xv_U, h.symm⟩)
              · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, hA, v, hvU, y, hyU,
                  {pathWeight wv we P_vxP, pathWeight wv we P_vy}, hyv_ne.symm, hmv, hmy,
                  Finset.card_pair heq2, ?_⟩)))
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                exact ha.elim (fun h => ⟨P_vxP, hP_vxP_path, hP_vxP_U, h.symm⟩)
                  (fun h => ⟨P_vy, hP_vy_path, hP_vy_U, h.symm⟩)
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, hA, x, hxU, y, hyU,
                {pathWeight wv we P, pathWeight wv we P_vxvy}, hxy, hmx, hmy,
                Finset.card_pair heq1, ?_⟩)))
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              exact ha.elim (fun h => ⟨P, hP_path, hP_U, h.symm⟩)
                (fun h => ⟨P_vxvy, hP_vxvy_path, hP_vxvy_U, h.symm⟩)
          · simp only [m', ite_eq_right hvy] at hmy'
            have hmv : 2 * k - 2 ≤ m v := le_trans hmy' (hv_max y hyU)
            let P' : G.Walk v y := Walk.cons hvx P
            have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
              intro w hw
              simp only [P', Walk.support_cons, List.mem_cons] at hw
              exact hw.elim (fun h => h ▸ hvU) (hP_U w)
            exact Or.inr (Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv, hmy',
              P', hP_path.cons hv_not_P, hP'_U⟩))
        · simp only [m', ite_eq_right hvx] at hmx'
          by_cases hvy : G.Adj v y
          · have hmv : 2 * k - 2 ≤ m v := le_trans hmx' (hv_max x hxU)
            let P' : G.Walk x v := P.concat hvy.symm
            have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
              intro w hw
              simp only [P', Walk.support_concat, List.mem_append, List.mem_singleton] at hw
              exact hw.elim (hP_U w) (fun h => h ▸ hvU)
            exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv,
              P', hP_path.concat hv_not_P hvy.symm, hP'_U⟩))
          · simp only [m', ite_eq_right hvy] at hmy'
            exact Or.inr (Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP_path, hP_U⟩))
      -- Case 1.3: ConfigC r in U'
      · rcases hC' with ⟨r, hr2, hrk, x, hxU', y, hyU', W, hxy, hmx', hmy', hW_card, hW_paths⟩
        have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
        have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
        have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
        have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
        by_cases hvx : G.Adj v x
        · by_cases hvy : G.Adj v y
          · by_cases hr_eq : r = k
            · have hW_univ : W = Finset.univ := Finset.eq_univ_of_card W (hW_card.trans hr_eq)
              let c₀ : A := wv v + we s(v, x) + we s(y, v)
              have hmem : -c₀ ∈ W := by simp [hW_univ]
              obtain ⟨P, hP_path, hP_U', hP_w⟩ := hW_paths (-c₀) hmem
              have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
              obtain ⟨hCyc, hCyc_w⟩ :=
                cons_concat_isCycle_and_weight wv we P hP_path hxy hv_not_P hvx hvy.symm
              refine Or.inl ⟨v, Walk.cons hvx (P.concat hvy.symm), hCyc, ?_⟩
              rw [hCyc_w, hP_w]
              have hc0_sum : -c₀ + wv v + we s(v, x) + we s(y, v) = -c₀ + c₀ := by
                dsimp only [c₀]; ac_rfl
              rw [hc0_sum, neg_add_cancel]
            · have hr_lt : r < k := by omega
              simp only [m', ite_eq_left hvx] at hmx'
              simp only [m', ite_eq_left hvy] at hmy'
              have hmx : 2 * (k - r) ≤ m x := by omega
              have hmy : 2 * (k - r) ≤ m y := by omega
              have hmv : 2 * (k - r) ≤ m v := le_trans hmx (hv_max x hxU)
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                x, y, v, x, y, v, hvx.symm, hvy.symm, Walk.nil, Walk.nil, Walk.nil, W,
                Walk.IsPath.nil, Walk.IsPath.nil, Walk.IsPath.nil,
                by simp [hxU], by simp [hyU], by simp [hvU],
                by simp [hxy.symm], by simp [hxv.symm], by simp [hyv_ne.symm],
                by omega, hmy, hmv, hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w⟩ := hW_paths a haW
              refine ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw), hP_w,
                by simp, by simp, ?_⟩
              intro w hw hv_mem
              simp only [Walk.support_nil, List.mem_singleton] at hv_mem
              exact (Finset.mem_erase.mp (hP_U' w hw)).1 hv_mem
          · simp only [m', ite_eq_right hvy] at hmy'
            have hmv : 2 * (k - r) + 1 ≤ m v := le_trans hmy' (hv_max y hyU)
            let W' : Finset A := shiftFinset W (wv v + we s(v, x))
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrk, v, hvU, y, hyU, W',
              hyv_ne.symm, hmv, hmy', (card_shiftFinset W _).trans hW_card, ?_⟩)))
            intro b hb
            rw [mem_shiftFinset_iff] at hb
            rcases hb with ⟨a, haW, rfl⟩
            obtain ⟨P, hP_path, hP_U', hP_w⟩ := hW_paths a haW
            have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
            let Q : G.Walk v y := Walk.cons hvx P
            have hQ_U : ∀ w ∈ Q.support, w ∈ U := by
              intro w hw
              simp only [Q, Walk.support_cons, List.mem_cons] at hw
              exact hw.elim (fun h => h ▸ hvU) (fun h => Finset.mem_of_mem_erase (hP_U' w h))
            have hQ_w : pathWeight wv we Q = a + (wv v + we s(v, x)) := by
              simp only [Q, pathWeight_cons, hP_w]
              ac_rfl
            exact ⟨Q, hP_path.cons hv_not_P, hQ_U, hQ_w⟩
        · simp only [m', ite_eq_right hvx] at hmx'
          by_cases hvy : G.Adj v y
          · have hmv : 2 * (k - r) + 1 ≤ m v := le_trans hmx' (hv_max x hxU)
            let W' : Finset A := shiftFinset W (wv v + we s(y, v))
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrk, x, hxU, v, hvU, W',
              hxv, hmx', hmv, (card_shiftFinset W _).trans hW_card, ?_⟩)))
            intro b hb
            rw [mem_shiftFinset_iff] at hb
            rcases hb with ⟨a, haW, rfl⟩
            obtain ⟨P, hP_path, hP_U', hP_w⟩ := hW_paths a haW
            have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
            let Q : G.Walk x v := P.concat hvy.symm
            have hQ_U : ∀ w ∈ Q.support, w ∈ U := by
              intro w hw
              simp only [Q, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
              exact hw.elim (fun h => Finset.mem_of_mem_erase (hP_U' w h)) (fun h => h ▸ hvU)
            have hQ_w : pathWeight wv we Q = a + (wv v + we s(y, v)) := by
              simp only [Q, pathWeight_concat, hP_w]
              ac_rfl
            exact ⟨Q, hP_path.concat hv_not_P hvy.symm, hQ_U, hQ_w⟩
          · simp only [m', ite_eq_right hvy] at hmy'
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrk, x, hxU, y, hyU, W,
              hxy, hmx', hmy', hW_card, ?_⟩)))
            intro a haW
            obtain ⟨P, hP_path, hP_U', hP_w⟩ := hW_paths a haW
            exact ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw), hP_w⟩
      -- Case 1.4: ConfigD r in U'
      · rcases hD' with ⟨r, hr2, hr_lt, x, y, z, x', y', z', hxz, hyz, Px, Py, Pz, W,
          hPx, hPy, hPz, hPx_U', hPy_U', hPz_U', hd_xy, hd_xz, hd_yz,
          hmx', hmy', hmz', hW_card, hW_paths⟩
        have hx'U : x' ∈ U := Finset.mem_of_mem_erase (hPx_U' x' Px.end_mem_support)
        have hy'U : y' ∈ U := Finset.mem_of_mem_erase (hPy_U' y' Py.end_mem_support)
        have hz'U : z' ∈ U := Finset.mem_of_mem_erase (hPz_U' z' Pz.end_mem_support)
        have hPx_U : ∀ w ∈ Px.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hPx_U' w hw)
        have hPy_U : ∀ w ∈ Py.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hPy_U' w hw)
        have hPz_U : ∀ w ∈ Pz.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hPz_U' w hw)
        by_cases hvx' : G.Adj v x'
        · by_cases hvz' : G.Adj v z'
          -- v adjacent to x' and z' (covers {x', z'} and {x', y', z'})
          · have hmz'_u : 2 * (k - (r + 1)) + 1 ≤ m z' := by
              simp only [m', ite_eq_left hvz'] at hmz'
              omega
            have hmy'_u : 2 * (k - (r + 1)) + 1 ≤ m y' := by
              by_cases hvy' : G.Adj v y'
              · simp only [m', ite_eq_left hvy'] at hmy'; omega
              · simp only [m', ite_eq_right hvy'] at hmy'; omega
            have hmv_u : 2 * (k - (r + 1)) + 1 ≤ m v := le_trans hmz'_u (hv_max z' hz'U)
            rcases configD_step_xz hvU hxz hyz hPx hPy hPz hPx_U' hPy_U' hPz_U'
                hd_xy hd_xz hd_yz hW_card hW_paths hvx' hvz' hmy'_u hmz'_u hmv_u with hCyc | hCr1
            · exact Or.inl hCyc
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + 1, by omega, by omega, hCr1⟩)))
          · simp only [m', ite_eq_right hvz'] at hmz'
            have hmv_2kr : 2 * (k - r) ≤ m v := le_trans hmz' (hv_max z' hz'U)
            have hv_not_Px : v ∉ Px.support := fun hv => (Finset.mem_erase.mp (hPx_U' v hv)).1 rfl
            let Px_v : G.Walk x v := Px.concat hvx'.symm
            have hPx_v_path : Px_v.IsPath := hPx.concat hv_not_Px hvx'.symm
            have hPx_v_U : ∀ w ∈ Px_v.support, w ∈ U := by
              intro w hw
              simp only [Px_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
              exact hw.elim (hPx_U w) (fun h => h ▸ hvU)
            have hd_vx_y : List.Disjoint Px_v.support Py.support := by
              intro w hw₁ hw₂
              simp only [Px_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₁
              rcases hw₁ with hw_Px | rfl
              · exact hd_xy hw_Px hw₂
              · exact (Finset.mem_erase.mp (hPy_U' w hw₂)).1 rfl
            have hd_vx_z : List.Disjoint Px_v.support Pz.support := by
              intro w hw₁ hw₂
              simp only [Px_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₁
              rcases hw₁ with hw_Px | rfl
              · exact hd_xz hw_Px hw₂
              · exact (Finset.mem_erase.mp (hPz_U' w hw₂)).1 rfl
            by_cases hvy' : G.Adj v y'
            -- {x', y'} only: swap (x, v, Px_v) ↔ (y, y', Py)
            · simp only [m', ite_eq_left hvy'] at hmy'
              have hmy'_u : 2 * (k - r) - 1 ≤ m y' := by omega
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                y, x, z, y', v, z', hyz, hxz, Py, Px_v, Pz, W,
                hPy, hPx_v_path, hPz, hPy_U, hPx_v_U, hPz_U,
                hd_vx_y.symm, hd_yz, hd_vx_z, hmy'_u, hmv_2kr, hmz', hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
              refine ⟨P.reverse, hP_path.reverse, ?_, by rw [pathWeight_reverse, hP_w], ?_, ?_, ?_⟩
              · intro w hw
                rw [Walk.support_reverse, List.mem_reverse] at hw
                exact Finset.mem_of_mem_erase (hP_U' w hw)
              · intro w hw hw_Py
                rw [Walk.support_reverse, List.mem_reverse] at hw
                exact hP_Py w hw hw_Py
              · intro w hw hw_Pxv
                rw [Walk.support_reverse, List.mem_reverse] at hw
                simp only [Px_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw_Pxv
                rcases hw_Pxv with hw_Px | rfl
                · exact hP_Px w hw hw_Px
                · exact False.elim ((Finset.mem_erase.mp (hP_U' w hw)).1 rfl)
              · intro w hw
                rw [Walk.support_reverse, List.mem_reverse] at hw
                exact hP_Pz w hw
            -- {x'} only: extend Px to v
            · simp only [m', ite_eq_right hvy'] at hmy'
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                x, y, z, v, y', z', hxz, hyz, Px_v, Py, Pz, W,
                hPx_v_path, hPy, hPz, hPx_v_U, hPy_U, hPz_U,
                hd_vx_y, hd_vx_z, hd_yz, by omega, hmy', hmz', hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
              refine ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw),
                hP_w, ?_, hP_Py, hP_Pz⟩
              intro w hw hw_Pxv
              simp only [Px_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw_Pxv
              rcases hw_Pxv with hw_Px | rfl
              · exact hP_Px w hw hw_Px
              · exact False.elim ((Finset.mem_erase.mp (hP_U' w hw)).1 rfl)
        · simp only [m', ite_eq_right hvx'] at hmx'
          by_cases hvy' : G.Adj v y'
          · by_cases hvz' : G.Adj v z'
            -- {y', z'} only: swap (x, x', Px) ↔ (y, y', Py) and apply configD_step_xz
            · simp only [m', ite_eq_left hvz'] at hmz'
              have hmx'_u : 2 * (k - (r + 1)) + 1 ≤ m x' := by omega
              have hmz'_u : 2 * (k - (r + 1)) + 1 ≤ m z' := by omega
              have hmv_u : 2 * (k - (r + 1)) + 1 ≤ m v := le_trans hmz'_u (hv_max z' hz'U)
              have hW_paths_rev : ∀ a ∈ W, ∃ P : G.Walk y x, P.IsPath ∧
                  (∀ w ∈ P.support, w ∈ U.erase v) ∧ pathWeight wv we P = a ∧
                  (∀ w ∈ P.support, w ∈ Py.support → w = y) ∧
                  (∀ w ∈ P.support, w ∈ Px.support → w = x) ∧
                  (∀ w ∈ P.support, w ∉ Pz.support) := by
                intro a haW
                obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
                refine ⟨P.reverse, hP_path.reverse, ?_, by rw [pathWeight_reverse, hP_w],
                  ?_, ?_, ?_⟩
                · intro w hw; rw [Walk.support_reverse, List.mem_reverse] at hw; exact hP_U' w hw
                · intro w hw; rw [Walk.support_reverse, List.mem_reverse] at hw; exact hP_Py w hw
                · intro w hw; rw [Walk.support_reverse, List.mem_reverse] at hw; exact hP_Px w hw
                · intro w hw; rw [Walk.support_reverse, List.mem_reverse] at hw; exact hP_Pz w hw
              rcases configD_step_xz hvU hyz hxz hPy hPx hPz hPy_U' hPx_U' hPz_U'
                  hd_xy.symm hd_yz hd_xz hW_card hW_paths_rev hvy' hvz' hmx'_u hmz'_u hmv_u with
                hCyc | hCr1
              · exact Or.inl hCyc
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + 1, by omega, by omega, hCr1⟩)))
            -- {y'} only: extend Py to v
            · simp only [m', ite_eq_right hvz'] at hmz'
              have hmv_2kr : 2 * (k - r) ≤ m v := le_trans hmz' (hv_max z' hz'U)
              have hv_not_Py : v ∉ Py.support := fun hv => (Finset.mem_erase.mp (hPy_U' v hv)).1 rfl
              let Py_v : G.Walk y v := Py.concat hvy'.symm
              have hPy_v_path : Py_v.IsPath := hPy.concat hv_not_Py hvy'.symm
              have hPy_v_U : ∀ w ∈ Py_v.support, w ∈ U := by
                intro w hw
                simp only [Py_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
                exact hw.elim (hPy_U w) (fun h => h ▸ hvU)
              have hd_x_vy : List.Disjoint Px.support Py_v.support := by
                intro w hw₁ hw₂
                simp only [Py_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₂
                rcases hw₂ with hw_Py | rfl
                · exact hd_xy hw₁ hw_Py
                · exact (Finset.mem_erase.mp (hPx_U' w hw₁)).1 rfl
              have hd_vy_z : List.Disjoint Py_v.support Pz.support := by
                intro w hw₁ hw₂
                simp only [Py_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₁
                rcases hw₁ with hw_Py | rfl
                · exact hd_yz hw_Py hw₂
                · exact (Finset.mem_erase.mp (hPz_U' w hw₂)).1 rfl
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                x, y, z, x', v, z', hxz, hyz, Px, Py_v, Pz, W,
                hPx, hPy_v_path, hPz, hPx_U, hPy_v_U, hPz_U,
                hd_x_vy, hd_xz, hd_vy_z, hmx', hmv_2kr, hmz', hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
              refine ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw),
                hP_w, hP_Px, ?_, hP_Pz⟩
              intro w hw hw_Pyv
              simp only [Py_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw_Pyv
              rcases hw_Pyv with hw_Py | rfl
              · exact hP_Py w hw hw_Py
              · exact False.elim ((Finset.mem_erase.mp (hP_U' w hw)).1 rfl)
          · simp only [m', ite_eq_right hvy'] at hmy'
            by_cases hvz' : G.Adj v z'
            -- {z'} only: extend Pz to v
            · have hmv_2kr : 2 * (k - r) ≤ m v := le_trans hmy' (hv_max y' hy'U)
              have hv_not_Pz : v ∉ Pz.support := fun hv => (Finset.mem_erase.mp (hPz_U' v hv)).1 rfl
              let Pz_v : G.Walk z v := Pz.concat hvz'.symm
              have hPz_v_path : Pz_v.IsPath := hPz.concat hv_not_Pz hvz'.symm
              have hPz_v_U : ∀ w ∈ Pz_v.support, w ∈ U := by
                intro w hw
                simp only [Pz_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw
                exact hw.elim (hPz_U w) (fun h => h ▸ hvU)
              have hd_x_vz : List.Disjoint Px.support Pz_v.support := by
                intro w hw₁ hw₂
                simp only [Pz_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₂
                rcases hw₂ with hw_Pz | rfl
                · exact hd_xz hw₁ hw_Pz
                · exact (Finset.mem_erase.mp (hPx_U' w hw₁)).1 rfl
              have hd_y_vz : List.Disjoint Py.support Pz_v.support := by
                intro w hw₁ hw₂
                simp only [Pz_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw₂
                rcases hw₂ with hw_Pz | rfl
                · exact hd_yz hw₁ hw_Pz
                · exact (Finset.mem_erase.mp (hPy_U' w hw₁)).1 rfl
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                x, y, z, x', y', v, hxz, hyz, Px, Py, Pz_v, W,
                hPx, hPy, hPz_v_path, hPx_U, hPy_U, hPz_v_U,
                hd_xy, hd_x_vz, hd_y_vz, hmx', hmy', hmv_2kr, hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
              refine ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw),
                hP_w, hP_Px, hP_Py, ?_⟩
              intro w hw hw_Pzv
              simp only [Pz_v, Walk.support_concat, List.mem_append, List.mem_singleton] at hw_Pzv
              rcases hw_Pzv with hw_Pz | rfl
              · exact hP_Pz w hw hw_Pz
              · exact (Finset.mem_erase.mp (hP_U' w hw)).1 rfl
            -- ∅: unchanged ConfigD r
            · simp only [m', ite_eq_right hvz'] at hmz'
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                x, y, z, x', y', z', hxz, hyz, Px, Py, Pz, W,
                hPx, hPy, hPz, hPx_U, hPy_U, hPz_U,
                hd_xy, hd_xz, hd_yz, hmx', hmy', hmz', hW_card, ?_⟩)))
              intro a haW
              obtain ⟨P, hP_path, hP_U', hP_w, hP_Px, hP_Py, hP_Pz⟩ := hW_paths a haW
              exact ⟨P, hP_path, fun w hw => Finset.mem_of_mem_erase (hP_U' w hw),
                hP_w, hP_Px, hP_Py, hP_Pz⟩

/-! ## 5. Diwan's Theorem 2 (`minDegree ≥ 2|A| - 1` and Integer `2k - 1` Corollary) -/

theorem exists_zero_cycle_fin {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : 2 * Fintype.card A - 1 ≤ G.minDegree)
    (wv : Fin n → A) (we : Sym2 (Fin n) → A) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ cycleWeightGroup wv we c = 0 := by
  have _ : Nonempty (Fin n) := hconn.nonempty
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      2 * Fintype.card A - 1 ≤ (Finset.univ.filter (fun w => G.Adj u w)).card + 0 := by
    intro u _
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, add_zero]
    exact le_trans hmin (G.minDegree_le_degree u)
  rcases deficit_induction_general hA G wv we n Finset.univ (fun _ => 0)
      (Fintype.card_fin n) hne hdeg with
    hCyc | ⟨_, _, hmA⟩ | ⟨_, _, _, _, _, hmB, _⟩ |
      ⟨r, _, hrk, _, _, _, _, _, _, hmC, _⟩ |
      ⟨r, _, hr_lt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmD, _⟩
  · exact hCyc
  · dsimp only at hmA; omega
  · dsimp only at hmB; omega
  · dsimp only at hmC; omega
  · dsimp only at hmD; omega

end Diwan2kMinus1

/-- **Diwan's Theorem 2 (Abelian-Group Formulation; Ajit A. Diwan, `arXiv:2407.01198v1`,
Theorem 2):**
Every finite undirected graph `G` with vertex weights `wv : V → A` and edge weights
`we : Sym2 V → A` in a finite abelian group `A` of order `2 ≤ Fintype.card A` and minimum degree
`2 * Fintype.card A - 1 ≤ G.minDegree` contains a simple cycle of zero total weight
(`cycleWeightGroup wv we c = 0`). -/
theorem exists_zero_cycle_of_two_card_sub_one_le_minDegree
    {V : Type*} [Fintype V] {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 2 * Fintype.card A - 1 ≤ G.minDegree) (wv : V → A) (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ cycleWeightGroup wv we c = 0 := by
  have hpos : 1 ≤ G.minDegree := by omega
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G hpos
  let _ := inst
  obtain ⟨v₀, c₀, hc₀, hw₀⟩ :=
    Diwan2kMinus1.exists_zero_cycle_fin hA G₂ hconn (le_trans hG hmin) (wv ∘ f) (we ∘ Sym2.map f)
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeightGroup] using hw₀

/-- **Diwan's Theorem 2 (Integer Divisibility Baseline; Ajit A. Diwan, `arXiv:2407.01198v1`,
Theorem 2):**
Known companion baseline to Diwan's Question 2 (`k + 1 ≤ G.minDegree`): for every `k ≥ 2`
and every finite undirected graph `G` with `2 * k - 1 ≤ G.minDegree` and integer vertex/edge
weights `(wv, we)`, there exists a simple cycle `c` whose total weight `cycleWeight wv we c` is
divisible by `k`. -/
theorem exists_cycle_weight_dvd_of_two_mul_sub_one (k : ℕ) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 2 * k - 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  have _ : NeZero k := ⟨by omega⟩
  have hcard : Fintype.card (ZMod k) = k := ZMod.card k
  have hA : 2 ≤ Fintype.card (ZMod k) := by omega
  have hG' : 2 * Fintype.card (ZMod k) - 1 ≤ G.minDegree := by omega
  obtain ⟨v, c, hc, hzero⟩ :=
    exists_zero_cycle_of_two_card_sub_one_le_minDegree hA G hG'
      (fun x => (wv x : ZMod k)) (fun e => (we e : ZMod k))
  exact ⟨v, c, hc, (dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero k wv we c).mpr hzero⟩

end S1Graphs
