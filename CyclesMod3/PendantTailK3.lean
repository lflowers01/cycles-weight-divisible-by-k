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
public import CyclesMod3.ConnectedDeficitK3

/-!
# Pendant-Tail Decomposition, Universal 3-Arc Triad, and `k = 3` Tail Transitions

General `L ≥ 1` pendant-path tail decomposition and deficit-closure lemmas over `ZMod 3`
(`Arxiv/2407.01198`):

1. **Pendant-tail decomposition (`PendantDecomp`):**
   - Exact internal-degree formulas `degIn_leaf_eq_one`, `degIn_internal_eq_two`,
     `degIn_core_nonroot`, and `degIn_core_root`.
   - Canonical simple tail subpaths `tailPath` (and `.reverse`) with exact support
     `{p k | a.val ≤ k.val ∧ k.val ≤ b.val}`.
2. **Universal 3-arc triad lemma (`three_arc_cycle_configC2`):**
   - Three internally disjoint simple paths `P_ab, P_bd, P_da` in `U` between vertices with
     `2 ≤ m` force `ConfigC2 G w U m` under `NoZeroEdgeCycle G w`.
3. **Main `L ≥ 1` pendant-tail transition theorems:**
   - `pendant_not_adj_leaf`, `pendant_only_adj_leaf_extend`, `pendant_only_adj_leaf_two_paths`,
     `pendant_skip_prev_configC2`, and `pendant_adj_prev_dichotomy`.
-/

@[expose] public section

namespace S1Graphs.PendantTailK3

open SimpleGraph
open S1Graphs.ConnectedDeficitK3

/-! ## 1. Pendant-Tail Decomposition, Degrees, and Tail Subpaths -/

/-- Decomposition of `C` into a core `V_core` rooted at `r = p 0 ∈ V_core` plus an induced
pendant path `p 0 — p 1 — ... — p L` whose vertices `p i` (`i ≠ 0`) lie outside `V_core` and
have no edges to `V_core \ {r}`. -/
def PendantDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C V_core : Finset V) (r : V) (L : ℕ) (p : Fin (L + 1) → V) : Prop :=
  r ∈ V_core ∧
  Function.Injective p ∧
  p 0 = r ∧
  (∀ i : Fin (L + 1), i.val ≠ 0 → p i ∉ V_core) ∧
  C = V_core ∪ Finset.univ.image p ∧
  (∀ u ∈ V_core, u ≠ r → ∀ i : Fin (L + 1), i.val ≠ 0 → ¬ G.Adj u (p i)) ∧
  (∀ i j : Fin (L + 1), (i.val ≠ 0 ∨ j.val ≠ 0) →
    (G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val))

theorem core_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) : V_core ⊆ C := by
  intro u hu
  rw [hd.2.2.2.2.1]
  exact Finset.mem_union_left _ hu

theorem tail_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (i : Fin (L + 1)) : p i ∈ C := by
  rw [hd.2.2.2.2.1]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ i))

theorem leaf_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) : p ⟨L, Nat.lt_succ_self L⟩ ∈ C :=
  tail_mem hd ⟨L, Nat.lt_succ_self L⟩

theorem leaf_notMem_core {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    p ⟨L, Nat.lt_succ_self L⟩ ∉ V_core :=
  hd.2.2.2.1 ⟨L, Nat.lt_succ_self L⟩ (by simp; omega)

theorem filter_adj_leaf_eq_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    C.filter (G.Adj (p ⟨L, Nat.lt_succ_self L⟩)) = {p ⟨L - 1, by omega⟩} := by
  rcases hd with ⟨_, _, hp0, _, hC_eq, hno_cross, htail_adj⟩
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  have hL_ne : idxL.val ≠ 0 := by simp [idxL]; omega
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hzC, hadj⟩
    rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
    rcases hzC with hzCore | ⟨j, _, rfl⟩
    · by_cases hzr : z = r
      · rw [hzr, ← hp0] at hadj ⊢
        have hrel := (htail_adj idxL 0 (Or.inl hL_ne)).mp hadj
        have hzero : (0 : Fin (L + 1)) = idxPrev := by
          ext
          simp only [idxL, idxPrev, Fin.val_zero] at hrel ⊢
          omega
        exact congrArg p hzero
      · exact (hno_cross z hzCore hzr idxL hL_ne hadj.symm).elim
    · have hrel := (htail_adj idxL j (Or.inl hL_ne)).mp hadj
      have hj_lt : j.val < L + 1 := j.isLt
      have hj_eq : j = idxPrev := by
        ext
        simp only [idxL, idxPrev] at hrel ⊢
        omega
      exact congrArg p hj_eq
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [hC_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxPrev))
    · refine (htail_adj idxL idxPrev (Or.inl hL_ne)).mpr (Or.inr ?_)
      simp only [idxL, idxPrev]
      omega

/-- Leaf membership, non-core property, and `degIn G C leaf = 1` for `1 ≤ L`. -/
theorem degIn_leaf_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    p ⟨L, Nat.lt_succ_self L⟩ ∈ C ∧
    p ⟨L, Nat.lt_succ_self L⟩ ∉ V_core ∧
    degIn G C (p ⟨L, Nat.lt_succ_self L⟩) = 1 := by
  refine ⟨leaf_mem hd, leaf_notMem_core hL hd, ?_⟩
  unfold degIn
  rw [filter_adj_leaf_eq_singleton hL hd, Finset.card_singleton]

/-- Every internal tail vertex `p ⟨j, _⟩` (`0 < j < L`) has `degIn G C = 2`. -/
theorem degIn_internal_eq_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) {j : ℕ} (hj0 : 0 < j) (hjL : j < L) :
    degIn G C (p ⟨j, by omega⟩) = 2 := by
  rcases hd with ⟨_, hp_inj, hp0, _, hC_eq, hno_cross, htail_adj⟩
  let idxJ : Fin (L + 1) := ⟨j, by omega⟩
  let idxPrev : Fin (L + 1) := ⟨j - 1, by omega⟩
  let idxNext : Fin (L + 1) := ⟨j + 1, by omega⟩
  have hj_ne : idxJ.val ≠ 0 := by simp [idxJ]; omega
  have hfilt : C.filter (G.Adj (p idxJ)) = {p idxPrev, p idxNext} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzC, hadj⟩
      rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
      rcases hzC with hzCore | ⟨k, _, rfl⟩
      · by_cases hzr : z = r
        · rw [hzr, ← hp0] at hadj ⊢
          have hrel := (htail_adj idxJ 0 (Or.inl hj_ne)).mp hadj
          left
          have hzero : (0 : Fin (L + 1)) = idxPrev := by
            ext
            simp only [idxJ, idxPrev, Fin.val_zero] at hrel ⊢
            omega
          exact congrArg p hzero
        · exact (hno_cross z hzCore hzr idxJ hj_ne hadj.symm).elim
      · have hrel := (htail_adj idxJ k (Or.inl hj_ne)).mp hadj
        rcases hrel with hnext | hprev
        · right
          have hk : k = idxNext := Fin.ext (by simp [idxJ, idxNext] at hnext ⊢; omega)
          exact congrArg p hk
        · left
          have hk : k = idxPrev := Fin.ext (by simp [idxJ, idxPrev] at hprev ⊢; omega)
          exact congrArg p hk
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxPrev))
        · refine (htail_adj idxJ idxPrev (Or.inl hj_ne)).mpr (Or.inr ?_)
          simp only [idxJ, idxPrev]
          omega
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idxNext))
        · exact (htail_adj idxJ idxNext (Or.inl hj_ne)).mpr (Or.inl (by simp [idxJ, idxNext]))
  have hne_pn : p idxPrev ≠ p idxNext := by
    intro heq
    have hidx := congrArg Fin.val (hp_inj heq)
    simp only [idxPrev, idxNext] at hidx
    omega
  unfold degIn
  rw [hfilt]
  simp [hne_pn]

/-- Non-root core vertices `u ∈ V_core \ {r}` have identical degree in `C` and `V_core`. -/
theorem degIn_core_nonroot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r u : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hu : u ∈ V_core) (hur : u ≠ r) :
    degIn G C u = degIn G V_core u := by
  rcases hd with ⟨hr_core, _, hp0, _, hC_eq, hno_cross, _⟩
  unfold degIn
  congr 1
  ext z
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hzC, hadj⟩ => ⟨?_, hadj⟩, fun ⟨hzCore, hadj⟩ => ⟨?_, hadj⟩⟩
  · rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
    rcases hzC with hzCore | ⟨i, _, rfl⟩
    · exact hzCore
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, hp0]
        exact hr_core
      · exact (hno_cross u hu hur i hi0 hadj).elim
  · rw [hC_eq]
    exact Finset.mem_union_left _ hzCore

/-- For `1 ≤ L`, the root `r` gains exactly the single pendant neighbor `p 1` in `C`. -/
theorem degIn_core_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p) :
    degIn G C r = degIn G V_core r + 1 := by
  rcases hd with ⟨_, _, hp0, hp_not_core, hC_eq, _, htail_adj⟩
  let idx1 : Fin (L + 1) := ⟨1, by omega⟩
  have h1_ne : idx1.val ≠ 0 := by simp [idx1]
  have hfilt : C.filter (G.Adj r) = insert (p idx1) (V_core.filter (G.Adj r)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzC, hadj⟩
      rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
      rcases hzC with hzCore | ⟨j, _, rfl⟩
      · exact Or.inr ⟨hzCore, hadj⟩
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          rw [hj_eq, hp0] at hadj
          exact (G.ne_of_adj hadj rfl).elim
        · left
          rw [← hp0] at hadj
          have hrel := (htail_adj 0 j (Or.inr hj0)).mp hadj
          have hj1 : j = idx1 := Fin.ext (by simp [idx1] at hrel ⊢; omega)
          exact congrArg p hj1
    · rintro (rfl | ⟨hzCore, hadj⟩)
      · refine ⟨?_, ?_⟩
        · rw [hC_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ idx1))
        · rw [← hp0]
          exact (htail_adj 0 idx1 (Or.inr h1_ne)).mpr (Or.inl rfl)
      · refine ⟨?_, hadj⟩
        rw [hC_eq]
        exact Finset.mem_union_left _ hzCore
  have hnotMem : p idx1 ∉ V_core.filter (G.Adj r) := by
    rw [Finset.mem_filter]
    exact fun h => hp_not_core idx1 h1_ne h.1
  unfold degIn
  rw [hfilt]
  simp [hnotMem]

def tailPathAux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    (n : ℕ) → (a b : Fin (L + 1)) → a.val + n = b.val → G.Walk (p a) (p b)
  | 0, a, b, hsum =>
    have hab_eq : a = b := Fin.ext (by omega)
    hab_eq ▸ Walk.nil
  | n + 1, a, b, hsum =>
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hadj : G.Adj (p a) (p a') :=
      (h.2.2.2.2.2.2 a a' (Or.inr (Nat.succ_ne_zero a.val))).mpr (Or.inl rfl)
    Walk.cons hadj (tailPathAux h n a' b (by dsimp only [a']; omega))

theorem mem_tailPathAux_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    ∀ (n : ℕ) (a b : Fin (L + 1)) (hsum : a.val + n = b.val) (z : V),
      z ∈ (tailPathAux h n a b hsum).support ↔
        ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z
  | 0, a, b, hsum, z => by
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    simp only [tailPathAux, Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro ⟨k, ⟨hak, hka⟩, rfl⟩
      have hk : k = a := Fin.ext (le_antisymm hka hak)
      exact congrArg p hk
  | n + 1, a, b, hsum, z => by
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hsum' : a'.val + n = b.val := by dsimp only [a']; omega
    simp only [tailPathAux, Walk.support_cons, List.mem_cons]
    rw [mem_tailPathAux_support h n a' b hsum' z]
    constructor
    · rintro (rfl | ⟨k, ⟨ha'k, hkb⟩, rfl⟩)
      · exact ⟨a, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨k, ⟨by dsimp only [a'] at ha'k; omega, hkb⟩, rfl⟩
    · rintro ⟨k, ⟨hak, hkb⟩, rfl⟩
      by_cases hka : k.val = a.val
      · left
        exact congrArg p (Fin.ext hka)
      · right
        exact ⟨k, ⟨by dsimp only [a']; omega, hkb⟩, rfl⟩

theorem tailPathAux_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) :
    ∀ (n : ℕ) (a b : Fin (L + 1)) (hsum : a.val + n = b.val),
      (tailPathAux h n a b hsum).IsPath
  | 0, a, b, hsum => by
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    exact Walk.IsPath.nil
  | n + 1, a, b, hsum => by
    let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
    have hsum' : a'.val + n = b.val := by dsimp only [a']; omega
    simp only [tailPathAux]
    rw [Walk.cons_isPath_iff]
    refine ⟨tailPathAux_isPath h n a' b hsum', ?_⟩
    rw [mem_tailPathAux_support h n a' b hsum' (p a)]
    rintro ⟨k, ⟨ha'k, _⟩, hpka⟩
    have hka : k.val = a.val := congrArg Fin.val (h.2.1 hpka)
    dsimp only [a'] at ha'k
    omega

/-- Simple subpath along the pendant tail from `p a` to `p b` (`a.val ≤ b.val`). -/
def tailPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    G.Walk (p a) (p b) :=
  tailPathAux h (b.val - a.val) a b (by omega)

theorem tailPath_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    (tailPath h a b hab).IsPath := by
  unfold tailPath
  exact tailPathAux_isPath h (b.val - a.val) a b (by omega)

@[simp]
theorem mem_tailPath_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) (z : V) :
    z ∈ (tailPath h a b hab).support ↔
      ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z := by
  unfold tailPath
  exact mem_tailPathAux_support h (b.val - a.val) a b (by omega) z

theorem tailPath_support_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    {z : V | z ∈ (tailPath h a b hab).support} =
      {z : V | ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z} := by
  ext z
  exact mem_tailPath_support h a b hab z

theorem tailPath_reverse_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) :
    (tailPath h a b hab).reverse.IsPath :=
  (tailPath_isPath h a b hab).reverse

@[simp]
theorem mem_tailPath_reverse_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (h : PendantDecomp G C V_core r L p) (a b : Fin (L + 1)) (hab : a.val ≤ b.val) (z : V) :
    z ∈ (tailPath h a b hab).reverse.support ↔
      ∃ k : Fin (L + 1), (a.val ≤ k.val ∧ k.val ≤ b.val) ∧ p k = z := by
  rw [Walk.support_reverse, List.mem_reverse, mem_tailPath_support]

/-! ## 2. Walk Gluing Helpers and Universal 3-Arc Triad Lemma -/

private lemma isPath_append_of_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} {P : G.Walk a b} {Q : G.Walk b c}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  induction P with
  | nil =>
    simpa using hQ
  | @cons x y b hadj P' ih =>
    obtain ⟨hP', hxP'⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hxb : x ≠ b := fun h => by
      subst h
      exact hxP' P'.end_mem_support
    have hPQ' : (P'.append Q).IsPath :=
      ih hP' hQ (fun z hzP' hzQ => hinter z (by simp [hzP']) hzQ)
    have hxPQ' : x ∉ (P'.append Q).support := by
      rw [Walk.mem_support_append_iff]
      rintro (hx_in_P' | hx_in_Q)
      · exact hxP' hx_in_P'
      · exact hxb (hinter x (by simp) hx_in_Q)
    simpa [Walk.cons_append] using
      (Walk.cons_isPath_iff hadj (P'.append Q)).mpr ⟨hPQ', hxPQ'⟩

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {P : G.Walk u v} (hmem : s(x, y) ∈ P.edges) : x ∈ P.support ∧ y ∈ P.support := by
  induction P with
  | nil =>
    simp at hmem
  | @cons a b v hadj P' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    simp only [Walk.support_cons, List.mem_cons]
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr P'.start_mem_support⟩
      · exact ⟨Or.inr P'.start_mem_support, Or.inl rfl⟩
    · obtain ⟨hx, hy⟩ := ih hmem'
      exact ⟨Or.inr hx, Or.inr hy⟩

private lemma zmod3_triad_sum_zero (w1 w2 w3 : ZMod 3)
    (h1 : w1 = w3 + w2) (h2 : w2 = w1 + w3) (h3 : w3 = w2 + w1) :
    w1 + w2 + w3 = 0 := by
  revert w1 w2 w3
  decide +kernel

private lemma zmod3_cauchy_davenport_sum (a1 a2 b1 b2 t : ZMod 3)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    t = a1 + b1 ∨ t = a1 + b2 ∨ t = a2 + b1 ∨ t = a2 + b2 := by
  revert a1 a2 b1 b2 t
  decide +kernel

/-- **Universal 3-Arc Triad Lemma (`three_arc_cycle_configC2`):**
If three pairwise distinct vertices `a, b, d ∈ U` with `2 ≤ m` are joined by simple paths
`P_ab, P_bd, P_da` in `U` whose supports intersect only at shared endpoints, then
`NoZeroEdgeCycle G w` forces `ConfigC2 G w U m`. -/
theorem three_arc_cycle_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {U : Finset V} {m : V → ℕ} {a b d : V}
    (hno : NoZeroEdgeCycle G w)
    (haU : a ∈ U) (hbU : b ∈ U) (hdU : d ∈ U)
    (hab : a ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    (hma : 2 ≤ m a) (hmb : 2 ≤ m b) (hmd : 2 ≤ m d)
    {P_ab : G.Walk a b} {P_bd : G.Walk b d} {P_da : G.Walk d a}
    (hP_ab : P_ab.IsPath) (hP_bd : P_bd.IsPath) (hP_da : P_da.IsPath)
    (hU_ab : ∀ z ∈ P_ab.support, z ∈ U)
    (hU_bd : ∀ z ∈ P_bd.support, z ∈ U)
    (hU_da : ∀ z ∈ P_da.support, z ∈ U)
    (hinter_b : ∀ z, z ∈ P_ab.support → z ∈ P_bd.support → z = b)
    (hinter_d : ∀ z, z ∈ P_bd.support → z ∈ P_da.support → z = d)
    (hinter_a : ∀ z, z ∈ P_da.support → z ∈ P_ab.support → z = a) :
    ConfigC2 G w U m := by
  let P₁ : G.Walk a d := P_ab.append P_bd
  let P₂ : G.Walk a d := P_da.reverse
  have hP₁ : P₁.IsPath := isPath_append_of_inter hP_ab hP_bd hinter_b
  have hP₂ : P₂.IsPath := hP_da.reverse
  have hdisj_ad : ∀ z, z ∈ P₁.support → z ∈ P₂.support → z = a ∨ z = d := by
    intro z hz₁ hz₂
    rw [Walk.mem_support_append_iff] at hz₁
    rw [Walk.support_reverse, List.mem_reverse] at hz₂
    rcases hz₁ with hz_ab | hz_bd
    · exact Or.inl (hinter_a z hz₂ hz_ab)
    · exact Or.inr (hinter_d z hz_bd hz₂)
  have hne_edges : P₁.edges ≠ P₂.edges := by
    intro heq
    cases P_bd with
    | nil => exact hbd rfl
    | @cons _ w' _ hadj_bw rest =>
      have hmem1 : s(b, w') ∈ P₁.edges := by
        simp [P₁, Walk.edges_append]
      rw [heq] at hmem1
      have hb_in_P₂ : b ∈ P₂.support := (mem_support_of_mem_edges hmem1).1
      rw [Walk.support_reverse, List.mem_reverse] at hb_in_P₂
      exact hbd (hinter_d b (by simp) hb_in_P₂)
  obtain ⟨hcyc, hcyc_sum⟩ :=
    two_disjoint_paths_isCycle_and_weight hP₁ hP₂ hda.symm hdisj_ad hne_edges w
  have hsum_ne :
      edgePathWeight w P_ab + edgePathWeight w P_bd + edgePathWeight w P_da ≠ 0 := by
    intro hz
    apply hno a (P₁.append P₂.reverse) hcyc
    rw [hcyc_sum]
    change edgePathWeight w P₁ + edgePathWeight w P₂ = 0
    simp only [P₁, P₂, edgePathWeight_append, edgePathWeight_reverse]
    exact hz
  let Q_ab : G.Walk a b := P_da.reverse.append P_bd.reverse
  have hQ_ab : Q_ab.IsPath := by
    refine isPath_append_of_inter hP_da.reverse hP_bd.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_d z hz2 hz1
  have hU_Qab : ∀ z ∈ Q_ab.support, z ∈ U := by
    intro z hz
    simp only [Q_ab, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_da z hz
    · exact hU_bd z hz
  by_cases hne1 : edgePathWeight w P_ab ≠ edgePathWeight w Q_ab
  · exact ⟨a, haU, b, hbU, hab, hma, hmb, P_ab, Q_ab, hP_ab, hQ_ab, hU_ab, hU_Qab, hne1⟩
  let Q_bd : G.Walk b d := P_ab.reverse.append P_da.reverse
  have hQ_bd : Q_bd.IsPath := by
    refine isPath_append_of_inter hP_ab.reverse hP_da.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_a z hz2 hz1
  have hU_Qbd : ∀ z ∈ Q_bd.support, z ∈ U := by
    intro z hz
    simp only [Q_bd, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_ab z hz
    · exact hU_da z hz
  by_cases hne2 : edgePathWeight w P_bd ≠ edgePathWeight w Q_bd
  · exact ⟨b, hbU, d, hdU, hbd, hmb, hmd, P_bd, Q_bd, hP_bd, hQ_bd, hU_bd, hU_Qbd, hne2⟩
  let Q_da : G.Walk d a := P_bd.reverse.append P_ab.reverse
  have hQ_da : Q_da.IsPath := by
    refine isPath_append_of_inter hP_bd.reverse hP_ab.reverse (fun z hz1 hz2 => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    exact hinter_b z hz2 hz1
  have hU_Qda : ∀ z ∈ Q_da.support, z ∈ U := by
    intro z hz
    simp only [Q_da, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hU_bd z hz
    · exact hU_ab z hz
  by_cases hne3 : edgePathWeight w P_da ≠ edgePathWeight w Q_da
  · exact ⟨d, hdU, a, haU, hda, hmd, hma, P_da, Q_da, hP_da, hQ_da, hU_da, hU_Qda, hne3⟩
  rw [not_ne_iff] at hne1 hne2 hne3
  simp only [Q_ab, Q_bd, Q_da, edgePathWeight_append,
    edgePathWeight_reverse] at hne1 hne2 hne3
  exact (hsum_ne (zmod3_triad_sum_zero _ _ _ hne1 hne2 hne3)).elim

/-! ## 3. Main `L ≥ 1` Pendant-Tail Transition Theorems -/

/-- If `v` is non-adjacent to the pendant leaf `p L`, then `3 ≤ m leaf ≤ m v` yields
`ConfigB U m`. -/
theorem pendant_not_adj_leaf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U C V_core : Finset V} {m : V → ℕ} {v r : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hnadj : ¬ G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)) :
    ConfigB U m := by
  let leaf := p ⟨L, Nat.lt_succ_self L⟩
  obtain ⟨hleafC, _, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  have hleafE : leaf ∈ U.erase v := hC_sub hleafC
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase hleafE
  have hleaf_ne : leaf ≠ v := (Finset.mem_erase.mp hleafE).1
  have h4 := hdeg leaf hleafC
  change 4 ≤ degIn G C (p ⟨L, Nat.lt_succ_self L⟩) +
    (if G.Adj v (p ⟨L, Nat.lt_succ_self L⟩) then m leaf + 1 else m leaf) at h4
  simp only [hleaf_deg, hnadj, ↓reduceIte] at h4
  have hm_leaf : 3 ≤ m leaf := by omega
  exact ⟨v, hvU, leaf, hleafU, hleaf_ne.symm,
    le_trans hm_leaf (hvmax leaf hleafU), hm_leaf⟩

/-- If `v` attaches inside `C = U.erase v` exclusively to `leaf = p L`, then `U` decomposes as
a pendant tail of length `L + 1` over the same core `(V_core, r)`. -/
theorem pendant_only_adj_leaf_extend {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C V_core : Finset V} {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hvU : v ∈ U)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (honly : ∀ z ∈ C, G.Adj v z → z = p ⟨L, Nat.lt_succ_self L⟩)
    (hCE : C = U.erase v) :
    ∃ p' : Fin (L + 2) → V, PendantDecomp G U V_core r (L + 1) p' := by
  have hv_notC : v ∉ C := by
    rw [hCE]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have hcore_sub : V_core ⊆ C := core_subset hd
  have htail_C : ∀ k : Fin (L + 1), p k ∈ C := tail_mem hd
  rcases hd with ⟨hr_core, hp_inj, hp0, hp_not_core, hC_eq, hno_cross, htail_adj⟩
  let p' : Fin (L + 2) → V := fun i => if hi : i.val < L + 1 then p ⟨i.val, hi⟩ else v
  refine ⟨p', hr_core, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [p'] at hij
    by_cases hi : i.val < L + 1 <;> by_cases hj : j.val < L + 1
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hidx : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨j.val, hj⟩ := hp_inj hij
      have hval : i.val = j.val := congrArg (Fin.val : Fin (L + 1) → ℕ) hidx
      exact Fin.ext hval
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hv_notC (hij ▸ htail_C ⟨i.val, hi⟩)).elim
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact (hv_notC (hij.symm ▸ htail_C ⟨j.val, hj⟩)).elim
    · exact Fin.ext (by omega)
  · have h0 : (0 : Fin (L + 2)).val < L + 1 := by simp
    dsimp only [p']
    simp only [h0, ↓reduceDIte]
    have hfin0 : (⟨(0 : Fin (L + 2)).val, h0⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp)
    rw [hfin0]
    exact hp0
  · intro i hi0
    dsimp only [p']
    by_cases hi : i.val < L + 1
    · simp only [hi, ↓reduceDIte]
      exact hp_not_core ⟨i.val, hi⟩ hi0
    · simp only [hi, ↓reduceDIte]
      exact fun hv_core => hv_notC (hcore_sub hv_core)
  · ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hzU
      by_cases hzv : z = v
      · right
        refine ⟨⟨L + 1, Nat.lt_succ_self (L + 1)⟩, ?_⟩
        simp [p', hzv]
      · have hzC : z ∈ C := by
          rw [hCE]
          exact Finset.mem_erase.mpr ⟨hzv, hzU⟩
        rw [hC_eq, Finset.mem_union, Finset.mem_image] at hzC
        rcases hzC with hzCore | ⟨k, _, rfl⟩
        · exact Or.inl hzCore
        · right
          have hk_lt : k.val < L + 1 := k.isLt
          refine ⟨⟨k.val, Nat.lt_succ_of_lt hk_lt⟩, ?_⟩
          dsimp only [p']
          simp only [hk_lt, ↓reduceDIte]
    · rintro (hzCore | ⟨i, rfl⟩)
      · have hzC : z ∈ C := hcore_sub hzCore
        rw [hCE] at hzC
        exact Finset.mem_of_mem_erase hzC
      · dsimp only [p']
        by_cases hi : i.val < L + 1
        · simp only [hi, ↓reduceDIte]
          have hzC : p ⟨i.val, hi⟩ ∈ C := htail_C ⟨i.val, hi⟩
          rw [hCE] at hzC
          exact Finset.mem_of_mem_erase hzC
        · simp only [hi, ↓reduceDIte]
          exact hvU
  · intro u hu hur i hi0
    dsimp only [p']
    by_cases hi : i.val < L + 1
    · simp only [hi, ↓reduceDIte]
      exact hno_cross u hu hur ⟨i.val, hi⟩ hi0
    · simp only [hi, ↓reduceDIte]
      intro huv
      have hu_eq : u = p ⟨L, Nat.lt_succ_self L⟩ := honly u (hcore_sub hu) huv.symm
      by_cases hL0 : L = 0
      · subst hL0
        exact hur (hu_eq.trans hp0)
      · exact hp_not_core ⟨L, Nat.lt_succ_self L⟩ hL0 (hu_eq ▸ hu)
  · intro i j hij0
    dsimp only [p']
    by_cases hi : i.val < L + 1 <;> by_cases hj : j.val < L + 1
    · simp only [hi, hj, ↓reduceDIte]
      exact htail_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij0
    · simp only [hi, hj, ↓reduceDIte]
      have hj_eq : j.val = L + 1 := by omega
      constructor
      · intro hadj
        have hpeq := honly (p ⟨i.val, hi⟩) (htail_C ⟨i.val, hi⟩) hadj.symm
        have hidx : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := hp_inj hpeq
        have hival : i.val = L := congrArg Fin.val hidx
        exact Or.inl (by omega)
      · intro hrel
        have hival : i.val = L := by omega
        have hfin : (⟨i.val, hi⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hival
        rw [hfin]
        exact hadj_leaf.symm
    · simp only [hi, hj, ↓reduceDIte]
      have hi_eq : i.val = L + 1 := by omega
      constructor
      · intro hadj
        have hpeq := honly (p ⟨j.val, hj⟩) (htail_C ⟨j.val, hj⟩) hadj
        have hidx : (⟨j.val, hj⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := hp_inj hpeq
        have hjval : j.val = L := congrArg Fin.val hidx
        exact Or.inr (by omega)
      · intro hrel
        have hjval : j.val = L := by omega
        have hfin : (⟨j.val, hj⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hjval
        rw [hfin]
        exact hadj_leaf
    · simp only [hi, hj, ↓reduceDIte]
      have hi_eq : i.val = L + 1 := by omega
      have hj_eq : j.val = L + 1 := by omega
      exact ⟨fun h => (G.ne_of_adj h rfl).elim, fun h => by omega⟩

/-- Prepending `v — p L — ... — p 0 = r` transports `HasTwoPathWeights G w V_core r x₁` to
`HasTwoPathWeights G w (insert v C) v x₁` for every `L : ℕ` (including `L = 0`). -/
theorem pendant_only_adj_leaf_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {C V_core : Finset V} {v r x₁ : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C V_core r L p) (hvC : v ∉ C)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (_hx₁ : x₁ ∈ V_core) (_hx₁r : x₁ ≠ r)
    (htwo : HasTwoPathWeights G w V_core r x₁) :
    HasTwoPathWeights G w (insert v C) v x₁ := by
  have hcore_sub : V_core ⊆ C := core_subset hd
  have htail_C : ∀ k : Fin (L + 1), p k ∈ C := tail_mem hd
  have hp0 : p 0 = r := hd.2.2.1
  subst hp0
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have h0L : (0 : Fin (L + 1)).val ≤ idxL.val := by simp
  let T₀ : G.Walk (p idxL) (p 0) := (tailPath hd 0 idxL h0L).reverse
  have hT₀_path : T₀.IsPath := tailPath_reverse_isPath hd 0 idxL h0L
  have hv_not_T₀ : v ∉ T₀.support := by
    intro hmem
    rcases (mem_tailPath_reverse_support hd 0 idxL h0L v).mp hmem with ⟨k, _, hk_eq⟩
    exact hvC (hk_eq ▸ htail_C k)
  let T : G.Walk v (p 0) := Walk.cons hadj_leaf T₀
  have hT_path : T.IsPath := (Walk.cons_isPath_iff hadj_leaf T₀).mpr ⟨hT₀_path, hv_not_T₀⟩
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, hP₁_core, hP₂_core, hne⟩
  have hinter : ∀ (P : G.Walk (p 0) x₁), (∀ z ∈ P.support, z ∈ V_core) →
      ∀ z, z ∈ T.support → z ∈ P.support → z = p 0 := by
    intro P hP_core z hzT hzP
    have hzCore : z ∈ V_core := hP_core z hzP
    simp only [T, Walk.support_cons, List.mem_cons] at hzT
    rcases hzT with rfl | hzT₀
    · exact (hvC (hcore_sub hzCore)).elim
    · rcases (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzT₀ with ⟨k, _, rfl⟩
      by_cases hk0 : k.val = 0
      · exact congrArg p (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 hzCore).elim
  have hsupp : ∀ (P : G.Walk (p 0) x₁), (∀ z ∈ P.support, z ∈ V_core) →
      ∀ z ∈ (T.append P).support, z ∈ insert v C := by
    intro P hP_core z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzT | hzP
    · simp only [T, Walk.support_cons, List.mem_cons] at hzT
      rcases hzT with rfl | hzT₀
      · exact Finset.mem_insert_self _ C
      · rcases (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzT₀ with ⟨k, _, rfl⟩
        exact Finset.mem_insert_of_mem (htail_C k)
    · exact Finset.mem_insert_of_mem (hcore_sub (hP_core z hzP))
  refine ⟨T.append P₁, T.append P₂,
    isPath_append_of_inter hT_path hP₁ (hinter P₁ hP₁_core),
    isPath_append_of_inter hT_path hP₂ (hinter P₂ hP₂_core),
    hsupp P₁ hP₁_core, hsupp P₂ hP₂_core, ?_⟩
  simp only [edgePathWeight_append]
  exact fun h => hne (add_left_cancel h)

/-- If `2 ≤ L`, `V_core` is connected, `v` is adjacent to `leaf` and to at least one other
vertex in `C`, and `v` skips `prev = p (L - 1)`, then `(v, leaf, prev)` closes via
`three_arc_cycle_configC2` to yield `ConfigC2 G w U m`. -/
theorem pendant_skip_prev_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 2 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hcore_conn : IsConnSet G V_core)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hnadj_prev : ¬ G.Adj v (p ⟨L - 1, by omega⟩))
    (hex : ∃ z ∈ C, z ≠ p ⟨L, Nat.lt_succ_self L⟩ ∧ G.Adj v z) :
    ConfigC2 G w U m := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  let leaf := p idxL
  let prev := p idxPrev
  change G.Adj v leaf at hadj_leaf
  change ¬ G.Adj v prev at hnadj_prev
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hleafC, hleaf_not_core, hleaf_deg⟩ := degIn_leaf_eq_one hL1 hd
  change leaf ∈ C at hleafC
  change leaf ∉ V_core at hleaf_not_core
  change degIn G C leaf = 1 at hleaf_deg
  have hprevC : prev ∈ C := tail_mem hd idxPrev
  have hprev_deg : degIn G C prev = 2 := degIn_internal_eq_two hd (by omega) (by omega)
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleafC)
  have hprevU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprevC)
  have hv_ne_leaf : v ≠ leaf := ((Finset.mem_erase.mp (hC_sub hleafC)).1).symm
  have hv_ne_prev : v ≠ prev := ((Finset.mem_erase.mp (hC_sub hprevC)).1).symm
  have hleaf_ne_prev : leaf ≠ prev := fun heq => by
    have hval := congrArg Fin.val (hd.2.1 heq)
    simp only [idxL, idxPrev] at hval
    omega
  have hm_leaf : 2 ≤ m leaf := by
    have h4 := hdeg leaf hleafC
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte] at h4
    omega
  have hm_prev : 2 ≤ m prev := by
    have h4 := hdeg prev hprevC
    simp only [hprev_deg, hnadj_prev, ↓reduceIte] at h4
    omega
  have hm_v : 2 ≤ m v := le_trans hm_leaf (hvmax leaf hleafU)
  have hadj_lp : G.Adj leaf prev :=
    (hd.2.2.2.2.2.2 idxL idxPrev (Or.inl (by simp [idxL]; omega))).mpr
      (Or.inr (by simp [idxL, idxPrev]; omega))
  have hex_walk : ∃ W : G.Walk v prev,
      ∀ u ∈ W.support, u ∈ insert v (C.erase leaf) := by
    rcases hex with ⟨z, hzC, hz_ne, hvz⟩
    have hz_in_union : z ∈ V_core ∪ Finset.univ.image p := hd.2.2.2.2.1 ▸ hzC
    rw [Finset.mem_union, Finset.mem_image] at hz_in_union
    rcases hz_in_union with hzCore | ⟨k, _, rfl⟩
    · obtain ⟨Q₀, _, hQ₀_core⟩ := hcore_conn.2 z hzCore r hd.1
      let Q₁ : G.Walk z (p 0) := hd.2.2.1 ▸ Q₀
      have hQ₁_core : ∀ u ∈ Q₁.support, u ∈ V_core := by
        have hp0 : p 0 = r := hd.2.2.1
        subst hp0
        exact hQ₀_core
      have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
      let T : G.Walk (p 0) prev := tailPath hd 0 idxPrev h0P
      refine ⟨Walk.cons hvz (Q₁.append T), ?_⟩
      intro u hu
      simp only [Walk.support_cons, Walk.mem_support_append_iff, List.mem_cons] at hu
      rcases hu with rfl | huQ | huT
      · exact Finset.mem_insert_self _ _
      · have huCore : u ∈ V_core := hQ₁_core u huQ
        have hu_ne_leaf : u ≠ leaf := fun h => by
          rw [h] at huCore
          exact hleaf_not_core huCore
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hu_ne_leaf, core_subset hd huCore⟩)
      · rcases (mem_tailPath_support hd 0 idxPrev h0P u).mp huT with ⟨j, ⟨_, hj_le⟩, rfl⟩
        have hj_ne : p j ≠ leaf := fun h => by
          have hval := congrArg Fin.val (hd.2.1 h)
          simp only [idxL, idxPrev] at hval hj_le
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj_ne, tail_mem hd j⟩)
    · have hk_lt : k.val < L := by
        have hk_isLt : k.val < L + 1 := k.isLt
        have hk_ne : k.val ≠ L := fun h => hz_ne (congrArg p (Fin.ext h))
        omega
      let T : G.Walk (p k) prev := tailPath hd k idxPrev (by simp [idxPrev]; omega)
      refine ⟨Walk.cons hvz T, ?_⟩
      intro u hu
      simp only [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | huT
      · exact Finset.mem_insert_self _ _
      · have huT' : u ∈ (tailPath hd k idxPrev (by simp [idxPrev]; omega)).support := huT
        rw [mem_tailPath_support] at huT'
        rcases huT' with ⟨j, ⟨_, hj_le⟩, rfl⟩
        have hj_ne : p j ≠ leaf := fun h => by
          have hval := congrArg Fin.val (hd.2.1 h)
          simp only [idxL, idxPrev] at hval hj_le
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj_ne, tail_mem hd j⟩)
  obtain ⟨W, hW_supp⟩ := hex_walk
  let P_pv : G.Walk prev v := W.bypass.reverse
  have hP_pv_avoid : ∀ u ∈ P_pv.support, u ∈ insert v (C.erase leaf) := by
    intro u hu
    rw [Walk.support_reverse, List.mem_reverse] at hu
    exact hW_supp u (W.support_bypass_subset_support hu)
  have hleaf_not_pv : leaf ∉ P_pv.support := by
    intro hm
    have hmem := hP_pv_avoid leaf hm
    rw [Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with hlv | ⟨hll, _⟩
    · exact hv_ne_leaf hlv.symm
    · exact hll rfl
  refine three_arc_cycle_configC2 hno hvU hleafU hprevU hv_ne_leaf hleaf_ne_prev
    hv_ne_prev.symm hm_v hm_leaf hm_prev hadj_leaf.isPath_toWalk hadj_lp.isPath_toWalk
    W.bypass_isPath.reverse ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hvU
    · exact hleafU
  · intro u hu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hleafU
    · exact hprevU
  · intro u hu
    have hmem := hP_pv_avoid u hu
    rw [Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with rfl | ⟨_, huC⟩
    · exact hvU
    · exact Finset.mem_of_mem_erase (hC_sub huC)
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu1 hu2
    rcases hu1 with rfl | rfl
    · rcases hu2 with hvl | hvp
      · exact (hv_ne_leaf hvl).elim
      · exact (hv_ne_prev hvp).elim
    · rfl
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu1
    rcases hu1 with rfl | rfl
    · exact (hleaf_not_pv hu2).elim
    · rfl
  · intro u hu1 hu2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu2
    rcases hu2 with rfl | rfl
    · rfl
    · exact (hleaf_not_pv hu1).elim

/-- **Adjacent-to-`prev` dichotomy (`pendant_adj_prev_dichotomy`):**
When `1 ≤ L`, `G.Adj v leaf`, and `G.Adj v prev`:
1. Either `ConfigC2 G w U m` holds (on `(v, leaf)`), or some `u_star ∈ {v, leaf}` satisfies
   `2 ≤ m u_star` and `HasTwoPathWeights G w {v, leaf, prev} u_star prev`.
2. Consequently, if some `x₁ ∈ V_core \ {r}` has `1 ≤ m x₁` and
   `HasTwoPathWeights G w V_core r x₁`, then `ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem pendant_adj_prev_dichotomy {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hd : PendantDecomp G C V_core r L p)
    (hC_sub : C ⊆ U.erase v) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w)
    (hadj_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hadj_prev : G.Adj v (p ⟨L - 1, by omega⟩)) :
    (ConfigC2 G w U m ∨
      ∃ u_star ∈ ({v, p ⟨L, Nat.lt_succ_self L⟩} : Finset V),
        2 ≤ m u_star ∧
        HasTwoPathWeights G w {v, p ⟨L, Nat.lt_succ_self L⟩, p ⟨L - 1, by omega⟩}
          u_star (p ⟨L - 1, by omega⟩)) ∧
    ((∃ x₁ ∈ V_core, x₁ ≠ r ∧ 1 ≤ m x₁ ∧ HasTwoPathWeights G w V_core r x₁) →
      ConfigC2 G w U m ∨ ConfigC3 G w U m) := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
  let leaf := p idxL
  let prev := p idxPrev
  let tri : Finset V := {v, leaf, prev}
  change G.Adj v leaf at hadj_leaf
  change G.Adj v prev at hadj_prev
  obtain ⟨hleafC, hleaf_not_core, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  change leaf ∈ C at hleafC
  change leaf ∉ V_core at hleaf_not_core
  change degIn G C leaf = 1 at hleaf_deg
  have hprevC : prev ∈ C := tail_mem hd idxPrev
  have hleafU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleafC)
  have hprevU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprevC)
  have hv_ne_leaf : v ≠ leaf := ((Finset.mem_erase.mp (hC_sub hleafC)).1).symm
  have hv_ne_prev : v ≠ prev := ((Finset.mem_erase.mp (hC_sub hprevC)).1).symm
  have hleaf_ne_prev : leaf ≠ prev := fun heq => by
    have hval := congrArg Fin.val (hd.2.1 heq)
    simp only [idxL, idxPrev] at hval
    omega
  have hm_leaf : 2 ≤ m leaf := by
    have h4 := hdeg leaf hleafC
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte] at h4
    omega
  have hm_v : 2 ≤ m v := le_trans hm_leaf (hvmax leaf hleafU)
  have hadj_lp : G.Adj leaf prev :=
    (hd.2.2.2.2.2.2 idxL idxPrev (Or.inl (by simp [idxL]; omega))).mpr
      (Or.inr (by simp [idxL, idxPrev]; omega))
  have htri_v : v ∈ tri := by simp [tri]
  have htri_l : leaf ∈ tri := by simp [tri]
  have htri_p : prev ∈ tri := by simp [tri]
  have htri_sub : tri ⊆ U := by
    intro z hz
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hvU
    · exact hleafU
    · exact hprevU
  have hcyc_ne : w s(leaf, prev) + w s(v, leaf) + w s(v, prev) ≠ 0 := by
    intro hsum
    let cyc : G.Walk v v :=
      Walk.cons hadj_leaf ((Walk.cons hadj_lp Walk.nil).concat hadj_prev.symm)
    have hv_not_lp : v ∉ (Walk.cons hadj_lp Walk.nil).support := by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1
      · exact hv_ne_prev h2
    have hcyc : cyc.IsCycle :=
      cons_concat_isCycle hadj_lp.isPath_toWalk hleaf_ne_prev hv_not_lp
        hadj_leaf hadj_prev.symm
    have heq : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat]
      have hsp : s(prev, v) = s(v, prev) := Sym2.eq_swap
      simp only [edgePathWeight_cons, edgePathWeight_nil, add_zero, hsp]
      exact hsum
    exact hno v cyc hcyc heq
  have hpart1 : ConfigC2 G w U m ∨
      ∃ u_star ∈ ({v, leaf} : Finset V),
        2 ≤ m u_star ∧ HasTwoPathWeights G w tri u_star prev := by
    let P_vl1 : G.Walk v leaf := Walk.cons hadj_leaf Walk.nil
    let P_vl2 : G.Walk v leaf := Walk.cons hadj_prev (Walk.cons hadj_lp.symm Walk.nil)
    have hP_vl2 : P_vl2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_lp.symm.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_prev h1
      · exact hv_ne_leaf h2
    have hU_vl1 : ∀ z ∈ P_vl1.support, z ∈ U := by
      intro z hz
      simp only [P_vl1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hvU
      · exact hleafU
    have hU_vl2 : ∀ z ∈ P_vl2.support, z ∈ U := by
      intro z hz
      simp only [P_vl2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hvU
      · exact hprevU
      · exact hleafU
    by_cases hne_vl : edgePathWeight w P_vl1 ≠ edgePathWeight w P_vl2
    · exact Or.inl ⟨v, hvU, leaf, hleafU, hv_ne_leaf, hm_v, hm_leaf,
        P_vl1, P_vl2, hadj_leaf.isPath_toWalk, hP_vl2, hU_vl1, hU_vl2, hne_vl⟩
    let P_vp1 : G.Walk v prev := Walk.cons hadj_prev Walk.nil
    let P_vp2 : G.Walk v prev := Walk.cons hadj_leaf (Walk.cons hadj_lp Walk.nil)
    have hP_vp2 : P_vp2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_lp.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1
      · exact hv_ne_prev h2
    have htri_vp1 : ∀ z ∈ P_vp1.support, z ∈ tri := by
      intro z hz
      simp only [P_vp1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact htri_v
      · exact htri_p
    have htri_vp2 : ∀ z ∈ P_vp2.support, z ∈ tri := by
      intro z hz
      simp only [P_vp2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact htri_v
      · exact htri_l
      · exact htri_p
    by_cases hne_vp : edgePathWeight w P_vp1 ≠ edgePathWeight w P_vp2
    · exact Or.inr ⟨v, by simp, hm_v, P_vp1, P_vp2,
        hadj_prev.isPath_toWalk, hP_vp2, htri_vp1, htri_vp2, hne_vp⟩
    let P_lp1 : G.Walk leaf prev := Walk.cons hadj_lp Walk.nil
    let P_lp2 : G.Walk leaf prev := Walk.cons hadj_leaf.symm (Walk.cons hadj_prev Walk.nil)
    have hP_lp2 : P_lp2.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hadj_prev.isPath_toWalk, ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h1 | h2)
      · exact hv_ne_leaf h1.symm
      · exact hleaf_ne_prev h2
    have htri_lp1 : ∀ z ∈ P_lp1.support, z ∈ tri := by
      intro z hz
      simp only [P_lp1, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact htri_l
      · exact htri_p
    have htri_lp2 : ∀ z ∈ P_lp2.support, z ∈ tri := by
      intro z hz
      simp only [P_lp2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact htri_l
      · exact htri_v
      · exact htri_p
    by_cases hne_lp : edgePathWeight w P_lp1 ≠ edgePathWeight w P_lp2
    · exact Or.inr ⟨leaf, by simp, hm_leaf, P_lp1, P_lp2,
        hadj_lp.isPath_toWalk, hP_lp2, htri_lp1, htri_lp2, hne_lp⟩
    rw [not_ne_iff] at hne_vl hne_vp hne_lp
    have hslp : s(prev, leaf) = s(leaf, prev) := Sym2.eq_swap
    have hsvl : s(leaf, v) = s(v, leaf) := Sym2.eq_swap
    simp only [P_vl1, P_vl2, P_vp1, P_vp2, P_lp1, P_lp2, edgePathWeight_cons,
      edgePathWeight_nil, add_zero] at hne_vl hne_vp hne_lp
    rw [hslp] at hne_vl
    rw [hsvl] at hne_lp
    have hzero : w s(v, leaf) + w s(v, prev) + w s(leaf, prev) = 0 :=
      zmod3_triad_sum_zero _ _ _
        (by rw [hne_vl, add_comm])
        (by rw [hne_vp, add_comm])
        (by rw [hne_lp, add_comm])
    have hzero' : w s(leaf, prev) + w s(v, leaf) + w s(v, prev) = 0 := by
      calc w s(leaf, prev) + w s(v, leaf) + w s(v, prev)
          = w s(v, leaf) + w s(v, prev) + w s(leaf, prev) := by ac_rfl
        _ = 0 := hzero
    exact (hcyc_ne hzero').elim
  refine ⟨hpart1, fun hcore_two => ?_⟩
  rcases hpart1 with hC2 | ⟨u_star, hu_mem, hmu2, P₁, P₂, hP₁, hP₂, hP₁_tri, hP₂_tri, hneP⟩
  · exact Or.inl hC2
  · right
    rcases hcore_two with
      ⟨x₁, hx₁_core, _hx₁r, hmx₁, R₁, R₂, hR₁, hR₂, hR₁_core, hR₂_core, hneR⟩
    have huU : u_star ∈ U := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact hvU
      · exact hleafU
    have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC_sub (core_subset hd hx₁_core))
    have hu_ne_x₁ : u_star ≠ x₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact ((Finset.mem_erase.mp (hC_sub (core_subset hd hx₁_core))).1).symm
      · intro heq
        rw [← heq] at hx₁_core
        exact hleaf_not_core hx₁_core
    have hp0 : p 0 = r := hd.2.2.1
    subst hp0
    have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
    let M₀ : G.Walk prev (p 0) := (tailPath hd 0 idxPrev h0P).reverse
    have hM₀ : M₀.IsPath := tailPath_reverse_isPath hd 0 idxPrev h0P
    have glue : ∀ {P : G.Walk u_star prev} {R : G.Walk (p 0) x₁},
        P.IsPath → R.IsPath →
        (∀ z ∈ P.support, z ∈ tri) → (∀ z ∈ R.support, z ∈ V_core) →
        ((P.append M₀).append R).IsPath ∧
          (∀ z ∈ ((P.append M₀).append R).support, z ∈ U) := by
      intro P R hP hR hP_tri hR_core
      have hPM : (P.append M₀).IsPath := by
        refine isPath_append_of_inter hP hM₀ (fun z hzP hzM => ?_)
        have hz_tri := hP_tri z hzP
        rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with
          ⟨k, ⟨_, hk_le⟩, rfl⟩
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz_tri
        rcases hz_tri with hkv | hkl | hkp
        · exact (((Finset.mem_erase.mp (hC_sub (tail_mem hd k))).1) hkv).elim
        · have hval := congrArg Fin.val (hd.2.1 hkl)
          simp only [idxL, idxPrev] at hval hk_le
          omega
        · exact hkp
      have hPMR : ((P.append M₀).append R).IsPath := by
        refine isPath_append_of_inter hPM hR (fun z hzPM hzR => ?_)
        have hzCore : z ∈ V_core := hR_core z hzR
        rw [Walk.mem_support_append_iff] at hzPM
        rcases hzPM with hzP | hzM
        · have hz_tri := hP_tri z hzP
          simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hz_tri
          rcases hz_tri with rfl | rfl | rfl
          · exact (((Finset.mem_erase.mp (hC_sub (core_subset hd hzCore))).1) rfl).elim
          · exact (hleaf_not_core hzCore).elim
          · by_cases hprev0 : idxPrev.val = 0
            · exact congrArg p (Fin.ext hprev0)
            · exact (hd.2.2.2.1 idxPrev hprev0 hzCore).elim
        · rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with ⟨k, _, rfl⟩
          by_cases hk0 : k.val = 0
          · exact congrArg p (Fin.ext hk0)
          · exact (hd.2.2.2.1 k hk0 hzCore).elim
      refine ⟨hPMR, fun z hz => ?_⟩
      simp only [Walk.mem_support_append_iff] at hz
      rcases hz with (hzP | hzM) | hzR
      · exact htri_sub (hP_tri z hzP)
      · rcases (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hzM with ⟨k, _, rfl⟩
        exact Finset.mem_of_mem_erase (hC_sub (tail_mem hd k))
      · exact Finset.mem_of_mem_erase (hC_sub (core_subset hd (hR_core z hzR)))
    refine ⟨u_star, huU, x₁, hx₁U, hu_ne_x₁, by omega, hmx₁, fun t => ?_⟩
    have ha_ne : edgePathWeight w P₁ + edgePathWeight w M₀ ≠
        edgePathWeight w P₂ + edgePathWeight w M₀ :=
      fun h => hneP (add_right_cancel h)
    rcases zmod3_cauchy_davenport_sum
        (edgePathWeight w P₁ + edgePathWeight w M₀)
        (edgePathWeight w P₂ + edgePathWeight w M₀)
        (edgePathWeight w R₁) (edgePathWeight w R₂) t ha_ne hneR with
      ht | ht | ht | ht
    · obtain ⟨hW, hWU⟩ := glue hP₁ hR₁ hP₁_tri hR₁_core
      exact ⟨(P₁.append M₀).append R₁, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₁ hR₂ hP₁_tri hR₂_core
      exact ⟨(P₁.append M₀).append R₂, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₂ hR₁ hP₂_tri hR₁_core
      exact ⟨(P₂.append M₀).append R₁, hW, hWU, by simp [ht.symm]⟩
    · obtain ⟨hW, hWU⟩ := glue hP₂ hR₂ hP₂_tri hR₂_core
      exact ⟨(P₂.append M₀).append R₂, hW, hWU, by simp [ht.symm]⟩

end S1Graphs.PendantTailK3
