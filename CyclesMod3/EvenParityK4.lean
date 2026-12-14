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
public import CyclesMod3.WalkCycleAlgebra

/-!
# Pure-Edge `2`-Torsion Theorem and Even-Vertex-Weight `k = 4` Theorem

Abelian-group and parity extensions for `Arxiv/2407.01198`:

1. `S1Graphs.exists_zero_edge_cycle_of_two_torsion`: for every finite elementary abelian `2`-group
   `A` (`[AddCommGroup A] [Fintype A]`, `2 ≤ Fintype.card A`, `∀ a : A, a + a = 0`) and every
   finite simple graph `G` with `Fintype.card A + 1 ≤ G.minDegree`, every pure edge weighting
   `we : Sym2 V → A` admits a simple cycle of edge-sum `0`.
2. `S1Graphs.exists_zero_edge_cycle_zmod4`: every finite simple graph `G` with `5 ≤ G.minDegree`
   and pure `ZMod 4` edge weights `we : Sym2 V → ZMod 4` admits a simple cycle of edge-sum `0`.
3. `S1Graphs.exists_cycle_weight_dvd_four_of_even_vertex_weights` and
   `S1Graphs.exists_cycle_weight_dvd_four_pure_edge`: for `5 ≤ G.minDegree`, integer vertex weights
   satisfying `∀ u, 2 ∣ wv u`, and arbitrary integer edge weights `we`, `G` contains a simple cycle
   with `(4 : ℤ) ∣ cycleWeight wv we c`.

*Proof architecture:* Both pure-edge theorems follow from a single `K`-free
`Finset.exists_max_image` deficit induction
(`EvenParityK4.exists_zero_edge_cycle_of_noPureEdgeStall`) tracking only `ConfigA` (`≥ k + 1`),
`ConfigB` (`≥ k`), and `ConfigC r` (`≥ k + 1 - r` for `2 ≤ r ≤ k`), omitting Diwan's `ConfigD`
because `-(e_x + e_y) ∈ {e_x + e_y, e_y - e_x, e_x - e_y}` holds identically in every
`2`-torsion group and in `ZMod 4`.
-/

@[expose] public section

namespace S1Graphs.EvenParityK4

open SimpleGraph

/-- Algebraic condition ruling out pure-edge Case 1.3 rank stalls:
for every pair of incident edge weights `e_x, e_y : A`, the zero-cycle target `-(e_x + e_y)` equals
at least one of the three rerouted path offsets `e_x + e_y`, `e_y - e_x`, or `e_x - e_y`. -/
def NoPureEdgeStall (A : Type*) [AddCommGroup A] : Prop :=
  ∀ e_x e_y : A,
    -(e_x + e_y) = e_x + e_y ∨ -(e_x + e_y) = e_y - e_x ∨ -(e_x + e_y) = e_x - e_y

/-- Every elementary abelian `2`-group (`∀ a : A, a + a = 0`) satisfies `NoPureEdgeStall`, since
`-(e_x + e_y) = e_x + e_y`. -/
theorem noPureEdgeStall_of_two_torsion {A : Type*} [AddCommGroup A]
    (h2 : ∀ a : A, a + a = 0) : NoPureEdgeStall A := by
  intro e_x e_y
  left
  exact neg_eq_iff_add_eq_zero.mpr (h2 (e_x + e_y))

/-- `ZMod 4` satisfies `NoPureEdgeStall` (verified kernel-side across all `16` pairs in
`ZMod 4 × ZMod 4`). -/
theorem noPureEdgeStall_zmod4 : NoPureEdgeStall (ZMod 4) := by
  unfold NoPureEdgeStall
  decide +kernel

/-- Degree of `u` inside a vertex subset `U : Finset V`. -/
def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (u : V) : ℕ :=
  (U.filter (G.Adj u)).card

/-- Extend a `Fin r`-indexed family by one new element at index `r`. -/
def extendFin {α : Type*} {r : ℕ} (P : Fin r → α) (P_new : α) (i : Fin (r + 1)) : α :=
  if h : i.val < r then P ⟨i.val, h⟩ else P_new

theorem forall_extendFin {α : Type*} {r : ℕ} {P : Fin r → α} {P_new : α}
    {p : α → Prop} (hP : ∀ i, p (P i)) (hnew : p P_new) :
    ∀ i : Fin (r + 1), p (extendFin P P_new i) := by
  intro i
  dsimp only [extendFin]
  split_ifs with h
  · exact hP ⟨i.val, h⟩
  · exact hnew

theorem injective_comp_extendFin {α β : Type*} {r : ℕ} {P : Fin r → α} {P_new : α}
    {f : α → β} (hinj : Function.Injective (fun i => f (P i)))
    (hfresh : ∀ i : Fin r, f (P i) ≠ f P_new) :
    Function.Injective (fun i : Fin (r + 1) => f (extendFin P P_new i)) := by
  intro i j hij
  dsimp only [extendFin] at hij
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [hi, hj, ↓reduceDIte] at hij
    have heq : (⟨i.val, hi⟩ : Fin r) = ⟨j.val, hj⟩ := hinj hij
    exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
  · simp only [hi, hj, ↓reduceDIte] at hij
    exact (hfresh ⟨i.val, hi⟩ hij).elim
  · simp only [hi, hj, ↓reduceDIte] at hij
    exact (hfresh ⟨j.val, hj⟩ hij.symm).elim
  · have hival : i.val = r := by omega
    have hjval : j.val = r := by omega
    exact Fin.ext (hival.trans hjval.symm)

/-- Inductive configurations `ConfigA` (`≥ k + 1`), `ConfigB` (`≥ k`), and `ConfigC r`
(`≥ k + 1 - r` for `2 ≤ r ≤ k`) on an induced subset `U : Finset V` with deficit `m : V → ℕ`.
No `ConfigD` is needed when `NoPureEdgeStall A` holds. -/
def PureEdgeConfig {V A : Type*} [AddCommGroup A] (k : ℕ) (G : SimpleGraph V)
    (we : Sym2 V → A) (U : Finset V) (m : V → ℕ) : Prop :=
  (∃ x ∈ U, k + 1 ≤ m x) ∨
  (∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ k ≤ m x ∧ k ≤ m y ∧
    ∃ P : G.Walk x y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ U) ∨
  (∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ k + 1 - r ≤ m x ∧ k + 1 - r ≤ m y ∧
      ∃ P : Fin r → G.Walk x y,
        (∀ i, (P i).IsPath) ∧
        (∀ i z, z ∈ (P i).support → z ∈ U) ∧
        Function.Injective (fun i => edgePathWeight we (P i)))

/-- Shared `K`-free deficit induction step for `ConfigB` and `ConfigC r`: given `r` (`1 ≤ r < k`)
simple `x--y` paths in `U'` of distinct `edgePathWeight` with `v ∈ U \ U'` adjacent to both
`x` and `y`, either closing one of `P i` through `v` yields a zero-sum simple cycle, or one of
`(x, y)`, `(v, y)`, `(x, v)` attains `r + 1` distinct-weight simple paths in `U`. -/
theorem step_both_adj {V A : Type*} [AddCommGroup A] {k r : ℕ}
    (hst : NoPureEdgeStall A) (hr1 : 1 ≤ r) (hrk : r < k)
    {G : SimpleGraph V} {we : Sym2 V → A}
    (hno : ∀ (u : V) (c : G.Walk u u), c.IsCycle → (c.edges.map we).sum ≠ 0)
    {U : Finset V} {m : V → ℕ} {v x y : V}
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxv : x ≠ v) (hyv_ne : y ≠ v) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmx : k + 1 - (r + 1) ≤ m x) (hmy : k + 1 - (r + 1) ≤ m y) (hmv : k + 1 - (r + 1) ≤ m v)
    (P : Fin r → G.Walk x y) (hP : ∀ i, (P i).IsPath)
    (hPU : ∀ i z, z ∈ (P i).support → z ∈ U) (hvP : ∀ i, v ∉ (P i).support)
    (hinj : Function.Injective (fun i => edgePathWeight we (P i))) :
    PureEdgeConfig k G we U m := by
  let ex : A := we s(v, x)
  let ey : A := we s(v, y)
  have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
  have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
  have hcyc_ne : ∀ i : Fin r, edgePathWeight we (P i) ≠ -(ex + ey) := by
    intro i heq
    let C : G.Walk v v := Walk.cons hvx ((P i).concat hvy.symm)
    have hC : C.IsCycle := cons_concat_isCycle (hP i) hxy (hvP i) hvx hvy.symm
    have hsum : (C.edges.map we).sum = 0 := by
      rw [sum_edges_cons_concat, hsy, heq]
      change -(ex + ey) + ex + ey = 0
      rw [add_assoc, neg_add_cancel]
    exact hno v C hC hsum
  -- Candidate 1: (x, y) with P_new = x -- v -- y
  let P_new : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
  have hP_new_path : P_new.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hvy.isPath_toWalk, ?_⟩
    simp [hxv, hxy]
  have hP_new_U : ∀ z ∈ P_new.support, z ∈ U := by
    intro z hz
    simp only [P_new, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hxU
    · exact hvU
    · exact hyU
  have hP_new_w : edgePathWeight we P_new = ex + ey := by
    simp [P_new, hsx, ex, ey]
  by_cases h1 : ∀ i : Fin r, edgePathWeight we (P i) ≠ edgePathWeight we P_new
  · refine Or.inr (Or.inr ⟨r + 1, by omega, by omega, x, hxU, y, hyU, hxy, hmx, hmy,
      extendFin P P_new,
      forall_extendFin hP hP_new_path,
      forall_extendFin (p := fun w : G.Walk x y => ∀ z ∈ w.support, z ∈ U) hPU hP_new_U,
      injective_comp_extendFin hinj h1⟩)
  -- Candidate 2: (v, y) with Q_i = v -- x -- P_i and Q_new = v -- y
  let Q : Fin r → G.Walk v y := fun i => Walk.cons hvx (P i)
  let Q_new : G.Walk v y := Walk.cons hvy Walk.nil
  have hQ_path : ∀ i, (Q i).IsPath := fun i =>
    (Walk.cons_isPath_iff hvx (P i)).mpr ⟨hP i, hvP i⟩
  have hQ_U : ∀ i z, z ∈ (Q i).support → z ∈ U := by
    intro i z hz
    simp only [Q, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hvU
    · exact hPU i z hz
  have hQ_inj : Function.Injective (fun i => edgePathWeight we (Q i)) := by
    intro i j hij
    simp only [Q, edgePathWeight_cons] at hij
    exact hinj (add_left_cancel hij)
  have hQ_new_U : ∀ z ∈ Q_new.support, z ∈ U := by
    intro z hz
    simp only [Q_new, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hvU
    · exact hyU
  by_cases h2 : ∀ i : Fin r, edgePathWeight we (Q i) ≠ edgePathWeight we Q_new
  · refine Or.inr (Or.inr ⟨r + 1, by omega, by omega, v, hvU, y, hyU, hyv_ne.symm, hmv, hmy,
      extendFin Q Q_new,
      forall_extendFin hQ_path hvy.isPath_toWalk,
      forall_extendFin (p := fun w : G.Walk v y => ∀ z ∈ w.support, z ∈ U) hQ_U hQ_new_U,
      injective_comp_extendFin hQ_inj h2⟩)
  -- Candidate 3: (x, v) with R_i = P_i -- y -- v and R_new = x -- v
  let R : Fin r → G.Walk x v := fun i => (P i).concat hvy.symm
  let R_new : G.Walk x v := Walk.cons hvx.symm Walk.nil
  have hR_path : ∀ i, (R i).IsPath := fun i => (hP i).concat (hvP i) hvy.symm
  have hR_U : ∀ i z, z ∈ (R i).support → z ∈ U := by
    intro i z hz
    simp only [R, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hPU i z hz
    · exact hvU
  have hR_inj : Function.Injective (fun i => edgePathWeight we (R i)) := by
    intro i j hij
    simp only [R, edgePathWeight_concat] at hij
    exact hinj (add_right_cancel hij)
  have hR_new_U : ∀ z ∈ R_new.support, z ∈ U := by
    intro z hz
    simp only [R_new, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hxU
    · exact hvU
  by_cases h3 : ∀ i : Fin r, edgePathWeight we (R i) ≠ edgePathWeight we R_new
  · refine Or.inr (Or.inr ⟨r + 1, by omega, by omega, x, hxU, v, hvU, hxv, hmx, hmv,
      extendFin R R_new,
      forall_extendFin hR_path hvx.symm.isPath_toWalk,
      forall_extendFin (p := fun w : G.Walk x v => ∀ z ∈ w.support, z ∈ U) hR_U hR_new_U,
      injective_comp_extendFin hR_inj h3⟩)
  -- All 3 candidates collided: extract i₁, i₂, i₃ and contradict NoPureEdgeStall
  have hi₁_ex : ∃ i₁ : Fin r, edgePathWeight we (P i₁) = ex + ey := by
    by_contra! hc
    exact h1 fun i => by rw [hP_new_w]; exact hc i
  have hi₂_ex : ∃ i₂ : Fin r, edgePathWeight we (P i₂) = ey - ex := by
    have hcoll : ∃ i₂ : Fin r, edgePathWeight we (Q i₂) = edgePathWeight we Q_new := by
      by_contra! hc
      exact h2 hc
    obtain ⟨i₂, hi₂⟩ := hcoll
    simp only [Q, Q_new, edgePathWeight_cons, edgePathWeight_nil, add_zero] at hi₂
    refine ⟨i₂, ?_⟩
    calc edgePathWeight we (P i₂)
        = -ex + (ex + edgePathWeight we (P i₂)) := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -ex + ey := by rw [hi₂]
      _ = ey - ex := by rw [sub_eq_add_neg, add_comm]
  have hi₃_ex : ∃ i₃ : Fin r, edgePathWeight we (P i₃) = ex - ey := by
    have hcoll : ∃ i₃ : Fin r, edgePathWeight we (R i₃) = edgePathWeight we R_new := by
      by_contra! hc
      exact h3 hc
    obtain ⟨i₃, hi₃⟩ := hcoll
    simp only [R, R_new, edgePathWeight_concat, edgePathWeight_cons, edgePathWeight_nil,
      add_zero, hsy, hsx] at hi₃
    refine ⟨i₃, ?_⟩
    calc edgePathWeight we (P i₃)
        = (edgePathWeight we (P i₃) + ey) + -ey := by rw [add_assoc, add_neg_cancel, add_zero]
      _ = ex + -ey := by rw [hi₃]
      _ = ex - ey := by rw [sub_eq_add_neg]
  obtain ⟨i₁, hi₁⟩ := hi₁_ex
  obtain ⟨i₂, hi₂⟩ := hi₂_ex
  obtain ⟨i₃, hi₃⟩ := hi₃_ex
  rcases hst ex ey with hcase | hcase | hcase
  · exact (hcyc_ne i₁ (hi₁.trans hcase.symm)).elim
  · exact (hcyc_ne i₂ (hi₂.trans hcase.symm)).elim
  · exact (hcyc_ne i₃ (hi₃.trans hcase.symm)).elim

/-- Main `K`-free `Finset.exists_max_image` deficit induction for pure edge weights in any finite
abelian group satisfying `NoPureEdgeStall A`. -/
theorem pure_edge_deficit_induction {V A : Type*} [DecidableEq V] [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (hst : NoPureEdgeStall A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (we : Sym2 V → A)
    (hno : ∀ (u : V) (c : G.Walk u u), c.IsCycle → (c.edges.map we).sum ≠ 0) :
    ∀ (n : ℕ) (U : Finset V) (m : V → ℕ),
      U.card = n → U.Nonempty → (∀ u ∈ U, Fintype.card A + 1 ≤ degIn G U u + m u) →
      PureEdgeConfig (Fintype.card A) G we U m := by
  let k : ℕ := Fintype.card A
  have hk2 : 2 ≤ k := hA
  intro n
  induction n with
  | zero =>
    intro U _ hcard hne
    exact absurd hcard (Finset.Nonempty.card_pos hne).ne'
  | succ n ih =>
    intro U m hcard hne hdeg
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U m hne
    by_cases hmvk : k + 1 ≤ m v
    · exact Or.inl ⟨v, hvU, hmvk⟩
    have hmv_le : m v ≤ k := by omega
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
    have hdeg' : ∀ u ∈ U', k + 1 ≤ degIn G U' u + m' u := by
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
    · -- ConfigA in U' lifts to ConfigB in U
      rcases hA' with ⟨x, hxU', hxk⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hmx_le : m x ≤ m v := hvmax x hxU
      dsimp only [m'] at hxk
      by_cases hvx : G.Adj v x
      · simp only [hvx, ↓reduceIte] at hxk
        refine Or.inr (Or.inl ⟨v, hvU, x, hxU, hxv.symm, by omega, by omega,
          Walk.cons hvx Walk.nil, hvx.isPath_toWalk, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hvU
        · exact hxU
      · simp only [hvx, ↓reduceIte] at hxk
        omega
    · -- ConfigB in U' lifts to ConfigC 2 (when v hits both x, y) or ConfigB
      rcases hB' with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP, hPsupp⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hPsupp v hm)).1 rfl
      have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hPsupp z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmx1 : k + 1 - 2 ≤ m x := by omega
        have hmy1 : k + 1 - 2 ≤ m y := by omega
        have hmv1 : k + 1 - 2 ≤ m v := le_trans hmx1 (hvmax x hxU)
        exact step_both_adj hst (r := 1) (by omega) (by omega) hno hvU hxU hyU
          hxv hyv_ne hxy hvx hvy hmx1 hmy1 hmv1
          (fun _ : Fin 1 => P) (fun _ => hP) (fun _ => hPU) (fun _ => hvP)
          (fun i j _ => Subsingleton.elim i j)
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmvk' : k ≤ m v := le_trans hmy' (hvmax y hyU)
        refine Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmvk', hmy',
          Walk.cons hvx P, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, ?_⟩)
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hvU
        · exact hPU z hz
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmvk' : k ≤ m v := le_trans hmx' (hvmax x hxU)
        refine Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmvk',
          P.concat hvy.symm, hP.concat hvP hvy.symm, ?_⟩)
        intro z hz
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hPU z hz
        · exact hvU
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP, hPU⟩)
    · -- ConfigC r in U' either closes at r = k, advances to ConfigC (r + 1), or extends at r
      rcases hC' with ⟨r, hr2, hrk_le, x, hxU', y, hyU', hxy, hmx', hmy', P, hP, hPsupp, hinj⟩
      have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
      have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
      have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
      have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
      have hvP : ∀ i, v ∉ (P i).support := fun i hm =>
        (Finset.mem_erase.mp (hPsupp i v hm)).1 rfl
      have hPU : ∀ i z, z ∈ (P i).support → z ∈ U := fun i z hz =>
        Finset.mem_of_mem_erase (hPsupp i z hz)
      dsimp only [m'] at hmx' hmy'
      by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
      · by_cases hr_eq : r = k
        · -- Full group cardinality reached: pigeonhole forces a zero cycle through v
          have hcard_r : Fintype.card (Fin r) = Fintype.card A := by
            rw [Fintype.card_fin]
            exact hr_eq
          obtain ⟨i, hi⟩ := exists_index_add_eq_zero_of_injective hcard_r hinj
            (we s(v, x) + we s(y, v))
          let C : G.Walk v v := Walk.cons hvx ((P i).concat hvy.symm)
          have hC : C.IsCycle := cons_concat_isCycle (hP i) hxy (hvP i) hvx hvy.symm
          have hsum : (C.edges.map we).sum = 0 := by
            rw [sum_edges_cons_concat, add_assoc]
            exact hi
          exact (hno v C hC hsum).elim
        · -- 2 ≤ r < k: advance to ConfigC (r + 1) via step_both_adj
          simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
          have hr_lt : r < k := lt_of_le_of_ne hrk_le hr_eq
          have hmx_next : k + 1 - (r + 1) ≤ m x := by omega
          have hmy_next : k + 1 - (r + 1) ≤ m y := by omega
          have hmv_next : k + 1 - (r + 1) ≤ m v := le_trans hmx_next (hvmax x hxU)
          exact step_both_adj hst (by omega) hr_lt hno hvU hxU hyU
            hxv hyv_ne hxy hvx hvy hmx_next hmy_next hmv_next P hP hPU hvP hinj
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv_r : k + 1 - r ≤ m v := le_trans hmy' (hvmax y hyU)
        let Q : Fin r → G.Walk v y := fun i => Walk.cons hvx (P i)
        refine Or.inr (Or.inr ⟨r, hr2, hrk_le, v, hvU, y, hyU, hyv_ne.symm, hmv_r, hmy',
          Q, fun i => (Walk.cons_isPath_iff hvx (P i)).mpr ⟨hP i, hvP i⟩, ?_, ?_⟩)
        · intro i z hz
          simp only [Q, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hvU
          · exact hPU i z hz
        · intro i j hij
          simp only [Q, edgePathWeight_cons] at hij
          exact hinj (add_left_cancel hij)
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        have hmv_r : k + 1 - r ≤ m v := le_trans hmx' (hvmax x hxU)
        let R : Fin r → G.Walk x v := fun i => (P i).concat hvy.symm
        refine Or.inr (Or.inr ⟨r, hr2, hrk_le, x, hxU, v, hvU, hxv, hmx', hmv_r,
          R, fun i => (hP i).concat (hvP i) hvy.symm, ?_, ?_⟩)
        · intro i z hz
          simp only [R, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hPU i z hz
          · exact hvU
        · intro i j hij
          simp only [R, edgePathWeight_concat] at hij
          exact hinj (add_right_cancel hij)
      · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
        exact Or.inr (Or.inr ⟨r, hr2, hrk_le, x, hxU, y, hyU, hxy, hmx', hmy',
          P, hP, hPU, hinj⟩)

/-- Universe-polymorphic pure-edge theorem for any finite abelian group satisfying
`NoPureEdgeStall A`. -/
theorem exists_zero_edge_cycle_of_noPureEdgeStall
    {V : Type*} [Fintype V] {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (hst : NoPureEdgeStall A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Fintype.card A + 1 ≤ G.minDegree)
    (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 := by
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G (by omega)
  let _ := inst
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hmin' : Fintype.card A + 1 ≤ G₂.minDegree := le_trans hG hmin
  let we₂ : Sym2 (Fin n) → A := we ∘ Sym2.map f
  have hfin : ∃ (v₀ : Fin n) (c₀ : G₂.Walk v₀ v₀),
      c₀.IsCycle ∧ (c₀.edges.map we₂).sum = 0 := by
    by_contra! hno
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
        Fintype.card A + 1 ≤ degIn G₂ Finset.univ u + (fun _ : Fin n => 0) u := by
      intro u _
      have heq : degIn G₂ Finset.univ u = G₂.degree u := by
        rw [degIn, ← G₂.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
      rw [heq, add_zero]
      exact le_trans hmin' (G₂.minDegree_le_degree u)
    have hcfg := pure_edge_deficit_induction hA hst G₂ we₂ hno
      n Finset.univ (fun _ => 0) (Finset.card_fin n) hU hdeg
    rcases hcfg with ⟨x, _, hx⟩ | ⟨x, _, _, _, _, hx, _⟩ | ⟨r, hr2, hrk, x, _, _, _, _, hx, _⟩
    · cases hx
    · change Fintype.card A ≤ 0 at hx
      omega
    · change Fintype.card A + 1 - r ≤ 0 at hx
      omega
  obtain ⟨v₀, c₀, hc₀, hz₀⟩ := hfin
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [we₂, Walk.edges_map, List.map_map, Function.comp_def] using hz₀

theorem list_sum_map_add_int {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

theorem list_sum_add_self_div_two {V : Type*} (wv : V → ℤ) (hwv : ∀ u : V, 2 ∣ wv u) (l : List V) :
    (l.map (fun u => wv u / 2)).sum + (l.map (fun u => wv u / 2)).sum = (l.map wv).sum := by
  induction l with
  | nil => simp
  | cons u us ih =>
    have hu : (wv u / 2) + (wv u / 2) = wv u := by
      obtain ⟨q, hq⟩ := hwv u
      omega
    simp only [List.map_cons, List.sum_cons]
    calc (wv u / 2 + (us.map (fun x => wv x / 2)).sum) +
           (wv u / 2 + (us.map (fun x => wv x / 2)).sum)
        = ((wv u / 2) + (wv u / 2)) +
            ((us.map (fun x => wv x / 2)).sum + (us.map (fun x => wv x / 2)).sum) := by ac_rfl
      _ = wv u + (us.map wv).sum := by rw [hu, ih]

/-- Exact integer identity absorbing even vertex weights `wv u = 2 * (wv u / 2)` into symmetric
edge weights `we s(u, w) + wv u / 2 + wv w / 2` along any closed walk. -/
theorem even_vertex_weight_absorption_int {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (hwv : ∀ u : V, 2 ∣ wv u) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (c.edges.map (fun e => we e +
      Sym2.lift ⟨fun u w => wv u / 2 + wv w / 2,
        fun u w => add_comm (wv u / 2) (wv w / 2)⟩ e)).sum =
      cycleWeight wv we c := by
  rw [list_sum_map_add_int, sum_edges_endpoint_add_eq_two_nsmul,
    list_sum_add_self_div_two wv hwv, cycleWeight, add_comm]

end S1Graphs.EvenParityK4

namespace S1Graphs

open SimpleGraph S1Graphs.EvenParityK4

/-- **Theorem 1 (`2`-torsion pure-edge zero-cycle theorem):**
For every finite elementary abelian `2`-group `A` (`2 ≤ Fintype.card A`, `∀ a : A, a + a = 0`)
and every finite simple graph `G` with `Fintype.card A + 1 ≤ G.minDegree`, every pure edge
weighting `we : Sym2 V → A` admits a simple cycle whose edge weights sum to `0`.
(In particular, for `A = (ℤ/2ℤ)^m` of order `2^m ≥ 2`, minimum degree `2^m + 1` suffices.) -/
theorem exists_zero_edge_cycle_of_two_torsion
    {V : Type*} [Fintype V] {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (h2 : ∀ a : A, a + a = 0)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : Fintype.card A + 1 ≤ G.minDegree)
    (we : Sym2 V → A) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 :=
  exists_zero_edge_cycle_of_noPureEdgeStall hA (noPureEdgeStall_of_two_torsion h2) G hG we

/-- **Theorem 2a (Pure-edge `ZMod 4` zero-cycle theorem at `minDegree ≥ 5`):**
Every finite simple graph `G` with `5 ≤ G.minDegree` and pure `ZMod 4` edge weights
`we : Sym2 V → ZMod 4` contains a simple cycle whose edge weights sum to `0` in `ZMod 4`. -/
theorem exists_zero_edge_cycle_zmod4
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 5 ≤ G.minDegree) (we : Sym2 V → ZMod 4) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map we).sum = 0 := by
  have hcard : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  exact exists_zero_edge_cycle_of_noPureEdgeStall
    (by omega) noPureEdgeStall_zmod4 G (by omega) we

/-- **Theorem 2b (`k = 4` cycle-weight divisibility for even vertex weights at `minDegree ≥ 5`):**
Every finite simple graph `G` with `5 ≤ G.minDegree`, even integer vertex weights
`(∀ u, 2 ∣ wv u)`, and arbitrary integer edge weights `we` contains a simple cycle whose total
weight is divisible by `4`. -/
theorem exists_cycle_weight_dvd_four_of_even_vertex_weights
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 5 ≤ G.minDegree) (wv : V → ℤ) (hwv : ∀ u, 2 ∣ wv u) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (4 : ℤ) ∣ cycleWeight wv we c := by
  let ep : Sym2 V → ℤ :=
    Sym2.lift ⟨fun u w => wv u / 2 + wv w / 2, fun u w => add_comm (wv u / 2) (wv w / 2)⟩
  let we' : Sym2 V → ZMod 4 := fun e => ((we e + ep e : ℤ) : ZMod 4)
  obtain ⟨v, c, hc, hz⟩ := exists_zero_edge_cycle_zmod4 G hG we'
  refine ⟨v, c, hc, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_⟩
  rw [← even_vertex_weight_absorption_int wv hwv we c]
  have hcast :
      (((c.edges.map (fun e => we e + ep e)).sum : ℤ) : ZMod 4) =
        (c.edges.map we').sum := by
    simpa [we', List.map_map, Function.comp_def] using
      map_list_sum (Int.castAddHom (ZMod 4)) (c.edges.map (fun e => we e + ep e))
  exact hcast.trans hz

/-- **Pure-edge (`wv = 0`) integer divisibility corollary at `k = 4, minDegree ≥ 5`:**
Every finite simple graph `G` with `5 ≤ G.minDegree` and integer edge weights `we : Sym2 V → ℤ`
contains a simple cycle `c` with `(4 : ℤ) ∣ cycleWeight (fun _ => 0) we c`. -/
theorem exists_cycle_weight_dvd_four_pure_edge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : 5 ≤ G.minDegree) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (4 : ℤ) ∣ cycleWeight (fun _ => 0) we c :=
  exists_cycle_weight_dvd_four_of_even_vertex_weights G hG (fun _ => 0) (fun _ => dvd_zero 2) we

end S1Graphs
