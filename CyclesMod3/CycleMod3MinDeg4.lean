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
public import CyclesMod3.ConnectedDeficitK3
public import CyclesMod3.PendantTailK3
public import CyclesMod3.CoreClosureK3
public import CyclesMod3.StalledC2LargeK3

/-!
# Main `k = 3` (`minDegree ≥ 4`) Connected Deficit Induction and Divisibility Theorems

Combines `ConnectedDeficitK3`, `PendantTailK3`, `CoreClosureK3`, and `StalledC2LargeK3` via
strong induction on `U.card` to establish:
1. `S1Graphs.exists_cycle_weight_dvd_three`: every finite simple graph with `4 ≤ G.minDegree` and
   integer vertex/edge weights contains a simple cycle whose weight is divisible by `3`.
2. `S1Graphs.exists_cycle_weight_dvd_le_three`: unified `2 ≤ k ≤ 3` theorem
   at `k + 1 ≤ G.minDegree`.
-/

@[expose] public section

namespace S1Graphs.CycleMod3MinDeg4

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.PendantTailK3
open S1Graphs.CoreClosureK3
open S1Graphs.StalledC2LargeK3

/-! ## 1. Deficit Monotonicity and `L = 0, 1` `PendantDecomp` Unpackers -/

/-- Unified 5-state induction predicate on `(U, m)`. -/
def FiveState {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
    ∃ (V_core : Finset V) (r : V) (L : ℕ) (p : Fin (L + 1) → V),
      EscapingCore G w V_core r ∧ PendantDecomp G U V_core r L p

private lemma configA_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigA U m₀ → ConfigA U m :=
  fun ⟨x, hx, h4⟩ => ⟨x, hx, le_trans h4 (hle x hx)⟩

private lemma configB_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigB U m₀ → ConfigB U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy)⟩

private lemma configC2_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ} (hle : ∀ u ∈ U, m₀ u ≤ m u) :
    ConfigC2 G w U m₀ → ConfigC2 G w U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2, hp⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy), hp⟩

private lemma configC3_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ} (hle : ∀ u ∈ U, m₀ u ≤ m u) :
    ConfigC3 G w U m₀ → ConfigC3 G w U m :=
  fun ⟨x, hx, y, hy, hxy, h1, h2, hp⟩ =>
    ⟨x, hx, y, hy, hxy, le_trans h1 (hle x hx), le_trans h2 (hle y hy), hp⟩

private lemma pendantDecomp_zero_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {V_core : Finset V} {r : V} (hr : r ∈ V_core) :
    PendantDecomp G V_core V_core r 0 (fun _ => r) := by
  refine ⟨hr, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j _
    exact Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)
  · intro i hi; exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
  · ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨_, heq⟩ => heq ▸ hr⟩
  · intro _ _ _ i hi; exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
  · intro i j hij
    rcases hij with hi | hj
    · exact (hi (Nat.lt_one_iff.mp i.isLt)).elim
    · exact (hj (Nat.lt_one_iff.mp j.isLt)).elim

private lemma pendantDecomp_zero_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {p : Fin 1 → V} (hd : PendantDecomp G C V_core r 0 p) :
    C = V_core := by
  rcases hd with ⟨hr, _, hp0, _, hC, _, _⟩
  rw [hC]; ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨i, rfl⟩
  have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi0, hp0]; exact hr

private lemma pendantDecomp_one_unpack {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C V_core : Finset V} {r : V} {p : Fin 2 → V} (hd : PendantDecomp G C V_core r 1 p) :
    let leaf := p ⟨1, by decide⟩
    leaf ∉ V_core ∧ C = insert leaf V_core ∧ G.Adj r leaf ∧
      (∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf) := by
  intro leaf
  rcases hd with ⟨hr, _, hp0, hnot, hC, hno_cross, htail⟩
  refine ⟨hnot ⟨1, by decide⟩ (by decide), ?_, ?_, ?_⟩
  · rw [hC]; ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (hz | ⟨i, rfl⟩)
      · exact Or.inr hz
      · fin_cases i
        · exact Or.inr (hp0 ▸ hr)
        · exact Or.inl rfl
    · rintro (rfl | hz)
      · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inl hz
  · rw [← hp0]; exact (htail 0 ⟨1, by decide⟩ (Or.inr (by decide))).mpr (Or.inl rfl)
  · intro u hu hur; exact hno_cross u hu hur ⟨1, by decide⟩ (by decide)

/-! ## 2. Pendant Multi-Hit Closure, Cut-Side Witness Extraction, and Single-Component Step -/

private lemma pendant_multi_hit_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hL : 1 ≤ L) (hcore : EscapingCore G w V_core r) (hd : PendantDecomp G C V_core r L p)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩))
    (hex : ∃ z ∈ C, z ≠ p ⟨L, Nat.lt_succ_self L⟩ ∧ G.Adj v z) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  by_cases hL1 : L = 1
  · subst hL1
    obtain ⟨hleaf_not, hC_eq, hr_leaf, hleaf_only⟩ := pendantDecomp_one_unpack hd
    have hv_core : ∃ z ∈ V_core, G.Adj v z := by
      obtain ⟨z, hzC, hzne, hvz⟩ := hex
      rw [hC_eq, Finset.mem_insert] at hzC
      exact ⟨z, hzC.resolve_left hzne, hvz⟩
    exact escapingCore_L1_multi_hit hcore hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · have hL2 : 2 ≤ L := by omega
    let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
    by_cases hv_prev : G.Adj v (p idxPrev)
    · obtain ⟨hleaf_C, hleaf_not, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
      have hprev_C : p idxPrev ∈ C := tail_mem hd idxPrev
      have hprev_not : p idxPrev ∉ V_core := hd.2.2.2.1 idxPrev (by simp [idxPrev]; omega)
      have hlp_ne : p idxL ≠ p idxPrev := fun heq => by
        have hv_eq := congrArg Fin.val (hd.2.1 heq); simp only [idxL, idxPrev] at hv_eq; omega
      have hprev_leaf : G.Adj (p idxPrev) (p idxL) :=
        (hd.2.2.2.2.2.2 idxPrev idxL (Or.inr (by simp [idxL]; omega))).mpr
          (Or.inl (by simp [idxL, idxPrev]; omega))
      have hm_leaf : 2 ≤ m (p idxL) := by
        have h4 := hdeg (p idxL) hleaf_C
        dsimp only [idxL] at h4 ⊢
        rw [hleaf_deg] at h4
        simp only [hv_leaf, ↓reduceIte] at h4; omega
      have hm_v : 2 ≤ m v :=
        le_trans hm_leaf (hvmax (p idxL) (Finset.mem_of_mem_erase (hC_sub hleaf_C)))
      have hp0 : p 0 = r := hd.2.2.1
      have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
      let P_tail : G.Walk (p idxPrev) r := hp0 ▸ (tailPath hd 0 idxPrev h0P).reverse
      have hPt_path : P_tail.IsPath := by
        subst hp0; exact tailPath_reverse_isPath hd 0 idxPrev h0P
      have hPt_C : ∀ z ∈ P_tail.support, z ∈ C := by
        subst hp0; intro z hz
        obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
        exact tail_mem hd k
      have hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r := by
        subst hp0; intro z hz hzV
        obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
        by_cases hk0 : k.val = 0
        · exact congrArg p (Fin.ext hk0)
        · exact (hd.2.2.2.1 k hk0 hzV).elim
      have hPt_nleaf : p idxL ∉ P_tail.support := by
        subst hp0; intro hz
        obtain ⟨k, ⟨_, hkle⟩, hk_eq⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P _).mp hz
        have hval := congrArg Fin.val (hd.2.1 hk_eq); simp only [idxL, idxPrev] at hval hkle; omega
      have hdeg_core : ∀ u ∈ V_core, u ≠ r →
          4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u) := by
        intro u hu hur
        have hdC := degIn_core_nonroot hd hu hur
        have h4 := hdeg u (core_subset hd hu); rwa [hdC] at h4
      exact Or.inr (escapingCore_tail_adj_prev_all_hit hcore (core_subset hd)
        hleaf_C hleaf_not hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf
        hm_leaf hm_v P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno)
    · exact Or.inr (Or.inl (pendant_skip_prev_configC2 hL2 hd (escapingCore_isConnSet hcore).1
        hC_sub hvU hvmax hdeg hno hv_leaf hv_prev hex))

private lemma state_hasTwoPathWeights_or_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C₁ : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hC_sub : C₁ ⊆ U.erase v) (hC_conn : IsConnSet G C₁)
    (hu₀ : ∃ u₀ ∈ C₁, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C₁, 4 ≤ degIn G C₁ u + (if G.Adj v u then m u + 1 else m u))
    (hst : FiveState G w C₁ (fun u => if G.Adj v u then m u + 1 else m u)) :
    (ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m) ∨
      ∃ x₁ ∈ C₁, 1 ≤ m x₁ ∧ HasTwoPathWeights G w (insert v C₁) v x₁ := by
  have hv_not : v ∉ C₁ := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  rcases hst with hA | hB | hC2 | hC3 | ⟨V_core, r, L, p, hcore, hd⟩
  · rcases lift_configA hvU hvmax hC_sub hA with hA' | hB'
    · exact Or.inl (Or.inl hA')
    · exact Or.inl (Or.inr (Or.inl hB'))
  · rcases lift_configB hno hvU hvmax hC_sub hC_conn hB with hB' | hC2'
    · exact Or.inl (Or.inr (Or.inl hB'))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hC2')))
  · rcases lift_configC2 hno hvU hvmax hC_sub hC2 with hC2' | hC3' | hstall
    · exact Or.inl (Or.inr (Or.inr (Or.inl hC2')))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hC3')))
    · exact Or.inr (stalledC2_hasTwoPathWeights hv_not hstall)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (lift_configC3 hno hvU hvmax hC_sub hC3))))
  · by_cases hL0 : L = 0
    · subst hL0
      have hCEq : C₁ = V_core := pendantDecomp_zero_eq hd
      subst hCEq
      rcases escapingCore_L0_two_paths_or_close hcore hvU hC_sub hu₀ hno hvmax hdeg with
        hB | hC2 | hC3 | htp
      · exact Or.inl (Or.inr (Or.inl hB))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hC2)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hC3)))
      · exact Or.inr htp
    · have hL1 : 1 ≤ L := by omega
      by_cases hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)
      · obtain ⟨x₁, hx₁V, hx₁r, hdx₁, htwo⟩ := escapingCore_exists_nonroot_two_paths hcore
        have hx₁C : x₁ ∈ C₁ := core_subset hd hx₁V
        by_cases hmx₁ : 1 ≤ m x₁
        · exact Or.inr ⟨x₁, hx₁C, hmx₁,
            pendant_only_adj_leaf_two_paths hd hv_not hv_leaf hx₁V hx₁r htwo⟩
        · have hdC := degIn_core_nonroot hd hx₁V hx₁r
          have h4 := hdeg x₁ hx₁C; rw [hdC] at h4
          have hvx₁ : G.Adj v x₁ := by
            by_contra hnv; simp only [hnv, ↓reduceIte] at h4; omega
          have hx₁_ne_leaf : x₁ ≠ p ⟨L, Nat.lt_succ_self L⟩ := fun heq =>
            leaf_notMem_core hL1 hd (heq ▸ hx₁V)
          rcases pendant_multi_hit_close hL1 hcore hd hvU hC_sub hno hvmax hdeg hv_leaf
              ⟨x₁, hx₁C, hx₁_ne_leaf, hvx₁⟩ with hB | hC2 | hC3
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inl (Or.inr (Or.inr (Or.inl hC2)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr hC3)))
      · exact Or.inl (Or.inr (Or.inl
          (pendant_not_adj_leaf hL1 hd hC_sub hvU hvmax hdeg hv_leaf)))

/-! ## 3. Cut-Vertex Gluing and Single-Component `EscapingCore + PendantDecomp` Step -/

private lemma cut_split_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hC₁_conn : IsConnSet G C₁) (hC₂_conn : IsConnSet G C₂)
    (hu₁ : ∃ u₁ ∈ C₁, G.Adj v u₁) (hu₂ : ∃ u₂ ∈ C₂, G.Adj v u₂)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg₁ : ∀ u ∈ C₁, 4 ≤ degIn G C₁ u + (if G.Adj v u then m u + 1 else m u))
    (hdeg₂ : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + (if G.Adj v u then m u + 1 else m u))
    (hst₁ : FiveState G w C₁ (fun u => if G.Adj v u then m u + 1 else m u))
    (hst₂ : FiveState G w C₂ (fun u => if G.Adj v u then m u + 1 else m u)) :
    FiveState G w U m := by
  rcases state_hasTwoPathWeights_or_close hvU hC₁ hC₁_conn hu₁ hno hvmax hdeg₁ hst₁ with
    (hA | hB | hC2 | hC3) | ⟨x₁, hx₁, hm₁, htp₁⟩
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hC2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
  · rcases state_hasTwoPathWeights_or_close hvU hC₂ hC₂_conn hu₂ hno hvmax hdeg₂ hst₂ with
      (hA | hB | hC2 | hC3) | ⟨x₂, hx₂, hm₂, htp₂⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (cut_bridge_configC3 hC₁ hC₂ hdisj hvU hx₁ hx₂ hm₁ hm₂ htp₁ htp₂))))

private lemma single_comp_pendant_step {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hcore : EscapingCore G w V_core r) (hd : PendantDecomp G C V_core r L p) :
    FiveState G w U m := by
  have hC_sub : C ⊆ U.erase v := by rw [hCE]
  by_cases hL0 : L = 0
  · subst hL0
    have hCEq : C = V_core := pendantDecomp_zero_eq hd
    subst hCEq
    rcases escapingCore_L0_single_comp hcore hvU hCE hu₀ hno hvmax hdeg with
      hA | hB | hC2 | hC3 | hcoreU | ⟨r', hr', hcore', hvr', honly'⟩
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨U, v, 0, fun _ => v, hcoreU, pendantDecomp_zero_of_mem hvU⟩)))
    · have hd0 : PendantDecomp G C C r' 0 (fun _ => r') := pendantDecomp_zero_of_mem hr'
      obtain ⟨p', hp'⟩ := pendant_only_adj_leaf_extend hd0 hvU hvr' honly' hCE
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C, r', 1, p', hcore', hp'⟩)))
  · have hL1 : 1 ≤ L := by omega
    by_cases hv_leaf : G.Adj v (p ⟨L, Nat.lt_succ_self L⟩)
    · by_cases honly : ∀ z ∈ C, G.Adj v z → z = p ⟨L, Nat.lt_succ_self L⟩
      · obtain ⟨p', hp'⟩ := pendant_only_adj_leaf_extend hd hvU hv_leaf honly hCE
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V_core, r, L + 1, p', hcore, hp'⟩)))
      · simp only [not_forall] at honly
        obtain ⟨z, hzC, hvz, hzne⟩ := honly
        rcases pendant_multi_hit_close hL1 hcore hd hvU hC_sub hno hvmax hdeg hv_leaf
            ⟨z, hzC, hzne, hvz⟩ with hB | hC2 | hC3
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
    · exact Or.inr (Or.inl (pendant_not_adj_leaf hL1 hd hC_sub hvU hvmax hdeg hv_leaf))

private lemma fiveState_univ_zero_false {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → ZMod 3} (hmin : 4 ≤ G.minDegree)
    (hst : FiveState G w Finset.univ (fun _ => 0)) : False := by
  have deg_univ : ∀ u : Fin n, 4 ≤ degIn G Finset.univ u := fun u => by
    have heq : degIn G Finset.univ u = G.degree u := by
      rw [degIn, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    rw [heq]; exact le_trans hmin (G.minDegree_le_degree u)
  rcases hst with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, h, _⟩ | ⟨V_core, r, L, p, hcore, hd⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · by_cases hL0 : L = 0
    · subst hL0
      have hUeq : (Finset.univ : Finset (Fin n)) = V_core := pendantDecomp_zero_eq hd
      have hd3 : degIn G Finset.univ r ≤ 3 := hUeq ▸ escapingCore_degIn_le_three hcore r hd.1
      have hd4 := deg_univ r; omega
    · have hL1 : 1 ≤ L := by omega
      have hd1 := (degIn_leaf_eq_one hL1 hd).2.2
      have hd4 := deg_univ (p ⟨L, Nat.lt_succ_self L⟩); omega

/-! ## 3b. `|C| ≥ 3` Lower Bound on `StalledC2` and Main Strong Induction -/

private lemma path_in_pair_eq_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y : V} (hxy : x ≠ y) {P : G.Walk x y}
    (hP : P.IsPath) (hPC : ∀ z ∈ P.support, z ∈ ({x, y} : Finset V)) :
    edgePathWeight w P = w s(x, y) := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ u₁ _ h1 P1 =>
    have hu1 : u₁ ∈ ({x, y} : Finset V) := hPC u₁ (by simp)
    rw [Walk.cons_isPath_iff] at hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl
    · exact (h1.ne rfl).elim
    · cases P1 with
      | nil => simp
      | @cons _ _ _ _ P2 =>
        rw [Walk.cons_isPath_iff] at hP; exact (hP.1.2 (Walk.end_mem_support P2)).elim

private lemma zero_ne_two_mul_c (c : ZMod 3) (hc : c ≠ 0) : (0 : ZMod 3) ≠ 2 * c := by
  revert c hc; decide +kernel

private lemma stalledC2_card_ge_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {m : V → ℕ} {v : V} {C : Finset V}
    (hst : StalledC2 G w m v C) : 3 ≤ C.card := by
  rcases hst with ⟨x, hxC, y, hyC, hxy, _, _, _, _, c, hc, _, _,
    P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
  have hsub : ({x, y} : Finset V) ⊆ C := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun e => e ▸ hxC) (fun e => e ▸ hyC)
  by_contra hlt
  have heq : ({x, y} : Finset V) = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; omega)
  have e0 := path_in_pair_eq_edge (w := w) hxy hP₀ (fun z hz => heq.symm ▸ hP₀C z hz)
  have e2 := path_in_pair_eq_edge (w := w) hxy hP₂ (fun z hz => heq.symm ▸ hP₂C z hz)
  have h02 : (0 : ZMod 3) = 2 * c := by rw [← hwP₀, ← hwP₂, e0, e2]
  exact zero_ne_two_mul_c c hc h02

private lemma lift_configC2_tight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hdeg₁ : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hC2₀ : ConfigC2 G w C (fun u => 4 - degIn G C u)) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧
        m x = 1 ∧ m y = 1 ∧ degIn G C x = 2 ∧ degIn G C y = 2 ∧
        ∃ c : ZMod 3, c ≠ 0 ∧ w s(v, x) = c ∧ w s(v, y) = c ∧
          ∃ P₀ P₂ : G.Walk x y, P₀.IsPath ∧ P₂.IsPath ∧
            (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂.support, z ∈ C) ∧
            edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂ = 2 * c := by
  rcases hC2₀ with ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀, hm₀x₀, hm₀y₀, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  have hx₀_le2 : degIn G C x₀ ≤ 2 := by dsimp only at hm₀x₀; omega
  have hy₀_le2 : degIn G C y₀ ≤ 2 := by dsimp only at hm₀y₀; omega
  have hx₀v : x₀ ≠ v := (Finset.mem_erase.mp (hC_sub hx₀C)).1
  have hy₀v : y₀ ≠ v := (Finset.mem_erase.mp (hC_sub hy₀C)).1
  let m_xy : V → ℕ := fun u => if u = v then m v else if u = x₀ ∨ u = y₀ then m u else 0
  have hm_xy_le : ∀ u, m_xy u ≤ m u := fun u => by
    dsimp only [m_xy]
    split_ifs with huv _
    · rw [huv]
    · exact le_rfl
    · exact Nat.zero_le _
  have hm_xy_v : m_xy v = m v := by simp [m_xy]
  have hvmax_xy : ∀ u ∈ U, m_xy u ≤ m_xy v := fun u hu => by
    rw [hm_xy_v]; exact le_trans (hm_xy_le u) (hvmax u hu)
  have hm_xy_x₀ : m_xy x₀ = m x₀ := by simp [m_xy, hx₀v]
  have hm_xy_y₀ : m_xy y₀ = m y₀ := by simp [m_xy, hy₀v]
  have h2x₀ : 2 ≤ (if G.Adj v x₀ then m_xy x₀ + 1 else m_xy x₀) := by
    rw [hm_xy_x₀]; have := hdeg₁ x₀ hx₀C; omega
  have h2y₀ : 2 ≤ (if G.Adj v y₀ then m_xy y₀ + 1 else m_xy y₀) := by
    rw [hm_xy_y₀]; have := hdeg₁ y₀ hy₀C; omega
  have hC2_xy : ConfigC2 G w C (fun u => if G.Adj v u then m_xy u + 1 else m_xy u) :=
    ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀, h2x₀, h2y₀, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  rcases lift_configC2 hno hvU hvmax_xy hC_sub hC2_xy with hC2 | hC3 | hst
  · exact Or.inl (configC2_mono (fun u _ => hm_xy_le u) hC2)
  · exact Or.inr (Or.inl (configC3_mono (fun u _ => hm_xy_le u) hC3))
  · right; right
    rcases hst with ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx_xy, hmy_xy,
      c, hc, hwvx, hwvy, Q₀, Q₂, hQ₀, hQ₂, hQ₀C, hQ₂C, hwQ₀, hwQ₂⟩
    have mem_pair : ∀ {z : V}, z ∈ C → G.Adj v z → m_xy z = 1 → m z = 1 ∧ degIn G C z = 2 := by
      intro z hzC hvz hmz
      have hzv : z ≠ v := (Finset.mem_erase.mp (hC_sub hzC)).1
      dsimp only [m_xy] at hmz
      simp only [hzv, ↓reduceIte] at hmz
      by_cases hz_eq : z = x₀ ∨ z = y₀
      · simp only [hz_eq, ↓reduceIte] at hmz
        have hz_le2 : degIn G C z ≤ 2 := by
          rcases hz_eq with rfl | rfl
          · exact hx₀_le2
          · exact hy₀_le2
        have hz_ge4 := hdeg₁ z hzC
        simp only [hvz, ↓reduceIte] at hz_ge4
        exact ⟨hmz, by omega⟩
      · simp only [hz_eq, ↓reduceIte] at hmz
        omega
    obtain ⟨hmx, hx_deg⟩ := mem_pair hxC hvx hmx_xy
    obtain ⟨hmy, hy_deg⟩ := mem_pair hyC hvy hmy_xy
    exact ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, hx_deg, hy_deg,
      c, hc, hwvx, hwvy, Q₀, Q₂, hQ₀, hQ₂, hQ₀C, hQ₂C, hwQ₀, hwQ₂⟩

theorem fiveState_of_isConnSet :
    ∀ (n : ℕ) {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (w : Sym2 W → ZMod 3) (U : Finset W) (m : W → ℕ),
      U.card = n → IsConnSet G U → NoZeroEdgeCycle G w →
      (∀ u ∈ U, 4 ≤ degIn G U u + m u) →
      FiveState G w U m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _instEq G _ w U m hcard hconn hno hdegU
    obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U m hconn.1
    by_cases hmv4 : 4 ≤ m v
    · exact Or.inl ⟨v, hvU, hmv4⟩
    · have hd_pos : 0 < (U.filter (G.Adj v)).card := by
        have h4 := hdegU v hvU; dsimp only [degIn] at h4; omega
      obtain ⟨u₀, hu₀F⟩ := Finset.card_pos.mp hd_pos
      rw [Finset.mem_filter] at hu₀F
      have hu₀E : u₀ ∈ U.erase v := Finset.mem_erase.mpr ⟨hu₀F.2.ne', hu₀F.1⟩
      obtain ⟨C, hC_sub, hu₀C, hC_conn, _, hC_deg, hsplit⟩ :=
        comp_erase_dichotomy hconn hvU hu₀E hu₀F.2 m
      let m' : W → ℕ := fun u => if G.Adj v u then m u + 1 else m u
      have hdeg₁ : ∀ u ∈ C, 4 ≤ degIn G C u + m' u := fun u hu => by
        have heq : degIn G C u + m' u = degIn G U u + m u := hC_deg u hu
        rw [heq]; exact hdegU u (Finset.mem_of_mem_erase (hC_sub hu))
      have hEr_lt : (U.erase v).card < n := by
        rw [Finset.card_erase_of_mem hvU, hcard]
        have h2 : 2 ≤ U.card := Finset.card_pair hu₀F.2.ne' ▸ Finset.card_le_card (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz.elim (fun e => e ▸ hu₀F.1) (fun e => e ▸ hvU))
        omega
      have hC_lt : C.card < n := lt_of_le_of_lt (Finset.card_le_card hC_sub) hEr_lt
      rcases hsplit with hCE | ⟨u₂, _, hvu₂, C₂, hC₂_sdiff, hdisj, hu₂C₂, hC₂_conn, _, hC₂_deg⟩
      · let m₀ : W → ℕ := fun u => 4 - degIn G C u
        have hm₀_le : ∀ u ∈ C, m₀ u ≤ m' u := fun u hu => by
          have := hdeg₁ u hu; dsimp only [m₀]; omega
        have hdeg₀ : ∀ u ∈ C, 4 ≤ degIn G C u + m₀ u := fun u _ => by dsimp only [m₀]; omega
        rcases ih C.card hC_lt G w C m₀ rfl hC_conn hno hdeg₀ with
          hA₀ | hB₀ | hC2₀ | hC3₀ | ⟨V_core, r, L, p, hcore, hd⟩
        · rcases lift_configA hvU hvmax hC_sub (configA_mono hm₀_le hA₀) with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inl hB)
        · rcases lift_configB hno hvU hvmax hC_sub hC_conn (configB_mono hm₀_le hB₀) with hB | hC2
          · exact Or.inr (Or.inl hB)
          · exact Or.inr (Or.inr (Or.inl hC2))
        · rcases lift_configC2_tight hno hvU hvmax hC_sub hdeg₁ hC2₀ with
            hC2 | hC3 | ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, hx_deg, hy_deg,
              c, hc, hwvx, hwvy, P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
          · exact Or.inr (Or.inr (Or.inl hC2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
          · have hstall : StalledC2 G w m v C :=
              ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, c, hc, hwvx, hwvy,
                P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩
            have hc3 : 3 ≤ C.card := stalledC2_card_ge_three hstall
            by_cases hc_eq3 : C.card = 3
            · rcases stalledC2_card_three hc_eq3 hvU hCE hno hvmax hdeg₁ hstall with
                hB | hC2 | hC3 | ⟨r, hrU, hcoreU⟩
              · exact Or.inr (Or.inl hB)
              · exact Or.inr (Or.inr (Or.inl hC2))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨U, r, 0, fun _ => r, hcoreU, pendantDecomp_zero_of_mem hrU⟩)))
            · have hc4 : 4 ≤ C.card := by omega
              rcases stalledC2_deg_two_card_ge_four
                  (fun G' instG' w' S ms hS_lt hno' hS_conn hdegS =>
                    @ih S.card (lt_of_lt_of_eq hS_lt hcard) W _instEq G' instG' w' S ms rfl
                      hS_conn hno' hdegS)
                  hno hconn hvU hCE hC_conn hc4 hvmax hdegU
                  hxC hyC hxy hvx hvy hmx hmy hx_deg hy_deg hc hwvx hwvy
                  hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂ with
                hA | hB | hC2 | hC3
              · exact Or.inl hA
              · exact Or.inr (Or.inl hB)
              · exact Or.inr (Or.inr (Or.inl hC2))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (lift_configC3 hno hvU hvmax hC_sub (configC3_mono hm₀_le hC3₀)))))
        · exact single_comp_pendant_step hvU hCE ⟨u₀, hu₀C, hu₀F.2⟩ hno hvmax hdeg₁ hcore hd
      · have hC₂_sub : C₂ ⊆ U.erase v :=
          fun z hz => (Finset.mem_sdiff.mp (hC₂_sdiff hz)).1
        have hC₂_lt : C₂.card < n := lt_of_le_of_lt (Finset.card_le_card hC₂_sub) hEr_lt
        have hdeg₂ : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + m' u := fun u hu => by
          have heq : degIn G C₂ u + m' u = degIn G U u + m u := hC₂_deg u hu
          rw [heq]; exact hdegU u (Finset.mem_of_mem_erase (hC₂_sub hu))
        exact cut_split_close hvU hC_sub hC₂_sub hdisj hC_conn hC₂_conn
          ⟨u₀, hu₀C, hu₀F.2⟩ ⟨u₂, hu₂C₂, hvu₂⟩ hno hvmax hdeg₁ hdeg₂
          (ih C.card hC_lt G w C m' rfl hC_conn hno hdeg₁)
          (ih C₂.card hC₂_lt G w C₂ m' rfl hC₂_conn hno hdeg₂)

/-! ## 4. Pure `ZMod 3` Zero-Cycle Theorem and Top-Level Divisibility Theorems -/

end S1Graphs.CycleMod3MinDeg4

namespace S1Graphs

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.CycleMod3MinDeg4

/-- Every connected `G : SimpleGraph (Fin n)` with `4 ≤ G.minDegree` and `w : Sym2 (Fin n) → ZMod 3`
contains a simple cycle of edge-weight sum `0`. -/
theorem exists_zero_edge_cycle_zmod3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : 4 ≤ G.minDegree) (w : Sym2 (Fin n) → ZMod 3) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ (c.edges.map w).sum = 0 := by
  by_contra! hno
  have hne : Nonempty (Fin n) := hconn.nonempty
  have hU_conn : IsConnSet G Finset.univ := by
    refine ⟨Finset.univ_nonempty, fun x _ y _ => ?_⟩
    obtain ⟨W₀⟩ := hconn x y
    exact ⟨W₀.bypass, W₀.bypass_isPath, fun _ _ => Finset.mem_univ _⟩
  have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      4 ≤ degIn G Finset.univ u + (fun _ : Fin n => 0) u := by
    intro u _
    have heq : degIn G Finset.univ u = G.degree u := by
      rw [degIn, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    rw [heq, add_zero]; exact le_trans hmin (G.minDegree_le_degree u)
  exact fiveState_univ_zero_false hmin
    (fiveState_of_isConnSet n G w Finset.univ (fun _ => 0) (Finset.card_fin n) hU_conn hno hdeg)

/-- **Main theorem (`k = 3` case of Diwan's Question 2, `arXiv:2407.01198v1`):**
Every finite simple graph with minimum degree at least `4` and any integer weights on its vertices
and edges contains a simple cycle whose weight is divisible by `3`. -/
theorem exists_cycle_weight_dvd_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 4 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (3 : ℤ) ∣ cycleWeight wv we c := by
  refine exists_cycle_weight_dvd_of_connected_fin (k := 3) (d := 4) (by decide) ?_ G hG wv we
  intro n G₂ _ hconn hmin4 wv₂ we₂
  obtain ⟨v, c, hc, hz⟩ :=
    exists_zero_edge_cycle_zmod3 G₂ hconn hmin4 (absorbedEdgeWeight 3 wv₂ we₂)
  exact ⟨v, c, hc, (three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero wv₂ we₂ hc).mpr hz⟩

/-- **Unified `2 ≤ k ≤ 3` theorem:**
For `2 ≤ k ≤ 3`, every finite simple graph with minimum degree at least `k + 1` and any integer
weights on its vertices and edges contains a simple cycle whose weight is divisible by `k`. -/
theorem exists_cycle_weight_dvd_le_three (k : ℕ) (hk₂ : 2 ≤ k) (hk₃ : k ≤ 3)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : k + 1 ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl
  · exact exists_cycle_weight_dvd_two G hG wv we
  · exact exists_cycle_weight_dvd_three G hG wv we

end S1Graphs
