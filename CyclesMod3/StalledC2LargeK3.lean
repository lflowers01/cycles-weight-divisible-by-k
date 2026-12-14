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
public import CyclesMod3.PendantTailK3
public import CyclesMod3.CoreClosureK3

/-!
# Closure of `StalledC2` on Connected Subsets with `4 ≤ C.card` (`k = 3`)

Proves `stalledC2_deg_two_card_ge_four`: using the smaller-instance 5-state induction hypothesis
(`S.card < U.card`), `NoZeroEdgeCycle G w`, connectivity (`IsConnSet G U` and `IsConnSet G C`),
the maximum-deficit hypothesis (`∀ u ∈ U, m u ≤ m v` with `v ∈ U`), and the degree-deficit
hypothesis (`∀ u ∈ U, 4 ≤ degIn G U u + m u`), whenever `C = U.erase v` (`4 ≤ C.card`) enters the
rigid `StalledC2` state at `(x, y)` with `degIn G C x = 2` and `degIn G C y = 2`, `(U, m)`
satisfies `ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m`.
-/

@[expose] public section

namespace S1Graphs.StalledC2LargeK3

open SimpleGraph
open S1Graphs.ConnectedDeficitK3
open S1Graphs.PendantTailK3
open S1Graphs.CoreClosureK3

/-! ## 1. Deficit Monotonicity, Tightened Deficit, and Cut Confinement -/

private lemma configA_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigA U m₀ → ConfigA U m := by
  rintro ⟨x, hxU, hx4⟩
  exact ⟨x, hxU, le_trans hx4 (hle x hxU)⟩

private lemma configB_mono {V : Type*} {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigB U m₀ → ConfigB U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx3, hy3⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx3 (hle x hxU), le_trans hy3 (hle y hyU)⟩

private lemma configC2_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigC2 G w U m₀ → ConfigC2 G w U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx2, hy2, hpaths⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx2 (hle x hxU), le_trans hy2 (hle y hyU), hpaths⟩

private lemma configC3_mono {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ m : V → ℕ}
    (hle : ∀ u ∈ U, m₀ u ≤ m u) : ConfigC3 G w U m₀ → ConfigC3 G w U m := by
  rintro ⟨x, hxU, y, hyU, hxy, hx1, hy1, hpaths⟩
  exact ⟨x, hxU, y, hyU, hxy, le_trans hx1 (hle x hxU), le_trans hy1 (hle y hyU), hpaths⟩

private lemma degIn_eq_erase_add_ite {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {v u : V} (hv : v ∈ U) (hu : u ∈ U.erase v) :
    degIn G U u = degIn G (U.erase v) u + if G.Adj v u then 1 else 0 := by
  have h := degIn_erase_add_ite G hv hu (fun _ => 0)
  simp only [zero_add, add_zero] at h
  exact h.symm

private lemma degIn_v_ge_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U C : Finset V} {v x y : V}
    (hCE : C = U.erase v) (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) : 2 ≤ degIn G U v := by
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hsub : ({x, y} : Finset V) ⊆ U.filter (G.Adj v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hxU, hvx⟩
    · exact Finset.mem_filter.mpr ⟨hyU, hvy⟩
  have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
  unfold degIn
  exact hcard ▸ Finset.card_le_card hsub

private lemma degIn_ge_two_of_not_configAB {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u)
    (hvd2 : 2 ≤ degIn G U v) (hnB : ¬ ConfigB U m) :
    ∀ u ∈ U, 2 ≤ degIn G U u := by
  intro u huU
  by_cases huv : u = v
  · exact huv ▸ hvd2
  · by_contra! hlt
    have hmu3 : 3 ≤ m u := by
      have h4 := hdegU u huU
      omega
    exact hnB ⟨v, hvU, u, huU, Ne.symm huv, le_trans hmu3 (hvmax u huU), hmu3⟩

private def tightDeficit {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (v u : V) : ℕ :=
  if u = v then U.sup (fun z => 4 - degIn G U z) else 4 - degIn G U u

private lemma tightDeficit_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {m : V → ℕ} {v : V}
    (hvmax : ∀ u ∈ U, m u ≤ m v) (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u) :
    ∀ u ∈ U, tightDeficit G U v u ≤ m u := by
  intro u huU
  unfold tightDeficit
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    refine Finset.sup_le (fun z hzU => ?_)
    have h4 := hdegU z hzU
    have hzm := hvmax z hzU
    omega
  · simp only [huv, ↓reduceIte]
    have h4 := hdegU u huU
    omega

private lemma tightDeficit_le_vmax {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {v : V} :
    ∀ u ∈ U, tightDeficit G U v u ≤ tightDeficit G U v v := by
  intro u huU
  unfold tightDeficit
  simp only [↓reduceIte]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    exact Finset.le_sup (f := fun z => 4 - degIn G U z) huU

private lemma tightDeficit_deg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} {v : V} (hvU : v ∈ U) :
    ∀ u ∈ U, 4 ≤ degIn G U u + tightDeficit G U v u := by
  intro u _huU
  unfold tightDeficit
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hle : 4 - degIn G U u ≤ U.sup (fun z => 4 - degIn G U z) :=
      Finset.le_sup (f := fun z => 4 - degIn G U z) hvU
    omega
  · simp only [huv, ↓reduceIte]
    omega

private lemma walk_outside_hits_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w₀ u₀ z b : V} (Q : G.Walk z b)
    (hz : z ∈ (U.erase w₀) \ compOf G (U.erase w₀) u₀)
    (hb : b ∈ insert w₀ (compOf G (U.erase w₀) u₀))
    (hQU : ∀ u ∈ Q.support, u ∈ U) : w₀ ∈ Q.support := by
  induction Q with
  | nil =>
    rcases Finset.mem_sdiff.mp hz with ⟨hzE, hzNot⟩
    rcases Finset.mem_insert.mp hb with rfl | hbC
    · exact ((Finset.mem_erase.mp hzE).1 rfl).elim
    · exact (hzNot hbC).elim
  | @cons z z' b hadj Q' ih =>
    simp only [Walk.support_cons, List.mem_cons]
    by_cases hz'w : z' = w₀
    · exact Or.inr (hz'w ▸ Q'.start_mem_support)
    · have hz'U : z' ∈ U := hQU z' (by simp)
      have hz'E : z' ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨hz'w, hz'U⟩
      have hz'Not : z' ∉ compOf G (U.erase w₀) u₀ := fun hz'C =>
        not_adj_of_mem_compOf_of_mem_sdiff z' hz'C z hz hadj.symm
      exact Or.inr (ih (Finset.mem_sdiff.mpr ⟨hz'E, hz'Not⟩) hb
        (fun u hu => hQU u (by simp [hu])))

private lemma isPath_mem_insert_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w₀ u₀ a b : V} {P : G.Walk a b}
    (hP : P.IsPath) (hPU : ∀ u ∈ P.support, u ∈ U)
    (ha : a ∈ insert w₀ (compOf G (U.erase w₀) u₀))
    (hb : b ∈ insert w₀ (compOf G (U.erase w₀) u₀)) :
    ∀ z ∈ P.support, z ∈ insert w₀ (compOf G (U.erase w₀) u₀) := by
  induction P with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a a' b hadj P' ih =>
    obtain ⟨hP', ha_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hP'U : ∀ u ∈ P'.support, u ∈ U := fun u hu => hPU u (by simp [hu])
    by_cases ha' : a' ∈ insert w₀ (compOf G (U.erase w₀) u₀)
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih hP' hP'U ha' hb z hz
    · have ha'w : a' ≠ w₀ := fun h => ha' (Finset.mem_insert.mpr (Or.inl h))
      have ha'Not : a' ∉ compOf G (U.erase w₀) u₀ := fun h =>
        ha' (Finset.mem_insert_of_mem h)
      have ha'S : a' ∈ (U.erase w₀) \ compOf G (U.erase w₀) u₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha'w, hPU a' (by simp)⟩, ha'Not⟩
      rcases Finset.mem_insert.mp ha with rfl | haC
      · exact (ha_not (walk_outside_hits_cut P' ha'S hb hP'U)).elim
      · exact (not_adj_of_mem_compOf_of_mem_sdiff a haC a' ha'S hadj).elim

/-! ## 2. Cut-Vertex Side-1 Path-Weight Extraction (`cut_side1_hasTwoPathWeights`) -/

private lemma isPath_append_of_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b d : V} {P : G.Walk a b} {Q : G.Walk b d}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  induction P with
  | nil => simpa using hQ
  | @cons x y b hadj P' ih =>
    obtain ⟨hP', hxP'⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    have hxb : x ≠ b := fun h => hxP' (h ▸ P'.end_mem_support)
    have hPQ' : (P'.append Q).IsPath :=
      ih hP' hQ (fun z hzP' hzQ => hinter z (by simp [hzP']) hzQ)
    have hxPQ' : x ∉ (P'.append Q).support := by
      rw [Walk.mem_support_append_iff]
      rintro (hx_in_P' | hx_in_Q)
      · exact hxP' hx_in_P'
      · exact hxb (hinter x (by simp) hx_in_Q)
    simpa [Walk.cons_append] using (Walk.cons_isPath_iff hadj (P'.append Q)).mpr ⟨hPQ', hxPQ'⟩

private lemma exists_first_hit_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {p : V → Prop} [DecidablePred p] {a b : V}
    (W : G.Walk a b) (hW : W.IsPath) (hWS : ∀ z ∈ W.support, z ∈ S) (hb : p b) :
    ∃ (h : V) (L : G.Walk a h), p h ∧ L.IsPath ∧ (∀ z ∈ L.support, z ∈ S) ∧
      (∀ z ∈ L.support, z ∈ W.support) ∧ ∀ z ∈ L.support, p z → z = h := by
  induction W with
  | @nil a =>
    refine ⟨a, Walk.nil, hb, Walk.IsPath.nil, hWS, fun _ hz => hz, fun z hz _ => ?_⟩
    simpa using hz
  | @cons a a' b hadj W' ih =>
    by_cases ha : p a
    · refine ⟨a, Walk.nil, ha, Walk.IsPath.nil, ?_, ?_, fun z hz _ => by simpa using hz⟩
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hWS z (by simp [hz])
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        simp [hz]
    · obtain ⟨hW', ha_not⟩ := (Walk.cons_isPath_iff hadj W').mp hW
      obtain ⟨h, L', hh, hL', hL'S, hL'W, hfirst⟩ :=
        ih hW' (fun z hz => hWS z (by simp [hz])) hb
      have ha_notL : a ∉ L'.support := fun hm => ha_not (hL'W a hm)
      refine ⟨h, Walk.cons hadj L', hh, (Walk.cons_isPath_iff hadj L').mpr ⟨hL', ha_notL⟩,
        ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hWS z (by simp)
        · exact hL'S z hz
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hL'W z)
      · intro z hz hpz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (ha hpz).elim
        · exact hfirst z hz hpz

private lemma split_path_at_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y h : V} (P : G.Walk x y) (hP : P.IsPath) (hh : h ∈ P.support) :
    ∃ (A : G.Walk x h) (B : G.Walk h y),
      A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → z = h) ∧
      edgePathWeight w A + edgePathWeight w B = edgePathWeight w P := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hh
    subst hh
    exact ⟨Walk.nil, Walk.nil, Walk.IsPath.nil, Walk.IsPath.nil,
      fun _ hz => hz, fun _ hz => hz, fun z hz _ => by simpa using hz, by simp⟩
  | @cons x x' y hadj P' ih =>
    obtain ⟨hP', hx_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    by_cases hhx : h = x
    · subst hhx
      refine ⟨Walk.nil, Walk.cons hadj P', Walk.IsPath.nil, hP,
        fun z hz => ?_, fun _ hz => hz, fun z hz _ => by simpa using hz, by simp⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      simp [hz]
    · simp only [Walk.support_cons, List.mem_cons] at hh
      have hh' : h ∈ P'.support := hh.resolve_left hhx
      obtain ⟨A', B, hA', hB, hA'P, hBP, hinter, hwAB⟩ := ih hP' hh'
      have hx_notA : x ∉ A'.support := fun hm => hx_not (hA'P x hm)
      refine ⟨Walk.cons hadj A', B, (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hx_notA⟩, hB,
        ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'P z)
      · intro z hz
        simp [hBP z hz]
      · intro z hzA hzB
        simp only [Walk.support_cons, List.mem_cons] at hzA
        rcases hzA with rfl | hzA'
        · exact (hx_not (hBP z hzB)).elim
        · exact hinter z hzA' hzB
      · rw [edgePathWeight_cons, add_assoc, hwAB, edgePathWeight_cons]

private lemma zmod3_two_c_add_c (c : ZMod 3) : 2 * c + c = 0 := by
  revert c
  decide +kernel

private lemma zmod3_cut_p0 (wL wA wB c : ZMod 3) (hc : c ≠ 0) (hAB : wA + wB = 0) :
    wL + wA ≠ wL + (wB + (c + c)) ∨ wL + wB ≠ wL + (wA + (c + c)) := by
  revert wL wA wB c
  decide +kernel

private lemma zmod3_cut_p2 (wL wA wB c : ZMod 3) (hc : c ≠ 0) (hAB : wA + wB = 2 * c) :
    wL + wA ≠ wL + (wB + (c + c)) ∨ wL + wB ≠ wL + (wA + (c + c)) := by
  revert wL wA wB c
  decide +kernel

private lemma internal_hit_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {S : Finset V}
    {v x y w₀ h : V} {c : ZMod 3}
    (hvS : v ∈ S) (hxS : x ∈ S) (hyS : y ∈ S)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hhx : h ≠ x) (hhy : h ≠ y)
    {L : G.Walk w₀ h} (hL : L.IsPath) (hLS : ∀ z ∈ L.support, z ∈ S)
    (hv_notL : v ∉ L.support)
    {P : G.Walk x y} (hP : P.IsPath) (hPS : ∀ z ∈ P.support, z ∈ S)
    (hv_notP : v ∉ P.support) (hhP : h ∈ P.support)
    (hfirstP : ∀ z ∈ L.support, z ∈ P.support → z = h)
    (halg : ∀ wA wB : ZMod 3, wA + wB = edgePathWeight w P →
      edgePathWeight w L + wA ≠ edgePathWeight w L + (wB + (c + c)) ∨
      edgePathWeight w L + wB ≠ edgePathWeight w L + (wA + (c + c))) :
    HasTwoPathWeights G w S w₀ x ∨ HasTwoPathWeights G w S w₀ y := by
  obtain ⟨A, B, hA, hB, hAP, hBP, hinterAB, hwAB⟩ := split_path_at_mem (w := w) P hP hhP
  have hx_notB : x ∉ B.support := fun hm => hhx (hinterAB x A.start_mem_support hm).symm
  have hy_notA : y ∉ A.support := fun hm => hhy (hinterAB y hm B.end_mem_support).symm
  let Vyx : G.Walk y x := Walk.cons hvy.symm (Walk.cons hvx Walk.nil)
  let Vxy : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
  have hVyx : Vyx.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hvx.isPath_toWalk, ?_⟩
    simp [hyv, hxy.symm]
  have hVxy : Vxy.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hvy.isPath_toWalk, ?_⟩
    simp [hxv, hxy]
  have hBV : (B.append Vyx).IsPath := by
    refine isPath_append_of_inter hB hVyx (fun z hzB hzV => ?_)
    simp only [Vyx, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzV
    rcases hzV with hzy | hzv | hzx
    · exact hzy
    · exact (hv_notP (hBP v (hzv ▸ hzB))).elim
    · exact (hx_notB (hzx ▸ hzB)).elim
  have hAV : (A.reverse.append Vxy).IsPath := by
    refine isPath_append_of_inter hA.reverse hVxy (fun z hzA hzV => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hzA
    simp only [Vxy, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzV
    rcases hzV with hzx | hzv | hzy
    · exact hzx
    · exact (hv_notP (hAP v (hzv ▸ hzA))).elim
    · exact (hy_notA (hzy ▸ hzA)).elim
  let Q₁ : G.Walk w₀ x := L.append A.reverse
  let Q₂ : G.Walk w₀ x := L.append (B.append Vyx)
  let R₁ : G.Walk w₀ y := L.append B
  let R₂ : G.Walk w₀ y := L.append (A.reverse.append Vxy)
  have hQ₁ : Q₁.IsPath := isPath_append_of_inter hL hA.reverse (fun z hzL hzA => by
    rw [Walk.support_reverse, List.mem_reverse] at hzA
    exact hfirstP z hzL (hAP z hzA))
  have hQ₂ : Q₂.IsPath := isPath_append_of_inter hL hBV (fun z hzL hzBV => by
    rw [Walk.mem_support_append_iff] at hzBV
    rcases hzBV with hzB | hzV
    · exact hfirstP z hzL (hBP z hzB)
    · simp only [Vyx, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzV
      rcases hzV with hzy | hzv | hzx
      · exact hzy.trans (hfirstP y (hzy ▸ hzL) P.end_mem_support)
      · exact (hv_notL (hzv ▸ hzL)).elim
      · exact (hhx (hfirstP x (hzx ▸ hzL) P.start_mem_support).symm).elim)
  have hR₁ : R₁.IsPath := isPath_append_of_inter hL hB
    (fun z hzL hzB => hfirstP z hzL (hBP z hzB))
  have hR₂ : R₂.IsPath := isPath_append_of_inter hL hAV (fun z hzL hzAV => by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzAV
    rcases hzAV with hzA | hzV
    · exact hfirstP z hzL (hAP z hzA)
    · simp only [Vxy, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzV
      rcases hzV with hzx | hzv | hzy
      · exact hzx.trans (hfirstP x (hzx ▸ hzL) P.start_mem_support)
      · exact (hv_notL (hzv ▸ hzL)).elim
      · exact (hhy (hfirstP y (hzy ▸ hzL) P.end_mem_support).symm).elim)
  have hQ₁S : ∀ z ∈ Q₁.support, z ∈ S := by
    intro z hz
    simp only [Q₁, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (hLS z) (fun h => hPS z (hAP z h))
  have hQ₂S : ∀ z ∈ Q₂.support, z ∈ S := by
    intro z hz
    simp only [Q₂, Vyx, Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzL | hzB | rfl | rfl | rfl
    · exact hLS z hzL
    · exact hPS z (hBP z hzB)
    · exact hyS
    · exact hvS
    · exact hxS
  have hR₁S : ∀ z ∈ R₁.support, z ∈ S := by
    intro z hz
    simp only [R₁, Walk.mem_support_append_iff] at hz
    exact hz.elim (hLS z) (fun h => hPS z (hBP z h))
  have hR₂S : ∀ z ∈ R₂.support, z ∈ S := by
    intro z hz
    simp only [R₂, Vxy, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with hzL | hzA | rfl | rfl | rfl
    · exact hLS z hzL
    · exact hPS z (hAP z hzA)
    · exact hxS
    · exact hvS
    · exact hyS
  have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
  have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
  rcases halg (edgePathWeight w A) (edgePathWeight w B) hwAB with hneQ | hneR
  · refine Or.inl ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, ?_⟩
    simpa [Q₁, Q₂, Vyx, hsy, hwvx, hwvy] using hneQ
  · refine Or.inr ⟨R₁, R₂, hR₁, hR₂, hR₁S, hR₂S, ?_⟩
    simpa [R₁, R₂, Vxy, hsx, hwvx, hwvy] using hneR

private lemma cut_side1_hasTwoPathWeights {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ}
    {v x y w₀ : V} {c : ZMod 3}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (hw₀C : w₀ ∈ C) (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ∃ t₁ ∈ compOf G (U.erase w₀) v,
      1 ≤ m₀ t₁ ∧ HasTwoPathWeights G w (insert w₀ (compOf G (U.erase w₀) v)) w₀ t₁ := by
  let C₁ := compOf G (U.erase w₀) v
  let S₁ := insert w₀ C₁
  have hv_notC : v ∉ C := fun h => (Finset.mem_erase.mp (hCE ▸ h)).1 rfl
  have hvw₀ : v ≠ w₀ := ((Finset.mem_erase.mp (hCE ▸ hw₀C)).1).symm
  have hvC₁ : v ∈ C₁ := self_mem_compOf (Finset.mem_erase.mpr ⟨hvw₀, hvU⟩)
  have hvS₁ : v ∈ S₁ := Finset.mem_insert_of_mem hvC₁
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hxv : x ≠ v := (Finset.mem_erase.mp (hCE ▸ hxC)).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (hCE ▸ hyC)).1
  have hxS₁ : x ∈ S₁ := by
    by_cases hxw : x = w₀
    · exact Finset.mem_insert.mpr (Or.inl hxw)
    · exact Finset.mem_insert_of_mem (adj_mem_compOf hvC₁ (Finset.mem_erase.mpr ⟨hxw, hxU⟩) hvx)
  have hyS₁ : y ∈ S₁ := by
    by_cases hyw : y = w₀
    · exact Finset.mem_insert.mpr (Or.inl hyw)
    · exact Finset.mem_insert_of_mem (adj_mem_compOf hvC₁ (Finset.mem_erase.mpr ⟨hyw, hyU⟩) hvy)
  have hP₀S₁ : ∀ z ∈ P₀.support, z ∈ S₁ := isPath_mem_insert_compOf hP₀
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hP₀C z hz)) hxS₁ hyS₁
  have hP₂S₁ : ∀ z ∈ P₂.support, z ∈ S₁ := isPath_mem_insert_compOf hP₂
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hP₂C z hz)) hxS₁ hyS₁
  obtain ⟨W₀, hW₀, hW₀C⟩ := hC_conn.2 w₀ hw₀C x hxC
  obtain ⟨h, L, hh, hL, hLC, _, hfirst⟩ :=
    exists_first_hit_path (p := fun z => z ∈ P₀.support ∨ z ∈ P₂.support) W₀ hW₀ hW₀C
      (Or.inl P₀.start_mem_support)
  have hhS₁ : h ∈ S₁ := hh.elim (hP₀S₁ h) (hP₂S₁ h)
  have hLS₁ : ∀ z ∈ L.support, z ∈ S₁ := isPath_mem_insert_compOf hL
    (fun z hz => Finset.mem_of_mem_erase (hCE ▸ hLC z hz)) (Finset.mem_insert_self w₀ C₁) hhS₁
  have hv_notL : v ∉ L.support := fun hm => hv_notC (hLC v hm)
  have hv_notP₀ : v ∉ P₀.support := fun hm => hv_notC (hP₀C v hm)
  have hv_notP₂ : v ∉ P₂.support := fun hm => hv_notC (hP₂C v hm)
  have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
  have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
  by_cases hhx : h = x
  · subst hhx
    refine ⟨v, hvC₁, hmv, L.concat hvx.symm, L.append (P₂.concat hvy.symm),
      hL.concat hv_notL hvx.symm, ?_, ?_, ?_, ?_⟩
    · refine isPath_append_of_inter hL (hP₂.concat hv_notP₂ hvy.symm) (fun z hzL hzP => ?_)
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hzP
      rcases hzP with hzP | rfl
      · exact hfirst z hzL (Or.inr hzP)
      · exact (hv_notL hzL).elim
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzL | rfl
      · exact hLS₁ z hzL
      · exact hvS₁
    · intro z hz
      simp only [Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hzL | hzP | rfl
      · exact hLS₁ z hzL
      · exact hP₂S₁ z hzP
      · exact hvS₁
    · simp only [edgePathWeight_concat, edgePathWeight_append, hsx, hsy, hwvx, hwvy, hwP₂,
        zmod3_two_c_add_c, add_zero]
      intro heq
      exact hc_ne (add_left_cancel (heq.trans (add_zero _).symm))
  by_cases hhy : h = y
  · subst hhy
    refine ⟨v, hvC₁, hmv, L.concat hvy.symm, L.append (P₂.reverse.concat hvx.symm),
      hL.concat hv_notL hvy.symm, ?_, ?_, ?_, ?_⟩
    · have hv_notRev : v ∉ P₂.reverse.support := by simpa [Walk.support_reverse] using hv_notP₂
      refine isPath_append_of_inter hL (hP₂.reverse.concat hv_notRev hvx.symm) (fun z hzL hzP => ?_)
      simp only [Walk.support_concat, Walk.support_reverse, List.mem_append,
        List.mem_reverse, List.mem_singleton] at hzP
      rcases hzP with hzP | rfl
      · exact hfirst z hzL (Or.inr hzP)
      · exact (hv_notL hzL).elim
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hzL | rfl
      · exact hLS₁ z hzL
      · exact hvS₁
    · intro z hz
      simp only [Walk.mem_support_append_iff, Walk.support_concat, Walk.support_reverse,
        List.mem_append, List.mem_reverse, List.mem_singleton] at hz
      rcases hz with hzL | hzP | rfl
      · exact hLS₁ z hzL
      · exact hP₂S₁ z hzP
      · exact hvS₁
    · simp only [edgePathWeight_concat, edgePathWeight_append, edgePathWeight_reverse,
        hsx, hsy, hwvx, hwvy, hwP₂, zmod3_two_c_add_c, add_zero]
      intro heq
      exact hc_ne (add_left_cancel (heq.trans (add_zero _).symm))
  have hxw₀ : x ≠ w₀ := fun hxw => hhx ((hfirst w₀ L.start_mem_support
    (Or.inl (hxw ▸ P₀.start_mem_support))).symm.trans hxw.symm)
  have hyw₀ : y ≠ w₀ := fun hyw => hhy ((hfirst w₀ L.start_mem_support
    (Or.inl (hyw ▸ P₀.end_mem_support))).symm.trans hyw.symm)
  have hxC₁ : x ∈ C₁ := (Finset.mem_insert.mp hxS₁).resolve_left hxw₀
  have hyC₁ : y ∈ C₁ := (Finset.mem_insert.mp hyS₁).resolve_left hyw₀
  rcases hh with hhP₀ | hhP₂
  · rcases internal_hit_two_paths hvS₁ hxS₁ hyS₁ hxy hxv hyv hvx hvy hwvx hwvy hhx hhy
        hL hLS₁ hv_notL hP₀ hP₀S₁ hv_notP₀ hhP₀ (fun z hzL hzP => hfirst z hzL (Or.inl hzP))
        (fun wA wB hAB => zmod3_cut_p0 _ wA wB c hc_ne (hwP₀ ▸ hAB)) with h2x | h2y
    · exact ⟨x, hxC₁, hmx, h2x⟩
    · exact ⟨y, hyC₁, hmy, h2y⟩
  · rcases internal_hit_two_paths hvS₁ hxS₁ hyS₁ hxy hxv hyv hvx hvy hwvx hwvy hhx hhy
        hL hLS₁ hv_notL hP₂ hP₂S₁ hv_notP₂ hhP₂ (fun z hzL hzP => hfirst z hzL (Or.inr hzP))
        (fun wA wB hAB => zmod3_cut_p2 _ wA wB c hc_ne (hwP₂ ▸ hAB)) with h2x | h2y
    · exact ⟨x, hxC₁, hmx, h2x⟩
    · exact ⟨y, hyC₁, hmy, h2y⟩

/-! ## 3. Cut-Vertex Side-2 Lifts Across Arbitrary `w₀` -/

private lemma zmod3_triad_sum_zero (wP ea eb : ZMod 3)
    (h1 : wP = ea + eb) (h2 : ea = eb + wP) (h3 : eb = ea + wP) :
    wP + ea + eb = 0 := by
  revert wP ea eb
  decide +kernel

private lemma cut_side2_lift_ABC2C3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ : Finset V} {m₀ : V → ℕ} {v w₀ t₁ : V}
    (hno : NoZeroEdgeCycle G w)
    (hvU : v ∈ U) (hw₀U : w₀ ∈ U) (hvC₁ : v ∈ C₁)
    (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀) (hdisj : Disjoint C₁ C₂)
    (hC₂_conn : IsConnSet G C₂)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (h : ConfigA C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigB C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigC2 G w C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) ∨
      ConfigC3 G w C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u)) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have bridge : ∀ {u : V}, u ∈ C₂ → 1 ≤ m₀ u →
      HasTwoPathWeights G w (insert w₀ C₂) w₀ u → ConfigC3 G w U m₀ :=
    fun hu hmu h2 => cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hu hmt₁ hmu htwo₁ h2
  rcases h with hA | hB | hC2 | hC3
  · rcases hA with ⟨a, haC₂, ha4⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hav : a ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ haC₂)
    by_cases hwa : G.Adj w₀ a
    · simp only [hwa, ↓reduceIte] at ha4
      exact Or.inr (Or.inl ⟨v, hvU, a, haU, hav.symm,
        le_trans (by omega) (hvmax a haU), by omega⟩)
    · simp only [hwa, ↓reduceIte] at ha4
      exact Or.inl ⟨a, haU, ha4⟩
  · rcases hB with ⟨a, haC₂, b, hbC₂, hab, hma, hmb⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    have hav : a ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ haC₂)
    have hbv : b ≠ v := fun heq => Finset.disjoint_left.mp hdisj hvC₁ (heq ▸ hbC₂)
    by_cases hwa : G.Adj w₀ a
    · by_cases hwb : G.Adj w₀ b
      · simp only [hwa, hwb, ↓reduceIte] at hma hmb
        obtain ⟨P, hP, hPC₂⟩ := hC₂_conn.2 a haC₂ b hbC₂
        have hw₀_notP : w₀ ∉ P.support := fun hm =>
          (Finset.mem_erase.mp (hC₂ (hPC₂ w₀ hm))).1 rfl
        have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz =>
          Finset.mem_of_mem_erase (hC₂ (hPC₂ z hz))
        have haw₀ : a ≠ w₀ := (Finset.mem_erase.mp (hC₂ haC₂)).1
        have hbw₀ : b ≠ w₀ := (Finset.mem_erase.mp (hC₂ hbC₂)).1
        have hsa : s(a, w₀) = s(w₀, a) := Sym2.eq_swap
        have hsb : s(b, w₀) = s(w₀, b) := Sym2.eq_swap
        let P' : G.Walk a b := Walk.cons hwa.symm (Walk.cons hwb Walk.nil)
        have hP' : P'.IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hwb.isPath_toWalk, ?_⟩
          simp [haw₀, hab]
        have hP'U : ∀ z ∈ P'.support, z ∈ U := by
          intro z hz
          simp only [P', Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact haU
          · exact hw₀U
          · exact hbU
        by_cases hne1 : edgePathWeight w P ≠ edgePathWeight w P'
        · exact Or.inr (Or.inr (Or.inl ⟨a, haU, b, hbU, hab, by omega, by omega,
            P, P', hP, hP', hPU, hP'U, hne1⟩))
        let Qa₁ : G.Walk w₀ a := Walk.cons hwa Walk.nil
        let Qa₂ : G.Walk w₀ a := Walk.cons hwb P.reverse
        have hw₀_notRev : w₀ ∉ P.reverse.support := by simpa [Walk.support_reverse] using hw₀_notP
        by_cases hne2 : edgePathWeight w Qa₁ ≠ edgePathWeight w Qa₂
        · refine Or.inr (Or.inr (Or.inr (bridge haC₂ (by omega) ⟨Qa₁, Qa₂,
            hwa.isPath_toWalk, (Walk.cons_isPath_iff hwb P.reverse).mpr ⟨hP.reverse, hw₀_notRev⟩,
            ?_, ?_, hne2⟩)))
          · intro z hz
            simp only [Qa₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              h ▸ Finset.mem_insert_of_mem haC₂)
          · intro z hz
            simp only [Qa₂, Walk.support_cons, Walk.support_reverse, List.mem_cons,
              List.mem_reverse] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              Finset.mem_insert_of_mem (hPC₂ z h))
        let Qb₁ : G.Walk w₀ b := Walk.cons hwb Walk.nil
        let Qb₂ : G.Walk w₀ b := Walk.cons hwa P
        by_cases hne3 : edgePathWeight w Qb₁ ≠ edgePathWeight w Qb₂
        · refine Or.inr (Or.inr (Or.inr (bridge hbC₂ (by omega) ⟨Qb₁, Qb₂,
            hwb.isPath_toWalk, (Walk.cons_isPath_iff hwa P).mpr ⟨hP, hw₀_notP⟩,
            ?_, ?_, hne3⟩)))
          · intro z hz
            simp only [Qb₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              h ▸ Finset.mem_insert_of_mem hbC₂)
          · intro z hz
            simp only [Qb₂, Walk.support_cons, List.mem_cons] at hz
            exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
              Finset.mem_insert_of_mem (hPC₂ z h))
        rw [not_ne_iff] at hne1 hne2 hne3
        simp only [P', Qa₁, Qa₂, Qb₁, Qb₂, edgePathWeight_cons, edgePathWeight_nil,
          edgePathWeight_reverse, add_zero, hsa] at hne1 hne2 hne3
        let cyc : G.Walk w₀ w₀ := Walk.cons hwa (P.concat hwb.symm)
        have hcyc : cyc.IsCycle := cons_concat_isCycle hP hab hw₀_notP hwa hwb.symm
        have hsum : (cyc.edges.map w).sum = 0 := by
          rw [sum_edges_cons_concat, hsb]
          exact zmod3_triad_sum_zero _ _ _ hne1 hne2 hne3
        exact (hno w₀ cyc hcyc hsum).elim
      · simp only [hwb, ↓reduceIte] at hmb
        exact Or.inr (Or.inl ⟨v, hvU, b, hbU, hbv.symm, le_trans hmb (hvmax b hbU), hmb⟩)
    · simp only [hwa, ↓reduceIte] at hma
      exact Or.inr (Or.inl ⟨v, hvU, a, haU, hav.symm, le_trans hma (hvmax a haU), hma⟩)
  · rcases hC2 with ⟨a, haC₂, b, hbC₂, hab, hma, hmb, P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    have hw₀_not1 : w₀ ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₁C w₀ hm))).1 rfl
    have hw₀_not2 : w₀ ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₂C w₀ hm))).1 rfl
    by_cases hwa : G.Adj w₀ a
    · have hmb1 : 1 ≤ m₀ b := by by_cases hwb : G.Adj w₀ b <;> simp [hwb] at hmb <;> omega
      refine Or.inr (Or.inr (Or.inr (bridge hbC₂ hmb1 ⟨Walk.cons hwa P₁, Walk.cons hwa P₂,
        (Walk.cons_isPath_iff hwa P₁).mpr ⟨hP₁, hw₀_not1⟩,
        (Walk.cons_isPath_iff hwa P₂).mpr ⟨hP₂, hw₀_not2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons]
        exact fun h => hneP (add_left_cancel h)
    · by_cases hwb : G.Adj w₀ b
      · simp only [hwa, ↓reduceIte] at hma
        have hr1 : w₀ ∉ P₁.reverse.support := by simpa [Walk.support_reverse] using hw₀_not1
        have hr2 : w₀ ∉ P₂.reverse.support := by simpa [Walk.support_reverse] using hw₀_not2
        refine Or.inr (Or.inr (Or.inr (bridge haC₂ (by omega)
          ⟨Walk.cons hwb P₁.reverse, Walk.cons hwb P₂.reverse,
            (Walk.cons_isPath_iff hwb P₁.reverse).mpr ⟨hP₁.reverse, hr1⟩,
            (Walk.cons_isPath_iff hwb P₂.reverse).mpr ⟨hP₂.reverse, hr2⟩, ?_, ?_, ?_⟩)))
        · intro z hz
          simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
          exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
            Finset.mem_insert_of_mem (hP₁C z h))
        · intro z hz
          simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
          exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
            Finset.mem_insert_of_mem (hP₂C z h))
        · simp only [edgePathWeight_cons, edgePathWeight_reverse]
          exact fun h => hneP (add_left_cancel h)
      · simp only [hwa, hwb, ↓reduceIte] at hma hmb
        exact Or.inr (Or.inr (Or.inl ⟨a, haU, b, hbU, hab, hma, hmb, P₁, P₂, hP₁, hP₂,
          fun z hz => Finset.mem_of_mem_erase (hC₂ (hP₁C z hz)),
          fun z hz => Finset.mem_of_mem_erase (hC₂ (hP₂C z hz)), hneP⟩))
  · rcases hC3 with ⟨a, haC₂, b, hbC₂, hab, hma, hmb, hpaths⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase (hC₂ haC₂)
    have hbU : b ∈ U := Finset.mem_of_mem_erase (hC₂ hbC₂)
    by_cases hwa : G.Adj w₀ a <;> by_cases hwb : G.Adj w₀ b
    · obtain ⟨P, hP, hPC, hwP⟩ := hpaths (-(w s(w₀, a) + w s(b, w₀)))
      have hw₀_notP : w₀ ∉ P.support := fun hm => (Finset.mem_erase.mp (hC₂ (hPC w₀ hm))).1 rfl
      let cyc : G.Walk w₀ w₀ := Walk.cons hwa (P.concat hwb.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP hab hw₀_notP hwa hwb.symm
      have hsum : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
      exact (hno w₀ cyc hcyc hsum).elim
    · simp only [hwb, ↓reduceIte] at hmb
      obtain ⟨P₁, hP₁, hP₁C, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂C, hw2⟩ := hpaths 1
      have hn1 : w₀ ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₁C w₀ hm))).1 rfl
      have hn2 : w₀ ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC₂ (hP₂C w₀ hm))).1 rfl
      refine Or.inr (Or.inr (Or.inr (bridge hbC₂ hmb ⟨Walk.cons hwa P₁, Walk.cons hwa P₂,
        (Walk.cons_isPath_iff hwa P₁).mpr ⟨hP₁, hn1⟩,
        (Walk.cons_isPath_iff hwa P₂).mpr ⟨hP₂, hn2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons, hw1, hw2]
        intro heq
        exact zero_ne_one (add_left_cancel heq)
    · simp only [hwa, ↓reduceIte] at hma
      obtain ⟨P₁, hP₁, hP₁C, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂C, hw2⟩ := hpaths 1
      have hr1 : w₀ ∉ P₁.reverse.support := fun hm =>
        (Finset.mem_erase.mp (hC₂ (hP₁C w₀ (by simpa [Walk.support_reverse] using hm)))).1 rfl
      have hr2 : w₀ ∉ P₂.reverse.support := fun hm =>
        (Finset.mem_erase.mp (hC₂ (hP₂C w₀ (by simpa [Walk.support_reverse] using hm)))).1 rfl
      refine Or.inr (Or.inr (Or.inr (bridge haC₂ hma
        ⟨Walk.cons hwb P₁.reverse, Walk.cons hwb P₂.reverse,
          (Walk.cons_isPath_iff hwb P₁.reverse).mpr ⟨hP₁.reverse, hr1⟩,
          (Walk.cons_isPath_iff hwb P₂.reverse).mpr ⟨hP₂.reverse, hr2⟩, ?_, ?_, ?_⟩)))
      · intro z hz
        simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₁C z h))
      · intro z hz
        simp only [Walk.support_cons, Walk.support_reverse, List.mem_cons, List.mem_reverse] at hz
        exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _) (fun h =>
          Finset.mem_insert_of_mem (hP₂C z h))
      · simp only [edgePathWeight_cons, edgePathWeight_reverse, hw1, hw2]
        intro heq
        exact zero_ne_one (add_left_cancel heq)
    · simp only [hwa, hwb, ↓reduceIte] at hma hmb
      refine Or.inr (Or.inr (Or.inr ⟨a, haU, b, hbU, hab, hma, hmb, fun t => ?_⟩))
      obtain ⟨P, hP, hPC, hwP⟩ := hpaths t
      exact ⟨P, hP, fun z hz => Finset.mem_of_mem_erase (hC₂ (hPC z hz)), hwP⟩

/-! ## 4. Restricted Virtual-Edge Smoothing and Path/Cycle Lifting -/

private def restrictAddEdge {V : Type*} (G : SimpleGraph V) (S : Finset V) (p q : V)
    (hpq : p ≠ q) : SimpleGraph V where
  Adj a b := (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p)
  symm := ⟨by
    intro a b h
    rcases h with ⟨ha, hb, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨_, _, haa⟩ | ⟨rfl, hab⟩ | ⟨hab, rfl⟩
    · exact G.loopless.irrefl a haa
    · exact hpq hab
    · exact hpq hab⟩

private instance instDecidableRelRestrictAddEdge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) (hpq : p ≠ q) :
    DecidableRel (restrictAddEdge G S p q hpq).Adj :=
  fun a b => inferInstanceAs
    (Decidable ((a ∈ S ∧ b ∈ S ∧ G.Adj a b) ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p)))

private def addEdgeWeight {V : Type*} [DecidableEq V] (w : Sym2 V → ZMod 3)
    (p q : V) (wpq : ZMod 3) (e : Sym2 V) : ZMod 3 :=
  if e = s(p, q) then wpq else w e

private lemma adj_mem_S_of_restrictAddEdge {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} {hpq : p ≠ q} (hpS : p ∈ S) (hqS : q ∈ S) {a b : V}
    (h : (restrictAddEdge G S p q hpq).Adj a b) : a ∈ S ∧ b ∈ S := by
  rcases h with ⟨ha, hb, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hpS, hqS⟩
  · exact ⟨hqS, hpS⟩

private lemma degIn_restrictAddEdge_other {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q u : V} (hpq : p ≠ q)
    (huS : u ∈ S) (hup : u ≠ p) (huq : u ≠ q) :
    degIn (restrictAddEdge G S p q hpq) S u = degIn G S u := by
  unfold degIn
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨hzS, hadj⟩
    · exact (hup h1).elim
    · exact (huq h1).elim
  · rintro ⟨hzS, hadj⟩
    exact ⟨hzS, Or.inl ⟨huS, hzS, hadj⟩⟩

private lemma degIn_restrictAddEdge_left {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q) :
    degIn (restrictAddEdge G S p q hpq) S p = degIn G S p + 1 := by
  have hfilt : S.filter ((restrictAddEdge G S p q hpq).Adj p) =
      insert q (S.filter (G.Adj p)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨_, rfl⟩ | ⟨hqp, _⟩⟩
      · exact Or.inr ⟨hzS, hadj⟩
      · exact Or.inl rfl
      · exact (hpq hqp).elim
    · rintro (rfl | ⟨hzS, hadj⟩)
      · exact ⟨hqS, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨hzS, Or.inl ⟨hpS, hzS, hadj⟩⟩
  have hq_not : q ∉ S.filter (G.Adj p) := by
    rw [Finset.mem_filter]
    exact fun h => hnadj h.2
  unfold degIn
  rw [hfilt, Finset.card_insert_of_notMem hq_not]

private lemma degIn_restrictAddEdge_right {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q) :
    degIn (restrictAddEdge G S p q hpq) S q = degIn G S q + 1 := by
  have hfilt : S.filter ((restrictAddEdge G S p q hpq).Adj q) =
      insert p (S.filter (G.Adj q)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, ⟨_, _, hadj⟩ | ⟨hqp, _⟩ | ⟨_, rfl⟩⟩
      · exact Or.inr ⟨hzS, hadj⟩
      · exact (hpq hqp.symm).elim
      · exact Or.inl rfl
    · rintro (rfl | ⟨hzS, hadj⟩)
      · exact ⟨hpS, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨hzS, Or.inl ⟨hqS, hzS, hadj⟩⟩
  have hp_not : p ∉ S.filter (G.Adj q) := by
    rw [Finset.mem_filter]
    exact fun h => hnadj h.2.symm
  unfold degIn
  rw [hfilt, Finset.card_insert_of_notMem hp_not]

private def virtualArc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) (R : G.Walk p q) (a c : V)
    (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) : G.Walk a c :=
  if hap : a = p then
    have hcq : c = q := h.elim (fun h1 => h1.2) (fun h2 => (hpq (hap.symm.trans h2.1)).elim)
    hap ▸ hcq ▸ R
  else
    have haq : a = q := h.elim (fun h1 => (hap h1.1).elim) (fun h2 => h2.1)
    have hcp : c = p := h.elim (fun h1 => (hap h1.1).elim) (fun h2 => h2.2)
    haq ▸ hcp ▸ R.reverse

private lemma virtualArc_supp_weight {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) (R : G.Walk p q) (w : Sym2 V → ZMod 3)
    {a c : V} (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) :
    (∀ z, z ∈ (virtualArc hpq R a c h).support ↔ z ∈ R.support) ∧
    edgePathWeight w (virtualArc hpq R a c h) = edgePathWeight w R := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [virtualArc]
  · simp [virtualArc, hpq.symm, Walk.support_reverse]

private lemma virtualArc_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p q : V} (hpq : p ≠ q) {R : G.Walk p q} (hR : R.IsPath)
    {a c : V} (h : (a = p ∧ c = q) ∨ (a = q ∧ c = p)) :
    (virtualArc hpq R a c h).IsPath := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [virtualArc] using hR
  · simpa [virtualArc, hpq.symm] using hR.reverse

private def liftRestrictWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q} (R : G.Walk p q) :
    ∀ {a b : V}, (restrictAddEdge G S p q hpq).Walk a b → G.Walk a b
  | _, _, Walk.nil => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ hadj W' =>
    if hG : G.Adj a c then
      Walk.cons hG (liftRestrictWalk R W')
    else
      have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      (virtualArc hpq R a c hor).append (liftRestrictWalk R W')

private lemma liftRestrictWalk_eq_of_notMem_edges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (R : G.Walk p q) {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b)
    (hnot : s(p, q) ∉ W.edges) :
    (liftRestrictWalk R W).support = W.support ∧ (liftRestrictWalk R W).edges = W.edges := by
  induction W with
  | nil => simp [liftRestrictWalk]
  | @cons a c b hadj W' ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hG : G.Adj a c := by
      rcases hadj with ⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (hnot.1 rfl).elim
      · exact (hnot.1 Sym2.eq_swap).elim
    obtain ⟨hs, he⟩ := ih hnot.2
    simp [liftRestrictWalk, hG, hs, he]

private lemma liftRestrictWalk_weight {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hnadj : ¬ G.Adj p q) (R : G.Walk p q) (w : Sym2 V → ZMod 3)
    {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b) :
    edgePathWeight w (liftRestrictWalk R W) =
      edgePathWeight (addEdgeWeight w p q (edgePathWeight w R)) W := by
  induction W with
  | nil => rfl
  | @cons a c b hadj W' ih =>
    by_cases hG : G.Adj a c
    · have hne : s(a, c) ≠ s(p, q) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj hG
        · exact hnadj hG.symm
      simp [liftRestrictWalk, hG, addEdgeWeight, hne, ih]
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have heq : s(a, c) = s(p, q) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      simp [liftRestrictWalk, hG, addEdgeWeight, heq,
        (virtualArc_supp_weight hpq R w hor).2, ih]

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {P : G.Walk u v} (hmem : s(x, y) ∈ P.edges) : x ∈ P.support ∧ y ∈ P.support := by
  induction P with
  | nil => simp at hmem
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

private lemma liftRestrictWalk_support_sub {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hnadj : ¬ G.Adj p q) (R : G.Walk p q)
    {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b) (z : V)
    (hz : z ∈ (liftRestrictWalk R W).support) :
    z ∈ W.support ∨ (s(p, q) ∈ W.edges ∧ z ∈ R.support) := by
  induction W with
  | nil =>
    simp only [liftRestrictWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl (by simp [hz])
  | @cons a c b hadj W' ih =>
    by_cases hG : G.Adj a c
    · simp only [liftRestrictWalk, hG, ↓reduceDIte, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases ih hz' with hW' | ⟨he, hR'⟩
        · exact Or.inl (by simp [hW'])
        · exact Or.inr ⟨by simp [he], hR'⟩
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have heq : s(p, q) = s(a, c) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      simp only [liftRestrictWalk, hG, ↓reduceDIte, Walk.mem_support_append_iff] at hz
      rcases hz with hzV | hz'
      · exact Or.inr ⟨by simp [heq], (virtualArc_supp_weight hpq R (fun _ => 0) hor).1 z |>.mp hzV⟩
      · rcases ih hz' with hW' | ⟨he, hR'⟩
        · exact Or.inl (by simp [hW'])
        · exact Or.inr ⟨by simp [he], hR'⟩

private lemma walk_support_mem_S {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} {hpq : p ≠ q} (hpS : p ∈ S) (hqS : q ∈ S)
    {a b : V} (haS : a ∈ S) (W : (restrictAddEdge G S p q hpq).Walk a b) :
    ∀ z ∈ W.support, z ∈ S := by
  induction W with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ haS
  | @cons a c b hadj W' ih =>
    have hcS : c ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj).2
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h => h ▸ haS) (ih hcS z)

private lemma liftRestrictWalk_isPath {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {p q : V} {hpq : p ≠ q}
    (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    {a b : V} (haS : a ∈ S) {W : (restrictAddEdge G S p q hpq).Walk a b} (hW : W.IsPath) :
    (liftRestrictWalk R W).IsPath := by
  induction W with
  | nil => exact Walk.IsPath.nil
  | @cons a c b hadj W' ih =>
    have hcS : c ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj).2
    obtain ⟨hW', ha_notW'⟩ := (Walk.cons_isPath_iff hadj W').mp hW
    have hW'G : (liftRestrictWalk R W').IsPath := ih hcS hW'
    by_cases hG : G.Adj a c
    · simp only [liftRestrictWalk, hG, ↓reduceDIte]
      rw [Walk.cons_isPath_iff]
      refine ⟨hW'G, fun ha_in => ?_⟩
      rcases liftRestrictWalk_support_sub hnadj R W' a ha_in with haW' | ⟨he, haR⟩
      · exact ha_notW' haW'
      · obtain ⟨hpW', hqW'⟩ := mem_support_of_mem_edges he
        rcases hRS a haR haS with rfl | rfl
        · exact ha_notW' hpW'
        · exact ha_notW' hqW'
    · have hor : (a = p ∧ c = q) ∨ (a = q ∧ c = p) := by
        rcases hadj with ⟨_, _, h⟩ | h1 | h2
        · exact (hG h).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hnot_e : s(p, q) ∉ W'.edges := fun he => by
        obtain ⟨hpW', hqW'⟩ := mem_support_of_mem_edges he
        rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ha_notW' hpW'
        · exact ha_notW' hqW'
      have hsupp_eq := (liftRestrictWalk_eq_of_notMem_edges R W' hnot_e).1
      simp only [liftRestrictWalk, hG, ↓reduceDIte]
      refine isPath_append_of_inter (virtualArc_isPath hpq hR hor) hW'G (fun z hzV hzW' => ?_)
      rw [hsupp_eq] at hzW'
      have hzR : z ∈ R.support := (virtualArc_supp_weight hpq R (fun _ => 0) hor).1 z |>.mp hzV
      have hzS : z ∈ S := walk_support_mem_S hpS hqS hcS W' z hzW'
      have hza : z ≠ a := fun h => ha_notW' (h ▸ hzW')
      rcases hRS z hzR hzS with rfl | rfl <;> rcases hor with ⟨hap, hcq⟩ | ⟨haq, hcp⟩
      · exact (hza hap.symm).elim
      · exact hcp.symm
      · exact hcq.symm
      · exact (hza haq.symm).elim

private lemma split_path_at_edge {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {w' : Sym2 V → ZMod 3} {v' u : V} (P : H.Walk v' u) (hP : P.IsPath)
    (e : Sym2 V) (he : e ∈ P.edges) :
    ∃ (a b : V) (_ : H.Adj a b) (A : H.Walk v' a) (B : H.Walk b u),
      s(a, b) = e ∧ A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → False) ∧
      e ∉ A.edges ∧ e ∉ B.edges ∧
      edgePathWeight w' A + w' e + edgePathWeight w' B = edgePathWeight w' P := by
  induction P with
  | nil => simp at he
  | @cons v' c u hadj P' ih =>
    obtain ⟨hP', hv'_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    by_cases hhead : s(v', c) = e
    · have he_notB : e ∉ P'.edges := fun hm => by
        rw [← hhead] at hm
        exact hv'_not (mem_support_of_mem_edges hm).1
      refine ⟨v', c, hadj, Walk.nil, P', hhead, Walk.IsPath.nil, hP',
        fun z hz => ?_, fun z hz => by simp [hz], ?_, by simp, he_notB, ?_⟩
      · simp only [Walk.support_nil, List.mem_singleton] at hz
        simp [hz]
      · intro z hzA hzB
        simp only [Walk.support_nil, List.mem_singleton] at hzA
        exact hv'_not (hzA ▸ hzB)
      · simp [← hhead]
    · simp only [Walk.edges_cons, List.mem_cons] at he
      obtain ⟨a, b, hab, A', B, hsab, hA', hB, hA'P, hBP, hdisj, heA', heB, hw⟩ :=
        ih hP' (he.resolve_left (Ne.symm hhead))
      have hv'_notA : v' ∉ A'.support := fun hm => hv'_not (hA'P v' hm)
      refine ⟨a, b, hab, Walk.cons hadj A', B, hsab,
        (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hv'_notA⟩, hB, ?_, ?_, ?_, ?_, heB, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'P z)
      · intro z hz
        simp [hBP z hz]
      · intro z hzA hzB
        simp only [Walk.support_cons, List.mem_cons] at hzA
        exact hzA.elim (fun h => hv'_not (h ▸ hBP z hzB)) (fun h => hdisj z h hzB)
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hhead, heA'⟩
      · calc edgePathWeight w' (Walk.cons hadj A') + w' e + edgePathWeight w' B
            = w' s(v', c) + (edgePathWeight w' A' + w' e + edgePathWeight w' B) := by
                rw [edgePathWeight_cons]; ac_rfl
          _ = edgePathWeight w' (Walk.cons hadj P') := by rw [hw, edgePathWeight_cons]

private lemma close_virtual_arc_contradiction {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {S : Finset V} {p q a b : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    (hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p))
    {Q : G.Walk a b} (hQ : Q.IsPath) (hQS : ∀ z ∈ Q.support, z ∈ S)
    (hsum0 : edgePathWeight w Q + edgePathWeight w R = 0) : False := by
  let V_ab := virtualArc hpq R a b hor
  have hV : V_ab.IsPath := virtualArc_isPath hpq hR hor
  obtain ⟨hVsupp, hVw⟩ := virtualArc_supp_weight hpq R w hor
  have hab : a ≠ b := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpq
    · exact hpq.symm
  have hdisj : ∀ z, z ∈ Q.support → z ∈ V_ab.support → z = a ∨ z = b := by
    intro z hzQ hzV
    rcases hRS z ((hVsupp z).mp hzV) (hQS z hzQ) with rfl | rfl <;>
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hne_edges : Q.edges ≠ V_ab.edges := by
    intro heq
    cases R with
    | nil => exact hpq rfl
    | @cons _ w₁ _ hadj_pw R' =>
      have hmemV : s(p, w₁) ∈ V_ab.edges := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [V_ab, virtualArc]
        · simp [V_ab, virtualArc, hpq.symm, Walk.edges_reverse]
      rw [← heq] at hmemV
      have hw₁S : w₁ ∈ S := hQS w₁ (mem_support_of_mem_edges hmemV).2
      have hw₁R : w₁ ∈ (Walk.cons hadj_pw R').support := by simp
      rcases hRS w₁ hw₁R hw₁S with hwp | hwq
      · exact G.ne_of_adj hadj_pw hwp.symm
      · exact hnadj (hwq ▸ hadj_pw)
  obtain ⟨hcyc, hcyc_sum⟩ := two_disjoint_paths_isCycle_and_weight hQ hV hab hdisj hne_edges w
  apply hno a (Q.append V_ab.reverse) hcyc
  rw [hcyc_sum]
  change edgePathWeight w Q + edgePathWeight w V_ab = 0
  rw [hVw, hsum0]

private lemma noZeroEdgeCycle_restrictAddEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {S : Finset V} {p q : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q) :
    NoZeroEdgeCycle (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) := by
  let G' := restrictAddEdge G S p q hpq
  let w' := addEdgeWeight w p q (edgePathWeight w R)
  intro u cyc hcyc hsum
  cases cyc with
  | nil => exact hcyc.ne_nil rfl
  | @cons _ v' _ hadj₀ P =>
    have huS : u ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj₀).1
    have hv'S : v' ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hadj₀).2
    obtain ⟨hP, hnot₀⟩ := (Walk.cons_isCycle_iff P hadj₀).mp hcyc
    by_cases hmem : s(p, q) ∈ (Walk.cons hadj₀ P).edges
    · by_cases hhead : s(u, v') = s(p, q)
      · have hnotP : s(p, q) ∉ P.edges := hhead ▸ hnot₀
        obtain ⟨hPsupp, _⟩ := liftRestrictWalk_eq_of_notMem_edges R P hnotP
        have hPG : (liftRestrictWalk R P).IsPath :=
          liftRestrictWalk_isPath hpS hqS hnadj hR hRS hv'S hP
        have hPGS : ∀ z ∈ (liftRestrictWalk R P).reverse.support, z ∈ S := by
          intro z hz
          rw [Walk.support_reverse, List.mem_reverse, hPsupp] at hz
          exact walk_support_mem_S hpS hqS hv'S P z hz
        have hor : (u = p ∧ v' = q) ∨ (u = q ∧ v' = p) := by
          simpa [Sym2.eq_iff] using hhead
        have hsum' : edgePathWeight w (liftRestrictWalk R P).reverse + edgePathWeight w R = 0 := by
          rw [edgePathWeight_reverse, liftRestrictWalk_weight hnadj R w P]
          have hw0 : w' s(u, v') = edgePathWeight w R := by simp [w', addEdgeWeight, hhead]
          simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum
          change w' s(u, v') + edgePathWeight w' P = 0 at hsum
          rw [hw0, add_comm] at hsum
          exact hsum
        exact close_virtual_arc_contradiction hpq hno hnadj hR hRS hor hPG.reverse hPGS hsum'
      · simp only [Walk.edges_cons, List.mem_cons] at hmem
        have hmemP : s(p, q) ∈ P.edges := hmem.resolve_left (Ne.symm hhead)
        obtain ⟨a, b, hab, A, B, hsab, hA, hB, _, _, hdisjAB, heA, heB, hwAB⟩ :=
          split_path_at_edge (w' := w') P hP s(p, q) hmemP
        have hu_notA : u ∉ A.support := fun hm => hdisjAB u hm B.end_mem_support
        have hconsA : (Walk.cons hadj₀ A).IsPath :=
          (Walk.cons_isPath_iff hadj₀ A).mpr ⟨hA, hu_notA⟩
        have hM' : (B.append (Walk.cons hadj₀ A)).IsPath := by
          refine isPath_append_of_inter hB hconsA (fun z hzB hzCA => ?_)
          simp only [Walk.support_cons, List.mem_cons] at hzCA
          exact hzCA.elim id (fun hzA => (hdisjAB z hzA hzB).elim)
        have hnotM' : s(p, q) ∉ (B.append (Walk.cons hadj₀ A)).edges := by
          simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, not_or]
          exact ⟨heB, Ne.symm hhead, heA⟩
        have hbS : b ∈ S := (adj_mem_S_of_restrictAddEdge hpS hqS hab).2
        let MG := liftRestrictWalk R (B.append (Walk.cons hadj₀ A))
        have hMG : MG.IsPath := liftRestrictWalk_isPath hpS hqS hnadj hR hRS hbS hM'
        obtain ⟨hMGsupp, _⟩ := liftRestrictWalk_eq_of_notMem_edges R _ hnotM'
        have hMGS : ∀ z ∈ MG.reverse.support, z ∈ S := by
          intro z hz
          rw [Walk.support_reverse, List.mem_reverse, hMGsupp] at hz
          exact walk_support_mem_S hpS hqS hbS _ z hz
        have hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by simpa [Sym2.eq_iff] using hsab
        have hsum' : edgePathWeight w MG.reverse + edgePathWeight w R = 0 := by
          rw [edgePathWeight_reverse, liftRestrictWalk_weight hnadj R w _]
          simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum
          change w' s(u, v') + edgePathWeight w' P = 0 at hsum
          rw [← hwAB] at hsum
          have hwpq : w' s(p, q) = edgePathWeight w R := by simp [w', addEdgeWeight]
          rw [hwpq] at hsum
          simp only [edgePathWeight_append, edgePathWeight_cons]
          calc edgePathWeight w' B + (w' s(u, v') + edgePathWeight w' A) + edgePathWeight w R
              = w' s(u, v') + (edgePathWeight w' A + edgePathWeight w R + edgePathWeight w' B) := by
                  ac_rfl
            _ = 0 := hsum
        exact close_virtual_arc_contradiction hpq hno hnadj hR hRS hor hMG.reverse hMGS hsum'
    · simp only [Walk.edges_cons, List.mem_cons, not_or] at hmem
      have hG₀ : G.Adj u v' := by
        rcases hadj₀ with ⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact (hmem.1 rfl).elim
        · exact (hmem.1 Sym2.eq_swap).elim
      obtain ⟨hPsupp, hPedges⟩ := liftRestrictWalk_eq_of_notMem_edges R P hmem.2
      have hPG : (liftRestrictWalk R P).IsPath :=
        liftRestrictWalk_isPath hpS hqS hnadj hR hRS hv'S hP
      have hcycG : (Walk.cons hG₀ (liftRestrictWalk R P)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        exact ⟨hPG, hPedges ▸ hnot₀⟩
      apply hno u (Walk.cons hG₀ (liftRestrictWalk R P)) hcycG
      have hw0 : w s(u, v') = w' s(u, v') := by simp [w', addEdgeWeight, Ne.symm hmem.1]
      have hwP : ((liftRestrictWalk R P).edges.map w).sum = edgePathWeight w' P := by
        change edgePathWeight w (liftRestrictWalk R P) = edgePathWeight w' P
        exact liftRestrictWalk_weight hnadj R w P
      simp only [Walk.edges_cons, List.map_cons, List.sum_cons] at hsum ⊢
      rw [hw0, hwP]
      exact hsum

/-! ## 5. Cut-Vertex Side-2 `CorePred + PendantDecomp` Discharge -/

private lemma tailPath_from_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C Vc : Finset V} {r : V} {L : ℕ} {p : Fin (L + 1) → V}
    (hd : PendantDecomp G C Vc r L p) :
    ∃ T : G.Walk r (p ⟨L, Nat.lt_succ_self L⟩), T.IsPath ∧
      (∀ z ∈ T.support, z ∈ C) ∧ ∀ z ∈ T.support, z ∈ Vc → z = r := by
  have hex : ∃ T : G.Walk (p 0) (p ⟨L, Nat.lt_succ_self L⟩), T.IsPath ∧
      (∀ z ∈ T.support, z ∈ C) ∧ ∀ z ∈ T.support, z ∈ Vc → z = p 0 := by
    let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    let T := tailPath hd 0 idxL (Nat.zero_le L)
    refine ⟨T, tailPath_isPath hd 0 idxL (Nat.zero_le L), ?_, ?_⟩
    · intro z hz
      obtain ⟨k, _, rfl⟩ := (mem_tailPath_support hd 0 idxL (Nat.zero_le L) z).mp hz
      rw [hd.2.2.2.2.1]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · intro z hz hzVc
      obtain ⟨k, _, rfl⟩ := (mem_tailPath_support hd 0 idxL (Nat.zero_le L) z).mp hz
      by_cases hk0 : k.val = 0
      · exact congrArg p (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 hzVc).elim
  exact hd.2.2.1 ▸ hex

private lemma cut_side2_lift_pendant_pos {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ Vc : Finset V} {m₀ : V → ℕ} {w₀ t₁ r x₁ : V}
    {L : ℕ} {p : Fin (L + 1) → V}
    (hw₀U : w₀ ∈ U) (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀)
    (hdisj : Disjoint C₁ C₂)
    (hno_cross : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (hd2 : ∀ u ∈ C₂, 2 ≤ degIn G U u)
    (hm₀_eq : ∀ u ∈ C₂, m₀ u = 4 - degIn G U u)
    (hL : 1 ≤ L) (hd : PendantDecomp G C₂ Vc r L p)
    (hx₁ : x₁ ∈ Vc) (hx₁r : x₁ ≠ r) (hx₁_deg : degIn G Vc x₁ ≤ 3)
    (htwo_core : HasTwoPathWeights G w Vc r x₁) :
    ConfigC3 G w U m₀ := by
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  let leaf := p idxL
  obtain ⟨hleafC₂, _, hleaf_deg⟩ := degIn_leaf_eq_one hL hd
  change degIn G C₂ leaf = 1 at hleaf_deg
  have hdeg_iso := degIn_eq_of_isolated_in_erase G hw₀U hC₂ hno_cross (fun _ => 0)
  have hleaf_eq := hdeg_iso leaf hleafC₂
  have hleaf_d2 := hd2 leaf hleafC₂
  have hadj_leaf : G.Adj w₀ leaf := by
    by_contra hnadj
    simp only [hleaf_deg, hnadj, ↓reduceIte, add_zero] at hleaf_eq
    omega
  have hleaf_degU : degIn G U leaf = 2 := by
    simp only [hleaf_deg, hadj_leaf, ↓reduceIte, zero_add, add_zero] at hleaf_eq
    omega
  have hm_leaf : 1 ≤ m₀ leaf := by
    have hm := hm₀_eq leaf hleafC₂
    omega
  have hw₀_notC₂ : w₀ ∉ C₂ := fun hm => (Finset.mem_erase.mp (hC₂ hm)).1 rfl
  have hVc_sub : Vc ⊆ C₂ := fun z hz => hd.2.2.2.2.1 ▸ Finset.mem_union_left _ hz
  have hx₁C₂ : x₁ ∈ C₂ := hVc_sub hx₁
  by_cases hmx₁ : 1 ≤ m₀ x₁
  · exact cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hx₁C₂ hmt₁ hmx₁ htwo₁
      (pendant_only_adj_leaf_two_paths hd hw₀_notC₂ hadj_leaf hx₁ hx₁r htwo_core)
  · have hx₁_degC₂ : degIn G C₂ x₁ = degIn G Vc x₁ := degIn_core_nonroot hd hx₁ hx₁r
    have hx₁_eq := hdeg_iso x₁ hx₁C₂
    have hm_x₁_eq := hm₀_eq x₁ hx₁C₂
    have hadj_x₁ : G.Adj w₀ x₁ := by
      by_contra hnadj
      simp only [hnadj, ↓reduceIte, add_zero] at hx₁_eq
      omega
    obtain ⟨T, hT, hTC₂, hTVc⟩ := tailPath_from_root hd
    rcases htwo_core with ⟨R₁, R₂, hR₁, hR₂, hR₁Vc, hR₂Vc, hneR⟩
    have build : ∀ (R : G.Walk r x₁), R.IsPath → (∀ z ∈ R.support, z ∈ Vc) →
        (Walk.cons hadj_x₁ (R.reverse.append T)).IsPath ∧
        (∀ z ∈ (Walk.cons hadj_x₁ (R.reverse.append T)).support, z ∈ insert w₀ C₂) := by
      intro R hR hRVc
      have hRT : (R.reverse.append T).IsPath := isPath_append_of_inter hR.reverse hT
        (fun z hzR hzT => by
          rw [Walk.support_reverse, List.mem_reverse] at hzR
          exact hTVc z hzT (hRVc z hzR))
      have hRTC₂ : ∀ z ∈ (R.reverse.append T).support, z ∈ C₂ := by
        intro z hz
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
        exact hz.elim (fun h => hVc_sub (hRVc z h)) (hTC₂ z)
      have hw₀_not : w₀ ∉ (R.reverse.append T).support := fun hm => hw₀_notC₂ (hRTC₂ w₀ hm)
      refine ⟨(Walk.cons_isPath_iff hadj_x₁ _).mpr ⟨hRT, hw₀_not⟩, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h => h ▸ Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (hRTC₂ z h))
    obtain ⟨hQ₁, hQ₁S⟩ := build R₁ hR₁ hR₁Vc
    obtain ⟨hQ₂, hQ₂S⟩ := build R₂ hR₂ hR₂Vc
    refine cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hleafC₂ hmt₁ hm_leaf htwo₁
      ⟨Walk.cons hadj_x₁ (R₁.reverse.append T), Walk.cons hadj_x₁ (R₂.reverse.append T),
        hQ₁, hQ₂, hQ₁S, hQ₂S, ?_⟩
    simp only [edgePathWeight_cons, edgePathWeight_append, edgePathWeight_reverse]
    exact fun heq => hneR (add_right_cancel (add_left_cancel heq))

private lemma pendantDecomp_zero_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C Vc : Finset V} {r : V} {p : Fin (0 + 1) → V}
    (hd : PendantDecomp G C Vc r 0 p) : C = Vc := by
  rw [hd.2.2.2.2.1, Finset.union_eq_left]
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  have hi0 : i = 0 := Fin.ext (by omega)
  rw [hi0, hd.2.2.1]
  exact hd.1

private lemma cut_side2_lift_pendant_zero {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C₁ C₂ : Finset V} {m₀ : V → ℕ} {v w₀ t₁ r : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hw₀U : w₀ ∈ U) (hvC₁ : v ∈ C₁)
    (hC₁ : C₁ ⊆ U.erase w₀) (hC₂ : C₂ ⊆ U.erase w₀) (hdisj : Disjoint C₁ C₂)
    (hno_cross : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b)
    (hu₀ : ∃ u₂ ∈ C₂, G.Adj w₀ u₂)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u)
    (ht₁ : t₁ ∈ C₁) (hmt₁ : 1 ≤ m₀ t₁)
    (htwo₁ : HasTwoPathWeights G w (insert w₀ C₁) w₀ t₁)
    (hcore : EscapingCore G w C₂ r) :
    ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let U' := insert w₀ C₂
  let mc : V → ℕ := fun u => if u = w₀ then m₀ v else m₀ u
  have hw₀_notC₂ : w₀ ∉ C₂ := fun hm => (Finset.mem_erase.mp (hC₂ hm)).1 rfl
  have hU'_sub : U' ⊆ U := Finset.insert_subset_iff.mpr
    ⟨hw₀U, fun u hu => Finset.mem_of_mem_erase (hC₂ hu)⟩
  have hC₂_sub' : C₂ ⊆ U'.erase w₀ := by
    rw [Finset.erase_insert hw₀_notC₂]
  have hw₀max : ∀ u ∈ U', mc u ≤ mc w₀ := by
    intro u hu
    by_cases huw : u = w₀
    · simp [mc, huw]
    · simp only [mc, huw, ↓reduceIte]
      exact hvmax u (hU'_sub hu)
  have hdeg' : ∀ u ∈ C₂, 4 ≤ degIn G C₂ u + (if G.Adj w₀ u then mc u + 1 else mc u) := by
    intro u hu
    have huw : u ≠ w₀ := fun h => hw₀_notC₂ (h ▸ hu)
    simp only [mc, huw, ↓reduceIte]
    rw [degIn_eq_of_isolated_in_erase G hw₀U hC₂ hno_cross m₀ u hu]
    exact hdegU u (Finset.mem_of_mem_erase (hC₂ hu))
  have bridge : ∀ {u : V}, u ∈ C₂ → 1 ≤ m₀ u →
      HasTwoPathWeights G w U' w₀ u → ConfigC3 G w U m₀ :=
    fun hu hmu h2 => cut_bridge_configC3 hC₁ hC₂ hdisj hw₀U ht₁ hu hmt₁ hmu htwo₁ h2
  rcases escapingCore_L0_two_paths_or_close hcore (Finset.mem_insert_self w₀ C₂) hC₂_sub'
      hu₀ hno hw₀max hdeg' with hB | hC2 | hC3 | ⟨x₁, hx₁C₂, hmx₁, htwo₂⟩
  · rcases hB with ⟨a, haU', b, hbU', hab, hma, hmb⟩
    by_cases haw : a = w₀
    · have hbw : b ≠ w₀ := fun h => hab (haw.trans h.symm)
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hbw
      have hbv : b ≠ v := fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ hbC₂)
      simp only [mc, hbw, ↓reduceIte] at hmb
      exact Or.inl ⟨v, hvU, b, hU'_sub hbU', hbv.symm,
        le_trans hmb (hvmax b (hU'_sub hbU')), hmb⟩
    · have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
      have hav : a ≠ v := fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ haC₂)
      simp only [mc, haw, ↓reduceIte] at hma
      exact Or.inl ⟨v, hvU, a, hU'_sub haU', hav.symm,
        le_trans hma (hvmax a (hU'_sub haU')), hma⟩
  · rcases hC2 with ⟨a, haU', b, hbU', hab, hma, hmb, P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
    by_cases haw : a = w₀
    · subst haw
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hab.symm
      simp only [mc, hab.symm, ↓reduceIte] at hmb
      exact Or.inr (Or.inr (bridge hbC₂ (by omega) ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩))
    · by_cases hbw : b = w₀
      · subst hbw
        have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
        simp only [mc, haw, ↓reduceIte] at hma
        refine Or.inr (Or.inr (bridge haC₂ (by omega) ⟨P₁.reverse, P₂.reverse,
          hP₁.reverse, hP₂.reverse, ?_, ?_, by simpa [edgePathWeight_reverse] using hneP⟩))
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₁S z hz
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₂S z hz
      · simp only [mc, haw, hbw, ↓reduceIte] at hma hmb
        exact Or.inr (Or.inl ⟨a, hU'_sub haU', b, hU'_sub hbU', hab, hma, hmb,
          P₁, P₂, hP₁, hP₂, fun z hz => hU'_sub (hP₁S z hz),
          fun z hz => hU'_sub (hP₂S z hz), hneP⟩)
  · rcases hC3 with ⟨a, haU', b, hbU', hab, hma, hmb, hpaths⟩
    by_cases haw : a = w₀
    · subst haw
      have hbC₂ : b ∈ C₂ := (Finset.mem_insert.mp hbU').resolve_left hab.symm
      simp only [mc, hab.symm, ↓reduceIte] at hmb
      obtain ⟨P₁, hP₁, hP₁S, hw1⟩ := hpaths 0
      obtain ⟨P₂, hP₂, hP₂S, hw2⟩ := hpaths 1
      exact Or.inr (Or.inr (bridge hbC₂ hmb ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S,
        by rw [hw1, hw2]; exact zero_ne_one⟩))
    · by_cases hbw : b = w₀
      · subst hbw
        have haC₂ : a ∈ C₂ := (Finset.mem_insert.mp haU').resolve_left haw
        simp only [mc, haw, ↓reduceIte] at hma
        obtain ⟨P₁, hP₁, hP₁S, hw1⟩ := hpaths 0
        obtain ⟨P₂, hP₂, hP₂S, hw2⟩ := hpaths 1
        refine Or.inr (Or.inr (bridge haC₂ hma ⟨P₁.reverse, P₂.reverse,
          hP₁.reverse, hP₂.reverse, ?_, ?_, ?_⟩))
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₁S z hz
        · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact hP₂S z hz
        · rw [edgePathWeight_reverse, edgePathWeight_reverse, hw1, hw2]
          exact zero_ne_one
      · simp only [mc, haw, hbw, ↓reduceIte] at hma hmb
        refine Or.inr (Or.inr ⟨a, hU'_sub haU', b, hU'_sub hbU', hab, hma, hmb, fun t => ?_⟩)
        obtain ⟨P, hP, hPS, hwP⟩ := hpaths t
        exact ⟨P, hP, fun z hz => hU'_sub (hPS z hz), hwP⟩
  · have hx₁w : x₁ ≠ w₀ := fun h => hw₀_notC₂ (h ▸ hx₁C₂)
    simp only [mc, hx₁w, ↓reduceIte] at hmx₁
    exact Or.inr (Or.inr (bridge hx₁C₂ hmx₁ htwo₂))

private lemma exists_adj_cut_outside {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C₁ : Finset V} {w₀ a b : V}
    (hno_cross : ∀ x ∈ C₁, ∀ y ∈ (U.erase w₀) \ C₁, ¬ G.Adj x y)
    (W : G.Walk a b) (hWU : ∀ z ∈ W.support, z ∈ U)
    (ha : a ∈ (U.erase w₀) \ C₁) (hb : b ∈ C₁) :
    ∃ u₂ ∈ (U.erase w₀) \ C₁, G.Adj w₀ u₂ := by
  induction W with
  | nil => exact ((Finset.mem_sdiff.mp ha).2 hb).elim
  | @cons a a' b hadj W' ih =>
    by_cases ha'w : a' = w₀
    · exact ⟨a, ha, ha'w ▸ hadj.symm⟩
    · have ha'E : a' ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨ha'w, hWU a' (by simp)⟩
      have ha'not : a' ∉ C₁ := fun hc => hno_cross a' hc a ha hadj.symm
      exact ih (fun z hz => hWU z (by simp [hz])) (Finset.mem_sdiff.mpr ⟨ha'E, ha'not⟩) hb

private lemma cut_vertex_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ} {v x y w₀ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L p, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L p)
    (hno : NoZeroEdgeCycle G w) (hU_conn : IsConnSet G U) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hC_conn : IsConnSet G C) (hw₀U : w₀ ∈ U) (hnot_conn : ¬ IsConnSet G (U.erase w₀))
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v) (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u) (hm₀_other : ∀ u ∈ U, u ≠ v → m₀ u = 4 - degIn G U u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hw₀_ne_v : w₀ ≠ v := fun h => hnot_conn (h ▸ hCE ▸ hC_conn)
  have hw₀C : w₀ ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨hw₀_ne_v, hw₀U⟩
  obtain ⟨t₁, ht₁, hmt₁, htwo₁⟩ := cut_side1_hasTwoPathWeights hvU hCE hC_conn hw₀C hxC hyC hxy
    hvx hvy hmv hmx hmy hc_ne hwvx hwvy hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂
  let C₁ := compOf G (U.erase w₀) v
  have hvE : v ∈ U.erase w₀ := Finset.mem_erase.mpr ⟨hw₀_ne_v.symm, hvU⟩
  have hvC₁ : v ∈ C₁ := self_mem_compOf hvE
  have hC₁_sub : C₁ ⊆ U.erase w₀ := compOf_subset
  have hC₁_ne : C₁ ≠ U.erase w₀ := fun heq => hnot_conn (heq ▸ isConnSet_compOf hvE)
  obtain ⟨z₀, hz₀⟩ := Finset.sdiff_nonempty.mpr
    (fun hsub => hC₁_ne (Finset.Subset.antisymm hC₁_sub hsub))
  obtain ⟨W₀, _, hW₀U⟩ := hU_conn.2 z₀ (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz₀).1) v hvU
  obtain ⟨u₂, hu₂_sd, hadj_u₂⟩ :=
    exists_adj_cut_outside not_adj_of_mem_compOf_of_mem_sdiff W₀ hW₀U hz₀ hvC₁
  have hu₂E : u₂ ∈ U.erase w₀ := (Finset.mem_sdiff.mp hu₂_sd).1
  have hu₂_notC₁ : u₂ ∉ C₁ := (Finset.mem_sdiff.mp hu₂_sd).2
  let C₂ := compOf G (U.erase w₀) u₂
  have hC₂_sub : C₂ ⊆ U.erase w₀ := compOf_subset
  have hu₂C₂ : u₂ ∈ C₂ := self_mem_compOf hu₂E
  have hC₂_conn : IsConnSet G C₂ := isConnSet_compOf hu₂E
  have hC₂_iso : ∀ a ∈ C₂, ∀ b ∈ (U.erase w₀) \ C₂, ¬ G.Adj a b :=
    not_adj_of_mem_compOf_of_mem_sdiff
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, P₁, _, hP₁S⟩ := mem_compOf.mp hz1
    obtain ⟨_, P₂, _, hP₂S⟩ := mem_compOf.mp hz2
    refine hu₂_notC₁ (mem_compOf.mpr ⟨hu₂E, (P₁.append P₂.reverse).bypass,
      (P₁.append P₂.reverse).bypass_isPath, fun y' hy' => ?_⟩)
    have hy'' := (P₁.append P₂.reverse).support_bypass_subset_support hy'
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy''
    exact hy''.elim (hP₁S y') (hP₂S y')
  have hC₂_lt : C₂.card < U.card := by
    have hle := Finset.card_le_card hC₂_sub
    have her := Finset.card_erase_of_mem hw₀U
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hvU⟩
    omega
  have hdegC₂ : ∀ u ∈ C₂,
      4 ≤ degIn G C₂ u + (if G.Adj w₀ u then m₀ u + 1 else m₀ u) := by
    intro u hu
    rw [degIn_eq_of_isolated_in_erase G hw₀U hC₂_sub hC₂_iso m₀ u hu]
    exact hdegU u (Finset.mem_of_mem_erase (hC₂_sub hu))
  rcases hIH C₂ (fun u => if G.Adj w₀ u then m₀ u + 1 else m₀ u) hC₂_lt hC₂_conn hdegC₂ with
    hA | hB | hC2 | hC3 | ⟨Vc, r, L, p, hcore, hd⟩
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inl hA)
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inl hB))
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inr (Or.inl hC2)))
  · exact cut_side2_lift_ABC2C3 hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj hC₂_conn hvmax
      ht₁ hmt₁ htwo₁ (Or.inr (Or.inr (Or.inr hC3)))
  · by_cases hL0 : L = 0
    · subst hL0
      have hC₂_Vc := pendantDecomp_zero_eq hd
      exact Or.inr (cut_side2_lift_pendant_zero hno hvU hw₀U hvC₁ hC₁_sub hC₂_sub hdisj
        hC₂_iso ⟨u₂, hu₂C₂, hadj_u₂⟩ hvmax hdegU ht₁ hmt₁ htwo₁ (hC₂_Vc ▸ hcore))
    · obtain ⟨x₁, hx₁, hx₁r, hx₁_deg, htwo_c⟩ := escapingCore_exists_nonroot_two_paths hcore
      refine Or.inr (Or.inr (Or.inr (cut_side2_lift_pendant_pos hw₀U hC₁_sub hC₂_sub hdisj
        hC₂_iso ht₁ hmt₁ htwo₁ (fun u hu => hd2 u (Finset.mem_of_mem_erase (hC₂_sub hu)))
        (fun u hu => hm₀_other u (Finset.mem_of_mem_erase (hC₂_sub hu))
          (fun h => Finset.disjoint_left.mp hdisj hvC₁ (h ▸ hu)))
        (by omega) hd hx₁ hx₁r hx₁_deg htwo_c)))

/-! ## 6. Virtual-Edge Configuration Lifts and Degree-2 Utilities -/

private lemma exists_two_neighbors_of_degIn_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u₂ : V}
    (hd2 : degIn G U u₂ = 2) :
    ∃ p q : V, p ∈ U.erase u₂ ∧ q ∈ U.erase u₂ ∧ p ≠ q ∧ G.Adj u₂ p ∧ G.Adj u₂ q ∧
      ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q := by
  unfold degIn at hd2
  obtain ⟨p, q, hpq, hfilt⟩ := Finset.card_eq_two.mp hd2
  have hpF : p ∈ U.filter (G.Adj u₂) := by rw [hfilt]; simp
  have hqF : q ∈ U.filter (G.Adj u₂) := by rw [hfilt]; simp
  obtain ⟨hpU, hup⟩ := Finset.mem_filter.mp hpF
  obtain ⟨hqU, huq⟩ := Finset.mem_filter.mp hqF
  refine ⟨p, q, Finset.mem_erase.mpr ⟨hup.ne.symm, hpU⟩,
    Finset.mem_erase.mpr ⟨huq.ne.symm, hqU⟩, hpq, hup, huq, fun z hzU hadj => ?_⟩
  have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
  rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hzF
  exact hzF

private def walkToRestrict {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) :
    ∀ {a b : V} (W : G.Walk a b), (∀ z ∈ W.support, z ∈ S) →
      (restrictAddEdge G S p q hpq).Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ hadj W', hWS =>
    Walk.cons (Or.inl ⟨hWS a (by simp), hWS c (by simp), hadj⟩)
      (walkToRestrict hpq W' (fun z hz => hWS z (by simp [hz])))

private lemma walkToRestrict_support {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) {a b : V} (W : G.Walk a b) (hWS : ∀ z ∈ W.support, z ∈ S) :
    (walkToRestrict hpq W hWS).support = W.support := by
  induction W with
  | nil => rfl
  | @cons a c b hadj W' ih =>
    have h1 : (walkToRestrict hpq (Walk.cons hadj W') hWS).support =
        a :: (walkToRestrict hpq W' (fun z hz => hWS z (by simp [hz]))).support :=
      Walk.support_cons _ _
    rw [h1, Walk.support_cons, ih]

private lemma isConnSet_restrictAddEdge {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {p q : V} (hpq : p ≠ q) (hconn : IsConnSet G S) :
    IsConnSet (restrictAddEdge G S p q hpq) S := by
  refine ⟨hconn.1, fun a ha b hb => ?_⟩
  obtain ⟨P, hP, hPS⟩ := hconn.2 a ha b hb
  let P' := walkToRestrict hpq P hPS
  have hsupp : P'.support = P.support := walkToRestrict_support hpq P hPS
  refine ⟨P', ?_, fun z hz => hPS z (hsupp ▸ hz)⟩
  rw [Walk.isPath_def, hsupp]
  exact hP.support_nodup

private lemma lift_ABC2C3_restrictAddEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U S : Finset V} {ms m₀ : V → ℕ} {p q : V} (hpq : p ≠ q)
    (hSU : S ⊆ U) (hpS : p ∈ S) (hqS : q ∈ S) (hnadj : ¬ G.Adj p q)
    {R : G.Walk p q} (hR : R.IsPath) (hRU : ∀ z ∈ R.support, z ∈ U)
    (hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q)
    (hms : ∀ u ∈ S, ms u ≤ m₀ u)
    (h : ConfigA S ms ∨ ConfigB S ms ∨
      ConfigC2 (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms ∨
      ConfigC3 (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have suppU : ∀ {a b : V} (W : (restrictAddEdge G S p q hpq).Walk a b),
      (∀ z ∈ W.support, z ∈ S) → ∀ z ∈ (liftRestrictWalk R W).support, z ∈ U := by
    intro a b W hWS z hz
    rcases liftRestrictWalk_support_sub hnadj R W z hz with hzW | ⟨_, hzR⟩
    · exact hSU (hWS z hzW)
    · exact hRU z hzR
  rcases h with hA | hB | hC2 | hC3
  · rcases hA with ⟨a, haS, ha4⟩
    exact Or.inl ⟨a, hSU haS, le_trans ha4 (hms a haS)⟩
  · rcases hB with ⟨a, haS, b, hbS, hab, ha3, hb3⟩
    exact Or.inr (Or.inl ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha3 (hms a haS), le_trans hb3 (hms b hbS)⟩)
  · rcases hC2 with ⟨a, haS, b, hbS, hab, ha2, hb2, P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
    refine Or.inr (Or.inr (Or.inl ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha2 (hms a haS), le_trans hb2 (hms b hbS),
      liftRestrictWalk R P₁, liftRestrictWalk R P₂,
      liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP₁,
      liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP₂,
      suppU P₁ hP₁S, suppU P₂ hP₂S, ?_⟩))
    rwa [liftRestrictWalk_weight hnadj R w P₁, liftRestrictWalk_weight hnadj R w P₂]
  · rcases hC3 with ⟨a, haS, b, hbS, hab, ha1, hb1, hpaths⟩
    refine Or.inr (Or.inr (Or.inr ⟨a, hSU haS, b, hSU hbS, hab,
      le_trans ha1 (hms a haS), le_trans hb1 (hms b hbS), fun t => ?_⟩))
    obtain ⟨P, hP, hPS, hwP⟩ := hpaths t
    exact ⟨liftRestrictWalk R P, liftRestrictWalk_isPath hpS hqS hnadj hR hRS haS hP,
      suppU P hPS, by rw [liftRestrictWalk_weight hnadj R w P, hwP]⟩

private lemma no_pendant_pos_of_minDeg_two {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {S Vc : Finset V} {r : V}
    {L : ℕ} {f : Fin (L + 1) → V}
    (hd2 : ∀ u ∈ S, 2 ≤ degIn H S u) (hd : PendantDecomp H S Vc r L f) :
    S = Vc := by
  by_cases hL0 : L = 0
  · subst hL0
    exact pendantDecomp_zero_eq hd
  · obtain ⟨hleafS, _, hleaf_deg⟩ := degIn_leaf_eq_one (by omega) hd
    have hge := hd2 _ hleafS
    omega

private lemma degIn_smooth_deg2_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u₂ p q : V}
    (hu₂U : u₂ ∈ U) (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂) (hpq : p ≠ q)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q) :
    ∀ u ∈ U.erase u₂, degIn (restrictAddEdge G (U.erase u₂) p q hpq) (U.erase u₂) u =
      degIn G U u := by
  intro u huE
  have huU : u ∈ U := Finset.mem_of_mem_erase huE
  have hdegU := degIn_eq_erase_add_ite G hu₂U huE
  by_cases h1 : u = p
  · subst h1
    rw [degIn_restrictAddEdge_left hpq hpE hqE hnadj, hdegU]
    simp [hup]
  · by_cases h2 : u = q
    · subst h2
      rw [degIn_restrictAddEdge_right hpq hpE hqE hnadj, hdegU]
      simp [huq]
    · have hn : ¬ G.Adj u₂ u := fun ha => (honly u huU ha).elim h1 h2
      rw [degIn_restrictAddEdge_other hpq huE h1 h2, hdegU]
      simp [hn]

private lemma deg2_smooth_to_core
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {u₂ p q : V} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hu₂U : u₂ ∈ U)
    (hS_conn : IsConnSet G (U.erase u₂))
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u) :
    (ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀) ∨
      ∃ r, EscapingCore (restrictAddEdge G (U.erase u₂) p q hpq)
        (addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q))) (U.erase u₂) r := by
  let S := U.erase u₂
  let R : G.Walk p q := Walk.cons hup.symm (Walk.cons huq Walk.nil)
  have hR : R.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨huq.isPath_toWalk, ?_⟩
    simp [hup.ne.symm, hpq]
  have hwR : edgePathWeight w R = w s(p, u₂) + w s(u₂, q) := by simp [R]
  have hRU : ∀ z ∈ R.support, z ∈ U := by
    intro z hz
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_of_mem_erase hpE
    · exact hu₂U
    · exact Finset.mem_of_mem_erase hqE
  have hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q := by
    intro z hz hzS
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((Finset.mem_erase.mp hzS).1 rfl).elim
    · exact Or.inr rfl
  have hno' := noZeroEdgeCycle_restrictAddEdge hpq hno hpE hqE hnadj hR hRS
  have hconn' := isConnSet_restrictAddEdge hpq hS_conn
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hu₂U
    have hpos := Finset.card_pos.mpr ⟨u₂, hu₂U⟩
    omega
  have hdeg_eq := degIn_smooth_deg2_eq hu₂U hpE hqE hpq hup huq hnadj honly
  let ms : V → ℕ := fun u => 4 - degIn G U u
  have hdegS : ∀ u ∈ S, 4 ≤ degIn (restrictAddEdge G S p q hpq) S u + ms u := by
    intro u hu
    dsimp only [ms]
    rw [hdeg_eq u hu]
    omega
  have hms_le : ∀ u ∈ S, ms u ≤ m₀ u := fun u hu => hm₀_ge u (Finset.mem_of_mem_erase hu)
  rcases hIH (restrictAddEdge G S p q hpq) (addEdgeWeight w p q (edgePathWeight w R)) S ms
      hS_lt hno' hconn' hdegS with hA | hB | hC2 | hC3 | ⟨Vc, r, L, f, hcore, hd⟩
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inl hA))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inl hB)))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inr (Or.inl hC2))))
  · exact Or.inl (lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset u₂ U)
      hpE hqE hnadj hR hRU hRS hms_le (Or.inr (Or.inr (Or.inr hC3))))
  · have hVc_eq : Vc = U.erase u₂ := (no_pendant_pos_of_minDeg_two
      (fun u hu => by rw [hdeg_eq u hu]; exact hd2 u (Finset.mem_of_mem_erase hu)) hd).symm
    subst hVc_eq
    rw [hwR] at hcore
    exact Or.inr ⟨r, hcore⟩

private inductive SubWit : Type
  | zeroCyc (a b : ℕ) (rest : List ℕ)
  | cfgC2 (i j : ℕ) (l1 l2 : List ℕ)
  | cfgC3 (i j : ℕ) (l0 l1 l2 : List ℕ)

private def allN3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
private def allN4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3
private def allN5 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

private lemma allN3_iff (f : ℕ → Bool) : allN3 f = true ↔ ∀ x < 3, f x = true := by
  simp only [allN3, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  · intro h
    exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩

private lemma allN4_iff (f : ℕ → Bool) : allN4 f = true ↔ ∀ x < 4, f x = true := by
  simp only [allN4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

private lemma allN5_iff (f : ℕ → Bool) : allN5 f = true ↔ ∀ x < 5, f x = true := by
  simp only [allN5, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  · intro h
    exact ⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩,
      h 3 (by decide)⟩, h 4 (by decide)⟩

private lemma not_beq_nat {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]
    intro e; rw [← Nat.beq_eq, h] at e; cases e
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]
    exact Nat.beq_eq.mp h

private def evalSW (spec : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | cur, dst, [] => if Nat.beq cur dst then 0 else 3
  | cur, dst, nxt :: rest =>
    let w1 := spec cur nxt
    let w2 := evalSW spec nxt dst rest
    if Nat.ble w1 2 && Nat.ble w2 2 then Nat.mod (Nat.add w1 w2) 3 else 3

private def validWalkSW (N i : ℕ) (l : List ℕ) : Bool :=
  (i < N) && l.all (· < N) && (i :: l).Nodup

private def validSW (N : ℕ) : SubWit → Bool
  | .zeroCyc a b rest => (b < N) && validWalkSW N a rest && (2 ≤ rest.length)
  | .cfgC2 i j l1 l2 =>
    (i < N) && (j < N) && (i != j) && validWalkSW N i l1 && validWalkSW N i l2
  | .cfgC3 i j l0 l1 l2 =>
    (i < N) && (j < N) && (i != j) &&
      validWalkSW N i l0 && validWalkSW N i l1 && validWalkSW N i l2

private def checkSW (spec : ℕ → ℕ → ℕ) (m : ℕ → ℕ) : SubWit → Bool
  | .zeroCyc a b rest =>
    let w1 := spec a b
    let w2 := evalSW spec a b rest
    Nat.ble w1 2 && Nat.ble w2 2 && Nat.beq (Nat.mod (Nat.add w1 w2) 3) 0
  | .cfgC2 i j l1 l2 =>
    Nat.ble 2 (m i) && Nat.ble 2 (m j) &&
      let w1 := evalSW spec i j l1
      let w2 := evalSW spec i j l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2
  | .cfgC3 i j l0 l1 l2 =>
    Nat.ble 1 (m i) && Nat.ble 1 (m j) &&
      Nat.beq (evalSW spec i j l0) 0 && Nat.beq (evalSW spec i j l1) 1 &&
      Nat.beq (evalSW spec i j l2) 2

private def nthV {V : Type*} (d : V) : List V → ℕ → V
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthV d xs n

private lemma nthV_mem {V : Type*} (d : V) :
    ∀ {l : List V} {i : ℕ}, i < l.length → nthV d l i ∈ l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, _ + 1, hi => List.mem_cons_of_mem _ (nthV_mem d (Nat.lt_of_succ_lt_succ hi))

private lemma nthV_inj {V : Type*} (d : V) :
    ∀ {l : List V}, l.Nodup → ∀ i < l.length, ∀ j < l.length,
      nthV d l i = nthV d l j → i = j
  | [], _, _, hi, _, _, _ => by simp at hi
  | _ :: _, _, 0, _, 0, _, _ => rfl
  | _ :: _, hnd, 0, _, _ + 1, hj, heq => by
    dsimp only [nthV] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq ▸ nthV_mem d (Nat.lt_of_succ_lt_succ hj))).elim
  | _ :: _, hnd, _ + 1, hi, 0, _, heq => by
    dsimp only [nthV] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq.symm ▸ nthV_mem d (Nat.lt_of_succ_lt_succ hi))).elim
  | _ :: _, hnd, i + 1, hi, j + 1, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nthV_inj d hnd.2 i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj) heq)

private lemma nodup_snocV {V : Type*} {v : V} :
    ∀ {l : List V}, l.Nodup → v ∉ l → (l ++ [v]).Nodup
  | [], _, _ => by simp
  | _ :: _, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, nodup_snocV hnd.2 fun h => hnot (List.mem_cons_of_mem _ h)⟩
    rintro (hx | rfl); exact hnd.1 hx; exact hnot List.mem_cons_self

private lemma nodup_map_inj {V : Type*} {N : ℕ} {vtx : ℕ → V}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) :
    ∀ {l : List ℕ}, l.Nodup → (∀ x ∈ l, x < N) → (l.map vtx).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hall => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2 (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map]; rintro ⟨y, hy, hyx⟩
    have hyN := hall y (List.mem_cons_of_mem _ hy)
    exact hnd.1 (hinj y hyN x (hall x List.mem_cons_self) hyx ▸ hy)

private lemma zmod3_cast_mod {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    (((a + b) % 3 : ℕ) : ZMod 3) = (a : ZMod 3) + (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_ne {c : ZMod 3} {a b : ℕ} (hc : c ≠ 0)
    (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    c * (a : ZMod 3) ≠ c * (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert c hc; decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_surj_mul {c : ZMod 3} (hc : c ≠ 0) (t : ZMod 3) :
    t = c * (0 : ℕ) ∨ t = c * (1 : ℕ) ∨ t = c * (2 : ℕ) := by
  revert c hc t; decide +kernel

private lemma cons_rev_isCycleSW {V : Type*} {G : SimpleGraph V} {u v : V}
    (hab : G.Adj u v) (P : G.Walk u v) (hnd : P.support.Nodup) (hlen : 2 ≤ P.length) :
    (Walk.cons hab P.reverse).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.support_reverse, Walk.length_cons, Walk.length_reverse]
  exact ⟨List.nodup_reverse.mpr hnd, by omega⟩

private def buildWalkSW {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → evalSW spec cur dst l < 3 →
      { P : G.Walk (vtx cur) (vtx dst) //
        P.support = (cur :: l).map vtx ∧ P.length = l.length ∧
          edgePathWeight w P = c * (evalSW spec cur dst l : ZMod 3) }
  | cur, dst, [], _, _, hev => by
    simp only [evalSW] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      exact ⟨Walk.nil, by simp, by simp, by simp [evalSW, Nat.beq_refl]⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [evalSW] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1 : spec cur nxt < 3 := by omega
      have hw2 : evalSW spec nxt dst rest < 3 := by omega
      obtain ⟨hst, hwst⟩ := hadj cur hcur nxt hnxt hw1
      obtain ⟨P', hsup', hlen', hwt'⟩ := buildWalkSW hadj nxt dst rest hnxt hrest hw2
      refine ⟨Walk.cons hst P', by simp [hsup'], by simp [hlen'], ?_⟩
      simp only [evalSW, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2, Bool.and_self, ↓reduceIte]
      change edgePathWeight w (Walk.cons hst P') =
        c * (((spec cur nxt + evalSW spec nxt dst rest) % 3 : ℕ) : ZMod 3)
      rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod hw1 hw2]
    · omega

private lemma validWalkSW_iff {N i : ℕ} {l : List ℕ} :
    validWalkSW N i l = true ↔ i < N ∧ (∀ x ∈ l, x < N) ∧ (i :: l).Nodup := by
  unfold validWalkSW
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private lemma realize_walkSW {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {U : Finset V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) (hvtx : ∀ k < N, vtx k ∈ U)
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {i j : ℕ} {l : List ℕ} (hv : validWalkSW N i l = true) (hlt : evalSW spec i j l < 3) :
    ∃ P : G.Walk (vtx i) (vtx j),
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧ P.length = l.length ∧
        edgePathWeight w P = c * (evalSW spec i j l : ZMod 3) := by
  obtain ⟨hi, hl, hnd⟩ := validWalkSW_iff.mp hv
  obtain ⟨P, hsup, hlen, hwt⟩ := buildWalkSW hadj i j l hi hl hlt
  refine ⟨P, ?_, ?_, hlen, hwt⟩
  · rw [Walk.isPath_def, hsup]
    refine nodup_map_inj hinj hnd fun k hk => ?_
    rw [List.mem_cons] at hk; exact hk.elim (fun e => e ▸ hi) (hl k)
  · intro z hz; rw [hsup, List.mem_map] at hz; obtain ⟨k, hk, rfl⟩ := hz
    rw [List.mem_cons] at hk
    exact hk.elim (fun e => e ▸ hvtx i hi) fun hk' => hvtx k (hl k hk')

private theorem sound_checkSW_list {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) (hvtx : ∀ k < N, vtx k ∈ U)
    (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List SubWit} (hval : wits.all (validSW N) = true)
    (hany : wits.any (checkSW spec m_idx) = true) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  have hv := (List.all_eq_true.mp hval) wit hw_mem
  cases wit with
  | zeroCyc a b rest =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hb, hvw⟩, hlen2⟩
    have ha : a < N := (validWalkSW_iff.mp hvw).1
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalSW spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalSW spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj a ha b hb hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize_walkSW hinj hvtx hadj hvw hw2
    have hcyc := cons_rev_isCycleSW hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgC2 i j l1 l2 =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, not_beq_nat] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalSW spec i j l1 < 3 := by omega
    have hw2 : evalSW spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkSW hinj hvtx hadj hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkSW hinj hvtx hadj hv2 hw2
    refine Or.inl ⟨vtx i, hvtx i hi, vtx j, hvtx j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hwt1, hwt2]; exact zmod3_mul_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validSW, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkSW, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize_walkSW (j := j) hinj hvtx hadj hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkSW (j := j) hinj hvtx hadj hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkSW (j := j) hinj hvtx hadj hv2 (by omega)
    refine Or.inr ⟨vtx i, hvtx i hi, vtx j, hvtx j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩
    rcases zmod3_surj_mul hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩

private def coreDSW : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def coreKSW : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def corePSW : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 | 4, 0 | 0, 4 | 4, 1 | 1, 4 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | _, _ => 3

private def subdivSpec (cspec : ℕ → ℕ → ℕ) (N pi qi w1 w2 i j : ℕ) : ℕ :=
  if (Nat.beq i pi && Nat.beq j N) || (Nat.beq i N && Nat.beq j pi) then w1
  else if (Nat.beq i qi && Nat.beq j N) || (Nat.beq i N && Nat.beq j qi) then w2
  else if (Nat.beq i pi && Nat.beq j qi) || (Nat.beq i qi && Nat.beq j pi) then 3
  else if Nat.ble (Nat.add i 1) N && Nat.ble (Nat.add j 1) N then cspec i j
  else 3

private def dropPSpec (pi qi w1 w2 w3 i j : ℕ) : ℕ :=
  if (Nat.beq i pi && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j pi) then w1
  else if (Nat.beq i qi && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j qi) then w2
  else if (Nat.beq i 4 && Nat.beq j 5) || (Nat.beq i 5 && Nat.beq j 4) then w3
  else if (Nat.beq i pi && Nat.beq j qi) || (Nat.beq i qi && Nat.beq j pi) then 3
  else if Nat.ble i 4 && Nat.ble j 4 then corePSW i j
  else 3

private def witsSubdivD : List SubWit := [
  .cfgC2 0 4 [4] [3, 1, 2, 4], .cfgC2 0 4 [3, 2, 4] [4],
  .cfgC2 0 4 [4] [2, 1, 3, 4], .cfgC2 0 4 [2, 3, 4] [4],
  .cfgC2 1 4 [4] [3, 0, 2, 4], .cfgC2 0 4 [2, 4] [3, 1, 4],
  .cfgC2 1 4 [4] [2, 0, 3, 4], .cfgC2 0 4 [3, 4] [2, 1, 4],
  .cfgC2 0 4 [2, 1, 3, 4] [2, 4], .cfgC2 0 4 [3, 4] [3, 1, 2, 4]
]

private def witsSubdivK : List SubWit := [
  .cfgC2 0 4 [4] [2, 1, 4], .cfgC3 2 4 [1, 4] [1, 3, 0, 4] [0, 4],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 4] [1, 4], .cfgC3 0 4 [4] [3, 1, 2, 4] [1, 2, 4],
  .cfgC3 2 4 [4] [1, 3, 0, 4] [1, 0, 4], .cfgC3 1 4 [2, 4] [3, 0, 4] [0, 4],
  .cfgC3 0 4 [4] [2, 1, 3, 4] [1, 3, 4], .cfgC3 3 4 [4] [1, 2, 0, 4] [1, 0, 4],
  .cfgC3 1 4 [3, 4] [2, 0, 4] [0, 4], .cfgC3 1 4 [4] [3, 0, 2, 4] [0, 2, 4],
  .cfgC3 2 4 [4] [0, 3, 1, 4] [0, 1, 4], .cfgC3 0 4 [2, 4] [3, 1, 4] [1, 4],
  .cfgC3 1 4 [4] [2, 0, 3, 4] [0, 3, 4], .cfgC3 3 4 [4] [0, 2, 1, 4] [0, 1, 4],
  .cfgC3 0 4 [3, 4] [2, 1, 4] [1, 4], .cfgC2 0 4 [2, 1, 3, 4] [2, 4],
  .cfgC3 0 4 [3, 4] [3, 1, 2, 4] [2, 4], .cfgC3 0 4 [2, 4] [2, 1, 3, 4] [3, 4],
  .cfgC2 1 4 [4] [2, 0, 4], .cfgC2 1 4 [2, 0, 3, 4] [2, 4],
  .cfgC2 2 4 [0, 3, 1, 4] [0, 4], .cfgC2 2 4 [4] [0, 3, 4],
  .cfgC2 3 4 [0, 2, 1, 4] [0, 4], .cfgC2 3 4 [4] [0, 2, 4]
]

private def witsSubdivP : List SubWit := [
  .cfgC2 4 5 [0, 5] [0, 3, 1, 2, 5], .cfgC3 1 5 [2, 5] [3, 0, 5] [4, 0, 5],
  .cfgC2 4 5 [0, 5] [0, 2, 1, 3, 5], .cfgC3 1 5 [3, 5] [2, 0, 5] [4, 0, 5],
  .cfgC2 4 5 [5] [1, 2, 0, 5], .cfgC3 2 5 [0, 5] [0, 3, 1, 4, 5] [1, 4, 5],
  .cfgC2 4 5 [1, 5] [1, 3, 0, 2, 5], .cfgC3 0 5 [2, 5] [3, 1, 5] [4, 1, 5],
  .cfgC2 4 5 [1, 5] [1, 2, 0, 3, 5], .cfgC3 0 5 [3, 5] [2, 1, 5] [4, 1, 5],
  .cfgC2 4 5 [5] [0, 2, 1, 5], .cfgC3 2 5 [1, 5] [1, 3, 0, 4, 5] [0, 4, 5],
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 5], .cfgC3 0 5 [3, 5] [3, 1, 2, 5] [2, 5]
]

private def witsDropP : List SubWit := [
  .zeroCyc 0 4 [5, 4], .zeroCyc 0 3 [4, 5, 2, 3], .zeroCyc 0 3 [4, 5, 2, 1, 3],
  .cfgC3 0 4 [4] [3, 1, 2, 5, 4] [5, 4], .zeroCyc 0 3 [5, 4, 1, 3],
  .zeroCyc 0 2 [4, 5, 3, 2], .zeroCyc 0 2 [4, 5, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [5, 4], .zeroCyc 0 2 [5, 4, 1, 2],
  .zeroCyc 1 4 [5, 4], .zeroCyc 0 2 [3, 1, 4, 5, 2],
  .cfgC3 0 4 [4] [3, 1, 5, 4] [2, 5, 4], .zeroCyc 0 2 [4, 5, 1, 3, 2],
  .zeroCyc 0 2 [3, 5, 4, 1, 2], .cfgC3 0 4 [4] [2, 1, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 1, 2], .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 2], .zeroCyc 0 3 [4, 5, 3]
]

private theorem witsSubdivD_v : witsSubdivD.all (validSW 5) = true := by decide +kernel
private theorem witsSubdivK_v : witsSubdivK.all (validSW 5) = true := by decide +kernel
private theorem witsSubdivP_v : witsSubdivP.all (validSW 6) = true := by decide +kernel
private theorem witsDropP_v : witsDropP.all (validSW 6) = true := by decide +kernel

private def mSubdivD : ℕ → ℕ | 0 | 1 | 4 => 2 | 2 | 3 => 1 | _ => 0
private def mSubdivP : ℕ → ℕ | 4 | 5 => 2 | 0 | 1 | 2 | 3 => 1 | _ => 0
private def mDropP : ℕ → ℕ | 0 | 1 | 2 | 3 | 4 | 5 => 1 | _ => 0

private def mSubdivK (vi w1 w2 k : ℕ) : ℕ :=
  if Nat.beq k 4 then 2
  else if Nat.beq w1 0 && Nat.beq w2 0 && Nat.beq k vi then 2
  else if Nat.ble k 3 then 1 else 0

private theorem subdivD_ok :
    (allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (coreDSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreDSW pi qi) ||
            witsSubdivD.any (checkSW (subdivSpec coreDSW 4 pi qi w1 w2) mSubdivD)) = true := by
  decide +kernel

private theorem subdivK_ok :
    (allN4 fun vi => allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (coreKSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreKSW pi qi) ||
            witsSubdivK.any (checkSW (subdivSpec coreKSW 4 pi qi w1 w2)
              (mSubdivK vi w1 w2))) = true := by
  decide +kernel

private theorem subdivP_ok :
    (allN5 fun pi => allN5 fun qi =>
      Nat.beq pi qi || Nat.beq (corePSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) ||
            witsSubdivP.any (checkSW (subdivSpec corePSW 5 pi qi w1 w2) mSubdivP)) = true := by
  decide +kernel

private theorem dropP_ok :
    (allN4 fun pi => allN4 fun qi =>
      Nat.beq pi qi || Nat.beq (corePSW pi qi) 3 ||
        allN3 fun w1 => allN3 fun w2 => allN3 fun w3 =>
          !Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) ||
            witsDropP.any (checkSW (dropPSpec pi qi w1 w2 w3) mDropP)) = true := by
  decide +kernel

private lemma zmod3_inv_mulSW {c a : ZMod 3} (hc : c ≠ 0) : c * (c * a) = a := by
  revert c a hc; decide +kernel

private lemma nat_lt3_eqSW {n k : ℕ} (hn : n < 3) (hk : k < 3)
    (h : (n : ZMod 3) = (k : ZMod 3)) : n = k := by
  match n, k with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert h; decide +kernel
  | _ + 3, _ => omega
  | _, _ + 3 => omega

private lemma mem_list_idx {V : Type*} (d : V) :
    ∀ {l : List V} {z : V}, z ∈ l → ∃ i < l.length, nthV d l i = z
  | [], _, hz => by simp at hz
  | _ :: _, _, hz => by
    rcases List.mem_cons.mp hz with rfl | hzas
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, heq⟩ := mem_list_idx d hzas
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private lemma nthV_append_left {V : Type*} (d : V) {l₁ l₂ : List V} {i : ℕ}
    (hi : i < l₁.length) : nthV d (l₁ ++ l₂) i = nthV d l₁ i := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ _ => exact ih (by simpa using hi)

private lemma nthV_append_last {V : Type*} (d x : V) :
    ∀ (l : List V), nthV d (l ++ [x]) l.length = x
  | [] => rfl
  | _ :: xs => nthV_append_last d x xs

private lemma pair_beq_iff {a b x y : ℕ} :
    ((Nat.beq a x && Nat.beq b y) || (Nat.beq a y && Nat.beq b x)) = true ↔
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simp [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]

private lemma subdiv_core_close {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {u₂ p q : V} (hpq : p ≠ q) {N : ℕ} {l : List V} {c' : ZMod 3}
    {cspec : ℕ → ℕ → ℕ} {m_fn : ℕ → ℕ → ℕ → ℕ} {wits : List SubWit}
    (hno : NoZeroEdgeCycle G w) (hc' : c' ≠ 0)
    (hu₂U : u₂ ∈ U) (hu₂_not : u₂ ∉ l) (hup : G.Adj u₂ p) (huq : G.Adj u₂ q)
    (hlen : l.length = N) (hnd : l.Nodup)
    (hlU : ∀ z ∈ l, z ∈ U) (hpL : p ∈ l) (hqL : q ∈ l)
    (hcs_diag : ∀ i < N, cspec i i = 3)
    (hcs_le3 : ∀ i < N, ∀ j < N, cspec i j ≤ 3)
    (hG'_adj : ∀ i < N, ∀ j < N, i ≠ j →
      (cspec i j < 3 →
        (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l i) (nthV u₂ l j) ∧
          addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q)) s(nthV u₂ l i, nthV u₂ l j) =
            c' * (cspec i j : ZMod 3)) ∧
      (cspec i j = 3 →
        ¬ (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l i) (nthV u₂ l j)))
    (hm_le : ∀ k < N + 1,
      m_fn (c' * w s(p, u₂)).val (c' * w s(u₂, q)).val k ≤ m₀ (nthV u₂ (l ++ [u₂]) k))
    (hval : wits.all (validSW (N + 1)) = true)
    (hcov : ∀ pi < N, ∀ qi < N, Nat.beq pi qi = false → Nat.beq (cspec pi qi) 3 = false →
      ∀ w1 < 3, ∀ w2 < 3, (w1 + w2) % 3 = cspec pi qi →
        wits.any (checkSW (subdivSpec cspec N pi qi w1 w2) (m_fn w1 w2)) = true) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  obtain ⟨pi, hpiL, hpi_eq⟩ := mem_list_idx u₂ hpL
  obtain ⟨qi, hqiL, hqi_eq⟩ := mem_list_idx u₂ hqL
  have hpi : pi < N := hlen ▸ hpiL
  have hqi : qi < N := hlen ▸ hqiL
  have hpq_ne : pi ≠ qi := fun e => hpq (hpi_eq ▸ hqi_eq ▸ congrArg (nthV u₂ l) e)
  have hG'pq : (restrictAddEdge G (U.erase u₂) p q hpq).Adj (nthV u₂ l pi) (nthV u₂ l qi) := by
    rw [hpi_eq, hqi_eq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcs_ne3 : cspec pi qi ≠ 3 := fun e => (hG'_adj pi hpi qi hqi hpq_ne).2 e hG'pq
  have hcs_lt3 : cspec pi qi < 3 := by have := hcs_le3 pi hpi qi hqi; omega
  have hw'_pq : addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q)) s(p, q) =
      c' * (cspec pi qi : ZMod 3) := by
    have h1 := ((hG'_adj pi hpi qi hqi hpq_ne).1 hcs_lt3).2
    rwa [hpi_eq, hqi_eq] at h1
  let w1 := (c' * w s(p, u₂)).val
  let w2 := (c' * w s(u₂, q)).val
  have hw_mod : (w1 + w2) % 3 = cspec pi qi := by
    refine nat_lt3_eqSW (Nat.mod_lt _ (by decide)) hcs_lt3 ?_
    rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add]
    have hadd : w s(p, u₂) + w s(u₂, q) = c' * (cspec pi qi : ZMod 3) := by
      simpa [addEdgeWeight] using hw'_pq
    rw [hadd, zmod3_inv_mulSW hc']
  let vtx := nthV u₂ (l ++ [u₂])
  have hnd_all : (l ++ [u₂]).Nodup := nodup_snocV hnd hu₂_not
  have hlen_all : (l ++ [u₂]).length = N + 1 := by simp [hlen]
  have hinj : ∀ i < N + 1, ∀ j < N + 1, vtx i = vtx j → i = j := by
    intro i hi j hj heq
    exact nthV_inj u₂ hnd_all i (hlen_all ▸ hi) j (hlen_all ▸ hj) heq
  have hvtxU : ∀ k < N + 1, vtx k ∈ U := by
    intro k hk
    dsimp only [vtx]
    have hmem := nthV_mem u₂ (l := l ++ [u₂]) (hlen_all ▸ hk)
    rw [List.mem_append, List.mem_singleton] at hmem
    exact hmem.elim (hlU _) (fun e => e.symm ▸ hu₂U)
  have vtx_lt : ∀ k < N, vtx k = nthV u₂ l k := fun k hk => nthV_append_left u₂ (hlen ▸ hk)
  have vtx_N : vtx N = u₂ := hlen ▸ nthV_append_last u₂ u₂ l
  have hbeq_pq : Nat.beq pi qi = false := by
    cases h : Nat.beq pi qi
    · rfl
    · exact (hpq_ne (Nat.beq_eq.mp h)).elim
  have hbeq_cs : Nat.beq (cspec pi qi) 3 = false := by
    cases h : Nat.beq (cspec pi qi) 3
    · rfl
    · exact (hcs_ne3 (Nat.beq_eq.mp h)).elim
  have hany := hcov pi hpi qi hqi hbeq_pq hbeq_cs w1 (ZMod.val_lt _) w2 (ZMod.val_lt _) hw_mod
  refine sound_checkSW_list hno hc' hinj hvtxU hm_le (fun i hi j hj hlt => ?_) hval hany
  unfold subdivSpec at hlt ⊢
  split_ifs at hlt ⊢ with hb1 hb2 hb3 hb4
  · rcases pair_beq_iff.mp hb1 with ⟨hip, hjN⟩ | ⟨hiN, hjp⟩
    · rw [hip, hjN, vtx_lt pi hpi, hpi_eq, vtx_N]
      exact ⟨hup.symm, by simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hiN, hjp, vtx_N, vtx_lt pi hpi, hpi_eq]
      refine ⟨hup, ?_⟩
      rw [Sym2.eq_swap]; simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · rcases pair_beq_iff.mp hb2 with ⟨hiq, hjN⟩ | ⟨hiN, hjq⟩
    · rw [hiq, hjN, vtx_lt qi hqi, hqi_eq, vtx_N]
      refine ⟨huq.symm, ?_⟩
      rw [Sym2.eq_swap]; simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
    · rw [hiN, hjq, vtx_N, vtx_lt qi hqi, hqi_eq]
      exact ⟨huq, by simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
  · omega
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb4
    change i + 1 ≤ N ∧ j + 1 ≤ N at hb4
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have hij : i ≠ j := fun e => by subst e; rw [hcs_diag i hiN] at hlt; omega
    have hnot_pq : ¬ ((i = pi ∧ j = qi) ∨ (i = qi ∧ j = pi)) := fun hp => hb3 (pair_beq_iff.mpr hp)
    obtain ⟨hG'ij, hw'ij⟩ := (hG'_adj i hiN j hjN hij).1 hlt
    rw [← vtx_lt i hiN, ← vtx_lt j hjN] at hG'ij hw'ij
    have hsym_ne : s(vtx i, vtx j) ≠ s(p, q) := by
      rw [ ← hpi_eq, ← hqi_eq, ← vtx_lt pi hpi, ← vtx_lt qi hqi, ne_eq, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot_pq (Or.inl ⟨hinj i hi pi (by omega) h1, hinj j hj qi (by omega) h2⟩)
      · exact hnot_pq (Or.inr ⟨hinj i hi qi (by omega) h1, hinj j hj pi (by omega) h2⟩)
    have hGij : G.Adj (vtx i) (vtx j) := by
      rcases hG'ij with ⟨_, _, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hsym_ne (by rw [h1, h2])).elim
      · exact (hsym_ne (by rw [h1, h2, Sym2.eq_swap])).elim
    simp only [addEdgeWeight, hsym_ne, ↓reduceIte] at hw'ij
    exact ⟨hGij, hw'ij⟩
  · omega

private lemma core4_H_adj {V : Type*} {H : SimpleGraph V} {w' : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ d : V} {c' : ZMod 3} {isK4 : Bool}
    (hq₁₂ : if isK4 then H.Adj q₁ q₂ ∧ w' s(q₁, q₂) = 0 else ¬ H.Adj q₁ q₂)
    (hh₁₂ : H.Adj h₁ h₂) (hwh : w' s(h₁, h₂) = 0)
    (h11 : H.Adj q₁ h₁) (h12 : H.Adj q₁ h₂) (h21 : H.Adj q₂ h₁) (h22 : H.Adj q₂ h₂)
    (hw11 : w' s(q₁, h₁) = c') (hw12 : w' s(q₁, h₂) = c')
    (hw21 : w' s(q₂, h₁) = c') (hw22 : w' s(q₂, h₂) = c') :
    let l := [q₁, q₂, h₁, h₂]
    let cspec := if isK4 then coreKSW else coreDSW
    ∀ i < 4, ∀ j < 4, i ≠ j →
      (cspec i j < 3 → H.Adj (nthV d l i) (nthV d l j) ∧
        w' s(nthV d l i, nthV d l j) = c' * (cspec i j : ZMod 3)) ∧
      (cspec i j = 3 → ¬ H.Adj (nthV d l i) (nthV d l j)) := by
  intro l cspec i hi j hj hij
  match i, j with
  | 0, 1 =>
    cases isK4 <;> simp only [cspec, l, nthV, coreDSW, coreKSW, Bool.false_eq_true,
      ↓reduceIte] at hq₁₂ ⊢
    · exact ⟨fun h => by omega, fun _ => hq₁₂⟩
    · exact ⟨fun _ => ⟨hq₁₂.1, by simp [hq₁₂.2]⟩, fun h => by omega⟩
  | 1, 0 =>
    cases isK4 <;> simp only [cspec, l, nthV, coreDSW, coreKSW, Bool.false_eq_true,
      ↓reduceIte] at hq₁₂ ⊢
    · exact ⟨fun h => by omega, fun _ ha => hq₁₂ ha.symm⟩
    · exact ⟨fun _ => ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩, fun h => by omega⟩
  | 2, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨hh₁₂, by simp [cspec, l, nthV, coreDSW, coreKSW, hwh]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨hh₁₂.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hwh]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h11, by simp [cspec, l, nthV, coreDSW, coreKSW, hw11]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 2, 0 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h11.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw11]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h12, by simp [cspec, l, nthV, coreDSW, coreKSW, hw12]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 0 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h12.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw12]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 1, 2 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h21, by simp [cspec, l, nthV, coreDSW, coreKSW, hw21]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 2, 1 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h21.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw21]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 1, 3 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h22, by simp [cspec, l, nthV, coreDSW, coreKSW, hw22]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 3, 1 =>
    cases isK4 <;> exact ⟨fun _ => ⟨h22.symm,
      by simp [cspec, l, nthV, coreDSW, coreKSW, Sym2.eq_swap, hw22]⟩,
      fun h => by simp [cspec, coreDSW, coreKSW] at h⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hij rfl).elim
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private lemma coreP_H_adj {V : Type*} {H : SimpleGraph V} {w' : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ pr d : V} {c' : ZMod 3}
    (hnq : ¬ H.Adj q₁ q₂) (hh₁₂ : H.Adj h₁ h₂) (hwh : w' s(h₁, h₂) = 0)
    (hpq₁ : H.Adj pr q₁) (hwp1 : w' s(pr, q₁) = 0)
    (hpq₂ : H.Adj pr q₂) (hwp2 : w' s(pr, q₂) = 0)
    (hnph₁ : ¬ H.Adj pr h₁) (hnph₂ : ¬ H.Adj pr h₂)
    (h11 : H.Adj q₁ h₁) (h12 : H.Adj q₁ h₂) (h21 : H.Adj q₂ h₁) (h22 : H.Adj q₂ h₂)
    (hw11 : w' s(q₁, h₁) = c') (hw12 : w' s(q₁, h₂) = c')
    (hw21 : w' s(q₂, h₁) = c') (hw22 : w' s(q₂, h₂) = c') :
    let l := [q₁, q₂, h₁, h₂, pr]
    ∀ i < 5, ∀ j < 5, i ≠ j →
      (corePSW i j < 3 → H.Adj (nthV d l i) (nthV d l j) ∧
        w' s(nthV d l i, nthV d l j) = c' * (corePSW i j : ZMod 3)) ∧
      (corePSW i j = 3 → ¬ H.Adj (nthV d l i) (nthV d l j)) := by
  intro l i hi j hj hij
  match i, j with
  | 0, 1 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnq⟩
  | 1, 0 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnq ha.symm⟩
  | 4, 2 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnph₁⟩
  | 2, 4 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnph₁ ha.symm⟩
  | 4, 3 => exact ⟨fun h => by simp [corePSW] at h, fun _ => hnph₂⟩
  | 3, 4 => exact ⟨fun h => by simp [corePSW] at h, fun _ ha => hnph₂ ha.symm⟩
  | 2, 3 => exact ⟨fun _ => ⟨hh₁₂, by simp [l, nthV, corePSW, hwh]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 2 => exact ⟨fun _ => ⟨hh₁₂.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hwh]⟩,
      fun h => by simp [corePSW] at h⟩
  | 4, 0 => exact ⟨fun _ => ⟨hpq₁, by simp [l, nthV, corePSW, hwp1]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 4 => refine ⟨fun _ => ⟨hpq₁.symm, ?_⟩, fun h => by simp [corePSW] at h⟩
            simp only [l, nthV, corePSW]; rw [Sym2.eq_swap, hwp1]; simp
  | 4, 1 => exact ⟨fun _ => ⟨hpq₂, by simp [l, nthV, corePSW, hwp2]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 4 => refine ⟨fun _ => ⟨hpq₂.symm, ?_⟩, fun h => by simp [corePSW] at h⟩
            simp only [l, nthV, corePSW]; rw [Sym2.eq_swap, hwp2]; simp
  | 0, 2 => exact ⟨fun _ => ⟨h11, by simp [l, nthV, corePSW, hw11]⟩,
      fun h => by simp [corePSW] at h⟩
  | 2, 0 => exact ⟨fun _ => ⟨h11.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw11]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 3 => exact ⟨fun _ => ⟨h12, by simp [l, nthV, corePSW, hw12]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 0 => exact ⟨fun _ => ⟨h12.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw12]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 2 => exact ⟨fun _ => ⟨h21, by simp [l, nthV, corePSW, hw21]⟩,
      fun h => by simp [corePSW] at h⟩
  | 2, 1 => exact ⟨fun _ => ⟨h21.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw21]⟩,
      fun h => by simp [corePSW] at h⟩
  | 1, 3 => exact ⟨fun _ => ⟨h22, by simp [l, nthV, corePSW, hw22]⟩,
      fun h => by simp [corePSW] at h⟩
  | 3, 1 => exact ⟨fun _ => ⟨h22.symm, by simp [l, nthV, corePSW, Sym2.eq_swap, hw22]⟩,
      fun h => by simp [corePSW] at h⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact (hij rfl).elim
  | _ + 5, _ => omega
  | _, _ + 5 => omega

private lemma degIn_le_two_of_sub_pair {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {z a b : V}
    (hsub : S.filter (H.Adj z) ⊆ ({a, b} : Finset V)) : degIn H S z ≤ 2 := by
  calc degIn H S z = (S.filter (H.Adj z)).card := rfl
    _ ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub
    _ ≤ ({b} : Finset V).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private lemma subdiv_escapingCore_discharge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U : Finset V} {m₀ : V → ℕ} {v u₂ p q r : V} (hpq : p ≠ q)
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hu₂U : u₂ ∈ U)
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hm₀_u₂ : 2 ≤ m₀ u₂) (hm₀_v : 2 ≤ m₀ v)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hv_nz : u₂ = v → w s(p, u₂) ≠ 0)
    (hcore : EscapingCore (restrictAddEdge G (U.erase u₂) p q hpq)
      (addEdgeWeight w p q (w s(p, u₂) + w s(u₂, q))) (U.erase u₂) r) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let S := U.erase u₂
  let H := restrictAddEdge G S p q hpq
  have hd3 := escapingCore_degIn_le_three hcore
  have hdeg_eq := degIn_smooth_deg2_eq hu₂U hpE hqE hpq hup huq hnadj honly
  have hm1 : ∀ z ∈ S, 1 ≤ m₀ z := fun z hz => by
    have h1 := hd3 z hz
    have h2 := hdeg_eq z hz
    have h3 := hm₀_ge z (Finset.mem_of_mem_erase hz)
    omega
  have hu₂_notS : u₂ ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  rcases hcore with hD | hK | hP
  · rcases hD with ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22, hwh,
      c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hd_q1 : degIn H S q₁ ≤ 2 := degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl
      · exact (H.loopless.irrefl _ hadj).elim
      · exact (hnq hadj).elim
      · simp
      · simp
    have hd_q2 : degIn H S q₂ ≤ 2 := degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl
      · exact (hnq hadj.symm).elim
      · exact (H.loopless.irrefl _ hadj).elim
      · simp
      · simp
    refine subdiv_core_close (N := 4) (l := l) (cspec := coreDSW) (m_fn := fun _ _ => mSubdivD)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide)
      (core4_H_adj (isK4 := false) (by simpa using hnq) hh₁₂ hwh h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivD_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · dsimp only [H, S] at hd_q1 hd_q2
      match k with
      | 0 =>
        have hq1S : q₁ ∈ S := (mem_iff q₁).mpr (by simp [l])
        have h1 := hdeg_eq q₁ hq1S; have h2 := hm₀_ge q₁ (Finset.mem_of_mem_erase hq1S)
        change 2 ≤ m₀ q₁; omega
      | 1 =>
        have hq2S : q₂ ∈ S := (mem_iff q₂).mpr (by simp [l])
        have h1 := hdeg_eq q₂ hq2S; have h2 := hm₀_ge q₂ (Finset.mem_of_mem_erase hq2S)
        change 2 ≤ m₀ q₂; omega
      | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
      | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
      | 4 => exact hm₀_u₂
    · have h := (allN4_iff _).mp ((allN4_iff _).mp subdivD_ok pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreDSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2
  · rcases hK with ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hq₁₂, hh₁₂, h11, h12, h21, h22,
      hwq, hwh, c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hex_vi : ∃ vi < 4,
        (u₂ ≠ v → nthV u₂ (l ++ [u₂]) vi = v) := by
      by_cases huv : u₂ = v
      · exact ⟨0, by decide, fun h => (h huv).elim⟩
      · have hvL : v ∈ l := (mem_iff v).mp (Finset.mem_erase.mpr ⟨Ne.symm huv, hvU⟩)
        obtain ⟨vi, hvi, hveq⟩ := mem_list_idx u₂ hvL
        exact ⟨vi, by simpa [l] using hvi, fun _ => (nthV_append_left u₂ hvi).trans hveq⟩
    obtain ⟨vi, hvi, hvi_spec⟩ := hex_vi
    refine subdiv_core_close (N := 4) (l := l) (cspec := coreKSW) (m_fn := mSubdivK vi)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide)
      (core4_H_adj (isK4 := true) (by simp [hq₁₂, hwq]) hh₁₂ hwh h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivK_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · unfold mSubdivK
      split_ifs with hk4 h00 hk3
      · rw [Nat.beq_eq.mp hk4]; exact hm₀_u₂
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h00
        have hw1_z : w s(p, u₂) = 0 := by
          have hcast : ((c' * w s(p, u₂)).val : ZMod 3) = 0 := by rw [h00.1.1]; simp
          rw [ZMod.natCast_zmod_val] at hcast
          rw [← zmod3_inv_mulSW (a := w s(p, u₂)) hc', hcast, mul_zero]
        have huv : u₂ ≠ v := fun heq => hv_nz heq hw1_z
        rw [h00.2, hvi_spec huv]; exact hm₀_v
      · match k with
        | 0 => exact hm1 q₁ ((mem_iff q₁).mpr (by simp [l]))
        | 1 => exact hm1 q₂ ((mem_iff q₂).mpr (by simp [l]))
        | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
        | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
        | 4 => exact (hk4 rfl).elim
      · exact Nat.zero_le _
    · have h := (allN4_iff _).mp ((allN4_iff _).mp ((allN4_iff _).mp subdivK_ok vi hvi)
        pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (coreKSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2
  · rcases hP with ⟨q₁, q₂, h₁, h₂, pr, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c', hc', hw11, hw12, hw21, hw22⟩
    let l := [q₁, q₂, h₁, h₂, pr]
    have mem_iff : ∀ z, z ∈ S ↔ z ∈ l := fun z => by simp [S, hS_eq, l]
    have hd_pr : degIn H S pr ≤ 2 := degIn_le_two_of_sub_pair H (a := q₁) (b := q₂) fun z hz => by
      obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz
      rw [mem_iff] at hzS
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hnph₁ hadj).elim
      · exact (hnph₂ hadj).elim
      · exact (H.loopless.irrefl _ hadj).elim
    refine subdiv_core_close (N := 5) (l := l) (cspec := corePSW) (m_fn := fun _ _ => mSubdivP)
      hpq hno hc' hu₂U (fun hm => hu₂_notS ((mem_iff u₂).mpr hm)) hup huq rfl hnd
      (fun z hz => Finset.mem_of_mem_erase ((mem_iff z).mpr hz))
      ((mem_iff p).mp hpE) ((mem_iff q).mp hqE)
      (fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 => rfl)
      (fun i hi j hj => by
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
          4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide)
      (coreP_H_adj hnq hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2 hnph₁ hnph₂ h11 h12 h21 h22
        hw11 hw12 hw21 hw22)
      (fun k hk => ?_) witsSubdivP_v (fun pi hpi qi hqi hbp hbc w1 hw1 w2 hw2 hmod => ?_)
    · match k with
      | 0 => exact hm1 q₁ ((mem_iff q₁).mpr (by simp [l]))
      | 1 => exact hm1 q₂ ((mem_iff q₂).mpr (by simp [l]))
      | 2 => exact hm1 h₁ ((mem_iff h₁).mpr (by simp [l]))
      | 3 => exact hm1 h₂ ((mem_iff h₂).mpr (by simp [l]))
      | 4 =>
        dsimp only [H, S] at hd_pr
        have hprS : pr ∈ S := (mem_iff pr).mpr (by simp [l])
        have h1 := hdeg_eq pr hprS; have h2 := hm₀_ge pr (Finset.mem_of_mem_erase hprS)
        change 2 ≤ m₀ pr; omega
      | 5 => exact hm₀_u₂
    · have h := (allN5_iff _).mp ((allN5_iff _).mp subdivP_ok pi hpi) qi hqi
      rw [hbp, hbc, Bool.false_or, Bool.false_or] at h
      have h2 := (allN3_iff _).mp ((allN3_iff _).mp h w1 hw1) w2 hw2
      have hm : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) = true := Nat.beq_eq.mpr hmod
      rw [hm] at h2; simpa using h2

private lemma deg2_nonadj_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ} {v x y u₂ p q : V}
    {c : ZMod 3} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hu₂U : u₂ ∈ U) (hu₂_deg : degIn G U u₂ = 2) (hS_conn : IsConnSet G (U.erase u₂))
    (hpE : p ∈ U.erase u₂) (hqE : q ∈ U.erase u₂)
    (hup : G.Adj u₂ p) (huq : G.Adj u₂ q) (hnadj : ¬ G.Adj p q)
    (honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hvmax : ∀ u ∈ U, m₀ u ≤ m₀ v) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hm₀_u₂ : 2 ≤ m₀ u₂ := by have := hm₀_ge u₂ hu₂U; omega
  have hm₀_v : 2 ≤ m₀ v := le_trans hm₀_u₂ (hvmax u₂ hu₂U)
  have hv_nz : u₂ = v → w s(p, u₂) ≠ 0 := by
    intro huv; subst huv
    have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
    have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
    have hsub : ({x, y} : Finset V) ⊆ U.filter (G.Adj u₂) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxU, hvx⟩
      · exact Finset.mem_filter.mpr ⟨hyU, hvy⟩
    have heq_f : ({x, y} : Finset V) = U.filter (G.Adj u₂) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy]; exact le_of_eq hu₂_deg)
    have hpF : p ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hpE, hup⟩
    rw [← heq_f, Finset.mem_insert, Finset.mem_singleton] at hpF
    rcases hpF with rfl | rfl
    · rw [Sym2.eq_swap, hwvx]; exact hc_ne
    · rw [Sym2.eq_swap, hwvy]; exact hc_ne
  rcases deg2_smooth_to_core hpq hIH hno hu₂U hS_conn hpE hqE hup huq hnadj honly hd2 hm₀_ge with
    hABC | ⟨r, hcore⟩
  · exact hABC
  · rcases subdiv_escapingCore_discharge hpq hno hvU hu₂U hpE hqE hup huq hnadj honly
        hm₀_u₂ hm₀_v hm₀_ge hv_nz hcore with hC2 | hC3
    · exact Or.inr (Or.inr (Or.inl hC2))
    · exact Or.inr (Or.inr (Or.inr hC3))

/-! ## 7. Two-Connected Vertex-Erase Reduction to `StalledC2` -/

private lemma exists_two_adj_in_erase_of_degIn_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {z₀ : V}
    (hd2 : 2 ≤ degIn G U z₀) :
    ∃ a ∈ U.erase z₀, ∃ b ∈ U.erase z₀, a ≠ b ∧ G.Adj z₀ a ∧ G.Adj z₀ b := by
  have hlt : 1 < (U.filter (G.Adj z₀)).card := by
    unfold degIn at hd2; omega
  obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨haU, hza⟩ := Finset.mem_filter.mp haF
  obtain ⟨hbU, hzb⟩ := Finset.mem_filter.mp hbF
  exact ⟨a, Finset.mem_erase.mpr ⟨hza.ne', haU⟩,
    b, Finset.mem_erase.mpr ⟨hzb.ne', hbU⟩, hab, hza, hzb⟩

private lemma pendantDecomp_one_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S Vc : Finset V} {r : V} {f : Fin (1 + 1) → V}
    (hd : PendantDecomp G S Vc r 1 f) :
    let leaf := f ⟨1, by decide⟩
    S = insert leaf Vc ∧ G.Adj r leaf ∧ ∀ u ∈ Vc, u ≠ r → ¬ G.Adj u leaf := by
  intro leaf
  rcases hd with ⟨hr_core, _, hf0, _, hS_eq, hno_cross, htail_adj⟩
  refine ⟨?_, ?_, fun u hu hur => hno_cross u hu hur ⟨1, by decide⟩ (by decide)⟩
  · ext z
    simp only [hS_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro (hzV | ⟨i, rfl⟩)
      · exact Or.inr hzV
      · match i with
        | ⟨0, _⟩ => exact Or.inr (hf0.symm ▸ hr_core)
        | ⟨1, _⟩ => exact Or.inl rfl
    · rintro (rfl | hzV)
      · exact Or.inr ⟨⟨1, by decide⟩, rfl⟩
      · exact Or.inl hzV
  · rw [← hf0]
    exact (htail_adj 0 ⟨1, by decide⟩ (Or.inr (by decide))).mpr (Or.inl rfl)

private lemma two_conn_erase_reduce_to_stalled
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {mz : V → ℕ} {z₀ : V}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hz₀U : z₀ ∈ U)
    (hS_conn : IsConnSet G (U.erase z₀)) (hz₀_deg2 : 2 ≤ degIn G U z₀)
    (hz₀_max : ∀ u ∈ U, mz u ≤ mz z₀)
    (hdeg_mz : ∀ u ∈ U, 4 ≤ degIn G U u + mz u) :
    ConfigA U mz ∨ ConfigB U mz ∨ ConfigC2 G w U mz ∨ ConfigC3 G w U mz ∨
      EscapingCore G w U z₀ ∨ StalledC2 G w mz z₀ (U.erase z₀) := by
  let S := U.erase z₀
  let m' : V → ℕ := fun u => if G.Adj z₀ u then mz u + 1 else mz u
  have hS_sub : S ⊆ U.erase z₀ := Finset.Subset.refl S
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hz₀U
    have hpos := Finset.card_pos.mpr ⟨z₀, hz₀U⟩
    omega
  have hdegS : ∀ u ∈ S, 4 ≤ degIn G S u + m' u := fun u hu => by
    dsimp only [S, m']
    rw [degIn_erase_add_ite G hz₀U hu mz]
    exact hdeg_mz u (Finset.mem_of_mem_erase hu)
  obtain ⟨a, haS, b, hbS, hab, hza, hzb⟩ := exists_two_adj_in_erase_of_degIn_ge_two hz₀_deg2
  rcases hIH S m' hS_lt hS_conn hdegS with hA | hB | hC2 | hC3 | ⟨Vc, r, L, f, hcore, hd⟩
  · rcases lift_configA hz₀U hz₀_max hS_sub hA with hA' | hB'
    · exact Or.inl hA'
    · exact Or.inr (Or.inl hB')
  · rcases lift_configB hno hz₀U hz₀_max hS_sub hS_conn hB with hB' | hC2'
    · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr (Or.inl hC2'))
  · rcases lift_configC2 hno hz₀U hz₀_max hS_sub hC2 with hC2' | hC3' | hst
    · exact Or.inr (Or.inr (Or.inl hC2'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hst))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (lift_configC3 hno hz₀U hz₀_max hS_sub hC3))))
  · by_cases hL0 : L = 0
    · subst hL0
      have hSVc := pendantDecomp_zero_eq hd
      rcases escapingCore_L0_single_comp (hSVc ▸ hcore) hz₀U rfl ⟨a, haS, hza⟩
          hno hz₀_max hdegS with
        hA' | hB' | hC2' | hC3' | hEsc | ⟨r', _, _, _, honly⟩
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
      · exact Or.inr (Or.inr (Or.inl hC2'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEsc))))
      · exact (hab ((honly a haS hza).trans (honly b hbS hzb).symm)).elim
    · by_cases hL1 : L = 1
      · subst hL1
        let leaf := f ⟨1, by decide⟩
        by_cases hadj_l : G.Adj z₀ leaf
        · obtain ⟨hS_ins, hr_leaf, hleaf_only⟩ := pendantDecomp_one_spec hd
          have hexV : ∃ z ∈ Vc, G.Adj z₀ z := by
            by_cases hal : a = leaf
            · have hbl : b ≠ leaf := fun h => hab (hal.trans h.symm)
              have hbI : b ∈ insert leaf Vc := hS_ins ▸ hbS
              exact ⟨b, (Finset.mem_insert.mp hbI).resolve_left hbl, hzb⟩
            · have haI : a ∈ insert leaf Vc := hS_ins ▸ haS
              exact ⟨a, (Finset.mem_insert.mp haI).resolve_left hal, hza⟩
          rcases escapingCore_L1_multi_hit hcore (leaf_notMem_core (by decide) hd)
              hS_ins hr_leaf hleaf_only hz₀U hS_sub hadj_l hexV hno hz₀_max hdegS with
            hB' | hC2' | hC3'
          · exact Or.inr (Or.inl hB')
          · exact Or.inr (Or.inr (Or.inl hC2'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
        · exact Or.inr (Or.inl (pendant_not_adj_leaf (by decide) hd hS_sub hz₀U
            hz₀_max hdegS hadj_l))
      · have hL2 : 2 ≤ L := by omega
        let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
        let idxPrev : Fin (L + 1) := ⟨L - 1, by omega⟩
        let leaf := f idxL
        let prev := f idxPrev
        by_cases hadj_l : G.Adj z₀ leaf
        · by_cases hadj_p : G.Adj z₀ prev
          · have hf0 : f 0 = r := hd.2.2.1; subst hf0
            obtain ⟨hleafS, hleaf_not, hleaf_deg⟩ := degIn_leaf_eq_one (by omega) hd
            change degIn G S leaf = 1 at hleaf_deg
            have hm_leaf : 2 ≤ mz leaf := by
              have h4 := hdegS leaf hleafS
              change 4 ≤ degIn G S leaf +
                (if G.Adj z₀ leaf then mz leaf + 1 else mz leaf) at h4
              simp only [hleaf_deg, hadj_l, ↓reduceIte] at h4; omega
            have hm_z0 : 2 ≤ mz z₀ :=
              le_trans hm_leaf (hz₀_max leaf (Finset.mem_of_mem_erase hleafS))
            have hlp_ne : leaf ≠ prev := fun heq => by
              have hv := congrArg Fin.val (hd.2.1 heq); simp only [idxL, idxPrev] at hv; omega
            have hprev_leaf : G.Adj prev leaf :=
              (hd.2.2.2.2.2.2 idxPrev idxL (Or.inr (by simp [idxL]; omega))).mpr
                (Or.inl (by simp [idxPrev, idxL]; omega))
            have h0P : (0 : Fin (L + 1)).val ≤ idxPrev.val := by simp
            let P_tail : G.Walk prev (f 0) := (tailPath hd 0 idxPrev h0P).reverse
            rcases escapingCore_tail_adj_prev_all_hit hcore (core_subset hd) hleafS hleaf_not
                (tail_mem hd idxPrev) (hd.2.2.2.1 idxPrev (by simp [idxPrev]; omega)) hlp_ne
                hz₀U hS_sub hadj_l hadj_p hprev_leaf hm_leaf hm_z0 P_tail
                (tailPath_reverse_isPath hd 0 idxPrev h0P)
                (fun z hz => by
                  obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
                  exact tail_mem hd k)
                (fun z hz hzV => by
                  obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxPrev h0P z).mp hz
                  by_cases hk0 : k.val = 0
                  · exact congrArg f (Fin.ext hk0)
                  · exact (hd.2.2.2.1 k hk0 hzV).elim)
                (fun hz => by
                  obtain ⟨k, ⟨_, hkle⟩, hkl⟩ :=
                    (mem_tailPath_reverse_support hd 0 idxPrev h0P leaf).mp hz
                  have hv := congrArg Fin.val (hd.2.1 hkl)
                  simp only [idxPrev, idxL] at hkle hv; omega)
                (fun u hu hur => by
                  rw [← degIn_core_nonroot hd hu hur]; exact hdegS u (core_subset hd hu))
                hno with hC2' | hC3'
            · exact Or.inr (Or.inr (Or.inl hC2'))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hC3')))
          · have hex : ∃ z ∈ S, z ≠ leaf ∧ G.Adj z₀ z := by
              by_cases hal : a = leaf
              · exact ⟨b, hbS, fun h => hab (hal.trans h.symm), hzb⟩
              · exact ⟨a, haS, hal, hza⟩
            exact Or.inr (Or.inr (Or.inl (pendant_skip_prev_configC2 hL2 hd
              (escapingCore_isConnSet hcore).1 hS_sub hz₀U hz₀_max hdegS hno
              hadj_l hadj_p hex)))
        · exact Or.inr (Or.inl (pendant_not_adj_leaf (by omega) hd hS_sub hz₀U
            hz₀_max hdegS hadj_l))

/-! ## 8. Degree-2 Triangle Discharge (`G.Adj p q`) -/

private lemma not_mem_isPath_of_unique_adj {V : Type*} {G : SimpleGraph V}
    {A : Finset V} {u₂ y' a b : V} (P : G.Walk a b) (hP : P.IsPath)
    (ha : a ≠ u₂) (hb : b ≠ u₂) (hPA : ∀ z ∈ P.support, z ∈ A)
    (honly : ∀ z ∈ A, G.Adj u₂ z → z = y') : u₂ ∉ P.support := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton]
    exact ha.symm
  | @cons a d b hadj P' ih =>
    obtain ⟨hP', ha_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
    simp only [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨ha.symm, ?_⟩
    by_cases hdu : d = u₂
    · subst hdu
      cases P' with
      | nil => exact (hb rfl).elim
      | @cons _ e _ hadj2 R =>
        have ha_eq : a = y' := honly a (hPA a (by simp)) hadj.symm
        have he_eq : e = y' := honly e (hPA e (by simp)) hadj2
        have he_mem : e ∈ (Walk.cons hadj2 R).support :=
          List.mem_cons_of_mem _ R.start_mem_support
        exact (ha_not (ha_eq.trans he_eq.symm ▸ he_mem)).elim
    · exact ih hP' hdu hb (fun z hz => hPA z (List.mem_cons_of_mem _ hz))

private lemma isConnSet_erase_of_unique_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {u₂ y' : V}
    (hconn : IsConnSet G A) (hy' : y' ∈ A.erase u₂)
    (honly : ∀ z ∈ A, G.Adj u₂ z → z = y') : IsConnSet G (A.erase u₂) := by
  refine ⟨⟨y', hy'⟩, fun a ha b hb => ?_⟩
  obtain ⟨ha_ne, haA⟩ := Finset.mem_erase.mp ha
  obtain ⟨hb_ne, hbA⟩ := Finset.mem_erase.mp hb
  obtain ⟨P, hP, hPA⟩ := hconn.2 a haA b hbA
  have hnot := not_mem_isPath_of_unique_adj P hP ha_ne hb_ne hPA honly
  exact ⟨P, hP, fun z hz => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hz), hPA z hz⟩⟩

private lemma exists_unique_neighbor_of_degIn_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {y' : V}
    (hd1 : degIn G T y' = 1) :
    ∃ q' ∈ T.erase y', G.Adj y' q' ∧ ∀ z ∈ T, G.Adj y' z → z = q' := by
  unfold degIn at hd1
  obtain ⟨q', hfilt⟩ := Finset.card_eq_one.mp hd1
  have hqF : q' ∈ T.filter (G.Adj y') := hfilt ▸ Finset.mem_singleton_self q'
  obtain ⟨hqT, hyq⟩ := Finset.mem_filter.mp hqF
  refine ⟨q', Finset.mem_erase.mpr ⟨hyq.ne', hqT⟩, hyq, fun z hzT hadj => ?_⟩
  have hzF : z ∈ T.filter (G.Adj y') := Finset.mem_filter.mpr ⟨hzT, hadj⟩
  rwa [hfilt, Finset.mem_singleton] at hzF

private lemma zmod3_cdSW (a₁ a₂ b₁ b₂ t : ZMod 3) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    t = a₁ + b₁ ∨ t = a₁ + b₂ ∨ t = a₂ + b₁ ∨ t = a₂ + b₂ := by
  revert a₁ a₂ b₁ b₂ t; decide +kernel

private lemma glue_two_paths_configC3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U S₁ S₂ : Finset V} {m : V → ℕ}
    {a hub b : V} (hS₁ : S₁ ⊆ U) (hS₂ : S₂ ⊆ U)
    (hinter : ∀ z, z ∈ S₁ → z ∈ S₂ → z = hub)
    (ha : a ∈ S₁) (hb : b ∈ S₂) (hab : a ≠ b) (hma : 1 ≤ m a) (hmb : 1 ≤ m b)
    (h1 : HasTwoPathWeights G w S₁ a hub) (h2 : HasTwoPathWeights G w S₂ hub b) :
    ConfigC3 G w U m := by
  rcases h1 with ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, hneP⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hneQ⟩
  have build : ∀ {P : G.Walk a hub} {Q : G.Walk hub b}, P.IsPath → Q.IsPath →
      (∀ z ∈ P.support, z ∈ S₁) → (∀ z ∈ Q.support, z ∈ S₂) →
      (P.append Q).IsPath ∧ ∀ z ∈ (P.append Q).support, z ∈ U := by
    intro P Q hP hQ hPS hQS
    refine ⟨isPath_append_of_inter hP hQ (fun z hzP hzQ => hinter z (hPS z hzP) (hQS z hzQ)),
      fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    exact hz.elim (fun h => hS₁ (hPS z h)) (fun h => hS₂ (hQS z h))
  refine ⟨a, hS₁ ha, b, hS₂ hb, hab, hma, hmb, fun t => ?_⟩
  rcases zmod3_cdSW _ _ _ _ t hneP hneQ with ht | ht | ht | ht
  · obtain ⟨hp, hu⟩ := build hP₁ hQ₁ hP₁S hQ₁S
    exact ⟨P₁.append Q₁, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₁ hQ₂ hP₁S hQ₂S
    exact ⟨P₁.append Q₂, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₂ hQ₁ hP₂S hQ₁S
    exact ⟨P₂.append Q₁, hp, hu, by simp [ht.symm]⟩
  · obtain ⟨hp, hu⟩ := build hP₂ hQ₂ hP₂S hQ₂S
    exact ⟨P₂.append Q₂, hp, hu, by simp [ht.symm]⟩

private lemma zmod3_ne_3c {c : ZMod 3} (hc : c ≠ 0) : c ≠ c + (c + c) := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_2c {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ c + c := by
  revert c hc; decide +kernel

private lemma hasTwoPathWeights_symm {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b : V} (h : HasTwoPathWeights G w S a b) :
    HasTwoPathWeights G w S b a := by
  rcases h with ⟨P₁, P₂, hP₁, hP₂, h1S, h2S, hne⟩
  refine ⟨P₁.reverse, P₂.reverse, hP₁.reverse, hP₂.reverse, ?_, ?_,
    by simpa [edgePathWeight_reverse] using hne⟩
  · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact h1S z hz
  · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz; exact h2S z hz

private lemma two_paths_1_3 {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d e : V} {c : ZMod 3} (hc : c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) (hab : a ≠ b) (hde : d ≠ e)
    (had : G.Adj a d) (hae : G.Adj a e) (hbe : G.Adj b e) (hbd : G.Adj b d)
    (hwad : w s(a, d) = c) (hwae : w s(a, e) = c)
    (hwbe : w s(b, e) = c) (hwbd : w s(b, d) = c) : HasTwoPathWeights G w S a d := by
  let P₁ : G.Walk a d := Walk.cons had Walk.nil
  let P₂ : G.Walk a d := Walk.cons hae (Walk.cons hbe.symm (Walk.cons hbd Walk.nil))
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hae.ne, hab, had.ne]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨hbd.isPath_toWalk, by simp [hbe.ne', hde.symm]⟩
  refine ⟨P₁, P₂, had.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · have hseb : s(e, b) = s(b, e) := Sym2.eq_swap
    simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hseb, hwad, hwae, hwbe, hwbd]; exact zmod3_ne_3c hc

private lemma two_paths_0_2 {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d : V} {c : ZMod 3} (hc : c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (had : G.Adj a d) (hab : G.Adj a b) (hbd : G.Adj b d)
    (hwad : w s(a, d) = 0) (hwab : w s(a, b) = c) (hwbd : w s(b, d) = c) :
    HasTwoPathWeights G w S a d := by
  let P₁ : G.Walk a d := Walk.cons had Walk.nil
  let P₂ : G.Walk a d := Walk.cons hab (Walk.cons hbd Walk.nil)
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨hbd.isPath_toWalk, by simp [hab.ne, had.ne]⟩
  refine ⟨P₁, P₂, had.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  · simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hwad, hwab, hwbd]; exact zmod3_zero_ne_2c hc

private lemma two_paths_pocket_root {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {pr q₁ q₂ h₁ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hpr : pr ∈ S) (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hh₁ : h₁ ∈ S)
    (hq₁₂ : q₁ ≠ q₂) (hpr_h₁ : pr ≠ h₁)
    (hpq₁ : G.Adj pr q₁) (hpq₂ : G.Adj pr q₂) (hq₂h₁ : G.Adj q₂ h₁) (hq₁h₁ : G.Adj q₁ h₁)
    (hwp1 : w s(pr, q₁) = 0) (hwp2 : w s(pr, q₂) = 0)
    (hw21 : w s(q₂, h₁) = c) (hw11 : w s(q₁, h₁) = c) : HasTwoPathWeights G w S pr q₁ := by
  let P₁ : G.Walk pr q₁ := Walk.cons hpq₁ Walk.nil
  let P₂ : G.Walk pr q₁ := Walk.cons hpq₂ (Walk.cons hq₂h₁ (Walk.cons hq₁h₁.symm Walk.nil))
  have hP₂ : P₂.IsPath := by
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hpq₂.ne, hpr_h₁, hpq₁.ne]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨hq₁h₁.symm.isPath_toWalk, by simp [hq₂h₁.ne, hq₁₂.symm]⟩
  refine ⟨P₁, P₂, hpq₁.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
  · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> assumption
  · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · have hsh : s(h₁, q₁) = s(q₁, h₁) := Sym2.eq_swap
    simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
    rw [hsh, hwp1, hwp2, hw21, hw11, zero_add]; exact zmod3_zero_ne_2c hc

private lemma two_adj_degIn_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) :
    2 ≤ degIn G S u := by
  have hsub : ({a, b} : Finset V) ⊆ S.filter (G.Adj u) := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun e => e ▸ Finset.mem_filter.mpr ⟨ha, hua⟩)
      (fun e => e ▸ Finset.mem_filter.mpr ⟨hb, hub⟩)
  unfold degIn
  exact Finset.card_pair hab ▸ Finset.card_le_card hsub

private lemma escapingCore_minDeg_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {Vc : Finset V} {r : V} (h : EscapingCore G w Vc r) :
    ∀ u ∈ Vc, 2 ≤ degIn G Vc u := by
  intro u hu
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, _⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, _⟩ |
    ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, hpq₁, hpq₂, _⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h11 h12
    · exact two_adj_degIn_ge_two (by simp) (by simp) hh₁₂.ne h21 h22
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h11.symm h21.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 h12.symm h22.symm
    · exact two_adj_degIn_ge_two (by simp) (by simp) hq12 hpq₁ hpq₂

private lemma escapingCore_exists_nonroot_avoid {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {Vc : Finset V} {r : V} (h : EscapingCore G w Vc r) (bad : V) :
    ∃ x₁ ∈ Vc, x₁ ≠ r ∧ x₁ ≠ bad ∧ degIn G Vc x₁ ≤ 3 ∧ HasTwoPathWeights G w Vc r x₁ := by
  have hdeg := escapingCore_degIn_le_three h
  have hex2 : ∃ x₁ x₂ : V, x₁ ∈ Vc ∧ x₂ ∈ Vc ∧ x₁ ≠ x₂ ∧ x₁ ≠ r ∧ x₂ ≠ r ∧
      HasTwoPathWeights G w Vc r x₁ ∧ HasTwoPathWeights G w Vc r x₂ := by
    rcases h with
      ⟨q₁, q₂, h₁, h₂, hnd, rfl, hr, _, hh₁₂, h11, h12, h21, h22, _, c, hc,
        hw11, hw12, hw21, hw22⟩ |
      ⟨q₁, q₂, h₁, h₂, hnd, rfl, hr, _, hh₁₂, h11, h12, h21, h22, _, _, c, hc,
        hw11, hw12, hw21, hw22⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, hrp, _, _, h11, _, h21, _, hpq₁, hpq₂, _, _,
        _, hwp1, hwp2, c, hc, hw11, _, hw21, _⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      rcases hr with rfl | rfl
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h11.ne', h12.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne
            h11 h12 h22 h21 hw11 hw12 hw22 hw21,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne.symm
            h12 h11 h21 h22 hw12 hw11 hw21 hw22⟩
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h21.ne', h22.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne
            h21 h22 h12 h11 hw21 hw22 hw12 hw11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne.symm
            h22 h21 h11 h12 hw22 hw21 hw11 hw12⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      have hs11 : w s(h₁, q₁) = c := by rw [Sym2.eq_swap]; exact hw11
      have hs12 : w s(h₂, q₁) = c := by rw [Sym2.eq_swap]; exact hw12
      have hs21 : w s(h₁, q₂) = c := by rw [Sym2.eq_swap]; exact hw21
      have hs22 : w s(h₂, q₂) = c := by rw [Sym2.eq_swap]; exact hw22
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h11.ne', h12.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne
            h11 h12 h22 h21 hw11 hw12 hw22 hw21,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12 hh₁₂.ne.symm
            h12 h11 h21 h22 hw12 hw11 hw21 hw22⟩
      · exact ⟨h₁, h₂, by simp, by simp, hh₁₂.ne, h21.ne', h22.ne',
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne
            h21 h22 h12 h11 hw21 hw22 hw12 hw11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hq12.symm hh₁₂.ne.symm
            h22 h21 h11 h12 hw22 hw21 hw11 hw12⟩
      · exact ⟨q₁, q₂, by simp, by simp, hq12, h11.ne, h21.ne,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne hq12
            h11.symm h21.symm h22.symm h12.symm hs11 hs21 hs22 hs12,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne hq12.symm
            h21.symm h11.symm h12.symm h22.symm hs21 hs11 hs12 hs22⟩
      · exact ⟨q₁, q₂, by simp, by simp, hq12, h12.ne, h22.ne,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne.symm hq12
            h12.symm h22.symm h21.symm h11.symm hs12 hs22 hs21 hs11,
          two_paths_1_3 hc (by simp) (by simp) (by simp) (by simp) hh₁₂.ne.symm hq12.symm
            h22.symm h12.symm h11.symm h21.symm hs22 hs12 hs11 hs21⟩
    · rw [hrp]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
      have hph1 : pr ≠ h₁ := fun e => hnd.2.2.1 (Or.inr e.symm)
      exact ⟨q₁, q₂, by simp, by simp, hq12, hpq₁.ne', hpq₂.ne',
        two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12 hph1
          hpq₁ hpq₂ h21 h11 hwp1 hwp2 hw21 hw11,
        two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12.symm hph1
          hpq₂ hpq₁ h11 h21 hwp2 hwp1 hw11 hw21⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hne, hr₁, hr₂, ht₁, ht₂⟩ := hex2
  by_cases hb1 : x₁ = bad
  · exact ⟨x₂, hx₂, hr₂, fun e => hne (hb1.trans e.symm), hdeg x₂ hx₂, ht₂⟩
  · exact ⟨x₁, hx₁, hr₁, hb1, hdeg x₁ hx₁, ht₁⟩

private lemma core_bipartite_adj_two_paths {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {q₁ q₂ h₁ h₂ u z : V} {c : ZMod 3} (hc : c ≠ 0)
    (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hh₁ : h₁ ∈ S) (hh₂ : h₂ ∈ S) (hq12 : q₁ ≠ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (hq_pair : G.Adj q₁ q₂ → w s(q₁, q₂) = 0)
    (hu : u = q₁ ∨ u = q₂ ∨ u = h₁ ∨ u = h₂) (hz : z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂)
    (hadj : G.Adj u z) : HasTwoPathWeights G w S u z := by
  have hs11 : w s(h₁, q₁) = c := by rw [Sym2.eq_swap]; exact hw11
  have tp_qh1 : HasTwoPathWeights G w S q₁ h₁ := two_paths_1_3 hc hq₁ hq₂ hh₁ hh₂ hq12 hh₁₂.ne
    h11 h12 h22 h21 hw11 hw12 hw22 hw21
  have tp_qh2 : HasTwoPathWeights G w S q₁ h₂ := two_paths_1_3 hc hq₁ hq₂ hh₂ hh₁ hq12
    hh₁₂.ne.symm h12 h11 h21 h22 hw12 hw11 hw21 hw22
  have tp_2h1 : HasTwoPathWeights G w S q₂ h₁ := two_paths_1_3 hc hq₂ hq₁ hh₁ hh₂ hq12.symm
    hh₁₂.ne h21 h22 h12 h11 hw21 hw22 hw12 hw11
  have tp_2h2 : HasTwoPathWeights G w S q₂ h₂ := two_paths_1_3 hc hq₂ hq₁ hh₂ hh₁ hq12.symm
    hh₁₂.ne.symm h22 h21 h11 h12 hw22 hw21 hw11 hw12
  have tp_hh : HasTwoPathWeights G w S h₁ h₂ :=
    two_paths_0_2 hc hh₁ hq₁ hh₂ hh₁₂ h11.symm h12 hwh hs11 hw12
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  · exact (hadj.ne rfl).elim
  · exact two_paths_0_2 hc hq₁ hh₁ hq₂ hadj h11 h21.symm (hq_pair hadj) hw11
      (by rw [Sym2.eq_swap]; exact hw21)
  · exact tp_qh1
  · exact tp_qh2
  · exact hasTwoPathWeights_symm (two_paths_0_2 hc hq₁ hh₁ hq₂ hadj.symm h11 h21.symm
      (hq_pair hadj.symm) hw11 (by rw [Sym2.eq_swap]; exact hw21))
  · exact (hadj.ne rfl).elim
  · exact tp_2h1
  · exact tp_2h2
  · exact hasTwoPathWeights_symm tp_qh1
  · exact hasTwoPathWeights_symm tp_2h1
  · exact (hadj.ne rfl).elim
  · exact tp_hh
  · exact hasTwoPathWeights_symm tp_qh2
  · exact hasTwoPathWeights_symm tp_2h2
  · exact hasTwoPathWeights_symm tp_hh
  · exact (hadj.ne rfl).elim

private lemma escapingCore_adj_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {Vc : Finset V} {r u z : V}
    (h : EscapingCore G w Vc r) (hu : u ∈ Vc) (hz : z ∈ Vc) (hadj : G.Adj u z) :
    HasTwoPathWeights G w Vc u z := by
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, rfl, _, _, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, pr, hnd, rfl, _, hnq, hh₁₂, h11, h12, h21, h22, hpq₁, hpq₂, hnph₁, hnph₂,
      hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
      (fun e => hnd.1 (Or.inl e)) hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22
      (fun ha => (hnq ha).elim) hu hz hadj
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
      (fun e => hnd.1 (Or.inl e)) hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22
      (fun _ => hwq) hu hz hadj
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hq12 : q₁ ≠ q₂ := fun e => hnd.1 (Or.inl e)
    have hph1 : pr ≠ h₁ := fun e => hnd.2.2.1 (Or.inr e.symm)
    have tp_p1 : HasTwoPathWeights G w {q₁, q₂, h₁, h₂, pr} pr q₁ :=
      two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12 hph1
        hpq₁ hpq₂ h21 h11 hwp1 hwp2 hw21 hw11
    have tp_p2 : HasTwoPathWeights G w {q₁, q₂, h₁, h₂, pr} pr q₂ :=
      two_paths_pocket_root hc (by simp) (by simp) (by simp) (by simp) hq12.symm hph1
        hpq₂ hpq₁ h11 h21 hwp2 hwp1 hw11 hw21
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hz
    by_cases hup : u = pr
    · rw [hup] at hadj ⊢
      rcases hz with h | h | h | h | h <;> rw [h] at hadj ⊢
      · exact tp_p1
      · exact tp_p2
      · exact (hnph₁ hadj).elim
      · exact (hnph₂ hadj).elim
      · exact (hadj.ne rfl).elim
    · by_cases hzp : z = pr
      · rw [hzp] at hadj ⊢
        rcases hu with h | h | h | h | h <;> rw [h] at hadj ⊢
        · exact hasTwoPathWeights_symm tp_p1
        · exact hasTwoPathWeights_symm tp_p2
        · exact (hnph₁ hadj.symm).elim
        · exact (hnph₂ hadj.symm).elim
        · exact (hadj.ne rfl).elim
      · have hu4 : u = q₁ ∨ u = q₂ ∨ u = h₁ ∨ u = h₂ := by
          rcases hu with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hup h).elim
        have hz4 : z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
          rcases hz with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hzp h).elim
        exact core_bipartite_adj_two_paths hc (by simp) (by simp) (by simp) (by simp)
          hq12 hh₁₂ hwh h11 h12 h21 h22 hw11 hw12 hw21 hw22 (fun ha => (hnq ha).elim)
          hu4 hz4 hadj

private lemma pendant_leaf_to_core_two_paths {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {T Vc : Finset V} {r x₁ : V}
    {L : ℕ} {f : Fin (L + 1) → V} (hd : PendantDecomp G T Vc r L f)
    (htwo : HasTwoPathWeights G w Vc r x₁) :
    HasTwoPathWeights G w T (f ⟨L, Nat.lt_succ_self L⟩) x₁ := by
  rw [← hd.2.2.1] at htwo
  let idxL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have h0L : (0 : Fin (L + 1)).val ≤ idxL.val := by simp
  let M : G.Walk (f idxL) (f 0) := (tailPath hd 0 idxL h0L).reverse
  have hM : M.IsPath := tailPath_reverse_isPath hd 0 idxL h0L
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, h1V, h2V, hne⟩
  have build : ∀ {P : G.Walk (f 0) x₁}, P.IsPath → (∀ z ∈ P.support, z ∈ Vc) →
      (M.append P).IsPath ∧ ∀ z ∈ (M.append P).support, z ∈ T := by
    intro P hP hPV
    refine ⟨isPath_append_of_inter hM hP (fun z hzM hzP => ?_), fun z hz => ?_⟩
    · obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzM
      by_cases hk0 : k.val = 0
      · exact congrArg f (Fin.ext hk0)
      · exact (hd.2.2.2.1 k hk0 (hPV _ hzP)).elim
    · rw [Walk.mem_support_append_iff] at hz
      rcases hz with hzM | hzP
      · obtain ⟨k, _, rfl⟩ := (mem_tailPath_reverse_support hd 0 idxL h0L z).mp hzM
        exact tail_mem hd k
      · exact core_subset hd (hPV z hzP)
  obtain ⟨hp1, hs1⟩ := build hP₁ h1V
  obtain ⟨hp2, hs2⟩ := build hP₂ h2V
  refine ⟨M.append P₁, M.append P₂, hp1, hp2, hs1, hs2, ?_⟩
  simp only [edgePathWeight_append]
  exact fun e => hne (add_left_cancel e)

private lemma triangle_two_paths_to_y {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {m₀ : V → ℕ} {u₂ x' y' : V} {c' : ZMod 3}
    (hu₂x : G.Adj u₂ x') (hu₂y : G.Adj u₂ y') (hxy : G.Adj x' y')
    (hc : c' ≠ 0) (hwux : w s(u₂, x') = c') (hwuy : w s(u₂, y') = c')
    (hmu₂ : 1 ≤ m₀ u₂) (hmx : 1 ≤ m₀ x') :
    ∃ s_star ∈ ({u₂, x'} : Finset V), 1 ≤ m₀ s_star ∧
      HasTwoPathWeights G w {u₂, x', y'} s_star y' := by
  by_cases hw0 : w s(x', y') = 0
  · let P₁ : G.Walk x' y' := Walk.cons hxy Walk.nil
    let P₂ : G.Walk x' y' := Walk.cons hu₂x.symm (Walk.cons hu₂y Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hu₂y.isPath_toWalk, by simp [hu₂x.ne', hxy.ne]⟩
    refine ⟨x', by simp, hmx, P₁, P₂, hxy.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp
    · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · have hs : s(x', u₂) = s(u₂, x') := Sym2.eq_swap
      simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero]
      rw [hw0, hs, hwux, hwuy]; exact zmod3_zero_ne_2c hc
  · let P₁ : G.Walk u₂ y' := Walk.cons hu₂y Walk.nil
    let P₂ : G.Walk u₂ y' := Walk.cons hu₂x (Walk.cons hxy Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hxy.isPath_toWalk, by simp [hu₂x.ne, hu₂y.ne]⟩
    refine ⟨u₂, by simp, hmu₂, P₁, P₂, hu₂y.isPath_toWalk, hP₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl <;> simp
    · intro z hz; simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl <;> simp
    · simp only [P₁, P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero, hwux, hwuy]
      exact fun e => hw0 (add_left_cancel (e.symm.trans (add_zero c').symm))

private lemma degIn_T_p_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U T : Finset V} {x' y' p' : V}
    (hT_sub : T ⊆ U) (hT_conn : IsConnSet G T) (hT_card : 3 ≤ T.card)
    (hx'_notT : x' ∉ T) (hx'U : x' ∈ U) (hy'T : y' ∈ T) (hp'T : p' ∈ T) (hp'y : p' ≠ y')
    (hx'p : G.Adj x' p') (hy'_deg : degIn G T y' = 1)
    (hp'_degU : degIn G U p' = degIn G T p' + 1)
    (hx'_onlyT : ∀ z ∈ T, G.Adj x' z → z = y' ∨ z = p')
    (htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      G.Adj u a → G.Adj u b → G.Adj a b) :
    2 ≤ degIn G T p' := by
  by_contra! hlt
  have hcard_pos : 0 < ((T.erase y').erase p').card := by
    have h1 := Finset.card_erase_of_mem hy'T
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp'y, hp'T⟩)
    omega
  obtain ⟨z₃, hz₃E⟩ := Finset.card_pos.mp hcard_pos
  have hz₃_ne_p : z₃ ≠ p' := (Finset.mem_erase.mp hz₃E).1
  have hz₃_ne_y : z₃ ≠ y' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₃E)).1
  have hz₃T : z₃ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₃E)
  obtain ⟨W, hW, hWT⟩ := hT_conn.2 p' hp'T z₃ hz₃T
  cases W with
  | nil => exact hz₃_ne_p rfl
  | @cons _ r' _ hp'r W' =>
    have hr'T : r' ∈ T := hWT r' (List.mem_cons_of_mem _ W'.start_mem_support)
    have hpos : 1 ≤ degIn G T p' := Finset.card_pos.mpr ⟨r', Finset.mem_filter.mpr ⟨hr'T, hp'r⟩⟩
    have hd1 : degIn G T p' = 1 := by omega
    by_cases hry : r' = y'
    · subst hry
      obtain ⟨_, hp'_not⟩ := (Walk.cons_isPath_iff hp'r W').mp hW
      cases W' with
      | nil => exact hz₃_ne_y rfl
      | @cons _ w₂ _ hy'w₂ W'' =>
        obtain ⟨q₀, _, _, hy_only⟩ := exists_unique_neighbor_of_degIn_one hy'_deg
        have hqp : p' = q₀ := hy_only p' hp'T hp'r.symm
        have hqw : w₂ = q₀ := hy_only w₂ (hWT w₂ (by simp)) hy'w₂
        rw [hqp.trans hqw.symm] at hp'_not
        exact hp'_not (List.mem_cons_of_mem _ W''.start_mem_support)
    · have hnxr : ¬ G.Adj x' r' := fun ha => (hx'_onlyT r' hr'T ha).elim hry hp'r.ne'
      have hxr_ne : x' ≠ r' := fun e => hx'_notT (e ▸ hr'T)
      exact hnxr (htri_all p' (hT_sub hp'T) (by omega) x' hx'U r' (hT_sub hr'T)
        hxr_ne hx'p.symm hp'r)

private lemma c2_via_u2_xp {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U T : Finset V} {m₀ : V → ℕ}
    {u₂ x' p' b : V} (hT_sub : T ⊆ U) (hu₂U : u₂ ∈ U) (hx'U : x' ∈ U)
    (hu₂_notT : u₂ ∉ T) (hx'_notT : x' ∉ T) (hp'T : p' ∈ T) (hbT : b ∈ T)
    (hu₂x : G.Adj u₂ x') (hx'p : G.Adj x' p')
    (hmu₂ : 2 ≤ m₀ u₂) (hmb : 2 ≤ m₀ b) (htwo : HasTwoPathWeights G w T p' b) :
    ConfigC2 G w U m₀ := by
  rcases htwo with ⟨P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩
  let M : G.Walk u₂ p' := Walk.cons hu₂x (Walk.cons hx'p Walk.nil)
  have hu₂p : u₂ ≠ p' := fun e => hu₂_notT (by rwa [e])
  have hM : M.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hx'p.isPath_toWalk, by simp [hu₂x.ne, hu₂p]⟩
  have build : ∀ {P : G.Walk p' b}, P.IsPath → (∀ z ∈ P.support, z ∈ T) →
      (M.append P).IsPath ∧ ∀ z ∈ (M.append P).support, z ∈ U := by
    intro P hP hPT
    refine ⟨isPath_append_of_inter hM hP (fun z hzM hzP => ?_), fun z hz => ?_⟩
    · simp only [M, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzM
      rcases hzM with rfl | rfl | rfl
      · exact (hu₂_notT (hPT _ hzP)).elim
      · exact (hx'_notT (hPT _ hzP)).elim
      · rfl
    · rw [Walk.mem_support_append_iff] at hz
      rcases hz with hzM | hzP
      · simp only [M, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hzM
        rcases hzM with rfl | rfl | rfl
        · exact hu₂U
        · exact hx'U
        · exact hT_sub hp'T
      · exact hT_sub (hPT z hzP)
  obtain ⟨hp1, hs1⟩ := build hP₁ h1T
  obtain ⟨hp2, hs2⟩ := build hP₂ h2T
  refine ⟨u₂, hu₂U, b, hT_sub hbT, fun e => hu₂_notT (e ▸ hbT), hmu₂, hmb,
    M.append P₁, M.append P₂, hp1, hp2, hs1, hs2, ?_⟩
  simp only [edgePathWeight_append]
  exact fun e => hne (add_left_cancel e)

private lemma c3_via_adj_outside {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U T : Finset V} {m : V → ℕ}
    {x' p' b : V} (hT_sub : T ⊆ U) (hx'U : x' ∈ U) (hx'_notT : x' ∉ T) (hbT : b ∈ T)
    (hxp : G.Adj x' p') (hmx : 1 ≤ m x') (hmb : 1 ≤ m b)
    (hpaths : ∀ t : ZMod 3, ∃ P : G.Walk p' b,
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ T) ∧ edgePathWeight w P = t) :
    ConfigC3 G w U m := by
  refine ⟨x', hx'U, b, hT_sub hbT, fun e => hx'_notT (by rwa [e]), hmx, hmb, fun t => ?_⟩
  obtain ⟨P, hP, hPT, hwP⟩ := hpaths (t - w s(x', p'))
  have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
  refine ⟨Walk.cons hxp P, (Walk.cons_isPath_iff hxp P).mpr ⟨hP, hx'_notP⟩, ?_, ?_⟩
  · intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | h
    · exact hx'U
    · exact hT_sub (hPT z h)
  · rw [edgePathWeight_cons, hwP, add_sub_cancel]

private lemma card_quad_le_four {V : Type*} [DecidableEq V] (a b d e : V) :
    ({a, b, d, e} : Finset V).card ≤ 4 :=
  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
    (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (by simp)))))

private lemma deg2_triangle_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {u₂ : V}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hcard5 : 5 ≤ U.card)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      G.Adj u a → G.Adj u b → G.Adj a b)
    (hd2 : ∀ u ∈ U, 2 ≤ degIn G U u)
    (hu₂U : u₂ ∈ U) (hu₂_deg : degIn G U u₂ = 2)
    (hu₂_max : ∀ u ∈ U, m₀ u ≤ m₀ u₂) (hm₀_u₂ : 2 ≤ m₀ u₂)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hm₀_deg3 : ∀ u ∈ U, m₀ u = 1 → degIn G U u = 3) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hdeg_m₀ : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u := fun u hu => by have := hm₀_ge u hu; omega
  rcases two_conn_erase_reduce_to_stalled hIH hno hu₂U (h2conn u₂ hu₂U) (by omega)
      hu₂_max hdeg_m₀ with hA | hB | hC2 | hC3 | hEsc | hst
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr (Or.inl hC2))
  · exact Or.inr (Or.inr (Or.inr hC3))
  · rcases hEsc with ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, hU_eq, hu₂p, hnq, _, _, _, _, _, hpq₁, hpq₂, _⟩
    · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
    · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rw [← hu₂p] at hpq₁ hpq₂
      exact (hnq (htri_all u₂ hu₂U hu₂_deg q₁ (by simp [hU_eq]) q₂ (by simp [hU_eq])
        (fun e => hnd.1 (Or.inl e)) hpq₁ hpq₂)).elim
  · let S := U.erase u₂
    rcases hst with ⟨x', hx'S, y', hy'S, hxy_ne, hu₂x, hu₂y, hmx'1, hmy'1,
      c', hc', hwux, hwuy, _⟩
    have hx'U : x' ∈ U := Finset.mem_of_mem_erase hx'S
    have hy'U : y' ∈ U := Finset.mem_of_mem_erase hy'S
    have hxy : G.Adj x' y' := htri_all u₂ hu₂U hu₂_deg x' hx'U y' hy'U hxy_ne hu₂x hu₂y
    have honly_u2 : ∀ z ∈ U, G.Adj u₂ z → z = x' ∨ z = y' := by
      have hsub : ({x', y'} : Finset V) ⊆ U.filter (G.Adj u₂) := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx'U, hu₂x⟩
        · exact Finset.mem_filter.mpr ⟨hy'U, hu₂y⟩
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hxy_ne]; exact le_of_eq hu₂_deg)
      intro z hzU hadj
      have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
      rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
    have hx'_degS : degIn G S x' = 2 := by
      have h1 := hm₀_deg3 x' hx'U hmx'1; have h2 := degIn_eq_erase_add_ite G hu₂U hx'S
      simp only [hu₂x, ↓reduceIte] at h2; dsimp only [S]; omega
    have hy'_degS : degIn G S y' = 2 := by
      have h1 := hm₀_deg3 y' hy'U hmy'1; have h2 := degIn_eq_erase_add_ite G hu₂U hy'S
      simp only [hu₂y, ↓reduceIte] at h2; dsimp only [S]; omega
    let T := S.erase x'
    have hy'T : y' ∈ T := Finset.mem_erase.mpr ⟨hxy_ne.symm, hy'S⟩
    have hT_sub : T ⊆ U := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hu₂_notT : u₂ ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hx'_notT : x' ∉ T := fun h => (Finset.mem_erase.mp h).1 rfl
    have hT_conn : IsConnSet G T := by
      have hTeq : T = (U.erase x').erase u₂ := Finset.erase_right_comm
      rw [hTeq]
      refine isConnSet_erase_of_unique_adj (h2conn x' hx'U) (by rwa [← hTeq]) fun z hz hadj => ?_
      exact (honly_u2 z (Finset.mem_of_mem_erase hz) hadj).resolve_left (Finset.mem_erase.mp hz).1
    have hT_card : 3 ≤ T.card ∧ T.card < U.card := by
      dsimp only [T, S]
      have h1 := Finset.card_erase_of_mem hu₂U; have h2 := Finset.card_erase_of_mem hx'S; omega
    have hy'_degT : degIn G T y' = 1 := by
      have h1 := degIn_eq_erase_add_ite G hx'S hy'T
      change degIn G S y' = degIn G T y' + if G.Adj x' y' then 1 else 0 at h1
      simp only [hxy, ↓reduceIte] at h1; omega
    obtain ⟨p', hp'T, hp'y, hx'p, hx'_onlyT⟩ :
        ∃ p' ∈ T, p' ≠ y' ∧ G.Adj x' p' ∧ ∀ z ∈ T, G.Adj x' z → z = y' ∨ z = p' := by
      obtain ⟨p₁, q₁, hp1T, hq1T, hpq1, hxp1, hxq1, honlyS⟩ :=
        exists_two_neighbors_of_degIn_two hx'_degS
      rcases honlyS y' hy'S hxy with rfl | rfl
      · exact ⟨q₁, hq1T, hpq1.symm, hxq1, fun z hzT ha =>
          honlyS z (Finset.mem_of_mem_erase hzT) ha⟩
      · exact ⟨p₁, hp1T, hpq1, hxp1, fun z hzT ha =>
          (honlyS z (Finset.mem_of_mem_erase hzT) ha).symm⟩
    have hdeg_U_T : ∀ z ∈ T, z ≠ y' →
        degIn G U z = degIn G T z + if G.Adj x' z then 1 else 0 := by
      intro z hzT hzy
      have hzS : z ∈ S := Finset.mem_of_mem_erase hzT
      have hnu : ¬ G.Adj u₂ z := fun ha =>
        (honly_u2 z (hT_sub hzT) ha).elim (Finset.mem_erase.mp hzT).1 hzy
      have h1 := degIn_eq_erase_add_ite G hu₂U hzS
      simp only [hnu, ↓reduceIte, add_zero] at h1
      exact h1.trans (degIn_eq_erase_add_ite G hx'S hzT)
    have hp'_degU : degIn G U p' = degIn G T p' + 1 := by
      have h1 := hdeg_U_T p' hp'T hp'y; simp only [hx'p, ↓reduceIte] at h1; exact h1
    have hd2_T : ∀ z ∈ T, z ≠ y' → 2 ≤ degIn G T z := by
      intro z hzT hzy
      by_cases hzp : z = p'
      · rw [hzp]; exact degIn_T_p_ge_two hT_sub hT_conn hT_card.1 hx'_notT hx'U hy'T hp'T hp'y
          hx'p hy'_degT hp'_degU hx'_onlyT htri_all
      · have hnx : ¬ G.Adj x' z := fun ha => (hx'_onlyT z hzT ha).elim hzy hzp
        have h1 := hdeg_U_T z hzT hzy; simp only [hnx, ↓reduceIte, add_zero] at h1
        rw [← h1]; exact hd2 z (hT_sub hzT)
    obtain ⟨s_star, hs_mem, hms_star, htp_star⟩ :=
      triangle_two_paths_to_y hu₂x hu₂y hxy hc' hwux hwuy (by omega) (le_of_eq hmx'1.symm)
    have glue_y : ∀ {b : V}, b ∈ T → 1 ≤ m₀ b →
        HasTwoPathWeights G w T y' b → ConfigC3 G w U m₀ := by
      intro b hbT hmb htp
      have hS1_sub : ({u₂, x', y'} : Finset V) ⊆ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hinter : ∀ z, z ∈ ({u₂, x', y'} : Finset V) → z ∈ T → z = y' := fun z hz1 hzT => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl | rfl
        · exact (hu₂_notT hzT).elim
        · exact (hx'_notT hzT).elim
        · rfl
      have hs_in : s_star ∈ ({u₂, x', y'} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem ⊢
        exact hs_mem.elim Or.inl (Or.inr ∘ Or.inl)
      have hs_ne_b : s_star ≠ b := by
        intro e; rw [e] at hs_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        exact hs_mem.elim (fun h => hu₂_notT (by rwa [← h])) (fun h => hx'_notT (by rwa [← h]))
      exact glue_two_paths_configC3 hS1_sub hT_sub hinter hs_in hbT hs_ne_b hms_star hmb
        htp_star htp
    let ms : V → ℕ := fun z => 4 - degIn G T z
    have hms_other : ∀ z ∈ T, z ≠ y' → z ≠ p' → ms z ≤ m₀ z := fun z hzT hzy hzp => by
      have hnx : ¬ G.Adj x' z := fun ha => (hx'_onlyT z hzT ha).elim hzy hzp
      have h1 := hdeg_U_T z hzT hzy; simp only [hnx, ↓reduceIte, add_zero] at h1
      dsimp only [ms]; rw [← h1]; exact hm₀_ge z (hT_sub hzT)
    have hm₀_ge1 : ∀ z ∈ T, 1 ≤ ms z → z ≠ p' → 1 ≤ m₀ z := fun z hzT hms1 hzp => by
      by_cases hzy : z = y'
      · rw [hzy]; exact le_of_eq hmy'1.symm
      · exact le_trans hms1 (hms_other z hzT hzy hzp)
    have hm₀_ge1_of_ms2 : ∀ z ∈ T, 2 ≤ ms z → 1 ≤ m₀ z := fun z hzT hms2 => by
      by_cases hzp : z = p'
      · rw [hzp]; dsimp only [ms] at hms2; rw [hzp] at hms2
        have h := hm₀_ge p' (hT_sub hp'T); omega
      · exact hm₀_ge1 z hzT (by omega) hzp
    rcases hIH T ms hT_card.2 hT_conn (fun z _ => by dsimp only [ms]; omega) with
      ⟨a, haT, ha4⟩ | ⟨a, haT, b, hbT, hab, ha3, hb3⟩ |
      ⟨a, haT, b, hbT, hab, ha2, hb2, P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩ |
      ⟨a, haT, b, hbT, hab, ha1, hb1, hpaths⟩ | ⟨Vc, r, L, f, hcore, hd⟩
    · dsimp only [ms] at ha4
      by_cases hay : a = y'
      · rw [hay, hy'_degT] at ha4; omega
      · have := hd2_T a haT hay; omega
    · dsimp only [ms] at ha3 hb3
      have hay : a = y' := by by_contra h; have := hd2_T a haT h; omega
      have hby : b = y' := by by_contra h; have := hd2_T b hbT h; omega
      exact (hab (hay.trans hby.symm)).elim
    · have htp : HasTwoPathWeights G w T a b := ⟨P₁, P₂, hP₁, hP₂, h1T, h2T, hne⟩
      by_cases hay : a = y'
      · rw [hay] at htp; exact Or.inr (Or.inr (Or.inr (glue_y hbT (hm₀_ge1_of_ms2 b hbT hb2) htp)))
      · by_cases hby : b = y'
        · rw [hby] at htp
          exact Or.inr (Or.inr (Or.inr
            (glue_y haT (hm₀_ge1_of_ms2 a haT ha2) (hasTwoPathWeights_symm htp))))
        · by_cases hap : a = p'
          · rw [hap] at htp
            exact Or.inr (Or.inr (Or.inl (c2_via_u2_xp hT_sub hu₂U hx'U hu₂_notT hx'_notT
              hp'T hbT hu₂x hx'p hm₀_u₂ (le_trans hb2 (hms_other b hbT hby (hap ▸ hab.symm))) htp)))
          · by_cases hbp : b = p'
            · rw [hbp] at htp
              exact Or.inr (Or.inr (Or.inl (c2_via_u2_xp hT_sub hu₂U hx'U hu₂_notT hx'_notT hp'T
                haT hu₂x hx'p hm₀_u₂ (le_trans ha2 (hms_other a haT hay (hbp ▸ hab)))
                (hasTwoPathWeights_symm htp))))
            · exact Or.inr (Or.inr (Or.inl ⟨a, hT_sub haT, b, hT_sub hbT, hab,
                le_trans ha2 (hms_other a haT hay hap), le_trans hb2 (hms_other b hbT hby hbp),
                P₁, P₂, hP₁, hP₂, fun z hz => hT_sub (h1T z hz),
                fun z hz => hT_sub (h2T z hz), hne⟩))
    · by_cases hap : a = p'
      · subst hap
        by_cases hby : b = y'
        · subst hby
          obtain ⟨P, hP, hPT, hwP⟩ := hpaths (-(w s(x', a) + w s(b, x')))
          have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
          have hcyc := cons_concat_isCycle hP hab hx'_notP hx'p hxy.symm
          have hsum : ((Walk.cons hx'p (P.concat hxy.symm)).edges.map w).sum = 0 := by
            rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
          exact (hno x' _ hcyc hsum).elim
        · exact Or.inr (Or.inr (Or.inr (c3_via_adj_outside hT_sub hx'U hx'_notT hbT hx'p
            (le_of_eq hmx'1.symm) (le_trans hb1 (hms_other b hbT hby hab.symm)) hpaths)))
      · by_cases hbp : b = p'
        · subst hbp
          by_cases hay : a = y'
          · subst hay
            obtain ⟨P, hP, hPT, hwP⟩ := hpaths (-(w s(x', a) + w s(b, x')))
            have hx'_notP : x' ∉ P.support := fun hm => hx'_notT (hPT x' hm)
            have hcyc := cons_concat_isCycle hP hab hx'_notP hxy hx'p.symm
            have hsum : ((Walk.cons hxy (P.concat hx'p.symm)).edges.map w).sum = 0 := by
              rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
            exact (hno x' _ hcyc hsum).elim
          · refine Or.inr (Or.inr (Or.inr (c3_via_adj_outside hT_sub hx'U hx'_notT haT hx'p
              (le_of_eq hmx'1.symm) (le_trans ha1 (hms_other a haT hay hab)) fun t => ?_)))
            obtain ⟨P, hP, hPT, hwP⟩ := hpaths t
            exact ⟨P.reverse, hP.reverse,
              fun z hz => hPT z (by simpa [Walk.support_reverse] using hz),
              by rw [edgePathWeight_reverse, hwP]⟩
        · refine Or.inr (Or.inr (Or.inr ⟨a, hT_sub haT, b, hT_sub hbT, hab,
            hm₀_ge1 a haT ha1 hap, hm₀_ge1 b hbT hb1 hbp, fun t => ?_⟩))
          obtain ⟨P, hP, hPT, hwP⟩ := hpaths t
          exact ⟨P, hP, fun z hz => hT_sub (hPT z hz), hwP⟩
    · by_cases hL0 : L = 0
      · subst hL0
        have := escapingCore_minDeg_ge_two (pendantDecomp_zero_eq hd ▸ hcore) y' hy'T; omega
      · have hL1 : 1 ≤ L := by omega
        let leaf := f ⟨L, Nat.lt_succ_self L⟩
        obtain ⟨hleafT, hleaf_notV, hleaf_deg⟩ := degIn_leaf_eq_one hL1 hd
        change leaf ∈ T at hleafT; change leaf ∉ Vc at hleaf_notV
        change degIn G T leaf = 1 at hleaf_deg
        have hleaf_eq : leaf = y' := by by_contra hne; have := hd2_T leaf hleafT hne; omega
        obtain ⟨x₁, hx₁V, hx₁r, hx₁p, hx₁_deg, htp_core⟩ :=
          escapingCore_exists_nonroot_avoid hcore p'
        have hx₁T : x₁ ∈ T := core_subset hd hx₁V
        have hx₁y : x₁ ≠ y' := fun e => hleaf_notV (by rwa [hleaf_eq, ← e])
        have hdeg_x1 : degIn G T x₁ ≤ 3 := by rwa [degIn_core_nonroot hd hx₁V hx₁r]
        have hm₀_x1 : 1 ≤ m₀ x₁ := le_trans (by dsimp only [ms]; omega)
          (hms_other x₁ hx₁T hx₁y hx₁p)
        have htp_T : HasTwoPathWeights G w T y' x₁ := by
          rw [← hleaf_eq]; exact pendant_leaf_to_core_two_paths hd htp_core
        exact Or.inr (Or.inr (Or.inr (glue_y hx₁T hm₀_x1 htp_T)))

/-! ## 9. Minimum-Degree-3 Discharge and Main Theorem -/

private lemma three_adj_degIn_ge_three {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V} {u a b e : V}
    (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hua : H.Adj u a) (hub : H.Adj u b) (hue : H.Adj u e) : 3 ≤ degIn H S u := by
  have hsub : ({a, b, e} : Finset V) ⊆ S.filter (H.Adj u) := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hua⟩
    · exact Finset.mem_filter.mpr ⟨hb, hub⟩
    · exact Finset.mem_filter.mpr ⟨he, hue⟩
  have hc3 : ({a, b, e} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hae]), Finset.card_pair hbe]
  unfold degIn
  exact hc3 ▸ Finset.card_le_card hsub

private lemma dropP_core_close {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {apex p q d q₁ q₂ h₁ h₂ : V} (hpq : p ≠ q) {c' : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc' : c' ≠ 0)
    (hapexU : apex ∈ U) (hap : G.Adj apex p) (haq : G.Adj apex q) (had : G.Adj apex d)
    (hnd : ([q₁, q₂, h₁, h₂, d] : List V).Nodup)
    (hapex_not : apex ∉ ([q₁, q₂, h₁, h₂, d] : List V))
    (hlU : ∀ z ∈ ([q₁, q₂, h₁, h₂, d] : List V), z ∈ U)
    (hp4 : p ∈ ([q₁, q₂, h₁, h₂] : List V)) (hq4 : q ∈ ([q₁, q₂, h₁, h₂] : List V))
    (hG'_adj : ∀ i < 5, ∀ j < 5, i ≠ j →
      (corePSW i j < 3 →
        (restrictAddEdge G (U.erase apex) p q hpq).Adj
          (nthV apex [q₁, q₂, h₁, h₂, d] i) (nthV apex [q₁, q₂, h₁, h₂, d] j) ∧
        addEdgeWeight w p q (w s(p, apex) + w s(apex, q))
          s(nthV apex [q₁, q₂, h₁, h₂, d] i, nthV apex [q₁, q₂, h₁, h₂, d] j) =
          c' * (corePSW i j : ZMod 3)) ∧
      (corePSW i j = 3 →
        ¬ (restrictAddEdge G (U.erase apex) p q hpq).Adj
          (nthV apex [q₁, q₂, h₁, h₂, d] i) (nthV apex [q₁, q₂, h₁, h₂, d] j)))
    (hm1_all : ∀ z ∈ ([q₁, q₂, h₁, h₂, d, apex] : List V), 1 ≤ m₀ z) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let l := [q₁, q₂, h₁, h₂, d]
  obtain ⟨pi, hpi4', hpi_eq4⟩ := mem_list_idx apex hp4
  obtain ⟨qi, hqi4', hqi_eq4⟩ := mem_list_idx apex hq4
  have hpi4 : pi < 4 := by simpa using hpi4'
  have hqi4 : qi < 4 := by simpa using hqi4'
  have hpi5 : pi < 5 := by omega
  have hqi5 : qi < 5 := by omega
  have hpi_eq : nthV apex l pi = p := (nthV_append_left apex hpi4').trans hpi_eq4
  have hqi_eq : nthV apex l qi = q := (nthV_append_left apex hqi4').trans hqi_eq4
  have hpq_ne : pi ≠ qi := fun e => hpq (hpi_eq ▸ hqi_eq ▸ congrArg (nthV apex l) e)
  have hG'pq :
      (restrictAddEdge G (U.erase apex) p q hpq).Adj (nthV apex l pi) (nthV apex l qi) := by
    rw [hpi_eq, hqi_eq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcs_ne3 : corePSW pi qi ≠ 3 := fun e => (hG'_adj pi hpi5 qi hqi5 hpq_ne).2 e hG'pq
  have hcs_lt3 : corePSW pi qi < 3 := by
    have hle : corePSW pi qi ≤ 3 := by
      match pi, qi with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
    omega
  have hw'_pq : addEdgeWeight w p q (w s(p, apex) + w s(apex, q)) s(p, q) =
      c' * (corePSW pi qi : ZMod 3) := by
    have h1 := ((hG'_adj pi hpi5 qi hqi5 hpq_ne).1 hcs_lt3).2
    rwa [hpi_eq, hqi_eq] at h1
  let w1 := (c' * w s(p, apex)).val
  let w2 := (c' * w s(apex, q)).val
  let w3 := (c' * w s(d, apex)).val
  have hw_mod : (w1 + w2) % 3 = corePSW pi qi := by
    refine nat_lt3_eqSW (Nat.mod_lt _ (by decide)) hcs_lt3 ?_
    rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add]
    have hadd : w s(p, apex) + w s(apex, q) = c' * (corePSW pi qi : ZMod 3) := by
      simpa [addEdgeWeight] using hw'_pq
    rw [hadd, zmod3_inv_mulSW hc']
  let vtx := nthV apex (l ++ [apex])
  have hnd_all : (l ++ [apex]).Nodup := nodup_snocV hnd hapex_not
  have hinj : ∀ i < 6, ∀ j < 6, vtx i = vtx j → i = j := fun i hi j hj heq =>
    nthV_inj apex hnd_all i (by simpa [l] using hi) j (by simpa [l] using hj) heq
  have hvtxU : ∀ k < 6, vtx k ∈ U := fun k hk => by
    dsimp only [vtx]
    have hm := nthV_mem apex (l := l ++ [apex]) (by simpa [l] using hk)
    rw [List.mem_append, List.mem_singleton] at hm
    exact hm.elim (hlU _) (fun e => e.symm ▸ hapexU)
  have vtx_lt : ∀ k < 5, vtx k = nthV apex l k := fun k hk =>
    nthV_append_left apex (by simpa [l] using hk)
  have vtx_4 : vtx 4 = d := rfl
  have vtx_5 : vtx 5 = apex := rfl
  have hbeq_pq : Nat.beq pi qi = false := by
    cases h : Nat.beq pi qi
    · rfl
    · exact (hpq_ne (Nat.beq_eq.mp h)).elim
  have hbeq_cs : Nat.beq (corePSW pi qi) 3 = false := by
    cases h : Nat.beq (corePSW pi qi) 3
    · rfl
    · exact (hcs_ne3 (Nat.beq_eq.mp h)).elim
  have hcov := (allN4_iff _).mp ((allN4_iff _).mp dropP_ok pi hpi4) qi hqi4
  rw [hbeq_pq, hbeq_cs, Bool.false_or, Bool.false_or] at hcov
  have h2 := (allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp hcov
    w1 (ZMod.val_lt _)) w2 (ZMod.val_lt _)) w3 (ZMod.val_lt _)
  have hm_mod : Nat.beq (Nat.mod (Nat.add w1 w2) 3) (corePSW pi qi) = true :=
    Nat.beq_eq.mpr hw_mod
  rw [hm_mod] at h2
  have hm_le : ∀ k < 6, mDropP k ≤ m₀ (vtx k) := fun k hk => by
    match k with
    | 0 => exact hm1_all q₁ (by simp)
    | 1 => exact hm1_all q₂ (by simp)
    | 2 => exact hm1_all h₁ (by simp)
    | 3 => exact hm1_all h₂ (by simp)
    | 4 => exact hm1_all d (by simp)
    | 5 => exact hm1_all apex (by simp)
  refine sound_checkSW_list hno hc' hinj hvtxU hm_le (fun i hi j hj hlt => ?_) witsDropP_v
    (by simpa using h2)
  unfold dropPSpec at hlt ⊢
  split_ifs at hlt ⊢ with hb1 hb2 hb3 hb4 hb5
  · rcases pair_beq_iff.mp hb1 with ⟨hip, hj5⟩ | ⟨hi5, hjp⟩
    · rw [hip, hj5, vtx_lt pi hpi5, hpi_eq, vtx_5]
      exact ⟨hap.symm, by simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hi5, hjp, vtx_5, vtx_lt pi hpi5, hpi_eq]
      refine ⟨hap, ?_⟩
      rw [Sym2.eq_swap]; simp only [w1, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · rcases pair_beq_iff.mp hb2 with ⟨hiq, hj5⟩ | ⟨hi5, hjq⟩
    · rw [hiq, hj5, vtx_lt qi hqi5, hqi_eq, vtx_5]
      refine ⟨haq.symm, ?_⟩
      rw [Sym2.eq_swap]; simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
    · rw [hi5, hjq, vtx_5, vtx_lt qi hqi5, hqi_eq]
      exact ⟨haq, by simp only [w2, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
  · rcases pair_beq_iff.mp hb3 with ⟨hi4, hj5⟩ | ⟨hi5, hj4⟩
    · rw [hi4, hj5, vtx_4, vtx_5]
      exact ⟨had.symm, by simp only [w3, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm⟩
    · rw [hi5, hj4, vtx_5, vtx_4]
      refine ⟨had, ?_⟩
      rw [Sym2.eq_swap]; simp only [w3, ZMod.natCast_zmod_val]; exact (zmod3_inv_mulSW hc').symm
  · omega
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb5
    have hi5 : i < 5 := by omega
    have hj5 : j < 5 := by omega
    have hij : i ≠ j := fun e => by
      subst e
      have hd_eq : corePSW i i = 3 := by match i with | 0 | 1 | 2 | 3 | 4 => rfl
      omega
    have hnot_pq : ¬ ((i = pi ∧ j = qi) ∨ (i = qi ∧ j = pi)) := fun hp => hb4 (pair_beq_iff.mpr hp)
    obtain ⟨hG'ij, hw'ij⟩ := (hG'_adj i hi5 j hj5 hij).1 hlt
    rw [← vtx_lt i hi5, ← vtx_lt j hj5] at hG'ij hw'ij
    have hsym_ne : s(vtx i, vtx j) ≠ s(p, q) := by
      rw [← hpi_eq, ← hqi_eq, ← vtx_lt pi hpi5, ← vtx_lt qi hqi5, ne_eq, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot_pq (Or.inl ⟨hinj i hi pi (by omega) h1, hinj j hj qi (by omega) h2⟩)
      · exact hnot_pq (Or.inr ⟨hinj i hi qi (by omega) h1, hinj j hj pi (by omega) h2⟩)
    have hGij : G.Adj (vtx i) (vtx j) := by
      rcases hG'ij with ⟨_, _, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hsym_ne (by rw [h1, h2])).elim
      · exact (hsym_ne (by rw [h1, h2, Sym2.eq_swap])).elim
    simp only [addEdgeWeight, hsym_ne, ↓reduceIte] at hw'ij
    exact ⟨hGij, hw'ij⟩
  · omega

private lemma one_leg_drop_discharge
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ} {apex p q d : V} (hpq : p ≠ q)
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u)
    (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hapexU : apex ∈ U) (hS_conn : IsConnSet G (U.erase apex))
    (hpS : p ∈ U.erase apex) (hqS : q ∈ U.erase apex) (hdS : d ∈ U.erase apex)
    (hpd : p ≠ d) (hqd : q ≠ d)
    (hap : G.Adj apex p) (haq : G.Adj apex q) (had : G.Adj apex d)
    (honly_apex : ∀ z ∈ U, G.Adj apex z → z = p ∨ z = q ∨ z = d)
    (hnadj_pq : ¬ G.Adj p q) (hd_deg3 : degIn G U d = 3) (hapex_deg3 : degIn G U apex = 3) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  let S := U.erase apex
  let R : G.Walk p q := Walk.cons hap.symm (Walk.cons haq Walk.nil)
  have hR : R.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨haq.isPath_toWalk, by simp [hap.ne.symm, hpq]⟩
  have hwR : edgePathWeight w R = w s(p, apex) + w s(apex, q) := by simp [R]
  have hRU : ∀ z ∈ R.support, z ∈ U := fun z hz => by
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_of_mem_erase hpS
    · exact hapexU
    · exact Finset.mem_of_mem_erase hqS
  have hRS : ∀ z ∈ R.support, z ∈ S → z = p ∨ z = q := fun z hz hzS => by
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact ((Finset.mem_erase.mp hzS).1 rfl).elim
    · exact Or.inr rfl
  let H := restrictAddEdge G S p q hpq
  have hno' := noZeroEdgeCycle_restrictAddEdge hpq hno hpS hqS hnadj_pq hR hRS
  have hconn' := isConnSet_restrictAddEdge hpq hS_conn
  have hS_lt : S.card < U.card := by
    dsimp only [S]
    have her := Finset.card_erase_of_mem hapexU
    have hpos := Finset.card_pos.mpr ⟨apex, hapexU⟩; omega
  have hd_degH : degIn H S d = 2 := by
    have h1 : degIn H S d = degIn G S d :=
      degIn_restrictAddEdge_other (G := G) hpq hdS hpd.symm hqd.symm
    have h2 := degIn_eq_erase_add_ite G hapexU hdS
    change degIn G U d = degIn G S d + if G.Adj apex d then 1 else 0 at h2
    simp only [had, ↓reduceIte] at h2; omega
  have hother_degH : ∀ u ∈ S, u ≠ d → degIn H S u = degIn G U u := fun u hu hud => by
    have huU : u ∈ U := Finset.mem_of_mem_erase hu
    have hdegU := degIn_eq_erase_add_ite G hapexU hu
    change degIn G U u = degIn G S u + if G.Adj apex u then 1 else 0 at hdegU
    by_cases h1 : u = p
    · rw [h1] at hdegU ⊢
      dsimp only [H, S] at hdegU ⊢
      rw [degIn_restrictAddEdge_left hpq hpS hqS hnadj_pq, hdegU]
      simp [hap]
    · by_cases h2 : u = q
      · rw [h2] at hdegU ⊢
        dsimp only [H, S] at hdegU ⊢
        rw [degIn_restrictAddEdge_right hpq hpS hqS hnadj_pq, hdegU]
        simp [haq]
      · have hn : ¬ G.Adj apex u := fun ha => by
          rcases honly_apex u huU ha with hp | hq | hd_eq
          · exact h1 hp
          · exact h2 hq
          · exact hud hd_eq
        dsimp only [H]
        rw [degIn_restrictAddEdge_other hpq hu h1 h2, hdegU]
        simp [hn]
  have hd3_other : ∀ u ∈ S, u ≠ d → 3 ≤ degIn H S u := fun u hu hud => by
    rw [hother_degH u hu hud]; exact hd3 u (Finset.mem_of_mem_erase hu)
  have hd2_H : ∀ u ∈ S, 2 ≤ degIn H S u := fun u hu => by
    by_cases hud : u = d
    · rw [hud, hd_degH]
    · exact le_trans (by decide) (hd3_other u hu hud)
  let ms : V → ℕ := fun u => 4 - degIn H S u
  have hms_le2 : ∀ u ∈ S, ms u ≤ 2 := fun u hu => by have := hd2_H u hu; dsimp only [ms]; omega
  rcases hIH H (addEdgeWeight w p q (edgePathWeight w R)) S ms hS_lt hno' hconn'
      (fun u _ => by dsimp only [ms]; omega) with
    ⟨a, haS, ha4⟩ | ⟨a, haS, _, _, _, ha3, _⟩ |
    ⟨a, haS, b, hbS, hab, ha2, hb2, _⟩ | ⟨a, haS, b, hbS, hab, ha1, hb1, hpaths⟩ |
    ⟨Vc, r, L, f, hcore, hd⟩
  · have := hms_le2 a haS; omega
  · have := hms_le2 a haS; omega
  · have had_eq : a = d := by
      by_contra h; have := hd3_other a haS h; dsimp only [ms] at ha2; omega
    have hbd_eq : b = d := by
      by_contra h; have := hd3_other b hbS h; dsimp only [ms] at hb2; omega
    exact (hab (had_eq.trans hbd_eq.symm)).elim
  · let ms1 : V → ℕ := fun u => if u = d then 1 else ms u
    have hms1_le : ∀ u ∈ S, ms1 u ≤ m₀ u := fun u hu => by
      dsimp only [ms1]; split_ifs with hud
      · rw [hud]; have := hm₀_ge d (Finset.mem_of_mem_erase hdS); omega
      · dsimp only [ms]; rw [hother_degH u hu hud]; exact hm₀_ge u (Finset.mem_of_mem_erase hu)
    refine lift_ABC2C3_restrictAddEdge (w := w) hpq (Finset.erase_subset apex U)
      hpS hqS hnadj_pq hR hRU hRS hms1_le (Or.inr (Or.inr (Or.inr ?_)))
    exact ⟨a, haS, b, hbS, hab, by dsimp only [ms1]; split_ifs <;> omega,
      by dsimp only [ms1]; split_ifs <;> omega, hpaths⟩
  · have hVc : Vc = S := (no_pendant_pos_of_minDeg_two hd2_H hd).symm; subst hVc
    have hd3_core := escapingCore_degIn_le_three hcore
    rw [hwR] at hcore
    rcases hcore with
      ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hnq, _⟩ |
      ⟨q₁, q₂, h₁, h₂, hnd, hS_eq, _, hq₁₂, hh₁₂, h11, h12, h21, h22, _⟩ |
      ⟨q₁, q₂, h₁, h₂, pr, hnd, hS_eq, _, hnq, hh₁₂, h11, h12, h21, h22,
        hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c', hc', hw11, hw12, hw21, hw22⟩
    · have hq1_le : degIn H S q₁ ≤ 2 :=
        degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
        obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz; rw [hS_eq] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl
        · exact (H.loopless.irrefl _ hadj).elim
        · exact (hnq hadj).elim
        · simp
        · simp
      have hq2_le : degIn H S q₂ ≤ 2 :=
        degIn_le_two_of_sub_pair H (a := h₁) (b := h₂) fun z hz => by
        obtain ⟨hzS, hadj⟩ := Finset.mem_filter.mp hz; rw [hS_eq] at hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl
        · exact (hnq hadj.symm).elim
        · exact (H.loopless.irrefl _ hadj).elim
        · simp
        · simp
      have hq1_d : q₁ = d := by
        by_contra h; have := hd3_other q₁ (by simp [hS_eq]) h; omega
      have hq2_d : q₂ = d := by
        by_contra h; have := hd3_other q₂ (by simp [hS_eq]) h; omega
      simp only [List.nodup_cons, List.mem_cons] at hnd
      exact (hnd.1 (Or.inl (hq1_d.trans hq2_d.symm))).elim
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      have hd_in : d ∈ ({q₁, q₂, h₁, h₂} : Finset V) := hS_eq ▸ hdS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
      have hd_ge3 : 3 ≤ degIn H S d := by
        rcases hd_in with rfl | rfl | rfl | rfl
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            h21.ne h22.ne hh₁₂.ne hq₁₂ h11 h12
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            h11.ne h12.ne hh₁₂.ne hq₁₂.symm h21 h22
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            hq₁₂.ne h12.ne h22.ne h11.symm h21.symm hh₁₂
        · exact three_adj_degIn_ge_three (by simp [hS_eq]) (by simp [hS_eq]) (by simp [hS_eq])
            hq₁₂.ne h11.ne h21.ne h12.symm h22.symm hh₁₂.symm
      omega
    · have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
      have hq12 : q₁ ≠ q₂ := fun e => hnd'.1 (Or.inl e)
      have hh1p : h₁ ≠ pr := fun e => hnd'.2.2.1 (Or.inr e)
      have hh2p : h₂ ≠ pr := hnd'.2.2.2.1
      have hd_pr : d = pr := by
        have hq1S : q₁ ∈ S := by simp [hS_eq]
        have hq2S : q₂ ∈ S := by simp [hS_eq]
        have hh1S : h₁ ∈ S := by simp [hS_eq]
        have hh2S : h₂ ∈ S := by simp [hS_eq]
        have hprS : pr ∈ S := by simp [hS_eq]
        have hd_in : d ∈ ({q₁, q₂, h₁, h₂, pr} : Finset V) := hS_eq ▸ hdS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
        rcases hd_in with h | h | h | h | h
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hh1S hh2S hprS hh₁₂.ne hh1p hh2p h11 h12 hpq₁.symm
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hh1S hh2S hprS hh₁₂.ne hh1p hh2p h21 h22 hpq₂.symm
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hq1S hq2S hh2S hq12 h12.ne h22.ne h11.symm h21.symm hh₁₂
          omega
        · rw [h] at hd_degH
          have := three_adj_degIn_ge_three hq1S hq2S hh1S hq12 h11.ne h21.ne
            h12.symm h22.symm hh₁₂.symm
          omega
        · exact h
      rw [← hd_pr] at hnd hS_eq hpq₁ hpq₂ hnph₁ hnph₂ hwp1 hwp2
      have mem_l : ∀ z, z ∈ S ↔ z ∈ ([q₁, q₂, h₁, h₂, d] : List V) := fun z => by simp [hS_eq]
      have hp4 : p ∈ ([q₁, q₂, h₁, h₂] : List V) := by
        have hpL := (mem_l p).mp hpS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL ⊢
        exact hpL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h =>
          h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr)
            fun h => (hpd h).elim
      have hq4 : q ∈ ([q₁, q₂, h₁, h₂] : List V) := by
        have hqL := (mem_l q).mp hqS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqL ⊢
        exact hqL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h =>
          h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr)
            fun h => (hqd h).elim
      have hm1_S : ∀ z ∈ S, 1 ≤ m₀ z := fun z hzS => by
        by_cases hzd : z = d
        · rw [hzd]; have := hm₀_ge d (Finset.mem_of_mem_erase hdS); omega
        · have h1 := hd3_core z hzS
          have h2 := hother_degH z hzS hzd
          have h3 := hm₀_ge z (Finset.mem_of_mem_erase hzS); omega
      have hm1_all : ∀ z ∈ ([q₁, q₂, h₁, h₂, d, apex] : List V), 1 ≤ m₀ z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with h | h | h | h | h | h <;> rw [h]
        · exact hm1_S q₁ (by simp [hS_eq])
        · exact hm1_S q₂ (by simp [hS_eq])
        · exact hm1_S h₁ (by simp [hS_eq])
        · exact hm1_S h₂ (by simp [hS_eq])
        · exact hm1_S d hdS
        · have := hm₀_ge apex hapexU; omega
      rcases dropP_core_close hpq hno hc' hapexU hap haq had hnd
          (fun hm => (Finset.mem_erase.mp ((mem_l apex).mpr hm)).1 rfl)
          (fun z hz => Finset.mem_of_mem_erase ((mem_l z).mpr hz)) hp4 hq4
          (coreP_H_adj hnq hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2 hnph₁ hnph₂ h11 h12 h21 h22
            hw11 hw12 hw21 hw22) hm1_all with hC2 | hC3
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr hC3))

private def diam5Spec (d wx wy wa wua i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 | 1, 0 => 1
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => d
  | 1, 3 | 3, 1 => wx
  | 2, 3 | 3, 2 => wy
  | 1, 4 | 4, 1 => wa
  | 3, 4 | 4, 3 => wua
  | _, _ => 3

private def mDiam5 : ℕ → ℕ | 0 | 1 | 2 => 1 | _ => 0

private def witsDiam5 : List SubWit := [
  .zeroCyc 1 3 [4, 3], .zeroCyc 0 1 [2, 3, 4, 1], .zeroCyc 0 1 [3, 4, 1],
  .zeroCyc 0 1 [2, 3, 1], .zeroCyc 0 2 [3, 2], .zeroCyc 0 1 [3, 1],
  .cfgC3 1 2 [3, 2] [4, 3, 0, 2] [0, 2],
  .cfgC3 1 2 [4, 3, 2] [3, 0, 2] [0, 2],
  .cfgC3 1 2 [3, 2] [0, 3, 2] [0, 2]
]

private theorem witsDiam5_v : witsDiam5.all (validSW 5) = true := by decide +kernel

private def diam5Surv (d wx wy wa wua : ℕ) : Bool :=
  (Nat.beq wx 1 && Nat.beq wy 1 && (Nat.beq d 0 || Nat.beq d 2) &&
    Nat.beq (Nat.mod (Nat.add wa wua) 3) 1) ||
  (Nat.beq wx 2 && Nat.beq wy 0)

private theorem diam5_ok :
    (allN3 fun d => allN3 fun wx => allN3 fun wy => allN3 fun wa => allN3 fun wua =>
      diam5Surv d wx wy wa wua ||
        witsDiam5.any (checkSW (diam5Spec d wx wy wa wua) mDiam5)) = true := by
  decide +kernel

private lemma val_eq_mulSW {c x : ZMod 3} (hc : c ≠ 0) {k : ℕ} (h : (c * x).val = k) :
    x = c * (k : ZMod 3) := by
  rw [← h, ZMod.natCast_zmod_val, zmod3_inv_mulSW hc]

private lemma mul_cast0_eqSW (c : ZMod 3) : c * ((0 : ℕ) : ZMod 3) = 0 := by
  revert c; decide +kernel

private lemma mul_cast1_eqSW (c : ZMod 3) : c * ((1 : ℕ) : ZMod 3) = c := by
  revert c; decide +kernel

private lemma mul_cast2_eqSW (c : ZMod 3) : c * ((2 : ℕ) : ZMod 3) = 2 * c := by
  revert c; decide +kernel

private lemma diam5_force {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {v x y u₃ a₁ : V} {c : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hnd : ([v, x, y, u₃, a₁] : List V).Nodup)
    (hlU : ∀ z ∈ ([v, x, y, u₃, a₁] : List V), z ∈ U)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃) (hxa₁ : G.Adj x a₁) (hu₃a₁ : G.Adj u₃ a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c) :
    (ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀) ∨
      (w s(x, u₃) = c ∧ w s(y, u₃) = c ∧ (w s(v, u₃) = 0 ∨ w s(v, u₃) = 2 * c) ∧
        w s(x, a₁) + w s(u₃, a₁) = c) ∨
      (w s(x, u₃) = 2 * c ∧ w s(y, u₃) = 0) := by
  let d := (c * w s(v, u₃)).val
  let wx := (c * w s(x, u₃)).val
  let wy := (c * w s(y, u₃)).val
  let wa := (c * w s(x, a₁)).val
  let wua := (c * w s(u₃, a₁)).val
  have hcov := (allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp ((allN3_iff _).mp
    ((allN3_iff _).mp diam5_ok d (ZMod.val_lt _)) wx (ZMod.val_lt _))
    wy (ZMod.val_lt _)) wa (ZMod.val_lt _)) wua (ZMod.val_lt _)
  rw [Bool.or_eq_true] at hcov
  rcases hcov with hsurv | hany
  · right
    unfold diam5Surv at hsurv
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hsurv
    rcases hsurv with ⟨⟨⟨hwx1, hwy1⟩, hd02⟩, hmod⟩ | ⟨hwx2, hwy0⟩
    · refine Or.inl ⟨(val_eq_mulSW hc hwx1).trans (mul_cast1_eqSW c),
        (val_eq_mulSW hc hwy1).trans (mul_cast1_eqSW c), ?_, ?_⟩
      · rcases hd02 with hd0 | hd2
        · exact Or.inl ((val_eq_mulSW hc hd0).trans (mul_cast0_eqSW c))
        · exact Or.inr ((val_eq_mulSW hc hd2).trans (mul_cast2_eqSW c))
      · have hmod' : (wa + wua) % 3 = 1 := hmod
        have hcast : (((wa + wua) % 3 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) :=
          congrArg Nat.cast hmod'
        rw [zmod3_cast_mod (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← mul_add] at hcast
        have hc2 := congrArg (c * ·) hcast
        rwa [zmod3_inv_mulSW hc, mul_cast1_eqSW] at hc2
    · exact Or.inr ⟨(val_eq_mulSW hc hwx2).trans (mul_cast2_eqSW c),
        (val_eq_mulSW hc hwy0).trans (mul_cast0_eqSW c)⟩
  · left
    let l := [v, x, y, u₃, a₁]
    let vtx := nthV v l
    have hinj : ∀ i < 5, ∀ j < 5, vtx i = vtx j → i = j := fun i hi j hj heq =>
      nthV_inj v hnd i (by simpa [l] using hi) j (by simpa [l] using hj) heq
    have hvtxU : ∀ k < 5, vtx k ∈ U := fun k hk =>
      hlU (vtx k) (nthV_mem v (by simpa [l] using hk))
    have hm_le : ∀ k < 5, mDiam5 k ≤ m₀ (vtx k) := fun k hk => by
      match k with
      | 0 => exact hmv
      | 1 => exact hmx
      | 2 => exact hmy
      | 3 | 4 => exact Nat.zero_le _
    refine sound_checkSW_list hno hc hinj hvtxU hm_le (fun i hi j hj hlt => ?_) witsDiam5_v hany
    match i, j with
    | 0, 1 => dsimp only [vtx, l, nthV, diam5Spec]
              exact ⟨hvx, by rw [hwvx]; exact (mul_cast1_eqSW c).symm⟩
    | 1, 0 => dsimp only [vtx, l, nthV, diam5Spec]; rw [Sym2.eq_swap]
              exact ⟨hvx.symm, by rw [hwvx]; exact (mul_cast1_eqSW c).symm⟩
    | 0, 2 => dsimp only [vtx, l, nthV, diam5Spec]
              exact ⟨hvy, by rw [hwvy]; exact (mul_cast1_eqSW c).symm⟩
    | 2, 0 => dsimp only [vtx, l, nthV, diam5Spec]; rw [Sym2.eq_swap]
              exact ⟨hvy.symm, by rw [hwvy]; exact (mul_cast1_eqSW c).symm⟩
    | 0, 3 => exact ⟨hvu₃, val_eq_mulSW hc rfl⟩
    | 3, 0 => rw [Sym2.eq_swap]; exact ⟨hvu₃.symm, val_eq_mulSW hc rfl⟩
    | 1, 3 => exact ⟨hxu₃, val_eq_mulSW hc rfl⟩
    | 3, 1 => rw [Sym2.eq_swap]; exact ⟨hxu₃.symm, val_eq_mulSW hc rfl⟩
    | 2, 3 => exact ⟨hyu₃, val_eq_mulSW hc rfl⟩
    | 3, 2 => rw [Sym2.eq_swap]; exact ⟨hyu₃.symm, val_eq_mulSW hc rfl⟩
    | 1, 4 => exact ⟨hxa₁, val_eq_mulSW hc rfl⟩
    | 4, 1 => rw [Sym2.eq_swap]; exact ⟨hxa₁.symm, val_eq_mulSW hc rfl⟩
    | 3, 4 => exact ⟨hu₃a₁, val_eq_mulSW hc rfl⟩
    | 4, 3 => rw [Sym2.eq_swap]; exact ⟨hu₃a₁.symm, val_eq_mulSW hc rfl⟩
    | 0, 0 | 0, 4 | 4, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 2, 4 | 4, 2 | 3, 3 | 4, 4 =>
      simp [diam5Spec] at hlt
    | _ + 5, _ => omega
    | _, _ + 5 => omega

private lemma split_path_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y u : V} (P : G.Walk x y) (hP : P.IsPath) (hu : u ∈ P.support) :
    ∃ (A : G.Walk x u) (B : G.Walk u y),
      A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ P.support) ∧ (∀ z ∈ B.support, z ∈ P.support) ∧
      (∀ z, z ∈ A.support → z ∈ B.support → z = u) ∧
      edgePathWeight w A + edgePathWeight w B = edgePathWeight w P := by
  induction P with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    refine ⟨Walk.nil, Walk.nil, Walk.IsPath.nil, Walk.IsPath.nil,
      fun _ h => h, fun _ h => h, fun z hz _ => ?_, by simp⟩
    simpa using hz
  | @cons x d y hadj P' ih =>
    by_cases hxu : x = u
    · subst hxu
      refine ⟨Walk.nil, Walk.cons hadj P', Walk.IsPath.nil, hP,
        fun z hz => ?_, fun _ h => h, fun z hz _ => by simpa using hz, by simp⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact List.mem_cons_self
    · obtain ⟨hP', hx_not⟩ := (Walk.cons_isPath_iff hadj P').mp hP
      simp only [Walk.support_cons, List.mem_cons] at hu
      obtain ⟨A', B, hA', hB, hA'S, hBS, hinter, hw⟩ := ih hP' (hu.resolve_left (Ne.symm hxu))
      have hx_notA : x ∉ A'.support := fun hm => hx_not (hA'S x hm)
      refine ⟨Walk.cons hadj A', B, (Walk.cons_isPath_iff hadj A').mpr ⟨hA', hx_notA⟩, hB,
        fun z hz => ?_, fun z hz => List.mem_cons_of_mem _ (hBS z hz),
        fun z hzA hzB => ?_, ?_⟩
      · simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (hA'S z)
      · simp only [Walk.support_cons, List.mem_cons] at hzA
        refine hzA.elim (fun e => ?_) (fun h => hinter z h hzB)
        rw [← e] at hx_not; exact (hx_not (hBS z hzB)).elim
      · rw [edgePathWeight_cons, edgePathWeight_cons, add_assoc, hw]

private lemma peel_first_step {V : Type*} {G : SimpleGraph V} {C : Finset V}
    {w : Sym2 V → ZMod 3} {x y u₃ a₁ : V} (P : G.Walk x y) (hP : P.IsPath) (hxy : x ≠ y)
    (hPC : ∀ z ∈ P.support, z ∈ C) (hu₃_not : u₃ ∉ P.support)
    (honly : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁) :
    ∃ P₁ : G.Walk a₁ y, P₁.IsPath ∧ (∀ z ∈ P₁.support, z ∈ P.support ∧ z ≠ x) ∧
      w s(x, a₁) + edgePathWeight w P₁ = edgePathWeight w P := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ s₁ _ hadj₁ P₁ =>
    obtain ⟨hP₁, hx_not⟩ := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
    have hs₁_in : s₁ ∈ (Walk.cons hadj₁ P₁).support :=
      List.mem_cons_of_mem _ P₁.start_mem_support
    have hs₁_ne : s₁ ≠ u₃ := fun e => hu₃_not (by rw [← e]; exact hs₁_in)
    have hs₁_eq : s₁ = a₁ := (honly s₁ (hPC s₁ hs₁_in) hadj₁).resolve_left hs₁_ne
    cases hs₁_eq
    refine ⟨P₁, hP₁, fun z hz => ⟨List.mem_cons_of_mem _ hz, fun e => ?_⟩,
      (edgePathWeight_cons hadj₁ P₁ w).symm⟩
    rw [e] at hz; exact hx_not hz

private lemma zmod3_leg_c (c wa wb wq wub : ZMod 3)
    (h0 : wa + wb + wq = 0) (hb : wb + wub = c) (heq : wb = c) :
    wa + (wq + wub) + c + 0 = 0 := by
  revert c wa wb wq wub h0 hb heq; decide +kernel

private lemma zmod3_leg_2c (c wa wb wq wub : ZMod 3)
    (h0 : wa + wb + wq = 0) (hb : wb + wub = c) (heq : wb = c * ((2 : ℕ) : ZMod 3)) :
    wa + (wq + wub) + c + c + c = 0 := by
  revert c wa wb wq wub h0 hb heq; decide +kernel

private lemma force_leg_zero {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hxy : x ≠ y) (hyu₃_ne : y ≠ u₃) (hxu₃_ne : x ≠ u₃) (hvy_ne : v ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c)
    {Q : G.Walk a₁ b₁} (hQ : Q.IsPath)
    (hQ_avoid : ∀ z ∈ Q.support, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ z ≠ u₃)
    (hwQ : w s(x, a₁) + w s(y, b₁) + edgePathWeight w Q = 0)
    (hsum_b : w s(y, b₁) + w s(u₃, b₁) = c) :
    w s(y, b₁) = 0 ∧ w s(u₃, b₁) = c := by
  have hu₃_notQ : u₃ ∉ Q.support := fun hm => (hQ_avoid u₃ hm).2.2.2 rfl
  let Qu : G.Walk a₁ u₃ := Q.concat hu₃b₁.symm
  have hQu : Qu.IsPath := hQ.concat hu₃_notQ hu₃b₁.symm
  have hx_notQu : x ∉ Qu.support := by
    simp only [Qu, Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · exact (hQ_avoid x hm).2.1 rfl
    · exact hxu₃_ne heq
  let M₁ : G.Walk x u₃ := Walk.cons hxa₁ Qu
  have hM₁ : M₁.IsPath := (Walk.cons_isPath_iff hxa₁ Qu).mpr ⟨hQu, hx_notQu⟩
  have hv_notM₁ : v ∉ M₁.support := by
    simp only [M₁, Qu, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hvx.ne heq
    · exact (hQ_avoid v hm).1 rfl
    · exact hvu₃.ne heq
  have hy_notM₁ : y ∉ M₁.support := by
    simp only [M₁, Qu, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hxy heq.symm
    · exact (hQ_avoid y hm).2.2.1 rfl
    · exact hyu₃_ne heq
  have hwM₁ : edgePathWeight w M₁ = w s(x, a₁) + (edgePathWeight w Q + w s(u₃, b₁)) := by
    simp [M₁, Qu, Sym2.eq_swap]
  rcases zmod3_surj_mul hc (w s(y, b₁)) with hwb0 | hwb1 | hwb2
  · rw [mul_cast0_eqSW] at hwb0
    exact ⟨hwb0, by rwa [hwb0, zero_add] at hsum_b⟩
  · rw [mul_cast1_eqSW] at hwb1
    have hcyc := cons_concat_isCycle hM₁ hxu₃_ne hv_notM₁ hvx hvu₃.symm
    have hsum : ((Walk.cons hvx (M₁.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwM₁, hwvx, Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_leg_c c _ _ _ _ hwQ hsum_b hwb1
    exact (hno v _ hcyc hsum).elim
  · let M₂ : G.Walk x y := M₁.concat hyu₃.symm
    have hM₂ : M₂.IsPath := hM₁.concat hy_notM₁ hyu₃.symm
    have hv_notM₂ : v ∉ M₂.support := by
      simp only [M₂, Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (hm | heq)
      · exact hv_notM₁ hm
      · exact hvy_ne heq
    have hcyc := cons_concat_isCycle hM₂ hxy hv_notM₂ hvx hvy.symm
    have hsum : ((Walk.cons hvx (M₂.concat hvy.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_concat, hwM₁,
        Sym2.eq_swap (a := u₃) (b := y), hwyu₃, hwvx, Sym2.eq_swap (a := y) (b := v), hwvy]
      exact zmod3_leg_2c c _ _ _ _ hwQ hsum_b hwb2
    exact (hno v _ hcyc hsum).elim

private lemma zmod3_c_add_eq_zero {c b : ZMod 3} (h : c + b = 0) : b = 2 * c := by
  revert c b h; decide +kernel

private lemma zmod3_c_zero_c_c (c : ZMod 3) : 0 + c + c + c = 0 := by
  revert c; decide +kernel

private lemma zmod3_2c_c_zero (c : ZMod 3) : 2 * c + c + 0 = 0 := by
  revert c; decide +kernel

private lemma zmod3_c_2c_c (c : ZMod 3) : c + (2 * c + (c + 0)) = c := by
  revert c; decide +kernel

private lemma zmod3_c_c_eq_2c (c : ZMod 3) : c + (c + 0) = 2 * c := by
  revert c; decide +kernel

private lemma c3_of_d_eq_2c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C : Finset V} {m₀ : V → ℕ}
    {v x y u₃ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hC_sub : C ⊆ U) (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hu₃U : u₃ ∈ U)
    (hxy : x ≠ y) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 2 * c) (hwyu₃ : w s(y, u₃) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) : ConfigC3 G w U m₀ := by
  refine ⟨x, hxU, y, hyU, hxy, hmx, hmy, fun t => ?_⟩
  rcases zmod3_surj_mul hc t with rfl | rfl | rfl
  · exact ⟨P₀, hP₀, fun z hz => hC_sub (hP₀C z hz), by rw [hwP₀, mul_cast0_eqSW]⟩
  · let Q₁ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvu₃ (Walk.cons hyu₃.symm Walk.nil))
    have hQ₁ : Q₁.IsPath := by
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvx.ne', hxu₃.ne, hxy]⟩
      rw [Walk.cons_isPath_iff]; exact ⟨hyu₃.symm.isPath_toWalk, by simp [hvu₃.ne, hvy.ne]⟩
    refine ⟨Q₁, hQ₁, fun z hz => ?_, ?_⟩
    · simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · simp only [Q₁, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), Sym2.eq_swap (a := u₃) (b := y),
        hwvx, hwvu₃, hwyu₃, mul_cast1_eqSW]
      exact zmod3_c_2c_c c
  · let Q₂ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hQ₂ : Q₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hvy.isPath_toWalk, by simp [hvx.ne', hxy]⟩
    refine ⟨Q₂, hQ₂, fun z hz => ?_, ?_⟩
    · simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [Q₂, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), hwvx, hwvy, mul_cast2_eqSW]
      exact zmod3_c_c_eq_2c c

private lemma not_u3_mem_P0 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {C : Finset V}
    {v x y u₃ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hv_notC : v ∉ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) : u₃ ∉ P₀.support := by
  intro hu₃P₀
  obtain ⟨A, B, hA, hB, hAS, hBS, hinter, hwAB⟩ := split_path_at_vertex (w := w) P₀ hP₀ hu₃P₀
  rw [hwP₀] at hwAB
  have hv_notA : v ∉ A.support := fun hm => hv_notC (hP₀C v (hAS v hm))
  have hv_notB : v ∉ B.reverse.support := fun hm =>
    hv_notC (hP₀C v (hBS v (by simpa [Walk.support_reverse] using hm)))
  rcases zmod3_surj_mul hc (edgePathWeight w A) with hwA0 | hwA1 | hwA2
  · rw [mul_cast0_eqSW] at hwA0
    have hy_notA : y ∉ A.support := fun hm => hyu₃.ne (hinter y hm B.end_mem_support)
    let Ay : G.Walk x y := A.concat hyu₃.symm
    have hv_notAy : v ∉ Ay.support := by
      simp only [Ay, Walk.support_concat, List.mem_append, List.not_mem_nil,
        List.mem_cons, or_false]
      exact fun h => h.elim hv_notA hvy.ne
    have hcyc := cons_concat_isCycle (hA.concat hy_notA hyu₃.symm) hxy hv_notAy hvx hvy.symm
    have hsum : ((Walk.cons hvx (Ay.concat hvy.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_concat, hwA0,
        Sym2.eq_swap (a := u₃) (b := y), Sym2.eq_swap (a := y) (b := v), hwyu₃, hwvx, hwvy]
      exact zmod3_c_zero_c_c c
    exact hno v _ hcyc hsum
  · rw [mul_cast1_eqSW] at hwA1
    have hwB2 : edgePathWeight w B = 2 * c := zmod3_c_add_eq_zero (by rwa [hwA1] at hwAB)
    have hcyc := cons_concat_isCycle hB.reverse hyu₃.ne hv_notB hvy hvu₃.symm
    have hsum : ((Walk.cons hvy (B.reverse.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, edgePathWeight_reverse, hwB2, hwvy,
        Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_2c_c_zero c
    exact hno v _ hcyc hsum
  · rw [mul_cast2_eqSW] at hwA2
    have hcyc := cons_concat_isCycle hA hxu₃.ne hv_notA hvx hvu₃.symm
    have hsum : ((Walk.cons hvx (A.concat hvu₃.symm)).edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwA2, hwvx, Sym2.eq_swap (a := u₃) (b := v), hwvu₃]
      exact zmod3_2c_c_zero c
    exact hno v _ hcyc hsum

private lemma walk_via_u3_in_R {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {u₃ a b : V} (hu₃R : u₃ ∈ R) (haR : a ∈ R) (hbR : b ∈ R)
    (ha : a = u₃ ∨ G.Adj u₃ a) (hb : b = u₃ ∨ G.Adj u₃ b) :
    ∃ W : G.Walk a b, ∀ z ∈ W.support, z ∈ R := by
  have h1 : ∃ W₁ : G.Walk a u₃, ∀ z ∈ W₁.support, z ∈ R := by
    rcases ha with rfl | hadj
    · exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    · refine ⟨Walk.cons hadj.symm Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun e => by rwa [e]) (fun e => by rwa [e])
  have h2 : ∃ W₂ : G.Walk u₃ b, ∀ z ∈ W₂.support, z ∈ R := by
    rcases hb with rfl | hadj
    · exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    · refine ⟨Walk.cons hadj Walk.nil, fun z hz => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun e => by rwa [e]) (fun e => by rwa [e])
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁.append W₂, fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff] at hz
  exact hz.elim (hW₁ z) (hW₂ z)

private lemma reroute_walk_to_R {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} {x y u₃ : V} (hnxy : ¬ G.Adj x y) (hu₃R : u₃ ∈ (C.erase x).erase y)
    (hx_star : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ G.Adj u₃ z)
    (hy_star : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ G.Adj u₃ z) :
    ∀ (n : ℕ) {s t : V} (W : G.Walk s t), W.length ≤ n →
      s ∈ (C.erase x).erase y → t ∈ (C.erase x).erase y →
      (∀ z ∈ W.support, z ∈ C) →
      ∃ W' : G.Walk s t, ∀ z ∈ W'.support, z ∈ (C.erase x).erase y := by
  intro n
  induction n with
  | zero =>
    intro s t W hlen hs _ _
    cases W with
    | nil =>
      exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    | cons _ _ => rw [Walk.length_cons] at hlen; omega
  | succ n ih =>
    intro s t W hlen hs ht hWC
    cases W with
    | nil =>
      exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩
    | @cons _ m _ hadj₁ W₁ =>
      let R := (C.erase x).erase y
      by_cases hmR : m ∈ R
      · rw [Walk.length_cons] at hlen
        obtain ⟨W₁', hW₁'⟩ := ih W₁ (by omega) hmR ht
          (fun z hz => hWC z (List.mem_cons_of_mem _ hz))
        refine ⟨Walk.cons hadj₁ W₁', fun z hz => ?_⟩
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun e => by rwa [e]) (hW₁' z)
      · have hmC : m ∈ C := hWC m (List.mem_cons_of_mem _ W₁.start_mem_support)
        have hxy_m : m = x ∨ m = y := by
          by_cases hmx : m = x
          · exact Or.inl hmx
          · by_cases hmy : m = y
            · exact Or.inr hmy
            · exact (hmR (Finset.mem_erase.mpr ⟨hmy, Finset.mem_erase.mpr ⟨hmx, hmC⟩⟩)).elim
        cases W₁ with
        | nil => exact (hmR ht).elim
        | @cons _ s' _ hadj₂ W₂ =>
          rw [Walk.length_cons, Walk.length_cons] at hlen
          have hsC : s ∈ C := hWC s List.mem_cons_self
          have hs'C : s' ∈ C := hWC s' (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ W₂.start_mem_support))
          have hmid : s' ∈ R ∧ ∃ Wm : G.Walk s s', ∀ z ∈ Wm.support, z ∈ R := by
            rcases hxy_m with rfl | rfl
            · have hs'R : s' ∈ R := Finset.mem_erase.mpr
                ⟨fun e => by cases e; exact hnxy hadj₂,
                  Finset.mem_erase.mpr ⟨hadj₂.ne', hs'C⟩⟩
              exact ⟨hs'R, walk_via_u3_in_R hu₃R hs hs'R
                (hx_star s hsC hadj₁.symm) (hx_star s' hs'C hadj₂)⟩
            · have hs'R : s' ∈ R := Finset.mem_erase.mpr ⟨hadj₂.ne',
                Finset.mem_erase.mpr
                  ⟨fun e => by cases e; exact hnxy hadj₂.symm, hs'C⟩⟩
              exact ⟨hs'R, walk_via_u3_in_R hu₃R hs hs'R
                (hy_star s hsC hadj₁.symm) (hy_star s' hs'C hadj₂)⟩
          obtain ⟨hs'R, Wm, hWm⟩ := hmid
          obtain ⟨W₂', hW₂'⟩ := ih W₂ (by omega) hs'R ht
            (fun z hz => hWC z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          refine ⟨Wm.append W₂', fun z hz => ?_⟩
          rw [Walk.mem_support_append_iff] at hz
          exact hz.elim (hWm z) (hW₂' z)

private lemma isConnSet_R_vx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} {x y u₃ : V} (hC_conn : IsConnSet G C) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (hx_star : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ G.Adj u₃ z)
    (hy_star : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ G.Adj u₃ z) :
    IsConnSet G ((C.erase x).erase y) := by
  refine ⟨⟨u₃, hu₃R⟩, fun a ha b hb => ?_⟩
  have haC : a ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  have hbC : b ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
  obtain ⟨W, _, hWC⟩ := hC_conn.2 a haC b hbC
  obtain ⟨W', hW'⟩ := reroute_walk_to_R hnxy hu₃R hx_star hy_star W.length W le_rfl ha hb hWC
  exact ⟨W'.bypass, W'.bypass_isPath, fun z hz => hW' z (W'.support_bypass_subset_support hz)⟩

private lemma zmod3_4c_eq_c (c : ZMod 3) : c + (c + (c + (c + 0))) = c := by
  revert c; decide +kernel

private lemma c3_x_a1_diamond {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U : Finset V} {m₀ : V → ℕ}
    {v x y u₃ a₁ : V} {c : ZMod 3} (hc : c ≠ 0)
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hu₃U : u₃ ∈ U) (ha₁U : a₁ ∈ U)
    (hxy : x ≠ y) (hva₁ : v ≠ a₁) (hvu₃ : v ≠ u₃) (hya₁ : y ≠ a₁)
    (hmx : 1 ≤ m₀ x) (hma₁ : 1 ≤ m₀ a₁)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hu₃a₁ : G.Adj u₃ a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwxu₃ : w s(x, u₃) = c) (hwyu₃ : w s(y, u₃) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwu₃a₁ : w s(u₃, a₁) = c) :
    ConfigC3 G w U m₀ := by
  refine ⟨x, hxU, a₁, ha₁U, hxa₁.ne, hmx, hma₁, fun t => ?_⟩
  rcases zmod3_surj_mul hc t with rfl | rfl | rfl
  · refine ⟨Walk.cons hxa₁ Walk.nil, hxa₁.isPath_toWalk, fun z hz => ?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hwxa₁]
  · let P₁ : G.Walk x a₁ :=
      Walk.cons hvx.symm (Walk.cons hvy (Walk.cons hyu₃ (Walk.cons hu₃a₁ Walk.nil)))
    have hP₁ : P₁.IsPath := by
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvx.ne', hxy, hxu₃.ne, hxa₁.ne]⟩
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hvy.ne, hvu₃, hva₁]⟩
      rw [Walk.cons_isPath_iff]; exact ⟨hu₃a₁.isPath_toWalk, by simp [hyu₃.ne, hya₁]⟩
    refine ⟨P₁, hP₁, fun z hz => ?_, ?_⟩
    · simp only [P₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · simp only [P₁, edgePathWeight_cons, edgePathWeight_nil]
      rw [Sym2.eq_swap (a := x) (b := v), hwvx, hwvy, hwyu₃, hwu₃a₁, mul_cast1_eqSW]
      exact zmod3_4c_eq_c c
  · let P₂ : G.Walk x a₁ := Walk.cons hxu₃ (Walk.cons hu₃a₁ Walk.nil)
    have hP₂ : P₂.IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hu₃a₁.isPath_toWalk, by simp [hxu₃.ne, hxa₁.ne]⟩
    refine ⟨P₂, hP₂, fun z hz => ?_, ?_⟩
    · simp only [P₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simp only [P₂, edgePathWeight_cons, edgePathWeight_nil]
      rw [hwxu₃, hwu₃a₁, mul_cast2_eqSW]; exact zmod3_c_c_eq_2c c

private lemma path_u3_a1_in_R_eq_c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {R : Finset V}
    {v x y u₃ a₁ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hv_notR : v ∉ R) (hx_notR : x ∉ R) (hy_notR : y ∉ R)
    (hxy : x ≠ y) (hxu₃_ne : x ≠ u₃)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hyu₃ : G.Adj y u₃) (hxa₁ : G.Adj x a₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwvu₃ : w s(v, u₃) = 0) (hwyu₃ : w s(y, u₃) = c) (hwxa₁ : w s(x, a₁) = 0)
    {P : G.Walk u₃ a₁} (hP : P.IsPath) (hPR : ∀ z ∈ P.support, z ∈ R) :
    edgePathWeight w P = c := by
  have hv_notP : v ∉ P.support := fun hm => hv_notR (hPR v hm)
  have hx_notP : x ∉ P.support := fun hm => hx_notR (hPR x hm)
  have hy_notP : y ∉ P.support := fun hm => hy_notR (hPR y hm)
  let Px : G.Walk u₃ x := P.concat hxa₁.symm
  have hPx : Px.IsPath := hP.concat hx_notP hxa₁.symm
  have hv_notPx : v ∉ Px.support := by
    simp only [Px, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hv_notP hvx.ne
  have hy_notPx : y ∉ Px.support := by
    simp only [Px, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hy_notP hxy.symm
  rcases zmod3_surj_mul hc (edgePathWeight w P) with hw0 | hw1 | hw2
  · rw [mul_cast0_eqSW] at hw0
    let Pyx : G.Walk y x := Walk.cons hyu₃ Px
    have hPyx : Pyx.IsPath := (Walk.cons_isPath_iff hyu₃ Px).mpr ⟨hPx, hy_notPx⟩
    have hv_notPyx : v ∉ Pyx.support := by
      simp only [Pyx, Walk.support_cons, List.mem_cons]
      exact fun h => h.elim hvy.ne hv_notPx
    have hcyc := cons_concat_isCycle hPyx hxy.symm hv_notPyx hvy hvx.symm
    have hsum : ((Walk.cons hvy (Pyx.concat hvx.symm)).edges.map w).sum = 0 := by
      dsimp only [Pyx, Px]
      rw [sum_edges_cons_concat, edgePathWeight_cons, edgePathWeight_concat,
        hw0, hwyu₃, Sym2.eq_swap (a := a₁) (b := x), hwxa₁, hwvy,
        Sym2.eq_swap (a := x) (b := v), hwvx]
      simpa using zmod3_c_zero_c_c c
    exact (hno v _ hcyc hsum).elim
  · exact hw1.trans (mul_cast1_eqSW c)
  · rw [mul_cast2_eqSW] at hw2
    have hcyc := cons_concat_isCycle hPx hxu₃_ne.symm hv_notPx hvu₃ hvx.symm
    have hsum : ((Walk.cons hvu₃ (Px.concat hvx.symm)).edges.map w).sum = 0 := by
      dsimp only [Px]
      rw [sum_edges_cons_concat, edgePathWeight_concat, hw2,
        Sym2.eq_swap (a := a₁) (b := x), hwxa₁, hwvu₃,
        Sym2.eq_swap (a := x) (b := v), hwvx]
      simpa using zmod3_2c_c_zero c
    exact (hno v _ hcyc hsum).elim

private lemma zmod3_c_zero_c_c_zero (c : ZMod 3) : 0 + (c + 0) + c + c = 0 := by
  revert c; decide +kernel

private lemma not_path_a1_b1_wt_c {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {R : Finset V}
    {v x y a₁ b₁ : V} {c : ZMod 3} (hno : NoZeroEdgeCycle G w)
    (hv_notR : v ∉ R) (hx_notR : x ∉ R) (hy_notR : y ∉ R) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwyb₁ : w s(y, b₁) = 0)
    {P : G.Walk a₁ b₁} (hP : P.IsPath) (hPR : ∀ z ∈ P.support, z ∈ R) :
    edgePathWeight w P ≠ c := by
  intro hwc
  have hv_notP : v ∉ P.support := fun hm => hv_notR (hPR v hm)
  have hx_notP : x ∉ P.support := fun hm => hx_notR (hPR x hm)
  have hy_notP : y ∉ P.support := fun hm => hy_notR (hPR y hm)
  let Py : G.Walk a₁ y := P.concat hyb₁.symm
  have hPy : Py.IsPath := hP.concat hy_notP hyb₁.symm
  have hx_notPy : x ∉ Py.support := by
    simp only [Py, Walk.support_concat, List.mem_append, List.not_mem_nil,
      List.mem_cons, or_false]
    exact fun h => h.elim hx_notP hxy
  let Pxy : G.Walk x y := Walk.cons hxa₁ Py
  have hPxy : Pxy.IsPath := (Walk.cons_isPath_iff hxa₁ Py).mpr ⟨hPy, hx_notPy⟩
  have hv_notPxy : v ∉ Pxy.support := by
    simp only [Pxy, Py, Walk.support_cons, Walk.support_concat, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false]
    rintro (heq | hm | heq)
    · exact hvx.ne heq
    · exact hv_notP hm
    · exact hvy.ne heq
  have hcyc := cons_concat_isCycle hPxy hxy hv_notPxy hvx hvy.symm
  have hsum : ((Walk.cons hvx (Pxy.concat hvy.symm)).edges.map w).sum = 0 := by
    dsimp only [Pxy, Py]
    rw [sum_edges_cons_concat, edgePathWeight_cons, edgePathWeight_concat,
      hwxa₁, hwc, Sym2.eq_swap (a := b₁) (b := y), hwyb₁, hwvx,
      Sym2.eq_swap (a := y) (b := v), hwvy]
    exact zmod3_c_zero_c_c_zero c
  exact hno v _ hcyc hsum

private lemma degIn_U_eq_degIn_R {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U C : Finset V} {v x y z : V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hxC : x ∈ C) (hy_rx : y ∈ C.erase x)
    (hzR : z ∈ (C.erase x).erase y) :
    degIn G U z = degIn G ((C.erase x).erase y) z +
      (if G.Adj y z then 1 else 0) + (if G.Adj x z then 1 else 0) +
      (if G.Adj v z then 1 else 0) := by
  have hzCx : z ∈ C.erase x := Finset.mem_of_mem_erase hzR
  have hzC : z ∈ C := Finset.mem_of_mem_erase hzCx
  have hzE : z ∈ U.erase v := hCE ▸ hzC
  have h1 := degIn_eq_erase_add_ite G hvU hzE
  rw [← hCE] at h1
  have h2 := degIn_eq_erase_add_ite G hxC hzCx
  have h3 := degIn_eq_erase_add_ite G hy_rx hzR
  rw [h1, h2, h3]

private lemma walk_trapped_in_set {V : Type*} {G : SimpleGraph V} {K E : Finset V}
    (htrap : ∀ a ∈ K, ∀ b ∈ E, G.Adj a b → b ∈ K) :
    ∀ {a b : V} (W : G.Walk a b), a ∈ K → (∀ z ∈ W.support, z ∈ E) → b ∈ K := by
  intro a b W
  induction W with
  | nil => exact fun ha _ => ha
  | @cons a d b hadj W' ih =>
    intro ha hWE
    exact ih (htrap a ha d (hWE d (List.mem_cons_of_mem _ W'.start_mem_support)) hadj)
      (fun z hz => hWE z (List.mem_cons_of_mem _ hz))

private lemma degIn_R_u3_ge_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U C : Finset V} {v x y u₃ a₁ b₁ : V}
    (hvU : v ∈ U) (hCE : C = U.erase v) (hxC : x ∈ C) (hy_rx : y ∈ C.erase x)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (ha₁_deg4 : 4 ≤ degIn G U a₁) :
    2 ≤ degIn G ((C.erase x).erase y) u₃ := by
  let R := (C.erase x).erase y
  by_cases hab : a₁ = b₁
  · rw [← hab] at hyb₁ hy_only
    by_contra! hlt
    have hpos : 1 ≤ degIn G R u₃ :=
      Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁R, hu₃a₁⟩⟩
    have hd1 : degIn G R u₃ = 1 := by dsimp only [R] at hlt hpos ⊢; omega
    obtain ⟨q₀, _, _, hq₀_only⟩ := exists_unique_neighbor_of_degIn_one hd1
    have hqa : a₁ = q₀ := hq₀_only a₁ ha₁R hu₃a₁
    have hu₃_onlyR : ∀ z ∈ R, G.Adj u₃ z → z = a₁ := fun z hz ha =>
      (hq₀_only z hz ha).trans hqa.symm
    have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
    have ha₁U : a₁ ∈ U := Finset.mem_of_mem_erase (hCE ▸ ha₁C)
    have hva₁ : ¬ G.Adj v a₁ := fun ha => by
      rcases hv_only a₁ ha₁U ha with rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₁R)).1 rfl
      · exact (Finset.mem_erase.mp ha₁R).1 rfl
      · exact hu₃a₁.ne rfl
    have hdeg_a1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx ha₁R
    simp only [hxa₁, hyb₁, hva₁, ↓reduceIte, add_zero] at hdeg_a1
    have hdR_a1 : 2 ≤ degIn G R a₁ := by dsimp only [R]; omega
    have hex_z0 : ∃ z₀ ∈ R, z₀ ≠ u₃ ∧ G.Adj a₁ z₀ := by
      by_contra! hall
      have hle : degIn G R a₁ ≤ 1 := by
        unfold degIn
        calc (R.filter (G.Adj a₁)).card ≤ ({u₃} : Finset V).card :=
              Finset.card_le_card fun z hz => by
                obtain ⟨hzR, hadj⟩ := Finset.mem_filter.mp hz
                rw [Finset.mem_singleton]
                by_contra hzu
                exact hall z hzR hzu hadj
          _ = 1 := Finset.card_singleton u₃
      omega
    obtain ⟨z₀, hz₀R, hz₀u₃, ha₁z₀⟩ := hex_z0
    have hz₀C : z₀ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀R)
    have hz₀U : z₀ ∈ U := Finset.mem_of_mem_erase (hCE ▸ hz₀C)
    have hva₁_ne : v ≠ a₁ := fun e => (Finset.mem_erase.mp (hCE ▸ ha₁C)).1 e.symm
    have hvE : v ∈ U.erase a₁ := Finset.mem_erase.mpr ⟨hva₁_ne, hvU⟩
    have hz₀E : z₀ ∈ U.erase a₁ := Finset.mem_erase.mpr ⟨ha₁z₀.ne', hz₀U⟩
    obtain ⟨W, _, hWE⟩ := (h2conn a₁ ha₁U).2 v hvE z₀ hz₀E
    let K : Finset V := {v, x, y, u₃}
    have htrap : ∀ s ∈ K, ∀ t ∈ U.erase a₁, G.Adj s t → t ∈ K := by
      intro s hsK t htE hadj
      obtain ⟨hta₁, htU⟩ := Finset.mem_erase.mp htE
      by_cases htv : t = v
      · simp [K, htv]
      · have htC : t ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨htv, htU⟩
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hsK ⊢
        rcases hsK with rfl | rfl | rfl | rfl
        · exact Or.inr (hv_only t htU hadj)
        · exact Or.inr (Or.inr (Or.inr ((hx_only t htC hadj).resolve_right hta₁)))
        · exact Or.inr (Or.inr (Or.inr ((hy_only t htC hadj).resolve_right hta₁)))
        · by_cases htx : t = x
          · exact Or.inr (Or.inl htx)
          · by_cases hty : t = y
            · exact Or.inr (Or.inr (Or.inl hty))
            · have htR : t ∈ R := Finset.mem_erase.mpr ⟨hty, Finset.mem_erase.mpr ⟨htx, htC⟩⟩
              exact (hta₁ (hu₃_onlyR t htR hadj)).elim
    have hz₀K : z₀ ∈ K := walk_trapped_in_set htrap W (by simp [K]) hWE
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz₀K
    rcases hz₀K with rfl | rfl | rfl | hzu
    · exact (Finset.mem_erase.mp (hCE ▸ hz₀C)).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₀R)).1 rfl
    · exact (Finset.mem_erase.mp hz₀R).1 rfl
    · exact hz₀u₃ hzu
  · exact two_adj_degIn_ge_two ha₁R hb₁R hab hu₃a₁ hu₃b₁

private lemma rvx_hih_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c) (hwvu₃ : w s(v, u₃) = 0)
    (hwxu₃ : w s(x, u₃) = c) (hwyu₃ : w s(y, u₃) = c)
    (hwxa₁ : w s(x, a₁) = 0) (hwyb₁ : w s(y, b₁) = 0)
    (ha₁_deg4 : 4 ≤ degIn G U a₁) (hb₁_deg4 : 4 ≤ degIn G U b₁) :
    ConfigC3 G w U m₀ := by
  let R := (C.erase x).erase y
  have hR_subC : R ⊆ C := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hR_subU : R ⊆ U := fun z hz => Finset.mem_of_mem_erase (hCE ▸ hR_subC hz)
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hv_notR : v ∉ R := fun hm => (Finset.mem_erase.mp (hCE ▸ hR_subC hm)).1 rfl
  have hx_notR : x ∉ R := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
  have hy_notR : y ∉ R := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have hy_rx : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyC⟩
  have hR_conn : IsConnSet G R := isConnSet_R_vx hC_conn hnxy hu₃R
    (fun z hz ha => (hx_only z hz ha).imp id fun e => by rw [e]; exact hu₃a₁)
    (fun z hz ha => (hy_only z hz ha).imp id fun e => by rw [e]; exact hu₃b₁)
  have hR_lt : R.card < U.card := by
    have hle := Finset.card_le_card (fun z hz => hCE ▸ hR_subC hz : R ⊆ U.erase v)
    have her := Finset.card_erase_of_mem hvU
    have hpos := Finset.card_pos.mpr ⟨v, hvU⟩; omega
  have hnv_not_u3 : ∀ z ∈ R, z ≠ u₃ → ¬ G.Adj v z := fun z hzR hzu ha => by
    rcases hv_only z (hR_subU hzR) ha with rfl | rfl | rfl
    · exact hx_notR hzR
    · exact hy_notR hzR
    · exact hzu rfl
  have hdeg_other : ∀ z ∈ R, z ∉ ({u₃, a₁, b₁} : Finset V) → degIn G R z = degIn G U z := by
    intro z hzR hz_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    rcases hz_not with ⟨hzu, hza, hzb⟩
    have hnv := hnv_not_u3 z hzR hzu
    have hnx : ¬ G.Adj x z := fun ha => (hx_only z (hR_subC hzR) ha).elim hzu hza
    have hny : ¬ G.Adj y z := fun ha => (hy_only z (hR_subC hzR) ha).elim hzu hzb
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx hzR
    change degIn G U z = degIn G R z + (if G.Adj y z then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj v z then 1 else 0) at h1
    simp only [hny, hnx, hnv, ↓reduceIte, add_zero] at h1; exact h1.symm
  have hd_a1 : 2 ≤ degIn G R a₁ ∧ (a₁ ≠ b₁ → 3 ≤ degIn G R a₁) := by
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx ha₁R
    change degIn G U a₁ = degIn G R a₁ + (if G.Adj y a₁ then 1 else 0) +
      (if G.Adj x a₁ then 1 else 0) + (if G.Adj v a₁ then 1 else 0) at h1
    have hnv := hnv_not_u3 a₁ ha₁R hu₃a₁.ne'
    simp only [hxa₁, hnv, ↓reduceIte, add_zero] at h1
    have hle1 : (if G.Adj y a₁ then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨by omega, fun hab => ?_⟩
    have hny : ¬ G.Adj y a₁ := fun ha => (hy_only a₁ (hR_subC ha₁R) ha).elim hu₃a₁.ne' hab
    simp only [hny, ↓reduceIte, add_zero] at h1; omega
  have hd_b1 : 2 ≤ degIn G R b₁ ∧ (a₁ ≠ b₁ → 3 ≤ degIn G R b₁) := by
    have h1 := degIn_U_eq_degIn_R (G := G) hvU hCE hxC hy_rx hb₁R
    change degIn G U b₁ = degIn G R b₁ + (if G.Adj y b₁ then 1 else 0) +
      (if G.Adj x b₁ then 1 else 0) + (if G.Adj v b₁ then 1 else 0) at h1
    have hnv := hnv_not_u3 b₁ hb₁R hu₃b₁.ne'
    simp only [hyb₁, hnv, ↓reduceIte, add_zero] at h1
    have hle1 : (if G.Adj x b₁ then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨by omega, fun hab => ?_⟩
    have hnx : ¬ G.Adj x b₁ := fun ha => (hx_only b₁ (hR_subC hb₁R) ha).elim hu₃b₁.ne' hab.symm
    simp only [hnx, ↓reduceIte, add_zero] at h1; omega
  have hd_u3 : 2 ≤ degIn G R u₃ := degIn_R_u3_ge_two hvU hCE hxC hy_rx h2conn
    hu₃R ha₁R hb₁R hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only ha₁_deg4
  have hd2_R : ∀ z ∈ R, 2 ≤ degIn G R z := fun z hzR => by
    by_cases hz_in : z ∈ ({u₃, a₁, b₁} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · exact hd_u3
      · exact hd_a1.1
      · exact hd_b1.1
    · rw [hdeg_other z hzR hz_in]; exact le_trans (by decide) (hd3 z (hR_subU hzR))
  have hnot_tp_a1 : ¬ HasTwoPathWeights G w R u₃ a₁ := by
    rintro ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have hw1 := path_u3_a1_in_R_eq_c hno hc hv_notR hx_notR hy_notR hxy hxu₃.ne
      hvx hvy hvu₃ hyu₃ hxa₁ hwvx hwvy hwvu₃ hwyu₃ hwxa₁ hP₁ h1R
    have hw2 := path_u3_a1_in_R_eq_c hno hc hv_notR hx_notR hy_notR hxy hxu₃.ne
      hvx hvy hvu₃ hyu₃ hxa₁ hwvx hwvy hwvu₃ hwyu₃ hwxa₁ hP₂ h2R
    exact hne (hw1.trans hw2.symm)
  have hnot_tp_b1 : ¬ HasTwoPathWeights G w R u₃ b₁ := by
    rintro ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have hw1 := path_u3_a1_in_R_eq_c hno hc hv_notR hy_notR hx_notR hxy.symm hyu₃.ne
      hvy hvx hvu₃ hxu₃ hyb₁ hwvy hwvx hwvu₃ hwxu₃ hwyb₁ hP₁ h1R
    have hw2 := path_u3_a1_in_R_eq_c hno hc hv_notR hy_notR hx_notR hxy.symm hyu₃.ne
      hvy hvx hvu₃ hxu₃ hyb₁ hwvy hwvx hwvu₃ hwxu₃ hwyb₁ hP₂ h2R
    exact hne (hw1.trans hw2.symm)
  let ms : V → ℕ := fun z => 4 - degIn G R z
  have lift_one : ∀ {p q : V}, p ∈ R → q ∈ R → p ≠ q → q ∉ ({u₃, a₁, b₁} : Finset V) →
      1 ≤ ms p → 1 ≤ ms q →
      (∀ t : ZMod 3, ∃ P : G.Walk p q,
        P.IsPath ∧ (∀ z ∈ P.support, z ∈ R) ∧ edgePathWeight w P = t) →
      ConfigC3 G w U m₀ := by
    intro p q hpR hqR hpq hq_not hmp1 hmq1 hpq_paths
    have hmq0 : 1 ≤ m₀ q := by
      dsimp only [ms] at hmq1; rw [hdeg_other q hqR hq_not] at hmq1
      exact le_trans hmq1 (hm₀_ge q (hR_subU hqR))
    by_cases hp_in : p ∈ ({u₃, a₁, b₁} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl | rfl
      · exact c3_via_adj_outside hR_subU hvU hv_notR hqR hvu₃ hmv hmq0 hpq_paths
      · exact c3_via_adj_outside hR_subU hxU hx_notR hqR hxa₁ hmx hmq0 hpq_paths
      · exact c3_via_adj_outside hR_subU hyU hy_notR hqR hyb₁ hmy hmq0 hpq_paths
    · have hmp0 : 1 ≤ m₀ p := by
        dsimp only [ms] at hmp1; rw [hdeg_other p hpR hp_in] at hmp1
        exact le_trans hmp1 (hm₀_ge p (hR_subU hpR))
      refine ⟨p, hR_subU hpR, q, hR_subU hqR, hpq, hmp0, hmq0, fun t => ?_⟩
      obtain ⟨P, hP, hPR, hwP⟩ := hpq_paths t
      exact ⟨P, hP, fun z hz => hR_subU (hPR z hz), hwP⟩
  rcases hIH R ms hR_lt hR_conn (fun z _ => by dsimp only [ms]; omega) with
    ⟨r₁, hr₁R, hr₁4⟩ | ⟨r₁, hr₁R, _, _, _, hr₁3, _⟩ |
    ⟨r₁, hr₁R, r₂, hr₂R, hr₁₂, hr₁2, hr₂2, P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩ |
    ⟨r₁, hr₁R, r₂, hr₂R, hr₁₂, hr₁1, hr₂1, hpaths⟩ | ⟨Vc, r, L, f, hcore, hd⟩
  · have := hd2_R r₁ hr₁R; dsimp only [ms] at hr₁4; omega
  · have := hd2_R r₁ hr₁R; dsimp only [ms] at hr₁3; omega
  · have htp : HasTwoPathWeights G w R r₁ r₂ := ⟨P₁, P₂, hP₁, hP₂, h1R, h2R, hne⟩
    have mem3 : ∀ {z : V}, z ∈ R → 2 ≤ ms z → z ∈ ({u₃, a₁, b₁} : Finset V) := by
      intro z hzR h2; by_contra hn
      have h3 := hd3 z (hR_subU hzR); rw [← hdeg_other z hzR hn] at h3
      dsimp only [ms] at h2; omega
    have h1 := mem3 hr₁R hr₁2; have h2 := mem3 hr₂R hr₂2
    by_cases hab : a₁ = b₁
    · subst hab
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hr₁₂ rfl).elim
      · exact (hnot_tp_a1 htp).elim
      · exact (hnot_tp_a1 (hasTwoPathWeights_symm htp)).elim
      · exact (hr₁₂ rfl).elim
    · have ha3 := hd_a1.2 hab; have hb3 := hd_b1.2 hab
      dsimp only [ms] at hr₁2 hr₂2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hr1u : r₁ = u₃ := by
        rcases h1 with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      have hr2u : r₂ = u₃ := by
        rcases h2 with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      exact (hr₁₂ (hr1u.trans hr2u.symm)).elim
  · by_cases hr2_in : r₂ ∈ ({u₃, a₁, b₁} : Finset V)
    · by_cases hr1_in : r₁ ∈ ({u₃, a₁, b₁} : Finset V)
      · obtain ⟨P₀', hP₀', h0R, hw0'⟩ := hpaths 0
        obtain ⟨Pc', hPc', hcR, hwc'⟩ := hpaths c
        have htp : HasTwoPathWeights G w R r₁ r₂ :=
          ⟨P₀', Pc', hP₀', hPc', h0R, hcR, by rw [hw0', hwc']; exact hc.symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_in hr2_in
        rcases hr1_in with rfl | rfl | rfl <;> rcases hr2_in with rfl | rfl | rfl
        · exact (hr₁₂ rfl).elim
        · exact (hnot_tp_a1 htp).elim
        · exact (hnot_tp_b1 htp).elim
        · exact (hnot_tp_a1 (hasTwoPathWeights_symm htp)).elim
        · exact (hr₁₂ rfl).elim
        · exact (not_path_a1_b1_wt_c hno hv_notR hx_notR hy_notR hxy hvx hvy hxa₁ hyb₁
            hwvx hwvy hwxa₁ hwyb₁ hPc' hcR hwc').elim
        · exact (hnot_tp_b1 (hasTwoPathWeights_symm htp)).elim
        · exact (not_path_a1_b1_wt_c hno hv_notR hx_notR hy_notR hxy hvx hvy hxa₁ hyb₁
            hwvx hwvy hwxa₁ hwyb₁ hPc'.reverse
            (fun z hz => hcR z (by simpa [Walk.support_reverse] using hz))
            (by rw [edgePathWeight_reverse, hwc'])).elim
        · exact (hr₁₂ rfl).elim
      · refine lift_one hr₂R hr₁R hr₁₂.symm hr1_in hr₂1 hr₁1 fun t => ?_
        obtain ⟨P, hP, hPR, hwP⟩ := hpaths t
        exact ⟨P.reverse, hP.reverse,
          fun z hz => hPR z (by simpa [Walk.support_reverse] using hz),
          by rw [edgePathWeight_reverse, hwP]⟩
    · exact lift_one hr₁R hr₂R hr₁₂ hr2_in hr₁1 hr₂1 hpaths
  · have hRVc : R = Vc := no_pendant_pos_of_minDeg_two hd2_R hd
    exact (hnot_tp_a1 (escapingCore_adj_two_paths (hRVc ▸ hcore) hu₃R ha₁R hu₃a₁)).elim

private lemma zmod3_2c_ne_0_and_c {c : ZMod 3} (hc : c ≠ 0) : 2 * c ≠ 0 ∧ 2 * c ≠ c := by
  revert c hc; decide +kernel

private lemma zmod3_add_swap_zero {a b p q : ZMod 3} (h1 : a + p = 0) (h2 : b + q = p) :
    a + b + q = 0 := by
  rw [← h1, ← h2, add_assoc]

private lemma nodup5_diamond {V : Type*} {C : Finset V} {v x y u₃ a₁ : V}
    (hv_notC : v ∉ C) (hxC : x ∈ C) (hyC : y ∈ C) (hu₃C : u₃ ∈ C) (ha₁C : a₁ ∈ C)
    (hxy : x ≠ y) (hxu₃ : x ≠ u₃) (hxa₁ : x ≠ a₁)
    (hyu₃ : y ≠ u₃) (hya₁ : y ≠ a₁) (hu₃a₁ : u₃ ≠ a₁) :
    ([v, x, y, u₃, a₁] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨fun e => hv_notC (e ▸ hxC), fun e => hv_notC (e ▸ hyC),
      fun e => hv_notC (e ▸ hu₃C), fun e => hv_notC (e ▸ ha₁C)⟩,
    ⟨hxy, hxu₃, hxa₁⟩, ⟨hyu₃, hya₁⟩, hu₃a₁, ⟨not_false, List.nodup_nil⟩⟩

private lemma diamond_residual_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y u₃ a₁ b₁ : V} {c : ZMod 3}
    (hIH : ∀ (S : Finset V) (ms : V → ℕ),
      S.card < U.card → IsConnSet G S → (∀ u ∈ S, 4 ≤ degIn G S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G w S ms ∨ ConfigC3 G w S ms ∨
        ∃ Vc r L f, EscapingCore G w Vc r ∧ PendantDecomp G S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hmv : 1 ≤ m₀ v) (hmx : 1 ≤ m₀ x) (hmy : 1 ≤ m₀ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hu₃R : u₃ ∈ (C.erase x).erase y)
    (ha₁R : a₁ ∈ (C.erase x).erase y) (hb₁R : b₁ ∈ (C.erase x).erase y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hvu₃ : G.Adj v u₃)
    (hxu₃ : G.Adj x u₃) (hyu₃ : G.Adj y u₃)
    (hxa₁ : G.Adj x a₁) (hyb₁ : G.Adj y b₁) (hu₃a₁ : G.Adj u₃ a₁) (hu₃b₁ : G.Adj u₃ b₁)
    (hv_only : ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃)
    (hx_only : ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁)
    (hy_only : ∀ z ∈ C, G.Adj y z → z = u₃ ∨ z = b₁)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hC_sub : C ⊆ U := fun z hz => Finset.mem_of_mem_erase (hCE ▸ hz)
  have hv_notC : v ∉ C := fun hm => (Finset.mem_erase.mp (hCE ▸ hm)).1 rfl
  have hu₃C : u₃ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
  have hb₁C : b₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
  have hya₁ : y ≠ a₁ := (Finset.mem_erase.mp ha₁R).1.symm
  have hxb₁ : x ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb₁R)).1.symm
  have hnd_a : ([v, x, y, u₃, a₁] : List V).Nodup := nodup5_diamond hv_notC hxC hyC hu₃C ha₁C
    hxy hxu₃.ne hxa₁.ne hyu₃.ne hya₁ hu₃a₁.ne
  have hnd_b : ([v, y, x, u₃, b₁] : List V).Nodup := nodup5_diamond hv_notC hyC hxC hu₃C hb₁C
    hxy.symm hyu₃.ne hyb₁.ne hxu₃.ne hxb₁ hu₃b₁.ne
  have hlU_a : ∀ z ∈ ([v, x, y, u₃, a₁] : List V), z ∈ U := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hvU
    · exact hC_sub hxC
    · exact hC_sub hyC
    · exact hC_sub hu₃C
    · exact hC_sub ha₁C
  have hlU_b : ∀ z ∈ ([v, y, x, u₃, b₁] : List V), z ∈ U := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hvU
    · exact hC_sub hyC
    · exact hC_sub hxC
    · exact hC_sub hu₃C
    · exact hC_sub hb₁C
  rcases diam5_force hno hc hnd_a hlU_a hmv hmx hmy hvx hvy hvu₃ hxu₃ hyu₃ hxa₁ hu₃a₁
      hwvx hwvy with hC23 | ⟨hwxu₃, hwyu₃, hd02, hsum_a⟩ | ⟨hwx2, hwy0⟩
  · exact hC23
  · rcases diam5_force hno hc hnd_b hlU_b hmv hmy hmx hvy hvx hvu₃ hyu₃ hxu₃ hyb₁ hu₃b₁
        hwvy hwvx with hC23 | ⟨_, _, _, hsum_b⟩ | ⟨hwy2, _⟩
    · exact hC23
    · rcases hd02 with hwvu₃ | hwvu₃_2
      · have hu₃_notP₀ : u₃ ∉ P₀.support := not_u3_mem_P0 hno hc hv_notC hxy hvx hvy hvu₃
          hxu₃ hyu₃ hwvx hwvy hwvu₃ hwyu₃ hP₀ hP₀C hwP₀
        obtain ⟨P₁, hP₁, hP₁S, hwP₁⟩ := peel_first_step P₀ hP₀ hxy hP₀C hu₃_notP₀ hx_only
        have hP₁_revC : ∀ z ∈ P₁.reverse.support, z ∈ C := fun z hz =>
          hP₀C z (hP₁S z (by simpa [Walk.support_reverse] using hz)).1
        have hu₃_notP₁ : u₃ ∉ P₁.reverse.support := fun hm =>
          hu₃_notP₀ (hP₁S u₃ (by simpa [Walk.support_reverse] using hm)).1
        obtain ⟨Qr, hQr, hQrS, hwQr⟩ :=
          peel_first_step P₁.reverse hP₁.reverse hya₁ hP₁_revC hu₃_notP₁ hy_only
        let Q : G.Walk a₁ b₁ := Qr.reverse
        have hQ_avoid : ∀ z ∈ Q.support, z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ z ≠ u₃ := by
          intro z hz
          obtain ⟨hzP₁r, hzy⟩ := hQrS z (by simpa [Q, Walk.support_reverse] using hz)
          obtain ⟨hzP₀, hzx⟩ := hP₁S z (by simpa [Walk.support_reverse] using hzP₁r)
          exact ⟨fun e => hv_notC (e ▸ hP₀C z hzP₀), hzx, hzy, fun e => hu₃_notP₀ (e ▸ hzP₀)⟩
        have hwQ : w s(x, a₁) + w s(y, b₁) + edgePathWeight w Q = 0 := by
          have h1 : w s(x, a₁) + edgePathWeight w P₁ = 0 := hwP₁.trans hwP₀
          have h2 : w s(y, b₁) + edgePathWeight w Q = edgePathWeight w P₁ := by
            dsimp only [Q]; rw [edgePathWeight_reverse, hwQr, edgePathWeight_reverse]
          exact zmod3_add_swap_zero h1 h2
        obtain ⟨hwyb₁, hwu₃b₁⟩ := force_leg_zero hno hc hxy hyu₃.ne hxu₃.ne hvy.ne
          hvx hvy hvu₃ hyu₃ hxa₁ hu₃b₁ hwvx hwvy hwvu₃ hwyu₃ hQr.reverse hQ_avoid hwQ hsum_b
        have hQr_avoid : ∀ z ∈ Qr.support, z ≠ v ∧ z ≠ y ∧ z ≠ x ∧ z ≠ u₃ := fun z hz => by
          have h := hQ_avoid z (by simpa [Q, Walk.support_reverse] using hz)
          exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
        have hwQr0 : w s(y, b₁) + w s(x, a₁) + edgePathWeight w Qr = 0 := by
          have hqeq : edgePathWeight w Qr = edgePathWeight w Q := by
            dsimp only [Q]; rw [edgePathWeight_reverse]
          rw [hqeq, add_comm (w s(y, b₁))]; exact hwQ
        obtain ⟨hwxa₁, hwu₃a₁⟩ := force_leg_zero hno hc hxy.symm hxu₃.ne hyu₃.ne hvx.ne
          hvy hvx hvu₃ hxu₃ hyb₁ hu₃a₁ hwvy hwvx hwvu₃ hwxu₃ hQr hQr_avoid hwQr0 hsum_a
        by_cases ha4 : 4 ≤ degIn G U a₁
        · by_cases hb4 : 4 ≤ degIn G U b₁
          · exact Or.inr (rvx_hih_discharge hIH hno hc hvU hCE hC_conn h2conn hd3 hm₀_ge
              hmv hmx hmy hxC hyC hxy hnxy hu₃R ha₁R hb₁R hvx hvy hvu₃ hxu₃ hyu₃
              hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only hwvx hwvy hwvu₃ hwxu₃ hwyu₃
              hwxa₁ hwyb₁ ha4 hb4)
          · have hmb₁ : 1 ≤ m₀ b₁ := by have := hm₀_ge b₁ (hC_sub hb₁C); omega
            exact Or.inr (c3_x_a1_diamond hc hvU (hC_sub hyC) (hC_sub hxC) (hC_sub hu₃C)
              (hC_sub hb₁C) hxy.symm (fun e => hv_notC (e ▸ hb₁C)) hvu₃.ne hxb₁ hmy hmb₁
              hvy hvx hyu₃ hxu₃ hyb₁ hu₃b₁ hwvy hwvx hwyu₃ hwxu₃ hwyb₁ hwu₃b₁)
        · have hma₁ : 1 ≤ m₀ a₁ := by have := hm₀_ge a₁ (hC_sub ha₁C); omega
          exact Or.inr (c3_x_a1_diamond hc hvU (hC_sub hxC) (hC_sub hyC) (hC_sub hu₃C)
            (hC_sub ha₁C) hxy (fun e => hv_notC (e ▸ ha₁C)) hvu₃.ne hya₁ hmx hma₁
            hvx hvy hxu₃ hyu₃ hxa₁ hu₃a₁ hwvx hwvy hwxu₃ hwyu₃ hwxa₁ hwu₃a₁)
      · exact Or.inr (c3_of_d_eq_2c hc hC_sub hvU (hC_sub hxC) (hC_sub hyC) (hC_sub hu₃C)
          hxy hmx hmy hvx hvy hvu₃ hxu₃ hyu₃ hwvx hwvy hwvu₃_2 hwyu₃ hP₀ hP₀C hwP₀)
    · exact ((zmod3_2c_ne_0_and_c hc).2 (hwy2.symm.trans hwyu₃)).elim
  · rcases diam5_force hno hc hnd_b hlU_b hmv hmy hmx hvy hvx hvu₃ hyu₃ hxu₃ hyb₁ hu₃b₁
        hwvy hwvx with hC23 | ⟨_, hwx_c, _, _⟩ | ⟨hwy2, _⟩
    · exact hC23
    · exact ((zmod3_2c_ne_0_and_c hc).2 (hwx2.symm.trans hwx_c)).elim
    · exact ((zmod3_2c_ne_0_and_c hc).1 (hwy2.symm.trans hwy0)).elim

private lemma exists_third_neighbor_of_degIn_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v x y : V}
    (hvU : v ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hv_deg3 : degIn G U v = 3) :
    ∃ u₃ ∈ ((U.erase v).erase x).erase y, G.Adj v u₃ ∧
      ∀ z ∈ U, G.Adj v z → z = x ∨ z = y ∨ z = u₃ := by
  have hv_ex : v ∈ U.erase x := Finset.mem_erase.mpr ⟨hvx.ne, hvU⟩
  have h1 := degIn_eq_erase_add_ite G hxU hv_ex
  simp only [hvx.symm, ↓reduceIte] at h1
  have hd2_ex : degIn G (U.erase x) v = 2 := by omega
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hvp₁, hvq₁, honly_ex⟩ :=
    exists_two_neighbors_of_degIn_two hd2_ex
  have hy_ex : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  have mk_mem : ∀ {u : V}, u ∈ (U.erase x).erase v → u ≠ y →
      u ∈ ((U.erase v).erase x).erase y := fun {u} hu huy => by
    rw [Finset.erase_right_comm] at hu
    exact Finset.mem_erase.mpr ⟨huy, hu⟩
  rcases honly_ex y hy_ex hvy with rfl | rfl
  · refine ⟨q₁, mk_mem hq₁ hpq₁.symm, hvq₁, fun z hzU hadj => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (honly_ex z (Finset.mem_erase.mpr ⟨hzx, hzU⟩) hadj)
  · refine ⟨p₁, mk_mem hp₁ hpq₁, hvp₁, fun z hzU hadj => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ((honly_ex z (Finset.mem_erase.mpr ⟨hzx, hzU⟩) hadj).symm)

private lemma extract_other_deg2_neighbor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {x y u₃ : V}
    (hnxy : ¬ G.Adj x y) (hx_deg : degIn G C x = 2) (hu₃C : u₃ ∈ C) (hxu₃ : G.Adj x u₃) :
    ∃ a₁ ∈ (C.erase x).erase y, u₃ ≠ a₁ ∧ G.Adj x a₁ ∧
      ∀ z ∈ C, G.Adj x z → z = u₃ ∨ z = a₁ := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, hxp₁, hxq₁, honly⟩ :=
    exists_two_neighbors_of_degIn_two hx_deg
  rcases honly u₃ hu₃C hxu₃ with rfl | rfl
  · have hqy : q₁ ≠ y := fun e => hnxy (by rwa [e] at hxq₁)
    exact ⟨q₁, Finset.mem_erase.mpr ⟨hqy, hq₁⟩, hpq₁, hxq₁, honly⟩
  · have hpy : p₁ ≠ y := fun e => hnxy (by rwa [e] at hxp₁)
    exact ⟨p₁, Finset.mem_erase.mpr ⟨hpy, hp₁⟩, hpq₁.symm, hxp₁,
      fun z hz ha => (honly z hz ha).symm⟩

private lemma deg3_apex_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hcard5 : 5 ≤ U.card)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2) (hv_deg3 : degIn G U v = 3)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  have hxE : x ∈ U.erase v := hCE ▸ hxC
  have hyE : y ∈ U.erase v := hCE ▸ hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hv_notC : v ∉ C := fun hm => (Finset.mem_erase.mp (hCE ▸ hm)).1 rfl
  have hx_degU : degIn G U x = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hxE
    rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
  have hy_degU : degIn G U y = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hyE
    rw [← hCE] at h1; simp only [hy_deg, hvy, ↓reduceIte] at h1; exact h1
  obtain ⟨u₃, hu₃R', hvu₃, hv_only⟩ :=
    exists_third_neighbor_of_degIn_three hvU hxU hyU hxy hvx hvy hv_deg3
  have hu₃R : u₃ ∈ (C.erase x).erase y := by rwa [hCE]
  have hu₃C : u₃ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃R)
  have hu₃E : u₃ ∈ U.erase v := hCE ▸ hu₃C
  have hu₃U : u₃ ∈ U := Finset.mem_of_mem_erase hu₃E
  have hxu₃_ne : x ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃R)).1.symm
  have hyu₃_ne : y ≠ u₃ := (Finset.mem_erase.mp hu₃R).1.symm
  by_cases hxu₃ : G.Adj x u₃
  · by_cases hyu₃ : G.Adj y u₃
    · by_cases hxy_adj : G.Adj x y
      · exfalso
        have pair_only : ∀ {a b : V}, b ∈ C → degIn G C a = 2 → G.Adj a b → G.Adj a u₃ →
            b ≠ u₃ → ∀ z ∈ C, G.Adj a z → z = b ∨ z = u₃ := by
          intro a b hbC ha_deg hab hau₃ hbu₃ z hzC hadj
          have hsub : ({b, u₃} : Finset V) ⊆ C.filter (G.Adj a) := fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hbC, hab⟩
            · exact Finset.mem_filter.mpr ⟨hu₃C, hau₃⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hbu₃]; exact le_of_eq ha_deg)
          have hzF : z ∈ C.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hzC, hadj⟩
          rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
        have hx_o := pair_only hyC hx_deg hxy_adj hxu₃ hyu₃_ne
        have hy_o := pair_only hxC hy_deg hxy_adj.symm hyu₃ hxu₃_ne
        have hex_z0 : ∃ z₀ ∈ U, z₀ ∉ ({v, x, y, u₃} : Finset V) := by
          by_contra! hall
          have hle := Finset.card_le_card (fun z hz => hall z hz : U ⊆ {v, x, y, u₃})
          have h4 := card_quad_le_four v x y u₃; omega
        obtain ⟨z₀, hz₀U, hz₀_not⟩ := hex_z0
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀_not
        have hv_eu3 : v ∈ U.erase u₃ := Finset.mem_erase.mpr ⟨hvu₃.ne, hvU⟩
        have hz₀_eu3 : z₀ ∈ U.erase u₃ := Finset.mem_erase.mpr ⟨hz₀_not.2.2.2, hz₀U⟩
        obtain ⟨W, _, hWE⟩ := (h2conn u₃ hu₃U).2 v hv_eu3 z₀ hz₀_eu3
        let K : Finset V := {v, x, y}
        have htrap : ∀ s ∈ K, ∀ t ∈ U.erase u₃, G.Adj s t → t ∈ K := by
          intro s hsK t htE hadj
          obtain ⟨htu₃, htU⟩ := Finset.mem_erase.mp htE
          by_cases htv : t = v
          · simp [K, htv]
          · have htC : t ∈ C := hCE ▸ Finset.mem_erase.mpr ⟨htv, htU⟩
            simp only [K, Finset.mem_insert, Finset.mem_singleton] at hsK ⊢
            rcases hsK with rfl | rfl | rfl
            · rcases hv_only t htU hadj with rfl | rfl | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact (htu₃ h).elim
            · exact Or.inr (Or.inr ((hx_o t htC hadj).resolve_right htu₃))
            · exact Or.inr (Or.inl ((hy_o t htC hadj).resolve_right htu₃))
        have hz₀K : z₀ ∈ K := walk_trapped_in_set htrap W (by simp [K]) hWE
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz₀K
        exact hz₀K.elim hz₀_not.1 fun h => h.elim hz₀_not.2.1 hz₀_not.2.2.1
      · obtain ⟨a₁, ha₁R, hu₃a₁_ne, hxa₁, hx_only⟩ :=
          extract_other_deg2_neighbor hxy_adj hx_deg hu₃C hxu₃
        obtain ⟨b₁, hb₁R', hu₃b₁_ne, hyb₁, hy_only⟩ :=
          extract_other_deg2_neighbor (fun ha => hxy_adj ha.symm) hy_deg hu₃C hyu₃
        have hb₁R : b₁ ∈ (C.erase x).erase y := by
          rw [Finset.erase_right_comm]; exact hb₁R'
        have ha₁C : a₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁R)
        have hb₁C : b₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁R)
        by_cases hu₃a₁ : G.Adj u₃ a₁
        · by_cases hu₃b₁ : G.Adj u₃ b₁
          · have hmv1 : 1 ≤ m₀ v := by have := hm₀_ge v hvU; omega
            have hmx1 : 1 ≤ m₀ x := by have := hm₀_ge x hxU; omega
            have hmy1 : 1 ≤ m₀ y := by have := hm₀_ge y hyU; omega
            rcases diamond_residual_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hc
                hvU hCE hC_conn h2conn hd3 hm₀_ge hmv1 hmx1 hmy1 hxC hyC hxy hxy_adj hu₃R
                ha₁R hb₁R hvx hvy hvu₃ hxu₃ hyu₃ hxa₁ hyb₁ hu₃a₁ hu₃b₁ hv_only hx_only hy_only
                hwvx hwvy hP₀ hP₀C hwP₀ with hC2 | hC3
            · exact Or.inr (Or.inr (Or.inl hC2))
            · exact Or.inr (Or.inr (Or.inr hC3))
          · refine one_leg_drop_discharge hu₃b₁_ne hIH hno hd3 hm₀_ge hyU (h2conn y hyU)
              (Finset.mem_erase.mpr ⟨hyu₃_ne.symm, hu₃U⟩)
              (Finset.mem_erase.mpr ⟨hyb₁.ne', Finset.mem_of_mem_erase (hCE ▸ hb₁C)⟩)
              (Finset.mem_erase.mpr ⟨hvy.ne, hvU⟩)
              hvu₃.ne' (fun e => hv_notC (e ▸ hb₁C))
              hyu₃ hyb₁ hvy.symm (fun z hzU hadj => ?_) hu₃b₁ hv_deg3 hy_degU
            by_cases hzv : z = v
            · exact Or.inr (Or.inr hzv)
            · exact (hy_only z (hCE ▸ Finset.mem_erase.mpr ⟨hzv, hzU⟩) hadj).imp id Or.inl
        · refine one_leg_drop_discharge hu₃a₁_ne hIH hno hd3 hm₀_ge hxU (h2conn x hxU)
            (Finset.mem_erase.mpr ⟨hxu₃_ne.symm, hu₃U⟩)
            (Finset.mem_erase.mpr ⟨hxa₁.ne', Finset.mem_of_mem_erase (hCE ▸ ha₁C)⟩)
            (Finset.mem_erase.mpr ⟨hvx.ne, hvU⟩)
            hvu₃.ne' (fun e => hv_notC (e ▸ ha₁C))
            hxu₃ hxa₁ hvx.symm (fun z hzU hadj => ?_) hu₃a₁ hv_deg3 hx_degU
          by_cases hzv : z = v
          · exact Or.inr (Or.inr hzv)
          · exact (hx_only z (hCE ▸ Finset.mem_erase.mpr ⟨hzv, hzU⟩) hadj).imp id Or.inl
    · refine one_leg_drop_discharge hyu₃_ne hIH hno hd3 hm₀_ge hvU (hCE ▸ hC_conn)
        hyE hu₃E hxE hxy.symm hxu₃_ne.symm hvy hvu₃ hvx (fun z hzU hadj => ?_) hyu₃
        hx_degU hv_deg3
      rcases hv_only z hzU hadj with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · refine one_leg_drop_discharge hxu₃_ne hIH hno hd3 hm₀_ge hvU (hCE ▸ hC_conn)
      hxE hu₃E hyE hxy hyu₃_ne.symm hvx hvu₃ hvy (fun z hzU hadj => ?_) hxu₃
      hy_degU hv_deg3
    rcases hv_only z hzU hadj with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private lemma mindeg3_stalled_discharge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ZMod 3}
    {U C : Finset V} {m₀ : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (w' : Sym2 V → ZMod 3)
      (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hcard5 : 5 ≤ U.card)
    (hvU : v ∈ U) (hCE : C = U.erase v) (hC_conn : IsConnSet G C)
    (h2conn : ∀ z ∈ U, IsConnSet G (U.erase z))
    (hd3 : ∀ u ∈ U, 3 ≤ degIn G U u) (hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2)
    (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₀C : ∀ z ∈ P₀.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) :
    ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
  by_cases hv4 : 4 ≤ degIn G U v
  · let mz : V → ℕ := fun u => 4 - degIn G U u
    have lift_mz : ConfigA U mz ∨ ConfigB U mz ∨ ConfigC2 G w U mz ∨ ConfigC3 G w U mz →
        ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ := by
      rintro (hA | hB | hC2 | hC3)
      · exact Or.inl (configA_mono hm₀_ge hA)
      · exact Or.inr (Or.inl (configB_mono hm₀_ge hB))
      · exact Or.inr (Or.inr (Or.inl (configC2_mono hm₀_ge hC2)))
      · exact Or.inr (Or.inr (Or.inr (configC3_mono hm₀_ge hC3)))
    have hxE : x ∈ U.erase v := hCE ▸ hxC
    have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
    have hx_degU : degIn G U x = 3 := by
      have h1 := degIn_eq_erase_add_ite G hvU hxE
      rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
    have hx_max : ∀ u ∈ U, mz u ≤ mz x := fun u hu => by
      have := hd3 u hu; dsimp only [mz]; omega
    rcases two_conn_erase_reduce_to_stalled (fun S ms hlt => hIH G w S ms hlt hno) hno hxU
        (h2conn x hxU) (by omega) hx_max (fun u _ => by dsimp only [mz]; omega) with
      hA | hB | hC2 | hC3 | hEsc | hst
    · exact lift_mz (Or.inl hA)
    · exact lift_mz (Or.inr (Or.inl hB))
    · exact lift_mz (Or.inr (Or.inr (Or.inl hC2)))
    · exact lift_mz (Or.inr (Or.inr (Or.inr hC3)))
    · rcases hEsc with ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, _, rfl, _⟩ |
        ⟨q₁, q₂, h₁, h₂, pr, _, hU_eq, hxpr, _, _, _, _, _, _, _, _, hnph₁, hnph₂, _⟩
      · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
      · have := card_quad_le_four q₁ q₂ h₁ h₂; omega
      · have hle2 : degIn G U pr ≤ 2 := degIn_le_two_of_sub_pair G (a := q₁) (b := q₂)
          fun z hz => by
          obtain ⟨hzU, hadj⟩ := Finset.mem_filter.mp hz; rw [hU_eq] at hzU
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
          rcases hzU with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact (hnph₁ hadj).elim
          · exact (hnph₂ hadj).elim
          · exact (G.loopless.irrefl _ hadj).elim
        rw [← hxpr] at hle2; omega
    · rcases hst with ⟨x', hx'S, y', hy'S, hx'y', hxx', hxy', hmx'1, hmy'1,
        c', hc', hwxx', hwxy', Q₀, _, hQ₀, _, hQ₀S, _, hwQ₀, _⟩
      have hx'_degU : degIn G U x' = 3 := by
        have h3 := hd3 x' (Finset.mem_of_mem_erase hx'S); dsimp only [mz] at hmx'1; omega
      have hy'_degU : degIn G U y' = 3 := by
        have h3 := hd3 y' (Finset.mem_of_mem_erase hy'S); dsimp only [mz] at hmy'1; omega
      have hx'_degS : degIn G (U.erase x) x' = 2 := by
        have h1 := degIn_eq_erase_add_ite G hxU hx'S
        simp only [hxx', ↓reduceIte] at h1; omega
      have hy'_degS : degIn G (U.erase x) y' = 2 := by
        have h1 := degIn_eq_erase_add_ite G hxU hy'S
        simp only [hxy', ↓reduceIte] at h1; omega
      exact deg3_apex_discharge hIH hno hc' hcard5 hxU rfl (h2conn x hxU) h2conn hd3 hm₀_ge
        hx'S hy'S hx'y' hxx' hxy' hx'_degS hy'_degS hx_degU hwxx' hwxy' hQ₀ hQ₀S hwQ₀
  · have hv_deg3 : degIn G U v = 3 := by have := hd3 v hvU; omega
    exact deg3_apex_discharge hIH hno hc hcard5 hvU hCE hC_conn h2conn hd3 hm₀_ge
      hxC hyC hxy hvx hvy hx_deg hy_deg hv_deg3 hwvx hwvy hP₀ hP₀C hwP₀

/-- Using the smaller-instance 5-state induction hypothesis `hIH` (`S.card < U.card`),
`NoZeroEdgeCycle G w`, connectivity (`IsConnSet G U` and `IsConnSet G C`), the maximum-deficit
hypothesis (`∀ u ∈ U, m u ≤ m v` with `v ∈ U`), and `∀ u ∈ U, 4 ≤ degIn G U u + m u`, whenever
`C = U.erase v` (`4 ≤ C.card`) enters `StalledC2` at `(x, y)` with `degIn G C x = 2` and
`degIn G C y = 2`, `(U, m)` satisfies
`ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem stalledC2_deg_two_card_ge_four
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v x y : V} {c : ZMod 3}
    (hIH : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj]
      (w' : Sym2 V → ZMod 3) (S : Finset V) (ms : V → ℕ),
      S.card < U.card → NoZeroEdgeCycle G' w' → IsConnSet G' S →
      (∀ u ∈ S, 4 ≤ degIn G' S u + ms u) →
      ConfigA S ms ∨ ConfigB S ms ∨ ConfigC2 G' w' S ms ∨ ConfigC3 G' w' S ms ∨
        ∃ Vc r L f, EscapingCore G' w' Vc r ∧ PendantDecomp G' S Vc r L f)
    (hno : NoZeroEdgeCycle G w)
    (hU_conn : IsConnSet G U) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hC_conn : IsConnSet G C) (hcard4 : 4 ≤ C.card)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdegU : ∀ u ∈ U, 4 ≤ degIn G U u + m u)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hmx : m x = 1) (hmy : m y = 1)
    (hx_deg : degIn G C x = 2) (hy_deg : degIn G C y = 2)
    (hc_ne : c ≠ 0) (hwvx : w s(v, x) = c) (hwvy : w s(v, y) = c)
    {P₀ P₂ : G.Walk x y} (hP₀ : P₀.IsPath) (hP₂ : P₂.IsPath)
    (hP₀C : ∀ z ∈ P₀.support, z ∈ C) (hP₂C : ∀ z ∈ P₂.support, z ∈ C)
    (hwP₀ : edgePathWeight w P₀ = 0) (hwP₂ : edgePathWeight w P₂ = 2 * c) :
    ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  have _ : m x = m y := hmx.trans hmy.symm
  by_cases hnB : ConfigB U m
  · exact Or.inr (Or.inl hnB)
  have hvd2 : 2 ≤ degIn G U v := degIn_v_ge_two hCE hxC hyC hxy hvx hvy
  have hd2 : ∀ u ∈ U, 2 ≤ degIn G U u := degIn_ge_two_of_not_configAB hvU hvmax hdegU hvd2 hnB
  have hcard5 : 5 ≤ U.card := by
    have her := Finset.card_erase_of_mem hvU; rw [← hCE] at her
    have hpos := Finset.card_pos.mpr ⟨v, hvU⟩; omega
  let m₀ := tightDeficit G U v
  have hm₀_le : ∀ u ∈ U, m₀ u ≤ m u := tightDeficit_le hvmax hdegU
  have hm₀_max : ∀ u ∈ U, m₀ u ≤ m₀ v := tightDeficit_le_vmax
  have hm₀_deg : ∀ u ∈ U, 4 ≤ degIn G U u + m₀ u := tightDeficit_deg hvU
  have hm₀_ge : ∀ u ∈ U, 4 - degIn G U u ≤ m₀ u := fun u hu => by have := hm₀_deg u hu; omega
  have lift_m₀ : ConfigA U m₀ ∨ ConfigB U m₀ ∨ ConfigC2 G w U m₀ ∨ ConfigC3 G w U m₀ →
      ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
    rintro (hA | hB | hC2 | hC3)
    · exact Or.inl (configA_mono hm₀_le hA)
    · exact Or.inr (Or.inl (configB_mono hm₀_le hB))
    · exact Or.inr (Or.inr (Or.inl (configC2_mono hm₀_le hC2)))
    · exact Or.inr (Or.inr (Or.inr (configC3_mono hm₀_le hC3)))
  apply lift_m₀
  have hxE : x ∈ U.erase v := hCE ▸ hxC
  have hyE : y ∈ U.erase v := hCE ▸ hyC
  have hx_degU : degIn G U x = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hxE
    rw [← hCE] at h1; simp only [hx_deg, hvx, ↓reduceIte] at h1; exact h1
  have hy_degU : degIn G U y = 3 := by
    have h1 := degIn_eq_erase_add_ite G hvU hyE
    rw [← hCE] at h1; simp only [hy_deg, hvy, ↓reduceIte] at h1; exact h1
  have hm₀x : m₀ x = 1 := by
    dsimp only [m₀, tightDeficit]
    simp only [(Finset.mem_erase.mp hxE).1, ↓reduceIte, hx_degU]
  have hm₀y : m₀ y = 1 := by
    dsimp only [m₀, tightDeficit]
    simp only [(Finset.mem_erase.mp hyE).1, ↓reduceIte, hy_degU]
  have hm₀v1 : 1 ≤ m₀ v := hm₀x ▸ hm₀_max x (Finset.mem_of_mem_erase hxE)
  by_cases h2conn : ∀ z ∈ U, IsConnSet G (U.erase z)
  · by_cases hex2 : ∃ u₂ ∈ U, degIn G U u₂ = 2
    · by_cases hnonadj : ∃ u₂ ∈ U, degIn G U u₂ = 2 ∧
          ∃ p ∈ U.erase u₂, ∃ q ∈ U.erase u₂, p ≠ q ∧ G.Adj u₂ p ∧ G.Adj u₂ q ∧ ¬ G.Adj p q
      · obtain ⟨u₂, hu₂U, hu₂_deg, p, hpE, q, hqE, hpq, hup, huq, hnadj⟩ := hnonadj
        have honly : ∀ z ∈ U, G.Adj u₂ z → z = p ∨ z = q := by
          have hsub : ({p, q} : Finset V) ⊆ U.filter (G.Adj u₂) := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hpE, hup⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hqE, huq⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair hpq]; exact le_of_eq hu₂_deg)
          intro z hzU hadj
          have hzF : z ∈ U.filter (G.Adj u₂) := Finset.mem_filter.mpr ⟨hzU, hadj⟩
          rwa [← heq, Finset.mem_insert, Finset.mem_singleton] at hzF
        exact deg2_nonadj_discharge hpq hIH hno hvU hCE hxC hyC hxy hvx hvy hc_ne hwvx hwvy
          hu₂U hu₂_deg (h2conn u₂ hu₂U) hpE hqE hup huq hnadj honly hd2 hm₀_max hm₀_ge
      · have htri_all : ∀ u ∈ U, degIn G U u = 2 → ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
            G.Adj u a → G.Adj u b → G.Adj a b := by
          intro u huU hud a haU b hbU hab hua hub
          by_contra hnadj
          exact hnonadj ⟨u, huU, hud, a, Finset.mem_erase.mpr ⟨hua.ne', haU⟩,
            b, Finset.mem_erase.mpr ⟨hub.ne', hbU⟩, hab, hua, hub, hnadj⟩
        obtain ⟨u₂, hu₂U, hu₂_deg⟩ := hex2
        have hm₀_v_le2 : m₀ v ≤ 2 := by
          dsimp only [m₀, tightDeficit]; simp only [↓reduceIte]
          exact Finset.sup_le fun z hzU => by have := hd2 z hzU; omega
        have hm₀_u₂ : 2 ≤ m₀ u₂ := by have := hm₀_ge u₂ hu₂U; omega
        have hm₀_v_ge2 : 2 ≤ m₀ v := le_trans hm₀_u₂ (hm₀_max u₂ hu₂U)
        have hu₂_max : ∀ u ∈ U, m₀ u ≤ m₀ u₂ := fun u hu =>
          le_trans (hm₀_max u hu) (le_trans hm₀_v_le2 hm₀_u₂)
        have hm₀_deg3 : ∀ u ∈ U, m₀ u = 1 → degIn G U u = 3 := fun u huU hm1 => by
          by_cases huv : u = v
          · rw [huv] at hm1; omega
          · dsimp only [m₀, tightDeficit] at hm1; simp only [huv, ↓reduceIte] at hm1
            have := hd2 u huU; omega
        exact deg2_triangle_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hcard5 h2conn
          htri_all hd2 hu₂U hu₂_deg hu₂_max hm₀_u₂ hm₀_ge hm₀_deg3
    · have hd3 : ∀ u ∈ U, 3 ≤ degIn G U u := fun u hu => by
        have h2 := hd2 u hu; have hne : degIn G U u ≠ 2 := fun e => hex2 ⟨u, hu, e⟩; omega
      exact mindeg3_stalled_discharge hIH hno hc_ne hcard5 hvU hCE hC_conn h2conn hd3 hm₀_ge
        hxC hyC hxy hvx hvy hx_deg hy_deg hwvx hwvy hP₀ hP₀C hwP₀
  · have hex_cut : ∃ w₀ ∈ U, ¬ IsConnSet G (U.erase w₀) := by
      by_contra hall
      exact h2conn fun z hz => by by_contra hn; exact hall ⟨z, hz, hn⟩
    obtain ⟨w₀, hw₀U, hnot_conn⟩ := hex_cut
    exact cut_vertex_discharge (fun S ms hlt => hIH G w S ms hlt hno) hno hU_conn hvU hCE
      hC_conn hw₀U hnot_conn hm₀_max hm₀_deg hd2
      (fun u _ huv => by dsimp only [m₀, tightDeficit]; simp only [huv, ↓reduceIte])
      hxC hyC hxy hvx hvy hm₀v1 (le_of_eq hm₀x.symm) (le_of_eq hm₀y.symm)
      hc_ne hwvx hwvy hP₀ hP₂ hP₀C hP₂C hwP₀ hwP₂

end S1Graphs.StalledC2LargeK3
