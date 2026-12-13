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
# Finite Escaping Cores and Core-Side Inductive Closures (`k = 3, minDegree ≥ 4`)

Formalizes the three finite `ZMod 3` escaping cores (`CoreDiamond`, `CoreK4`, `CorePocketDw`),
their connectivity, degree, and root-to-nonroot two-path-weight invariants, the `|C| = 3`
`StalledC2` core-birth theorem (`stalledC2_card_three`), the `L = 0` single- and multi-component
core transition theorems (`escapingCore_L0_two_paths_or_close`, `escapingCore_L0_single_comp`),
and the `L ≥ 1` core-side multi-hit closures (`escapingCore_L1_multi_hit`,
`escapingCore_tail_adj_prev_all_hit`).
-/

@[expose] public section

namespace S1Graphs.CoreClosureK3

open SimpleGraph S1Graphs.ConnectedDeficitK3

/-! ## 1. Escaping Core Definitions -/

/-- `CoreDiamond` (`C^ = K_4 - e`, `4` vertices, `5` edges) with attachment root `r ∈ {q₁, q₂}`. -/
def CoreDiamond {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ : V,
    ([q₁, q₂, h₁, h₂] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂} ∧
    (r = q₁ ∨ r = q₂) ∧
    ¬ G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    w s(h₁, h₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- `CoreK4` (`C~ = K_4`, `4` vertices, `6` edges) with any vertex `r ∈ V_core` as root. -/
def CoreK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ : V,
    ([q₁, q₂, h₁, h₂] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂} ∧
    r ∈ V_core ∧
    G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    w s(q₁, q₂) = 0 ∧ w s(h₁, h₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- `CorePocketDw` (`D]w = K_{2,3} + e`, `5` vertices, `7` edges) with degree-2 root `r = p`. -/
def CorePocketDw {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  ∃ q₁ q₂ h₁ h₂ p : V,
    ([q₁, q₂, h₁, h₂, p] : List V).Nodup ∧
    V_core = {q₁, q₂, h₁, h₂, p} ∧
    r = p ∧
    ¬ G.Adj q₁ q₂ ∧ G.Adj h₁ h₂ ∧
    G.Adj q₁ h₁ ∧ G.Adj q₁ h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
    G.Adj p q₁ ∧ G.Adj p q₂ ∧ ¬ G.Adj p h₁ ∧ ¬ G.Adj p h₂ ∧
    w s(h₁, h₂) = 0 ∧ w s(p, q₁) = 0 ∧ w s(p, q₂) = 0 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧
      w s(q₁, h₁) = c ∧ w s(q₁, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c

/-- Disjunction of the three `ZMod 3` escaping cores (`C^`, `C~`, `D]w`). -/
def EscapingCore {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (V_core : Finset V) (r : V) : Prop :=
  CoreDiamond G w V_core r ∨ CoreK4 G w V_core r ∨ CorePocketDw G w V_core r

/-! ## 2. Structural Degree, Connectivity, and Root Two-Path Invariants -/

private lemma card_four_of_nodup {V : Type*} [DecidableEq V] {a b d e : V}
    (hnd : ([a, b, d, e] : List V).Nodup) :
    ({a, b, d, e} : Finset V).card = 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨ha, hb, hd, _⟩
  rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using ha),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hb),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using hd),
    Finset.card_singleton]

private lemma card_five_of_nodup {V : Type*} [DecidableEq V] {a b d e f : V}
    (hnd : ([a, b, d, e, f] : List V).Nodup) :
    ({a, b, d, e, f} : Finset V).card = 5 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨ha, hb, hd, he, _⟩
  rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using ha),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hb),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, Finset.mem_singleton] using hd),
    Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using he),
    Finset.card_singleton]

theorem escapingCore_card_le_five {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} (h : EscapingCore G w V_core r) :
    V_core.card ≤ 5 := by
  rcases h with ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, rfl, _⟩
  · have hc := card_four_of_nodup hnd; omega
  · have hc := card_four_of_nodup hnd; omega
  · have hc := card_five_of_nodup hnd; omega

private lemma degIn_le_card_sub_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u : V} (hu : u ∈ S) :
    degIn G S u ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj u) ⊆ S.erase u := by
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ (S.erase u).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hu

private lemma degIn_le_card_sub_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u z₀ : V} (hu : u ∈ S) (hz₀ : z₀ ∈ S)
    (hne : z₀ ≠ u) (hnadj : ¬ G.Adj u z₀) :
    degIn G S u ≤ S.card - 2 := by
  have hsub : S.filter (G.Adj u) ⊆ (S.erase u).erase z₀ := by
    intro z hz
    rw [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩⟩
    rintro rfl
    exact hnadj hz.2
  have hzE : z₀ ∈ S.erase u := Finset.mem_erase.mpr ⟨hne, hz₀⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ ((S.erase u).erase z₀).card := Finset.card_le_card hsub
    _ = (S.erase u).card - 1 := Finset.card_erase_of_mem hzE
    _ = S.card - 1 - 1 := by rw [Finset.card_erase_of_mem hu]
    _ = S.card - 2 := by omega

theorem escapingCore_degIn_le_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) : ∀ u ∈ V_core, degIn G V_core u ≤ 3 := by
  intro u hu
  rcases h with ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ | ⟨q₁, q₂, h₁, h₂, hnd, rfl, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, rfl, _, hnq, _, _, _, _, _, _, _, hnph₁, hnph₂, _⟩
  · have hc := card_four_of_nodup hnd
    have hd := degIn_le_card_sub_one G {q₁, q₂, h₁, h₂} hu; omega
  · have hc := card_four_of_nodup hnd
    have hd := degIn_le_card_sub_one G {q₁, q₂, h₁, h₂} hu; omega
  · let S : Finset V := {q₁, q₂, h₁, h₂, p}
    have hc : S.card = 5 := card_five_of_nodup hnd
    change degIn G S u ≤ 3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁, hb, hd, he, _⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := q₂) (by simp [S])
        (fun e => hq₁ (Or.inl e.symm)) hnq; omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := q₁) (by simp [S])
        (fun e => hq₁ (Or.inl e)) (fun ha => hnq ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := p) (by simp [S])
        (fun e => hd (Or.inr e.symm)) (fun ha => hnph₁ ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := p) (by simp [S])
        (fun e => he e.symm) (fun ha => hnph₂ ha.symm); omega
    · have h1 := degIn_le_card_sub_two G S (by simp [S]) (z₀ := h₁) (by simp [S])
        (fun e => hd (Or.inr e)) hnph₁; omega

theorem escapingCore_degIn_root_le_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) : degIn G V_core r ≤ 3 := by
  have hr : r ∈ V_core := by
    rcases h with ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _⟩ | ⟨_, _, _, _, _, rfl, hr, _⟩ |
      ⟨q₁, q₂, h₁, h₂, p, _, rfl, rfl, _⟩
    · rcases hr with rfl | rfl <;> simp
    · exact hr
    · simp
  exact escapingCore_degIn_le_three h r hr

private lemma isConnSet_of_walks_to_hub {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {hub : V} (hhub : hub ∈ S)
    (hw : ∀ x ∈ S, ∃ W : G.Walk x hub, ∀ z ∈ W.support, z ∈ S) :
    IsConnSet G S := by
  refine ⟨⟨hub, hhub⟩, fun x hx y hy => ?_⟩
  obtain ⟨Wx, hWx⟩ := hw x hx
  obtain ⟨Wy, hWy⟩ := hw y hy
  let W : G.Walk x y := Wx.append Wy.reverse
  refine ⟨W.bypass, W.bypass_isPath, fun z hz => ?_⟩
  have hz' := W.support_bypass_subset_support hz
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz'
  exact hz'.elim (hWx z) (hWy z)

theorem escapingCore_isConnSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} (h : EscapingCore G w V_core r) :
    IsConnSet G V_core ∧ r ∈ V_core := by
  rcases h with
    ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _, hh₁₂, hq₁h₁, _, hq₂h₁, _⟩ |
    ⟨q₁, q₂, h₁, h₂, _, rfl, hr, _, hh₁₂, hq₁h₁, _, hq₂h₁, _⟩ |
    ⟨q₁, q₂, h₁, h₂, p, _, rfl, rfl, _, hh₁₂, hq₁h₁, _, hq₂h₁, _, hpq₁, _⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_,
      by rcases hr with rfl | rfl <;> simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_, hr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
  · refine ⟨isConnSet_of_walks_to_hub (hub := h₁) (by simp) fun x hx => ?_, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Walk.cons hq₁h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.cons hq₂h₁ Walk.nil, by simp⟩
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hh₁₂.symm Walk.nil, by simp⟩
    · exact ⟨Walk.cons hpq₁ (Walk.cons hq₁h₁ Walk.nil), by simp⟩

private lemma path1_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b : V} (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ P : G.Walk a b, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧ edgePathWeight w P = w s(a, b) := by
  refine ⟨Walk.cons hab Walk.nil, ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hab.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

private lemma path2_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d : V} (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    ∃ P : G.Walk a d, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧
      edgePathWeight w P = w s(a, b) + w s(b, d) := by
  refine ⟨Walk.cons hab (Walk.cons hbd Walk.nil), ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hab.ne, had]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hbd.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

private lemma path3_spec {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {S : Finset V} {a b d e : V} (hab : G.Adj a b) (hbd : G.Adj b d) (hde : G.Adj d e)
    (had : a ≠ d) (hae : a ≠ e) (hbe : b ≠ e)
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    ∃ P : G.Walk a e, P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧
      edgePathWeight w P = w s(a, b) + (w s(b, d) + w s(d, e)) := by
  refine ⟨Walk.cons hab (Walk.cons hbd (Walk.cons hde Walk.nil)), ?_, ?_, by simp⟩
  · rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hab.ne, had, hae]⟩
    rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp [hbd.ne, hbe]⟩
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hde.ne]⟩
  · intro z hz
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption

private lemma zmod3_c_ne_sum3 {c : ZMod 3} (hc : c ≠ 0) : c ≠ c + (c + c) := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_two {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ c + c := by
  revert c hc; decide +kernel

private lemma zmod3_zero_ne_zero_two {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ 0 + (c + c) := by
  revert c hc; decide +kernel

theorem escapingCore_exists_nonroot_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V}
    (h : EscapingCore G w V_core r) :
    ∃ x₁ ∈ V_core, x₁ ≠ r ∧ degIn G V_core x₁ ≤ 3 ∧ HasTwoPathWeights G w V_core r x₁ := by
  have hdeg := escapingCore_degIn_le_three h
  rcases h with
    ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, _, _, hq₁h₁, hq₁h₂, hq₂h₁, hq₂h₂, _, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, _, hVc, hr, hq₁₂, hh₁₂, hq₁h₁, hq₁h₂, hq₂h₁, hq₂h₂, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, _, _, hq₁h₁, _, hq₂h₁, _, hpq₁, hpq₂, hnph₁, _,
      _, hwp1, hwp2, c, hc, hw11, _, hw21, _⟩
  · subst hVc
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁n, _, hh₁n, _⟩
    rcases hr with hrq | hrq <;> rw [hrq]
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁h₁
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₂ hq₂h₂.symm hq₂h₁ (fun e => hq₁n (Or.inl e)) hq₁h₁.ne (fun e => hh₁n e.symm)
        (by simp) (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hq₁h₁.ne', hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := q₂), hw11, hw12, hw22, hw21]
      exact zmod3_c_ne_sum3 hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₂h₁
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₂h₂ hq₁h₂.symm hq₁h₁ (fun e => hq₁n (Or.inl e.symm)) hq₂h₁.ne (fun e => hh₁n e.symm)
        (by simp) (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hq₂h₁.ne', hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := q₁), hw21, hw22, hw12, hw11]
      exact zmod3_c_ne_sum3 hc
  · subst hVc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hrq | hrq | hrq | hrq <;> rw [hrq]
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁₂
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₁ hq₂h₁.symm hq₁₂.ne (by simp) (by simp) (by simp)
      refine ⟨q₂, by simp, hq₁₂.ne', hdeg q₂ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₂), hwq, hw11, hw21]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hq₁₂.symm
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₂h₁ hq₁h₁.symm hq₁₂.ne' (by simp) (by simp) (by simp)
      refine ⟨q₁, by simp, hq₁₂.ne, hdeg q₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := q₂) (b := q₁), Sym2.eq_swap (a := h₁) (b := q₁),
        hwq, hw21, hw11]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hh₁₂
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₁.symm hq₁h₂ hh₁₂.ne (by simp) (by simp) (by simp)
      refine ⟨h₂, by simp, hh₁₂.ne', hdeg h₂ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₁), hwh, hw11, hw12]
      exact zmod3_zero_ne_two hc
    · obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂}) hh₁₂.symm
        (by simp) (by simp)
      obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := {q₁, q₂, h₁, h₂})
        hq₁h₂.symm hq₁h₁ hh₁₂.ne' (by simp) (by simp) (by simp)
      refine ⟨h₁, by simp, hh₁₂.ne, hdeg h₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
      rw [hw₁, hw₂, Sym2.eq_swap (a := h₂) (b := h₁), Sym2.eq_swap (a := h₂) (b := q₁),
        hwh, hw12, hw11]
      exact zmod3_zero_ne_two hc
  · subst hVc; rw [hrp]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with ⟨hq₁n, _, hh₁n, _⟩
    obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := {q₁, q₂, h₁, h₂, p}) hpq₁
      (by simp) (by simp)
    obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path3_spec (w := w) (S := {q₁, q₂, h₁, h₂, p})
      hpq₂ hq₂h₁ hq₁h₁.symm (fun e => hh₁n (Or.inr e.symm)) hpq₁.ne (fun e => hq₁n (Or.inl e.symm))
      (by simp) (by simp) (by simp) (by simp)
    refine ⟨q₁, by simp, hpq₁.ne', hdeg q₁ (by simp), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hw₁, hw₂, Sym2.eq_swap (a := h₁) (b := q₁), hwp1, hwp2, hw21, hw11]
    exact zmod3_zero_ne_zero_two hc

/-! ## 3. Fast `Nat`-Encoded Reflective Witness Engine (`decide +kernel`, `< 100 MB` RAM) -/

private inductive Wit : Type
  | zeroCyc (a b : ℕ) (rest : List ℕ)
  | cfgB (i j : ℕ)
  | cfgC2 (i j : ℕ) (l1 l2 : List ℕ)
  | cfgC3 (i j : ℕ) (l0 l1 l2 : List ℕ)
  | twoPaths (vi x1 : ℕ) (l1 l2 : List ℕ)

private def allNat3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
private def allNat4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3

private lemma allNat3_iff (f : ℕ → Bool) : allNat3 f = true ↔ ∀ x < 3, f x = true := by
  simp only [allNat3, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ x hx; match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  · intro h; exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩

private lemma allNat4_iff (f : ℕ → Bool) : allNat4 f = true ↔ ∀ x < 4, f x = true := by
  simp only [allNat4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ x hx
    match x with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  · intro h; exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

private def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private lemma natMax_le {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : natMax a b ≤ x := by
  dsimp only [natMax]; split_ifs <;> assumption

private lemma not_beq_nat_iff {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]; intro e; rw [← Nat.beq_eq, h] at e; cases e
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_not]; exact Nat.beq_eq.mp h

private def evalWalkN (spec : ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | cur, dst, [] => if Nat.beq cur dst then 0 else 3
  | cur, dst, nxt :: rest =>
    let w1 := spec cur nxt
    let w2 := evalWalkN spec nxt dst rest
    if Nat.ble w1 2 && Nat.ble w2 2 then Nat.mod (Nat.add w1 w2) 3 else 3

private def validWalkStruct (N i : ℕ) (l : List ℕ) : Bool :=
  (i < N) && l.all (· < N) && (i :: l).Nodup

private def validWitStruct (N : ℕ) (allowB : Bool) (tpV : Option ℕ) : Wit → Bool
  | .zeroCyc a b rest => (b < N) && validWalkStruct N a rest && (2 ≤ rest.length)
  | .cfgB i j => allowB && (i < N) && (j < N) && (i != j)
  | .cfgC2 i j l1 l2 =>
    (i < N) && (j < N) && (i != j) && validWalkStruct N i l1 && validWalkStruct N i l2
  | .cfgC3 i j l0 l1 l2 =>
    (i < N) && (j < N) && (i != j) &&
      validWalkStruct N i l0 && validWalkStruct N i l1 && validWalkStruct N i l2
  | .twoPaths vi x1 l1 l2 =>
    match tpV with
    | none => false
    | some v0 =>
      (vi == v0) && (vi < N) && (x1 < N) && (vi != x1) &&
        validWalkStruct N vi l1 && validWalkStruct N vi l2

private def checkWitN (spec : ℕ → ℕ → ℕ) (m : ℕ → ℕ) : Wit → Bool
  | .zeroCyc a b rest =>
    let w1 := spec a b; let w2 := evalWalkN spec a b rest
    Nat.ble w1 2 && Nat.ble w2 2 && Nat.beq (Nat.mod (Nat.add w1 w2) 3) 0
  | .cfgB i j => Nat.ble 3 (m i) && Nat.ble 3 (m j)
  | .cfgC2 i j l1 l2 =>
    Nat.ble 2 (m i) && Nat.ble 2 (m j) &&
      let w1 := evalWalkN spec i j l1; let w2 := evalWalkN spec i j l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2
  | .cfgC3 i j l0 l1 l2 =>
    Nat.ble 1 (m i) && Nat.ble 1 (m j) &&
      Nat.beq (evalWalkN spec i j l0) 0 && Nat.beq (evalWalkN spec i j l1) 1 &&
      Nat.beq (evalWalkN spec i j l2) 2
  | .twoPaths vi x1 l1 l2 =>
    Nat.ble 1 (m x1) &&
      let w1 := evalWalkN spec vi x1 l1; let w2 := evalWalkN spec vi x1 l2
      Nat.ble w1 2 && Nat.ble w2 2 && !Nat.beq w1 w2

private def nthDef {V : Type*} (d : V) : List V → ℕ → V
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthDef d xs n

private lemma nthDef_mem {V : Type*} (d : V) :
    ∀ {l : List V} {i : ℕ}, i < l.length → nthDef d l i ∈ l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, n + 1, hi =>
    List.mem_cons_of_mem _ (nthDef_mem d (Nat.lt_of_succ_lt_succ hi))

private lemma nthDef_inj {V : Type*} (d : V) :
    ∀ {l : List V}, l.Nodup → ∀ i < l.length, ∀ j < l.length,
      nthDef d l i = nthDef d l j → i = j
  | [], _, i, hi, _, _, _ => by simp at hi
  | _ :: _, _, 0, _, 0, _, _ => rfl
  | _ :: xs, hnd, 0, _, j + 1, hj, heq => by
    dsimp only [nthDef] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq ▸ nthDef_mem d (Nat.lt_of_succ_lt_succ hj))).elim
  | _ :: xs, hnd, i + 1, hi, 0, _, heq => by
    dsimp only [nthDef] at heq; rw [List.nodup_cons] at hnd
    exact (hnd.1 (heq.symm ▸ nthDef_mem d (Nat.lt_of_succ_lt_succ hi))).elim
  | _ :: xs, hnd, i + 1, hi, j + 1, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ
      (nthDef_inj d hnd.2 i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj) heq)

private lemma nodup_snoc {V : Type*} {v : V} :
    ∀ {l : List V}, l.Nodup → v ∉ l → (l ++ [v]).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hnot => by
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, nodup_snoc hnd.2 fun h => hnot (List.mem_cons_of_mem _ h)⟩
    rintro (hx | rfl); exact hnd.1 hx; exact hnot List.mem_cons_self

private lemma nodup_map_of_inj_on {V : Type*} {N : ℕ} {vtx : ℕ → V}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j) :
    ∀ {l : List ℕ}, l.Nodup → (∀ x ∈ l, x < N) → (l.map vtx).Nodup
  | [], _, _ => by simp
  | x :: xs, hnd, hall => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on hinj hnd.2 (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map]; rintro ⟨y, hy, hyx⟩
    exact hnd.1 (hinj y (hall y (List.mem_cons_of_mem _ hy)) x (hall x List.mem_cons_self) hyx ▸ hy)

private lemma zmod3_cast_mod_add {a b : ℕ} (ha : a < 3) (hb : b < 3) :
    (((a + b) % 3 : ℕ) : ZMod 3) = (a : ZMod 3) + (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_cast_ne {c : ZMod 3} {a b : ℕ} (hc : c ≠ 0)
    (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    c * (a : ZMod 3) ≠ c * (b : ZMod 3) := by
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact (hne rfl).elim
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert c hc; decide +kernel
  | n + 3, _ => omega
  | _, n + 3 => omega

private lemma zmod3_mul_surj {c : ZMod 3} (hc : c ≠ 0) (t : ZMod 3) :
    t = c * (0 : ℕ) ∨ t = c * (1 : ℕ) ∨ t = c * (2 : ℕ) := by
  revert c hc t; decide +kernel

private lemma zmod3_inv_mul {c a : ZMod 3} (hc : c ≠ 0) : c * (c * a) = a := by
  revert c a hc; decide +kernel

private lemma cons_rev_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (hab : G.Adj u v) (P : G.Walk u v) (hnd : P.support.Nodup) (hlen : 2 ≤ P.length) :
    (Walk.cons hab P.reverse).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.support_reverse, Walk.length_cons, Walk.length_reverse]
  exact ⟨List.nodup_reverse.mpr hnd, by omega⟩

private def buildEdgeWalkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → evalWalkN spec cur dst l < 3 →
      { P : G.Walk (vtx cur) (vtx dst) //
        P.support = (cur :: l).map vtx ∧ P.length = l.length ∧
          edgePathWeight w P = c * (evalWalkN spec cur dst l : ZMod 3) }
  | cur, dst, [], _, _, hev => by
    simp only [evalWalkN] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      exact ⟨Walk.nil, by simp, by simp, by simp [evalWalkN, Nat.beq_refl]⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [evalWalkN] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1 : spec cur nxt < 3 := by omega
      have hw2 : evalWalkN spec nxt dst rest < 3 := by omega
      obtain ⟨hst, hwst⟩ := hadj cur hcur nxt hnxt hw1
      obtain ⟨P', hsup', hlen', hwt'⟩ := buildEdgeWalkN hadj nxt dst rest hnxt hrest hw2
      refine ⟨Walk.cons hst P', by simp [hsup'], by simp [hlen'], ?_⟩
      simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2, Bool.and_self, ↓reduceIte]
      change edgePathWeight w (Walk.cons hst P') =
        c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
      rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod_add hw1 hw2]
    · omega

private lemma validWalkStruct_iff {N i : ℕ} {l : List ℕ} :
    validWalkStruct N i l = true ↔ i < N ∧ (∀ x ∈ l, x < N) ∧ (i :: l).Nodup := by
  unfold validWalkStruct
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private lemma realize_walkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N : ℕ} {vtx : ℕ → V} {S : Finset V} {c : ZMod 3} {spec : ℕ → ℕ → ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx : ∀ k < N, vtx k ∈ S)
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {i j : ℕ} {l : List ℕ}
    (hv : validWalkStruct N i l = true) (hlt : evalWalkN spec i j l < 3) :
    ∃ P : G.Walk (vtx i) (vtx j),
      P.IsPath ∧ (∀ z ∈ P.support, z ∈ S) ∧ P.length = l.length ∧
        edgePathWeight w P = c * (evalWalkN spec i j l : ZMod 3) := by
  obtain ⟨hi, hl, hnd⟩ := validWalkStruct_iff.mp hv
  obtain ⟨P, hsup, hlen, hwt⟩ := buildEdgeWalkN hadj i j l hi hl hlt
  refine ⟨P, ?_, ?_, hlen, hwt⟩
  · rw [Walk.isPath_def, hsup]
    refine nodup_map_of_inj_on hinj hnd fun k hk => ?_
    rw [List.mem_cons] at hk; exact hk.elim (fun e => e ▸ hi) (hl k)
  · intro z hz; rw [hsup, List.mem_map] at hz; obtain ⟨k, hk, rfl⟩ := hz
    rw [List.mem_cons] at hk
    exact hk.elim (fun e => e ▸ hvtx i hi) fun hk' => hvtx k (hl k hk')

private theorem sound_checkWitN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U S_tp : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ} {allowB : Bool} {tpV : Option ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hS_sub : S_tp ⊆ U)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_S : ∀ k < N, vtx k ∈ S_tp)
    (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wit : Wit} (hv : validWitStruct N allowB tpV wit = true)
    (hcw : checkWitN spec m_idx wit = true) :
    (allowB = true ∧ ConfigB U m) ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ v0 x1, tpV = some v0 ∧ x1 < N ∧ x1 ≠ v0 ∧ 1 ≤ m (vtx x1) ∧
        HasTwoPathWeights G w S_tp (vtx v0) (vtx x1) := by
  have hvtx_U : ∀ k < N, vtx k ∈ U := fun k hk => hS_sub (hvtx_S k hk)
  cases wit with
  | zeroCyc a b rest =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hb, hvw⟩, hlen2⟩
    have ha : a < N := (validWalkStruct_iff.mp hvw).1
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalWalkN spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalWalkN spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj a ha b hb hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize_walkN hinj hvtx_S hadj hvw hw2
    have hcyc := cons_rev_isCycle hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod_add hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgB i j =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨hallow, hi⟩, hj⟩, hne⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq] at hcw
    exact Or.inl ⟨hallow, vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hcw.1 (hm_le i hi), le_trans hcw.2 (hm_le j hj)⟩
  | cfgC2 i j l1 l2 =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalWalkN spec i j l1 < 3 := by omega
    have hw2 : evalWalkN spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN hinj hvtx_U hadj hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN hinj hvtx_U hadj hv2 hw2
    refine Or.inr (Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩)
    rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN (j := j) hinj hvtx_U hadj hv2 (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩))
    rcases zmod3_mul_surj hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩
  | twoPaths vi x1 l1 l2 =>
    cases tpV with
    | none => simp [validWitStruct] at hv
    | some v0 =>
      simp only [validWitStruct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hv
      rcases hv with ⟨⟨⟨⟨⟨rfl, hvi⟩, hx1⟩, hne⟩, hv1⟩, hv2⟩
      simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
      rcases hcw with ⟨hmx1, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
      have hw1 : evalWalkN spec vi x1 l1 < 3 := by omega
      have hw2 : evalWalkN spec vi x1 l2 < 3 := by omega
      obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize_walkN hinj hvtx_S hadj hv1 hw1
      obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize_walkN hinj hvtx_S hadj hv2 hw2
      refine Or.inr (Or.inr (Or.inr ⟨vi, x1, rfl, hx1, Ne.symm hne,
        le_trans hmx1 (hm_le x1 hx1), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩))
      rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w

private theorem sound_checkWitN_list {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U S_tp : Finset V} {m : V → ℕ} {N : ℕ} {vtx : ℕ → V} {c : ZMod 3}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ} {allowB : Bool} {tpV : Option ℕ}
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0) (hS_sub : S_tp ⊆ U)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_S : ∀ k < N, vtx k ∈ S_tp) (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hadj : ∀ i < N, ∀ j < N, spec i j < 3 →
      G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List Wit} (hval : wits.all (validWitStruct N allowB tpV) = true)
    (hany : wits.any (checkWitN spec m_idx) = true) :
    (allowB = true ∧ ConfigB U m) ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ v0 x1, tpV = some v0 ∧ x1 < N ∧ x1 ≠ v0 ∧ 1 ≤ m (vtx x1) ∧
        HasTwoPathWeights G w S_tp (vtx v0) (vtx x1) := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  exact sound_checkWitN hno hc hS_sub hinj hvtx_S hm_le hadj
    ((List.all_eq_true.mp hval) wit hw_mem) hcw

private def codeEdge {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) (v u : V) : ℕ :=
  if G.Adj v u then (c * w s(v, u)).val else 3

private lemma codeEdge_lt4 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) (v u : V) : codeEdge G w c v u < 4 := by
  by_cases ha : G.Adj v u <;> simp only [codeEdge, ha, ↓reduceIte]
  · have := ZMod.val_lt (c * w s(v, u)); omega
  · decide

private lemma codeEdge_eq3_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    (codeEdge G w c v u == 3) = true ↔ ¬ G.Adj v u := by
  by_cases ha : G.Adj v u
  · refine ⟨fun h => ?_, fun h => (h ha).elim⟩
    simp only [codeEdge, ha, ↓reduceIte, beq_iff_eq] at h
    have := ZMod.val_lt (c * w s(v, u)); omega
  · simp [codeEdge, ha]

private lemma codeEdge_lt3_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    codeEdge G w c v u < 3 ↔ G.Adj v u := by
  by_cases ha : G.Adj v u <;> simp only [codeEdge, ha, ↓reduceIte]
  · exact iff_of_true (ZMod.val_lt _) trivial
  · decide

private lemma codeEdge_spec {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} (hc : c ≠ 0)
    (h : codeEdge G w c v u < 3) :
    G.Adj v u ∧ w s(v, u) = c * (codeEdge G w c v u : ZMod 3) := by
  have ha : G.Adj v u := codeEdge_lt3_iff.mp h
  refine ⟨ha, ?_⟩
  simp only [codeEdge, ha, ↓reduceIte, ZMod.natCast_zmod_val]
  exact (zmod3_inv_mul hc).symm

private lemma codeEdge_spec_symm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} (hc : c ≠ 0)
    (h : codeEdge G w c v u < 3) :
    G.Adj u v ∧ w s(u, v) = c * (codeEdge G w c v u : ZMod 3) := by
  obtain ⟨ha, hw⟩ := codeEdge_spec hc h
  exact ⟨ha.symm, by rw [Sym2.eq_swap]; exact hw⟩

private lemma m_bound_codeEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ZMod 3) (c : ZMod 3) {C : Finset V} {m : V → ℕ}
    {v u : V} {d : ℕ} (hdeg : 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hd : degIn G C u ≤ d) :
    (if codeEdge G w c v u == 3 then 4 - d else 3 - d) ≤ m u := by
  by_cases ha : G.Adj v u
  · have hne3 : (codeEdge G w c v u == 3) = false := by
      rw [Bool.eq_false_iff]; exact fun h => (codeEdge_eq3_iff.mp h) ha
    simp only [hne3, Bool.false_eq_true, ↓reduceIte]; simp only [ha, ↓reduceIte] at hdeg; omega
  · have heq3 : (codeEdge G w c v u == 3) = true := codeEdge_eq3_iff.mpr ha
    simp only [heq3, ↓reduceIte]; simp only [ha, ↓reduceIte] at hdeg; omega

/-! ## 4. Kernel-Checked `Nat` Witness Tables for All 13 Core Obligations -/

private def validWitTailStruct (N p0 r0 : ℕ) : Wit → Bool
  | .zeroCyc a b rest =>
    !(((a == p0) && (b == r0)) || ((a == r0) && (b == p0))) &&
      validWitStruct N false none (.zeroCyc a b rest)
  | w => validWitStruct N false none w

private def specThmAN (wxy wxz wyz wvz : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 => wxy
  | 0, 2 | 2, 0 => wxz
  | 1, 2 | 2, 1 => wyz
  | 3, 0 | 0, 3 | 3, 1 | 1, 3 => 1
  | 3, 2 | 2, 3 => wvz
  | _, _ => 3

private def mThmAN (wvz : ℕ) : ℕ → ℕ
  | 0 | 1 => 1
  | 2 | 3 => if wvz == 3 then 2 else 1
  | _ => 0

private def specB4N (isK4 : Bool) (o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 | 1, 0 => if isK4 then 0 else 3
  | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | 4, 0 | 0, 4 => o0
  | 4, 1 | 1, 4 => o1
  | 4, 2 | 2, 4 => o2
  | 4, 3 | 3, 4 => o3
  | _, _ => 3

private def mB4N (isK4 : Bool) (o0 o1 o2 o3 : ℕ) : ℕ → ℕ :=
  let m0 := if isK4 then (if o0 == 3 then 1 else 0) else (if o0 == 3 then 2 else 1)
  let m1 := if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  let m2 := if o2 == 3 then 1 else 0
  let m3 := if o3 == 3 then 1 else 0
  let mv := natMax (natMax m0 m1) (natMax m2 m3)
  fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => mv | _ => 0

private def specBPocketN (o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 2, 3 | 3, 2 | 4, 0 | 0, 4 | 4, 1 | 1, 4 => 0
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | 5, 0 | 0, 5 => o0
  | 5, 1 | 1, 5 => o1
  | 5, 2 | 2, 5 => o2
  | 5, 3 | 3, 5 => o3
  | 5, 4 | 4, 5 => o4
  | _, _ => 3

private def mBPocketN (o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ :=
  let m0 := if o0 == 3 then 1 else 0
  let m1 := if o1 == 3 then 1 else 0
  let m2 := if o2 == 3 then 1 else 0
  let m3 := if o3 == 3 then 1 else 0
  let m4 := if o4 == 3 then 2 else 1
  let mv := natMax (natMax (natMax m0 m1) (natMax m2 m3)) m4
  fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => mv | _ => 0

private def specC1_4N (isK4 : Bool) (wrl wvl o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 0, 4 | 4, 0 => wrl
  | 5, 4 | 4, 5 => wvl
  | 5, 0 | 0, 5 => o0
  | 5, 1 | 1, 5 => o1
  | 5, 2 | 2, 5 => o2
  | 5, 3 | 3, 5 => o3
  | i, j => if Nat.ble i 3 && Nat.ble j 3 then specB4N isK4 o0 o1 o2 o3 i j else 3

private def mC1_4N (isK4 : Bool) (o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 | 5 => 2
  | _ => 0

private def specC1_PocketN (wrl wvl o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 4, 5 | 5, 4 => wrl
  | 6, 5 | 5, 6 => wvl
  | 6, 0 | 0, 6 => o0
  | 6, 1 | 1, 6 => o1
  | 6, 2 | 2, 6 => o2
  | 6, 3 | 3, 6 => o3
  | 6, 4 | 4, 6 => o4
  | i, j => if Nat.ble i 4 && Nat.ble j 4 then specBPocketN o0 o1 o2 o3 o4 i j else 3

private def mC1_PocketN (o0 o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => if o0 == 3 then 1 else 0
  | 1 => if o1 == 3 then 1 else 0
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 => 0
  | 5 | 6 => 2
  | _ => 0

private def specC2_4N (isK4 : Bool) (wt wpl wvp wvl o0 o1 o2 o3 : ℕ) : ℕ → ℕ → ℕ
  | 4, 0 | 0, 4 => wt
  | 4, 5 | 5, 4 => wpl
  | 6, 4 | 4, 6 => wvp
  | 6, 5 | 5, 6 => wvl
  | 6, 0 | 0, 6 => o0
  | 6, 1 | 1, 6 => o1
  | 6, 2 | 2, 6 => o2
  | 6, 3 | 3, 6 => o3
  | i, j => if Nat.ble i 3 && Nat.ble j 3 then specB4N isK4 o0 o1 o2 o3 i j else 3

private def mC2_4N (isK4 : Bool) (o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 | 4 => 0
  | 1 => if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 5 | 6 => 2
  | _ => 0

private def specC2_PocketN (wt wpl wvp wvl o0 o1 o2 o3 o4 : ℕ) : ℕ → ℕ → ℕ
  | 5, 4 | 4, 5 => wt
  | 5, 6 | 6, 5 => wpl
  | 7, 5 | 5, 7 => wvp
  | 7, 6 | 6, 7 => wvl
  | 7, 0 | 0, 7 => o0
  | 7, 1 | 1, 7 => o1
  | 7, 2 | 2, 7 => o2
  | 7, 3 | 3, 7 => o3
  | 7, 4 | 4, 7 => o4
  | i, j => if Nat.ble i 4 && Nat.ble j 4 then specBPocketN o0 o1 o2 o3 o4 i j else 3

private def mC2_PocketN (o0 o1 o2 o3 : ℕ) : ℕ → ℕ
  | 0 => if o0 == 3 then 1 else 0
  | 1 => if o1 == 3 then 1 else 0
  | 2 => if o2 == 3 then 1 else 0
  | 3 => if o3 == 3 then 1 else 0
  | 4 | 5 => 0
  | 6 | 7 => 2
  | _ => 0

private def witsThmA : List Wit := [
  .cfgC3 0 2 [2] [3, 1, 2] [1, 2],
  .zeroCyc 0 1 [3, 2, 1],
  .cfgC3 0 1 [1] [2, 3, 1] [2, 1],
  .cfgC2 2 3 [0, 1, 3] [1, 0, 3],
  .zeroCyc 0 1 [2, 3, 1],
  .cfgC2 2 3 [0, 1, 3] [0, 3],
  .cfgC3 0 2 [2] [1, 3, 2] [1, 2],
  .zeroCyc 0 2 [3, 2],
  .zeroCyc 1 2 [3, 2]
]

private def witsB1D : List Wit := [
  .twoPaths 4 0 [3, 1, 2, 0] [3, 0],
  .twoPaths 4 0 [2, 1, 3, 0] [2, 0],
  .twoPaths 4 2 [1, 3, 0, 2] [1, 2],
  .twoPaths 4 2 [0, 3, 1, 2] [0, 2]
]

private def witsB2D : List Wit := [
  .cfgC2 0 4 [2, 1, 3, 4] [2, 3, 4],
  .cfgC2 1 4 [3, 0, 2, 4] [2, 4],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .cfgC3 1 4 [4] [3, 0, 2, 4] [2, 4],
  .zeroCyc 1 2 [4, 2],
  .cfgC3 3 4 [2, 4] [0, 2, 1, 4] [0, 2, 4],
  .cfgC3 0 4 [2, 4] [2, 1, 4] [3, 1, 2, 4],
  .zeroCyc 0 2 [4, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 4] [2, 3, 4],
  .zeroCyc 0 2 [4, 3, 2],
  .zeroCyc 0 2 [4, 1, 2],
  .cfgC3 2 3 [3] [0, 4, 1, 3] [0, 3],
  .cfgC3 2 4 [3, 4] [1, 3, 0, 4] [0, 3, 4],
  .zeroCyc 2 3 [4, 3],
  .cfgC3 2 4 [1, 4] [1, 3, 0, 4] [0, 3, 1, 4],
  .cfgC3 1 4 [2, 3, 4] [2, 0, 4] [2, 0, 3, 4],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 4] [1, 3, 0, 4]
]

private def witsB1K : List Wit := [
  .twoPaths 4 0 [3, 1, 2, 0] [3, 0],
  .twoPaths 4 3 [2, 3] [2, 0, 1, 3],
  .twoPaths 4 2 [1, 3, 0, 2] [1, 0, 2],
  .twoPaths 4 1 [0, 1] [0, 2, 1],
  .zeroCyc 0 1 [4, 1],
  .zeroCyc 0 2 [4, 1, 2],
  .zeroCyc 0 1 [2, 4, 1],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .zeroCyc 0 1 [4, 2, 1],
  .zeroCyc 2 3 [4, 3],
  .zeroCyc 0 1 [4, 3, 2, 1],
  .zeroCyc 0 2 [4, 3, 1, 2]
]

private def witsB2K : List Wit := [
  .zeroCyc 2 3 [4, 3],
  .zeroCyc 0 1 [3, 4, 2, 1],
  .cfgC3 0 4 [1, 2, 3, 4] [1, 2, 4] [2, 1, 3, 4],
  .cfgC3 0 1 [1] [2, 4, 3, 1] [2, 1],
  .zeroCyc 0 2 [3, 4, 1, 2],
  .cfgC3 0 4 [1, 4] [2, 1, 3, 4] [1, 2, 3, 4],
  .zeroCyc 0 1 [3, 4, 1],
  .zeroCyc 0 2 [3, 1, 4, 2],
  .cfgC3 0 4 [1, 4] [3, 1, 2, 4] [1, 2, 4],
  .zeroCyc 0 1 [2, 4, 1],
  .cfgC3 2 4 [3, 4] [0, 3, 1, 4] [0, 1, 3, 4],
  .cfgC3 3 4 [2, 4] [0, 2, 1, 4] [0, 1, 2, 4],
  .cfgC3 2 4 [0, 1, 4] [0, 1, 3, 4] [0, 3, 1, 4],
  .cfgC3 3 4 [0, 1, 4] [0, 1, 2, 4] [0, 2, 1, 4],
  .zeroCyc 0 2 [4, 3, 1, 2],
  .cfgC3 1 4 [0, 4] [2, 0, 3, 4] [0, 2, 3, 4],
  .zeroCyc 0 1 [4, 3, 2, 1],
  .zeroCyc 0 3 [4, 2, 1, 3],
  .cfgC3 1 4 [0, 4] [3, 0, 2, 4] [0, 2, 4],
  .zeroCyc 0 1 [4, 2, 1],
  .zeroCyc 0 1 [4, 1],
  .zeroCyc 0 2 [4, 1, 2],
  .cfgC3 2 3 [3] [0, 4, 1, 3] [0, 1, 3],
  .cfgC3 2 4 [3, 4] [1, 3, 0, 4] [0, 1, 3, 4],
  .cfgC3 3 4 [2, 4] [1, 2, 0, 4] [0, 1, 2, 4],
  .cfgC3 1 4 [0, 2, 3, 4] [2, 0, 4] [0, 4],
  .cfgC3 1 4 [0, 2, 4] [2, 0, 4] [0, 4]
]

private def witsB1P : List Wit := [
  .twoPaths 5 0 [4, 0] [4, 1, 2, 0],
  .twoPaths 5 4 [3, 0, 2, 1, 4] [3, 0, 4],
  .twoPaths 5 3 [2, 3] [2, 0, 3],
  .twoPaths 5 2 [1, 3, 0, 2] [1, 2],
  .twoPaths 5 1 [0, 4, 1] [0, 2, 1]
]

private def witsB2P : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 3, 5],
  .zeroCyc 0 2 [4, 5, 3, 1, 2],
  .cfgC3 0 4 [4] [2, 1, 3, 5, 4] [2, 1, 4],
  .zeroCyc 0 2 [4, 5, 3, 2],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 2, 5],
  .zeroCyc 0 2 [3, 1, 4, 5, 2],
  .cfgC3 1 4 [4] [3, 0, 2, 5, 4] [2, 0, 4],
  .zeroCyc 0 2 [4, 5, 2],
  .cfgC2 4 5 [1, 5] [0, 2, 1, 5],
  .zeroCyc 1 4 [5, 4],
  .zeroCyc 0 2 [4, 5, 1, 2],
  .cfgC3 3 4 [0, 2, 1, 4] [0, 4] [0, 2, 1, 5, 4],
  .cfgC2 4 5 [0, 5] [1, 2, 0, 5],
  .zeroCyc 0 4 [5, 4],
  .zeroCyc 0 2 [5, 4, 1, 2],
  .cfgC3 2 4 [0, 3, 1, 4] [0, 4] [1, 3, 0, 5, 4],
  .zeroCyc 0 2 [5, 3, 2],
  .zeroCyc 2 3 [5, 3],
  .zeroCyc 0 2 [5, 3, 1, 2]
]

private def witsC1D : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 2, 3, 5],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 2, 5],
  .cfgC2 4 5 [5] [0, 2, 1, 5],
  .zeroCyc 0 2 [4, 5, 1, 2],
  .zeroCyc 0 4 [5, 4],
  .cfgC2 4 5 [5] [0, 5],
  .cfgC3 2 5 [1, 5] [1, 3, 0, 4, 5] [0, 3, 1, 5],
  .cfgC2 1 4 [2, 0, 5, 4] [2, 0, 4],
  .cfgC3 2 3 [3] [0, 4, 5, 1, 3] [0, 3],
  .cfgC3 2 4 [1, 5, 4] [1, 3, 0, 4] [0, 3, 1, 5, 4],
  .cfgC2 1 5 [2, 0, 4, 5] [2, 0, 5],
  .cfgC3 2 4 [0, 4] [0, 3, 1, 5, 4] [1, 3, 0, 4]
]

private def witsC1K : List Wit := [
  .cfgC2 4 5 [0, 2, 1, 3, 5] [0, 1, 2, 3, 5],
  .cfgC2 4 5 [0, 3, 1, 2, 5] [0, 1, 2, 5],
  .cfgC2 4 5 [0, 1, 5] [0, 2, 1, 5],
  .zeroCyc 0 4 [5, 4],
  .cfgC2 4 5 [5] [0, 5],
  .cfgC3 1 4 [0, 4] [2, 0, 5, 4] [0, 5, 4],
  .cfgC3 1 4 [0, 4] [0, 5, 4] [2, 0, 4],
  .cfgC3 1 5 [0, 5] [2, 0, 4, 5] [0, 4, 5],
  .cfgC3 1 4 [0, 5, 4] [0, 4] [2, 0, 5, 4],
  .cfgC3 1 4 [0, 5, 4] [2, 0, 4] [0, 4],
  .cfgC3 1 5 [0, 5] [0, 4, 5] [2, 0, 5]
]

private def witsC1P : List Wit := [
  .zeroCyc 4 5 [6, 5],
  .cfgC2 5 6 [6] [4, 6],
  .cfgC2 5 6 [4, 0, 2, 1, 3, 6] [4, 0, 2, 3, 6],
  .cfgC2 5 6 [4, 0, 3, 1, 2, 6] [4, 0, 2, 6],
  .cfgC2 5 6 [4, 1, 6] [4, 0, 2, 1, 6],
  .cfgC2 5 6 [4, 0, 6] [4, 1, 2, 0, 6],
  .cfgC3 0 5 [4, 5] [2, 1, 4, 6, 5] [2, 1, 4, 5],
  .cfgC3 0 5 [2, 1, 4, 6, 5] [4, 6, 5] [2, 1, 4, 5],
  .cfgC3 0 6 [4, 6] [2, 1, 4, 5, 6] [2, 1, 4, 6],
  .cfgC3 0 5 [2, 1, 4, 5] [4, 5] [2, 1, 4, 6, 5],
  .cfgC3 0 5 [4, 6, 5] [2, 1, 4, 5] [2, 1, 4, 6, 5],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [4, 5, 6] [2, 1, 4, 6]
]

private def witsC2D : List Wit := [
  .cfgC2 5 6 [6] [4, 6],
  .zeroCyc 4 5 [6, 5],
  .cfgC2 1 5 [2, 0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC2 5 6 [4, 6] [4, 0, 2, 1, 6],
  .cfgC3 1 5 [6, 4, 5] [2, 0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC3 2 5 [1, 3, 0, 4, 5] [0, 4, 5] [0, 3, 1, 6, 4, 5],
  .cfgC2 5 6 [4, 0, 3, 1, 2, 6] [4, 0, 2, 6],
  .cfgC2 1 6 [2, 0, 4, 5, 6] [2, 0, 4, 6],
  .zeroCyc 0 2 [4, 6, 1, 2],
  .cfgC3 2 6 [1, 3, 0, 4, 5, 6] [0, 4, 5, 6] [0, 3, 1, 6],
  .cfgC3 2 5 [0, 4, 5] [0, 3, 1, 6, 4, 5] [1, 3, 0, 4, 5],
  .cfgC3 2 6 [0, 4, 5, 6] [0, 3, 1, 6] [1, 3, 0, 4, 5, 6],
  .cfgC3 2 5 [0, 3, 1, 6, 4, 5] [1, 3, 0, 4, 6, 5] [0, 4, 6, 5],
  .cfgC3 1 5 [6, 4, 5] [2, 0, 4, 5] [2, 0, 4, 6, 5]
]

private def witsC2K : List Wit := [
  .cfgC2 5 6 [6] [4, 6],
  .zeroCyc 4 5 [6, 5],
  .cfgC3 1 5 [0, 4, 5] [2, 0, 4, 6, 5] [0, 4, 6, 5],
  .cfgC2 5 6 [4, 0, 1, 6] [4, 6],
  .cfgC2 5 6 [4, 0, 2, 1, 6] [4, 0, 1, 6],
  .cfgC3 1 5 [0, 4, 5] [0, 4, 6, 5] [2, 0, 4, 5],
  .cfgC3 1 6 [0, 4, 6] [2, 0, 4, 5, 6] [0, 4, 5, 6],
  .cfgC3 1 5 [0, 4, 6, 5] [0, 4, 5] [2, 0, 4, 6, 5],
  .cfgC3 1 6 [0, 4, 6] [0, 4, 5, 6] [2, 0, 4, 6],
  .cfgC3 1 5 [0, 4, 6, 5] [2, 0, 4, 5] [0, 4, 5],
  .cfgC3 1 5 [2, 0, 4, 5] [0, 4, 5] [0, 4, 6, 5],
  .cfgC3 1 6 [0, 4, 5, 6] [0, 4, 6] [2, 0, 4, 5, 6],
  .cfgC3 1 5 [2, 0, 4, 6, 5] [0, 4, 6, 5] [0, 4, 5],
  .cfgC3 1 6 [2, 0, 4, 6] [0, 4, 6] [0, 4, 5, 6],
  .cfgC3 1 6 [2, 0, 4, 5, 6] [0, 4, 5, 6] [0, 4, 6],
  .cfgC3 1 6 [0, 4, 5, 6] [2, 0, 4, 6] [0, 4, 6]
]

private def witsC2P : List Wit := [
  .cfgC2 6 7 [7] [5, 7],
  .zeroCyc 5 6 [7, 6],
  .cfgC3 0 6 [4, 5, 6] [2, 1, 4, 5, 7, 6] [2, 1, 4, 5, 6],
  .cfgC2 6 7 [5, 4, 0, 7] [5, 7],
  .cfgC2 6 7 [5, 4, 1, 2, 0, 7] [5, 4, 0, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 7, 6] [4, 5, 7, 6] [2, 1, 4, 5, 6],
  .cfgC3 0 7 [4, 5, 7] [2, 1, 4, 5, 6, 7] [2, 1, 4, 5, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [4, 5, 6] [2, 1, 4, 5, 7, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 6, 7] [4, 5, 6, 7] [2, 1, 4, 5, 7],
  .cfgC3 0 6 [4, 5, 7, 6] [2, 1, 4, 5, 6] [2, 1, 4, 5, 7, 6],
  .cfgC3 0 6 [2, 1, 4, 5, 6] [2, 1, 4, 5, 7, 6] [4, 5, 7, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 7] [4, 5, 7] [2, 1, 4, 5, 6, 7],
  .cfgC3 0 6 [2, 1, 4, 5, 7, 6] [2, 1, 4, 5, 6] [4, 5, 6],
  .cfgC3 0 7 [2, 1, 4, 5, 7] [2, 1, 4, 5, 6, 7] [4, 5, 6, 7],
  .cfgC3 0 7 [2, 1, 4, 5, 6, 7] [2, 1, 4, 5, 7] [4, 5, 7],
  .cfgC3 0 7 [4, 5, 6, 7] [2, 1, 4, 5, 7] [2, 1, 4, 5, 6, 7]
]

private theorem witsThmA_v : witsThmA.all (validWitStruct 4 true none) = true := by decide +kernel
private theorem witsB1D_v : witsB1D.all (validWitStruct 5 true (some 4)) = true := by decide +kernel
private theorem witsB2D_v : witsB2D.all (validWitStruct 5 true none) = true := by decide +kernel
private theorem witsB1K_v : witsB1K.all (validWitStruct 5 true (some 4)) = true := by decide +kernel
private theorem witsB2K_v : witsB2K.all (validWitStruct 5 true none) = true := by decide +kernel
private theorem witsB1P_v : witsB1P.all (validWitStruct 6 true (some 5)) = true := by decide +kernel
private theorem witsB2P_v : witsB2P.all (validWitStruct 6 true none) = true := by decide +kernel
private theorem witsC1D_v : witsC1D.all (validWitStruct 6 false none) = true := by decide +kernel
private theorem witsC1K_v : witsC1K.all (validWitStruct 6 false none) = true := by decide +kernel
private theorem witsC1P_v : witsC1P.all (validWitStruct 7 false none) = true := by decide +kernel
private theorem witsC2D_v : witsC2D.all (validWitTailStruct 7 4 0) = true := by decide +kernel
private theorem witsC2K_v : witsC2K.all (validWitTailStruct 7 4 0) = true := by decide +kernel
private theorem witsC2P_v : witsC2P.all (validWitTailStruct 8 5 4) = true := by decide +kernel

private theorem thmA_okN :
    (allNat3 fun wxy => allNat3 fun wxz => allNat3 fun wyz => allNat4 fun wvz =>
      !(((wxy == 0) && ((wxz + wyz) % 3 == 2)) || ((wxy == 2) && ((wxz + wyz) % 3 == 0))) ||
        (((wvz == 3) || (wvz == 0)) && (wxy == 0) && (wxz == 1) && (wyz == 1)) ||
        witsThmA.any (checkWitN (specThmAN wxy wxz wyz wvz) (mThmAN wvz))) = true := by
  decide +kernel

private theorem b1D_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        witsB1D.any (checkWitN (specB4N false o0 o1 o2 o3) (mB4N false o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b2D_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((Nat.ble o0 2) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (Nat.ble o1 2) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 0) && (o1 == 0) && (o2 == 3) && (o3 == 3)) ||
        witsB2D.any (checkWitN (specB4N false o0 o1 o2 o3) (mB4N false o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b1K_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        witsB1K.any (checkWitN (specB4N true o0 o1 o2 o3) (mB4N true o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b2K_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((Nat.ble o0 2) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (Nat.ble o1 2) && (o2 == 3) && (o3 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (Nat.ble o2 2) && (o3 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (Nat.ble o3 2)) ||
        witsB2K.any (checkWitN (specB4N true o0 o1 o2 o3) (mB4N true o0 o1 o2 o3))) = true := by
  decide +kernel

private theorem b1P_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 => allNat4 fun o4 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (o4 == 3)) ||
        witsB1P.any (checkWitN (specBPocketN o0 o1 o2 o3 o4) (mBPocketN o0 o1 o2 o3 o4))) =
      true := by decide +kernel

private theorem b2P_okN :
    (allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 => allNat4 fun o4 =>
      ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (o4 == 3)) ||
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3) && (Nat.ble o4 2)) ||
        witsB2P.any (checkWitN (specBPocketN o0 o1 o2 o3 o4) (mBPocketN o0 o1 o2 o3 o4))) =
      true := by decide +kernel

private theorem c1D_okN :
    (allNat3 fun wrl => allNat3 fun wvl =>
      allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
          witsC1D.any (checkWitN (specC1_4N false wrl wvl o0 o1 o2 o3)
            (mC1_4N false o1 o2 o3))) = true := by decide +kernel

private theorem c1K_okN :
    (allNat3 fun wrl => allNat3 fun wvl =>
      allNat4 fun o0 => allNat4 fun o1 => allNat4 fun o2 => allNat4 fun o3 =>
        ((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) ||
          witsC1K.any (checkWitN (specC1_4N true wrl wvl o0 o1 o2 o3)
            (mC1_4N true o1 o2 o3))) = true := by decide +kernel

private theorem c1P_okN :
    (allNat3 fun wrl => allNat3 fun wvl => allNat3 fun ox =>
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl ox 3 3 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 ox 3 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 ox 3 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 ox 3) (mC1_PocketN 0 0 0 0)) &&
      witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 3 ox) (mC1_PocketN 3 3 3 3))) =
      true := by decide +kernel

private theorem c2D_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o1 => allNat4 fun o2 =>
          witsC2D.any (checkWitN (specC2_4N false wt wpl wvp wvl 3 o1 o2 3)
            (mC2_4N false o1 o2 0)))) = true := by decide +kernel

private theorem c2K_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o1 =>
          witsC2K.any (checkWitN (specC2_4N true wt wpl wvp wvl 3 o1 3 3)
            (mC2_4N true o1 0 0)))) = true := by decide +kernel

private theorem c2P_okN :
    (allNat3 fun wt => allNat3 fun wpl => allNat3 fun wvp =>
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      Nat.beq wvl 0 ||
        (allNat4 fun o0 =>
          witsC2P.any (checkWitN (specC2_PocketN wt wpl wvp wvl o0 3 3 3 3)
            (mC2_PocketN o0 0 0 0)))) = true := by decide +kernel

/-! ## 5. Theorem A (`|C| = 3` `StalledC2`) and Shared Core Model Helpers -/

private lemma degIn_le_card_sub_three {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u z₁ z₂ : V} (hu : u ∈ S) (hz₁ : z₁ ∈ S)
    (hz₂ : z₂ ∈ S) (h1u : z₁ ≠ u) (h2u : z₂ ≠ u) (h21 : z₂ ≠ z₁)
    (hn1 : ¬ G.Adj u z₁) (hn2 : ¬ G.Adj u z₂) :
    degIn G S u ≤ S.card - 3 := by
  have hsub : S.filter (G.Adj u) ⊆ ((S.erase u).erase z₁).erase z₂ := by
    intro z hz; rw [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · rintro rfl; exact hn2 hz.2
    · rintro rfl; exact hn1 hz.2
    · exact Finset.mem_erase.mpr ⟨hz.2.ne', hz.1⟩
  have hz1E : z₁ ∈ S.erase u := Finset.mem_erase.mpr ⟨h1u, hz₁⟩
  have hz2E : z₂ ∈ (S.erase u).erase z₁ :=
    Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h2u, hz₂⟩⟩
  calc degIn G S u = (S.filter (G.Adj u)).card := rfl
    _ ≤ (((S.erase u).erase z₁).erase z₂).card := Finset.card_le_card hsub
    _ = ((S.erase u).erase z₁).card - 1 := Finset.card_erase_of_mem hz2E
    _ = (S.erase u).card - 1 - 1 := by rw [Finset.card_erase_of_mem hz1E]
    _ = S.card - 1 - 1 - 1 := by rw [Finset.card_erase_of_mem hu]
    _ = S.card - 3 := by omega

private lemma nat_lt3_eq_of_zmod3 {n k : ℕ} (hn : n < 3) (hk : k < 3)
    (h : (n : ZMod 3) = (k : ZMod 3)) : n = k := by
  match n, k with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => revert h; decide +kernel
  | m + 3, _ => omega
  | _, m + 3 => omega

private lemma zmod3_mul_two_c {c : ZMod 3} (hc : c ≠ 0) : c * (2 * c) = (2 : ℕ) := by
  revert c hc; decide +kernel

private lemma zero_ne_two_mul {c : ZMod 3} (hc : c ≠ 0) : (0 : ZMod 3) ≠ 2 * c := by
  revert c hc; decide +kernel

private lemma card_three_eq_triple {V : Type*} [DecidableEq V] {C : Finset V} {x y : V}
    (hc : C.card = 3) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ z ∈ C, x ≠ z ∧ y ≠ z ∧ C = {x, y, z} := by
  have hyE : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have h1 : ((C.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, Finset.card_erase_of_mem hx, hc]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hzmem : z ∈ (C.erase x).erase y := by rw [hz]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hzmem
  refine ⟨z, hzmem.2.2, hzmem.2.1.symm, hzmem.1.symm, ?_⟩
  ext u; constructor
  · intro hu
    by_cases hux : u = x
    · simp [hux]
    · by_cases huy : u = y
      · simp [huy]
      · have huR : u ∈ (C.erase x).erase y :=
          Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, hu⟩⟩
        rw [hz, Finset.mem_singleton] at huR; simp [huR]
  · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hzmem.2.2

private lemma path_in_triple_cases {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z)
    {P : G.Walk x y} (hP : P.IsPath) (hPC : ∀ u ∈ P.support, u ∈ ({x, y, z} : Finset V)) :
    (G.Adj x y ∧ edgePathWeight w P = w s(x, y)) ∨
      (G.Adj x z ∧ G.Adj z y ∧ edgePathWeight w P = w s(x, z) + w s(z, y)) := by
  cases P with
  | nil => exact (hxy rfl).elim
  | @cons _ u₁ _ h1 P1 =>
    have hu1 : u₁ ∈ ({x, y, z} : Finset V) := hPC u₁ (by simp)
    rw [Walk.cons_isPath_iff] at hP; rcases hP with ⟨hP1, hx_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
    rcases hu1 with rfl | rfl | hu1z
    · exact (h1.ne rfl).elim
    · cases P1 with
      | nil => exact Or.inl ⟨h1, by simp⟩
      | @cons _ _ _ _ P2 =>
        rw [Walk.cons_isPath_iff] at hP1; exact (hP1.2 (Walk.end_mem_support P2)).elim
    · subst u₁; cases P1 with
      | nil => exact (hyz.symm rfl).elim
      | @cons _ u₂ _ h2 P2 =>
        have hu2 : u₂ ∈ ({x, y, z} : Finset V) := hPC u₂ (by simp)
        have hne_xu2 : u₂ ≠ x := by
          rintro rfl; exact hx_not (List.mem_cons_of_mem _ (Walk.start_mem_support P2))
        rw [Walk.cons_isPath_iff] at hP1; rcases hP1 with ⟨hP2, _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with hu2x | hu2y | hu2z
        · exact (hne_xu2 hu2x).elim
        · subst u₂; cases P2 with
          | nil => exact Or.inr ⟨h1, h2, by simp⟩
          | @cons _ _ _ _ P3 =>
            rw [Walk.cons_isPath_iff] at hP2; exact (hP2.2 (Walk.end_mem_support P3)).elim
        · exact (h2.ne hu2z.symm).elim

/-- **Theorem A (`|C| = 3` `StalledC2` Core Birth):** -/
theorem stalledC2_card_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hcard : C.card = 3) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hst : StalledC2 G w m v C) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ (∃ r ∈ U, EscapingCore G w U r) := by
  obtain ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx, hmy, c, hc, hwvx, hwvy,
    P₀, P₂, hP₀, hP₂, hP₀C, hP₂C, hwP₀, hwP₂⟩ := hst
  obtain ⟨z, hzC, hxz, hyz, hCeq⟩ := card_three_eq_triple hcard hxC hyC hxy
  have hv_not_C : v ∉ C := by rw [hCE]; simp
  have hxv : x ≠ v := fun e => hv_not_C (e ▸ hxC)
  have hyv : y ≠ v := fun e => hv_not_C (e ▸ hyC)
  have hzv : z ≠ v := fun e => hv_not_C (e ▸ hzC)
  have hxU : x ∈ U := Finset.mem_of_mem_erase (hCE ▸ hxC)
  have hyU : y ∈ U := Finset.mem_of_mem_erase (hCE ▸ hyC)
  have hzU : z ∈ U := Finset.mem_of_mem_erase (hCE ▸ hzC)
  have hU_eq : U = {v, z, x, y} := by
    have hins : insert v C = U := by rw [hCE, Finset.insert_erase hvU]
    rw [← hins, hCeq]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have h0_c := path_in_triple_cases (w := w) hxy hyz hP₀ (fun u hu => hCeq ▸ hP₀C u hu)
  have h2_c := path_in_triple_cases (w := w) hxy hyz hP₂ (fun u hu => hCeq ▸ hP₂C u hu)
  have h02_ne := zero_ne_two_mul hc
  have htri : G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧
      ((w s(x, y) = 0 ∧ w s(x, z) + w s(y, z) = 2 * c) ∨
       (w s(x, y) = 2 * c ∧ w s(x, z) + w s(y, z) = 0)) := by
    have hsw : s(z, y) = s(y, z) := Sym2.eq_swap
    rcases h0_c with ⟨hxyA, hw0⟩ | ⟨hxzA, hzyA, hw0⟩ <;>
      rcases h2_c with ⟨hxyB, hw2⟩ | ⟨hxzB, hzyB, hw2⟩
    · exact (h02_ne (by rw [← hwP₀, ← hwP₂, hw0, hw2])).elim
    · exact ⟨hxyA, hxzB, hzyB, Or.inl ⟨by rw [← hw0, hwP₀], by rw [← hsw, ← hw2, hwP₂]⟩⟩
    · exact ⟨hxyB, hxzA, hzyA, Or.inr ⟨by rw [← hw2, hwP₂], by rw [← hsw, ← hw0, hwP₀]⟩⟩
    · exact (h02_ne (by rw [← hwP₀, ← hwP₂, hw0, hw2])).elim
  rcases htri with ⟨hxyA, hxzA, hzyA, hw_cases⟩
  let wxy := (c * w s(x, y)).val; let wxz := (c * w s(x, z)).val
  let wyz := (c * w s(y, z)).val; let wvz := codeEdge G w c v z
  have hpairB : (((wxy == 0) && ((wxz + wyz) % 3 == 2)) ||
      ((wxy == 2) && ((wxz + wyz) % 3 == 0))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases hw_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨by simp [wxy, h1], nat_lt3_eq_of_zmod3 (Nat.mod_lt _ (by decide)) (by
      decide) ?_⟩
      rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← mul_add, h2, zmod3_mul_two_c hc]
    · right; refine ⟨nat_lt3_eq_of_zmod3 (ZMod.val_lt _) (by decide) ?_,
        nat_lt3_eq_of_zmod3 (Nat.mod_lt _ (by decide)) (by decide) ?_⟩
      · rw [ZMod.natCast_zmod_val, h1, zmod3_mul_two_c hc]
      · rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ← mul_add, h2, mul_zero]; rfl
  have hcov := (allNat4_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp
    ((allNat3_iff _).mp thmA_okN wxy (ZMod.val_lt _)) wxz (ZMod.val_lt _))
    wyz (ZMod.val_lt _)) wvz (codeEdge_lt4 G w c v z)
  rw [hpairB] at hcov
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  have hnd_v : ([v, z, x, y] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, hxy, not_false, by simp⟩
    · rintro (rfl | rfl | rfl); exact hzv rfl; exact hxv rfl; exact hyv rfl
    · rintro (rfl | rfl); exact hxz.symm rfl; exact hyz.symm rfl
  rcases hcov with ⟨⟨⟨hwvz30, hwxy0⟩, hwxz1⟩, hwyz1⟩ | hany
  · have hxy0 : w s(x, y) = 0 := by
      calc w s(x, y) = c * (c * w s(x, y)) := (zmod3_inv_mul hc).symm
        _ = c * (wxy : ZMod 3) := by rw [ZMod.natCast_zmod_val]
        _ = 0 := by rw [hwxy0]; simp
    have hzx_c : w s(z, x) = c := by
      calc w s(z, x) = w s(x, z) := congrArg w Sym2.eq_swap
        _ = c * (wxz : ZMod 3) := by rw [ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
        _ = c := by rw [hwxz1]; simp
    have hzy_c : w s(z, y) = c := by
      calc w s(z, y) = w s(y, z) := congrArg w Sym2.eq_swap
        _ = c * (wyz : ZMod 3) := by rw [ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
        _ = c := by rw [hwyz1]; simp
    rcases hwvz30 with hwvz3 | hwvz0
    · have h3eq : (codeEdge G w c v z == 3) = true := beq_iff_eq.mpr hwvz3
      have hnvz : ¬ G.Adj v z := codeEdge_eq3_iff.mp h3eq
      exact Or.inr (Or.inr (Or.inr ⟨v, hvU, Or.inl ⟨v, z, x, y, hnd_v, hU_eq, Or.inl rfl,
        hnvz, hxyA, hvx, hvy, hxzA.symm, hzyA, hxy0, c, hc, hwvx, hwvy, hzx_c, hzy_c⟩⟩))
    · have h0eq : codeEdge G w c v z = 0 := hwvz0
      obtain ⟨hvzA, hwvz_c⟩ := codeEdge_spec hc (by omega : codeEdge G w c v z < 3)
      have hwvz_z : w s(v, z) = 0 := by rw [hwvz_c, h0eq]; simp
      exact Or.inr (Or.inr (Or.inr ⟨v, hvU, Or.inr (Or.inl ⟨v, z, x, y, hnd_v, hU_eq, hvU,
        hvzA, hxyA, hvx, hvy, hxzA.symm, hzyA, hwvz_z, hxy0, c, hc, hwvx, hwvy, hzx_c, hzy_c⟩)⟩))
  · have hnd4 : ([x, y, z, v] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨?_, ?_, hzv, not_false, by simp⟩
      · rintro (rfl | rfl | rfl); exact hxy rfl; exact hxz rfl; exact hxv rfl
      · rintro (rfl | rfl); exact hyz rfl; exact hyv rfl
    let vtx := nthDef v [x, y, z, v]
    have hinj := nthDef_inj v hnd4
    have hvtx_U : ∀ k < 4, vtx k ∈ U := by
      intro k hk; match k with | 0 => exact hxU | 1 => exact hyU | 2 => exact hzU | 3 => exact hvU
    have hdegz : degIn G C z ≤ 2 := by have := degIn_le_card_sub_one G C hzC; omega
    have hmz := m_bound_codeEdge G w c (hdeg z hzC) hdegz
    have hm_le : ∀ k < 4, mThmAN wvz k ≤ m (vtx k) := by
      intro k hk
      match k with
      | 0 => change 1 ≤ m x; omega
      | 1 => change 1 ≤ m y; omega
      | 2 => change mThmAN wvz 2 ≤ m z; dsimp only [mThmAN, wvz]; exact hmz
      | 3 =>
        change mThmAN wvz 3 ≤ m v
        dsimp only [mThmAN, wvz]
        have hmvx := hvmax x hxU
        have hmvz := hvmax z hzU
        cases h3 : (codeEdge G w c v z == 3) <;>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at hmz ⊢ <;> omega
    have hadj : ∀ i < 4, ∀ j < 4, specThmAN wxy wxz wyz wvz i j < 3 →
        G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (specThmAN wxy wxz wyz wvz i j : ZMod
      3) := by
      intro i hi j hj hlt
      match i, j with
      | 0, 1 => simp only [vtx, nthDef, specThmAN, wxy, ZMod.natCast_zmod_val]
                exact ⟨hxyA, (zmod3_inv_mul hc).symm⟩
      | 1, 0 => simp only [vtx, nthDef, specThmAN, wxy, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hxyA.symm, (zmod3_inv_mul hc).symm⟩
      | 0, 2 => simp only [vtx, nthDef, specThmAN, wxz, ZMod.natCast_zmod_val]
                exact ⟨hxzA, (zmod3_inv_mul hc).symm⟩
      | 2, 0 => simp only [vtx, nthDef, specThmAN, wxz, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hxzA.symm, (zmod3_inv_mul hc).symm⟩
      | 1, 2 => simp only [vtx, nthDef, specThmAN, wyz, ZMod.natCast_zmod_val]
                exact ⟨hzyA.symm, (zmod3_inv_mul hc).symm⟩
      | 2, 1 => simp only [vtx, nthDef, specThmAN, wyz, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hzyA, (zmod3_inv_mul hc).symm⟩
      | 3, 0 => simp only [vtx, nthDef, specThmAN]; exact ⟨hvx, by rw [hwvx]; simp⟩
      | 0, 3 => simp only [vtx, nthDef, specThmAN]
                exact ⟨hvx.symm, by rw [Sym2.eq_swap, hwvx]; simp⟩
      | 3, 1 => simp only [vtx, nthDef, specThmAN]; exact ⟨hvy, by rw [hwvy]; simp⟩
      | 1, 3 => simp only [vtx, nthDef, specThmAN]
                exact ⟨hvy.symm, by rw [Sym2.eq_swap, hwvy]; simp⟩
      | 3, 2 => simp only [vtx, nthDef, specThmAN, wvz] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 3 => simp only [vtx, nthDef, specThmAN, wvz] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [specThmAN] at hlt
      | n + 4, _ => omega
      | _, n + 4 => omega
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvtx_U hm_le hadj
        witsThmA_v hany with ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · exact Or.inl hB
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr (Or.inl hC3))
    · simp at hnone

/-! ## 6. Theorems B1 and B2: `L = 0` Escaping Core Transitions -/

private lemma core4_hadjN {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {q₁ q₂ h₁ h₂ v : V} {c : ZMod 3} {isK4 : Bool} (hc : c ≠ 0)
    (hq₁₂ : if isK4 then G.Adj q₁ q₂ ∧ w s(q₁, q₂) = 0 else ¬ G.Adj q₁ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    ∀ i < 5, ∀ j < 5, specB4N isK4 o0 o1 o2 o3 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specB4N isK4 o0 o1 o2 o3 i j : ZMod 3) := by
  intro vtx o0 o1 o2 o3 i hi j hj hlt
  match i, j with
  | 0, 1 => cases isK4 <;> simp [specB4N] at hlt hq₁₂; simp only [vtx, nthDef, specB4N]
            exact ⟨hq₁₂.1, by rw [hq₁₂.2]; simp⟩
  | 1, 0 => cases isK4 <;> simp [specB4N] at hlt hq₁₂; simp only [vtx, nthDef, specB4N]
            exact ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩
  | 2, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 0, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [vtx, nthDef, specB4N]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [vtx, nthDef, specB4N]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [vtx, nthDef, specB4N]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [vtx, nthDef, specB4N]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [vtx, nthDef, specB4N]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [vtx, nthDef, specB4N]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 4, 0 => simp only [vtx, nthDef, specB4N, o0] at hlt ⊢; exact codeEdge_spec hc hlt
  | 0, 4 => simp only [vtx, nthDef, specB4N, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 1 => simp only [vtx, nthDef, specB4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
  | 1, 4 => simp only [vtx, nthDef, specB4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 2 => simp only [vtx, nthDef, specB4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
  | 2, 4 => simp only [vtx, nthDef, specB4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 4, 3 => simp only [vtx, nthDef, specB4N, o3] at hlt ⊢; exact codeEdge_spec hc hlt
  | 3, 4 => simp only [vtx, nthDef, specB4N, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => simp [specB4N] at hlt
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma corePocket_hadjN {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {q₁ q₂ h₁ h₂ p v : V} {c : ZMod 3} (hc : c ≠ 0)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (hpq₁ : G.Adj p q₁) (hwp1 : w s(p, q₁) = 0) (hpq₂ : G.Adj p q₂) (hwp2 : w s(p, q₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, p, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    ∀ i < 6, ∀ j < 6, specBPocketN o0 o1 o2 o3 o4 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specBPocketN o0 o1 o2 o3 o4 i j : ZMod 3) := by
  intro vtx o0 o1 o2 o3 o4 i hi j hj hlt
  match i, j with
  | 2, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 4, 0 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hpq₁, by rw [hwp1]; simp⟩
  | 0, 4 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hpq₁.symm, by rw [Sym2.eq_swap, hwp1]; simp⟩
  | 4, 1 => simp only [vtx, nthDef, specBPocketN]; exact ⟨hpq₂, by rw [hwp2]; simp⟩
  | 1, 4 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨hpq₂.symm, by rw [Sym2.eq_swap, hwp2]; simp⟩
  | 0, 2 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [vtx, nthDef, specBPocketN]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [vtx, nthDef, specBPocketN]
            exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 5, 0 => simp only [vtx, nthDef, specBPocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
  | 0, 5 => simp only [vtx, nthDef, specBPocketN, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 1 => simp only [vtx, nthDef, specBPocketN, o1] at hlt ⊢; exact codeEdge_spec hc hlt
  | 1, 5 => simp only [vtx, nthDef, specBPocketN, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 2 => simp only [vtx, nthDef, specBPocketN, o2] at hlt ⊢; exact codeEdge_spec hc hlt
  | 2, 5 => simp only [vtx, nthDef, specBPocketN, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 3 => simp only [vtx, nthDef, specBPocketN, o3] at hlt ⊢; exact codeEdge_spec hc hlt
  | 3, 5 => simp only [vtx, nthDef, specBPocketN, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 5, 4 => simp only [vtx, nthDef, specBPocketN, o4] at hlt ⊢; exact codeEdge_spec hc hlt
  | 4, 5 => simp only [vtx, nthDef, specBPocketN, o4] at hlt ⊢; exact codeEdge_spec_symm hc hlt
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => simp [specBPocketN] at hlt
  | 4, 2 | 2, 4 | 4, 3 | 3, 4 => simp [specBPocketN] at hlt
  | n + 6, _ => omega
  | _, n + 6 => omega

private lemma core4_m_leN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ZMod 3) (c : ZMod 3) {U C : Finset V} {m : V → ℕ} {q₁ q₂ h₁ h₂ v : V}
    {isK4 : Bool} (hnd : ([q₁, q₂, h₁, h₂] : List V).Nodup) (hC : C = {q₁, q₂, h₁, h₂})
    (hC_sub : C ⊆ U.erase v) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u))
    (hq_nadj : isK4 = false → ¬ G.Adj q₁ q₂) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    ∀ k < 5, mB4N isK4 o0 o1 o2 o3 k ≤ m (vtx k) := by
  intro vtx o0 o1 o2 o3
  have hc4 : C.card = 4 := hC ▸ card_four_of_nodup hnd
  have hmemU : ∀ u ∈ C, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hC_sub hu)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨hq₁n, _, _⟩
  have h0C : q₁ ∈ C := by simp [hC]
  have h1C : q₂ ∈ C := by simp [hC]
  have h2C : h₁ ∈ C := by simp [hC]
  have h3C : h₂ ∈ C := by simp [hC]
  have hm0 : (if isK4 then (if o0 == 3 then 1 else 0) else (if o0 == 3 then 2 else 1)) ≤ m q₁ := by
    cases isK4
    · have hd := degIn_le_card_sub_two G C h0C h1C (fun e => hq₁n (Or.inl e.symm)) (hq_nadj rfl)
      exact m_bound_codeEdge G w c (hdeg q₁ h0C) (by omega : degIn G C q₁ ≤ 2)
    · have hd := degIn_le_card_sub_one G C h0C
      exact m_bound_codeEdge G w c (hdeg q₁ h0C) (by omega : degIn G C q₁ ≤ 3)
  have hm1 : (if isK4 then (if o1 == 3 then 1 else 0) else (if o1 == 3 then 2 else 1)) ≤ m q₂ := by
    cases isK4
    · have hd := degIn_le_card_sub_two G C h1C h0C (fun e => hq₁n (Or.inl e))
        fun ha => hq_nadj rfl ha.symm
      exact m_bound_codeEdge G w c (hdeg q₂ h1C) (by omega : degIn G C q₂ ≤ 2)
    · have hd := degIn_le_card_sub_one G C h1C
      exact m_bound_codeEdge G w c (hdeg q₂ h1C) (by omega : degIn G C q₂ ≤ 3)
  have hm2 := m_bound_codeEdge G w c (hdeg h₁ h2C)
    (by have := degIn_le_card_sub_one G C h2C; omega : degIn G C h₁ ≤ 3)
  have hm3 := m_bound_codeEdge G w c (hdeg h₂ h3C)
    (by have := degIn_le_card_sub_one G C h3C; omega : degIn G C h₂ ≤ 3)
  have hv0 := hvmax q₁ (hmemU q₁ h0C); have hv1 := hvmax q₂ (hmemU q₂ h1C)
  have hv2 := hvmax h₁ (hmemU h₁ h2C); have hv3 := hvmax h₂ (hmemU h₂ h3C)
  intro k hk; match k with
  | 0 => exact hm0 | 1 => exact hm1 | 2 => exact hm2 | 3 => exact hm3
  | 4 => exact natMax_le (natMax_le (le_trans hm0 hv0) (le_trans hm1 hv1))
          (natMax_le (le_trans hm2 hv2) (le_trans hm3 hv3))

private lemma corePocket_m_leN {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (w : Sym2 V → ZMod 3) (c : ZMod 3) {U C : Finset V} {m : V → ℕ}
    {q₁ q₂ h₁ h₂ p v r₀ : V} (hcore : EscapingCore G w C r₀)
    (hnd : ([q₁, q₂, h₁, h₂, p] : List V).Nodup) (hC : C = {q₁, q₂, h₁, h₂, p})
    (hh₁₂ : G.Adj h₁ h₂) (hnph₁ : ¬ G.Adj p h₁) (hnph₂ : ¬ G.Adj p h₂)
    (hC_sub : C ⊆ U.erase v) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    let vtx := nthDef v [q₁, q₂, h₁, h₂, p, v]
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    ∀ k < 6, mBPocketN o0 o1 o2 o3 o4 k ≤ m (vtx k) := by
  intro vtx o0 o1 o2 o3 o4
  have hc5 : C.card = 5 := hC ▸ card_five_of_nodup hnd
  have hd3 := escapingCore_degIn_le_three hcore
  have hmemU : ∀ u ∈ C, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hC_sub hu)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with ⟨_, _, hh₁n, hh₂n, _⟩
  have h0C : q₁ ∈ C := by simp [hC]
  have h1C : q₂ ∈ C := by simp [hC]
  have h2C : h₁ ∈ C := by simp [hC]
  have h3C : h₂ ∈ C := by simp [hC]
  have h4C : p ∈ C := by simp [hC]
  have hm0 := m_bound_codeEdge G w c (hdeg q₁ h0C) (hd3 q₁ h0C)
  have hm1 := m_bound_codeEdge G w c (hdeg q₂ h1C) (hd3 q₂ h1C)
  have hm2 := m_bound_codeEdge G w c (hdeg h₁ h2C) (hd3 h₁ h2C)
  have hm3 := m_bound_codeEdge G w c (hdeg h₂ h3C) (hd3 h₂ h3C)
  have hdp := degIn_le_card_sub_three G C h4C h2C h3C
    (fun e => hh₁n (Or.inr e)) (fun e => hh₂n e) hh₁₂.ne' hnph₁ hnph₂
  have hm4 := m_bound_codeEdge G w c (hdeg p h4C) (by omega : degIn G C p ≤ 2)
  have hv0 := hvmax q₁ (hmemU q₁ h0C); have hv1 := hvmax q₂ (hmemU q₂ h1C)
  have hv2 := hvmax h₁ (hmemU h₁ h2C); have hv3 := hvmax h₂ (hmemU h₂ h3C)
  have hv4 := hvmax p (hmemU p h4C)
  intro k hk; match k with
  | 0 => exact hm0 | 1 => exact hm1 | 2 => exact hm2 | 3 => exact hm3 | 4 => exact hm4
  | 5 => exact natMax_le (natMax_le (natMax_le (le_trans hm0 hv0) (le_trans hm1 hv1))
          (natMax_le (le_trans hm2 hv2) (le_trans hm3 hv3))) (le_trans hm4 hv4)

private lemma only_adj_of_mem4 {V : Type*} {G : SimpleGraph V} {C : Finset V} {v a b d e : V}
    (hmem : ∀ z ∈ C, z = a ∨ z = b ∨ z = d ∨ z = e)
    (hnb : ¬ G.Adj v b) (hnd : ¬ G.Adj v d) (hne : ¬ G.Adj v e) :
    ∀ z ∈ C, G.Adj v z → z = a := by
  intro z hz hvz
  rcases hmem z hz with rfl | rfl | rfl | rfl
  · rfl
  · exact (hnb hvz).elim
  · exact (hnd hvz).elim
  · exact (hne hvz).elim

/-- **Theorem B1 (`escapingCore_L0_two_paths_or_close`):** -/
theorem escapingCore_L0_two_paths_or_close {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v r₀ : V}
    (hcore : EscapingCore G w C r₀) (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      ∃ x₁ ∈ C, 1 ≤ m x₁ ∧ HasTwoPathWeights G w (insert v C) v x₁ := by
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  have hS_sub : insert v C ⊆ U := Finset.insert_subset_iff.mpr
    ⟨hvU, fun u hu => Finset.mem_of_mem_erase (hC_sub hu)⟩
  rcases hcore with
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    hP
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b1D_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := false) hnd hC hC_sub hvmax hdeg (fun _ => hnq)
      have hadj := core4_hadjN (v := v) (isK4 := false) hc (by simpa using hnq) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1D_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b1K_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := true) hnd hC hC_sub hvmax hdeg (by intro h; simp at h)
      have hadj := core4_hadjN (v := v) (isK4 := true) hc (by simp [hq₁₂, hwq]) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1K_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))
  · have hcore' : EscapingCore G w C r₀ := Or.inr (Or.inr hP)
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hC, _, _, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp ((allNat4_iff _).mp b1P_okN o0 (codeEdge_lt4 G w c v _))
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _))
      o3 (codeEdge_lt4 G w c v _)) o4 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hall3 | hany
    · dsimp only [o0, o1, o2, o3, o4] at hall3
      simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
      obtain ⟨u₀, huC, hvu⟩ := hu₀; rw [hC] at huC
      simp only [Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl | rfl | rfl
      · exact (hall3.1.1.1.1 hvu).elim
      · exact (hall3.1.1.1.2 hvu).elim
      · exact (hall3.1.1.2 hvu).elim
      · exact (hall3.1.2 hvu).elim
      · exact (hall3.2 hvu).elim
    · have hnd6 : ([q₁, q₂, h₁, h₂, p, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd6
      have hvS : ∀ k < 6, nthDef v [q₁, q₂, h₁, h₂, p, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => simp [nthDef]
      have hmle := corePocket_m_leN w c hcore' hnd hC hh₁₂ hnph₁ hnph₂ hC_sub hvmax hdeg
      have hadj := corePocket_hadjN (v := v) hc hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB1P_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨v0, x1, hv0, hx1, hne, hmx1, htp⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl hC2)
      · exact Or.inr (Or.inr (Or.inl hC3))
      · injection hv0 with hv0'; subst hv0'
        have hxC : nthDef v [q₁, q₂, h₁, h₂, p, v] x1 ∈ C := by
          match x1 with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => exact (hne rfl).elim
        exact Or.inr (Or.inr (Or.inr ⟨_, hxC, hmx1, htp⟩))


private lemma codeEdge_ble2_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {c : ZMod 3} {v u : V} :
    Nat.ble (codeEdge G w c v u) 2 = true ↔ G.Adj v u := by
  rw [Nat.ble_eq, ← codeEdge_lt3_iff (w := w) (c := c)]; omega

private lemma evalWalkN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) :
    ∀ cur dst l, evalWalkN sp₁ cur dst l < 3 → evalWalkN sp₂ cur dst l = evalWalkN sp₁ cur dst l
  | _, _, [], _ => rfl
  | cur, dst, nxt :: rest, hlt => by
    dsimp only [evalWalkN] at hlt ⊢
    split_ifs at hlt with h12
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h12
      rw [hsp cur nxt (by omega), evalWalkN_mono hsp nxt dst rest (by omega),
        Nat.ble_eq.mpr h12.1, Nat.ble_eq.mpr h12.2]
    · omega

private lemma checkWitN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) (hm : ∀ i, m₁ i ≤ m₂ i) :
    ∀ wit, checkWitN sp₁ m₁ wit = true → checkWitN sp₂ m₂ wit = true
  | .zeroCyc a b rest, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h ⊢
    rw [hsp a b (by omega), evalWalkN_mono hsp a b rest (by omega)]; exact h
  | .cfgB i j, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq] at h ⊢
    exact ⟨le_trans h.1 (hm i), le_trans h.2 (hm j)⟩
  | .cfgC2 i j l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at h ⊢
    rw [evalWalkN_mono hsp i j l1 (by omega), evalWalkN_mono hsp i j l2 (by omega)]
    exact ⟨⟨le_trans h.1.1 (hm i), le_trans h.1.2 (hm j)⟩, h.2⟩
  | .cfgC3 i j l0 l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨hmi, hmj⟩, h0⟩, h1⟩, h2⟩
    rw [evalWalkN_mono hsp i j l0 (by omega), evalWalkN_mono hsp i j l1 (by omega),
      evalWalkN_mono hsp i j l2 (by omega)]
    exact ⟨⟨⟨⟨le_trans hmi (hm i), le_trans hmj (hm j)⟩, h0⟩, h1⟩, h2⟩
  | .twoPaths vi x1 l1 l2, h => by
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at h ⊢
    rw [evalWalkN_mono hsp vi x1 l1 (by omega), evalWalkN_mono hsp vi x1 l2 (by omega)]
    exact ⟨le_trans h.1 (hm x1), h.2⟩

private lemma any_checkWitN_mono {sp₁ sp₂ : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ} {wits : List Wit}
    (hsp : ∀ i j, sp₁ i j < 3 → sp₂ i j = sp₁ i j) (hm : ∀ i, m₁ i ≤ m₂ i)
    (hany : wits.any (checkWitN sp₁ m₁) = true) :
    wits.any (checkWitN sp₂ m₂) = true := by
  obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hany
  exact List.any_eq_true.mpr ⟨w, hw, checkWitN_mono hsp hm w hcw⟩

/-- **Theorem B2 (`escapingCore_L0_single_comp`):** -/
theorem escapingCore_L0_single_comp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v r₀ : V}
    (hcore : EscapingCore G w C r₀) (hvU : v ∈ U) (hCE : C = U.erase v)
    (hu₀ : ∃ u₀ ∈ C, G.Adj v u₀) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigA U m ∨ ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m ∨
      EscapingCore G w U v ∨
      ∃ r ∈ C, EscapingCore G w C r ∧ G.Adj v r ∧ (∀ z ∈ C, G.Adj v z → z = r) := by
  have hC_sub : C ⊆ U.erase v := by rw [hCE]
  have hv_not : v ∉ C := by rw [hCE]; simp
  have hU_ins : insert v C = U := by rw [hCE, Finset.insert_erase hvU]
  have hS_sub : insert v C ⊆ U := by rw [hU_ins]
  rcases hcore with
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    ⟨q₁, q₂, h₁, h₂, hnd, hC, _, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh, c, hc,
      hw11, hw12, hw21, hw22⟩ |
    hP
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b2D_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    have hmem4 : ∀ z ∈ C, z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
      intro z hz; rw [hC] at hz; simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with ((hall3 | ⟨⟨⟨hs0, hn1⟩, hn2⟩, hn3⟩) | ⟨⟨⟨hn0, hs1⟩, hn2⟩, hn3⟩) |
        ⟨⟨⟨ho0, ho1⟩, hn2⟩, hn3⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀
        rcases hmem4 u₀ huC with rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs0; rw [codeEdge_eq3_iff] at hn1 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, by simp [hC],
          Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, Or.inl rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hwh, c, hc, hw11, hw12, hw21, hw22⟩,
          hs0, only_adj_of_mem4 hmem4 hn1 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs1; rw [codeEdge_eq3_iff] at hn0 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, by simp [hC],
          Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, Or.inr rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hwh, c, hc, hw11, hw12, hw21, hw22⟩,
          hs1, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn2 hn3⟩))))
      · rw [beq_iff_eq] at ho0 ho1; rw [codeEdge_eq3_iff] at hn2 hn3
        obtain ⟨hv0, hwv0⟩ := codeEdge_spec hc (by omega : codeEdge G w c v q₁ < 3)
        obtain ⟨hv1, hwv1⟩ := codeEdge_spec hc (by omega : codeEdge G w c v q₂ < 3)
        have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
          intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
        have hU_eq : U = {q₁, q₂, h₁, h₂, v} := by
          rw [← hU_ins, hC]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr
          ⟨q₁, q₂, h₁, h₂, v, hnd5, hU_eq, rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hv0, hv1, hn2, hn3, hwh, by rw [hwv0, ho0]; simp, by rw [hwv1, ho1]; simp,
            c, hc, hw11, hw12, hw21, hw22⟩))))))
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := false) hnd hC hC_sub hvmax hdeg (fun _ => hnq)
      have hadj := core4_hadjN (v := v) (isK4 := false) hc (by simpa using hnq) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2D_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone
  · let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp b2K_okN o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    have hmem4 : ∀ z ∈ C, z = q₁ ∨ z = q₂ ∨ z = h₁ ∨ z = h₂ := by
      intro z hz; rw [hC] at hz; simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    have mkK4 : ∀ r ∈ C, EscapingCore G w C r := fun r hrC =>
      Or.inr (Or.inl ⟨q₁, q₂, h₁, h₂, hnd, hC, hrC, hq₁₂, hh₁₂, h11, h12, h21, h22,
        hwq, hwh, c, hc, hw11, hw12, hw21, hw22⟩)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with (((hall3 | ⟨⟨⟨hs0, hn1⟩, hn2⟩, hn3⟩) | ⟨⟨⟨hn0, hs1⟩, hn2⟩, hn3⟩) |
        ⟨⟨⟨hn0, hn1⟩, hs2⟩, hn3⟩) | ⟨⟨⟨hn0, hn1⟩, hn2⟩, hs3⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀
        rcases hmem4 u₀ huC with rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs0; rw [codeEdge_eq3_iff] at hn1 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, by simp [hC], mkK4 q₁ (by simp [hC]),
          hs0, only_adj_of_mem4 hmem4 hn1 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs1; rw [codeEdge_eq3_iff] at hn0 hn2 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₂, by simp [hC], mkK4 q₂ (by simp [hC]),
          hs1, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn2 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs2; rw [codeEdge_eq3_iff] at hn0 hn1 hn3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁, by simp [hC], mkK4 h₁ (by simp [hC]),
          hs2, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn1 hn3⟩))))
      · rw [codeEdge_ble2_iff] at hs3; rw [codeEdge_eq3_iff] at hn0 hn1 hn2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₂, by simp [hC], mkK4 h₂ (by simp [hC]),
          hs3, only_adj_of_mem4 (fun z hz => by
            rcases hmem4 z hz with rfl | rfl | rfl | rfl <;> simp) hn0 hn1 hn2⟩))))
    · have hnd5 : ([q₁, q₂, h₁, h₂, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd5
      have hvS : ∀ k < 5, nthDef v [q₁, q₂, h₁, h₂, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 => simp [nthDef, hC] | 4 => simp [nthDef]
      have hmle := core4_m_leN w c (isK4 := true) hnd hC hC_sub hvmax hdeg (by intro h; simp at h)
      have hadj := core4_hadjN (v := v) (isK4 := true) hc (by simp [hq₁₂, hwq]) hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2K_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone
  · have hcore' : EscapingCore G w C r₀ := Or.inr (Or.inr hP)
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hC, _, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    let o0 := codeEdge G w c v q₁; let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂; let o4 := codeEdge G w c v p
    have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat4_iff _).mp ((allNat4_iff _).mp b2P_okN o0 (codeEdge_lt4 G w c v _))
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _))
      o3 (codeEdge_lt4 G w c v _)) o4 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hspec | hany
    · dsimp only [o0, o1, o2, o3, o4] at hspec
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
      rcases hspec with hall3 | ⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hs4⟩
      · simp only [codeEdge_eq3_iff] at hall3
        obtain ⟨u₀, huC, hvu₀⟩ := hu₀; rw [hC] at huC
        simp only [Finset.mem_insert, Finset.mem_singleton] at huC
        rcases huC with rfl | rfl | rfl | rfl | rfl
        · exact (hall3.1.1.1.1 hvu₀).elim
        · exact (hall3.1.1.1.2 hvu₀).elim
        · exact (hall3.1.1.2 hvu₀).elim
        · exact (hall3.1.2 hvu₀).elim
        · exact (hall3.2 hvu₀).elim
      · rw [codeEdge_ble2_iff] at hs4; rw [codeEdge_eq3_iff] at hn0 hn1 hn2 hn3
        have hp_only : ∀ z ∈ C, G.Adj v z → z = p := by
          intro z hz hvz; rw [hC] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact (hn0 hvz).elim
          · exact (hn1 hvz).elim
          · exact (hn2 hvz).elim
          · exact (hn3 hvz).elim
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, by simp [hC],
          Or.inr (Or.inr ⟨q₁, q₂, h₁, h₂, p, hnd, hC, rfl, hnq, hh₁₂, h11, h12, h21, h22,
            hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩),
          hs4, hp_only⟩))))
    · have hnd6 : ([q₁, q₂, h₁, h₂, p, v] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hv_not; rw [hC]; simpa [Finset.mem_insert] using hm)
      have hinj := nthDef_inj v hnd6
      have hvS : ∀ k < 6, nthDef v [q₁, q₂, h₁, h₂, p, v] k ∈ insert v C := by
        intro k hk; match k with | 0 | 1 | 2 | 3 | 4 => simp [nthDef, hC] | 5 => simp [nthDef]
      have hmle := corePocket_m_leN w c hcore' hnd hC hh₁₂ hnph₁ hnph₂ hC_sub hvmax hdeg
      have hadj := corePocket_hadjN (v := v) hc hh₁₂ hwh hpq₁ hwp1 hpq₂ hwp2
        h11 h12 h21 h22 hw11 hw12 hw21 hw22
      rcases sound_checkWitN_list hno hc hS_sub hinj hvS hmle hadj witsB2P_v hany with
        ⟨_, hB⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl hC2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hC3)))
      · simp at hnone



/-! ## 7. Theorem C1: `L = 1` Pendant-Leaf Multi-Hit Core Closure -/

private lemma core4_inner_hadj {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ : V} {c : ZMod 3} {isK4 : Bool} {vtx : ℕ → V}
    (hv0 : vtx 0 = q₁) (hv1 : vtx 1 = q₂) (hv2 : vtx 2 = h₁) (hv3 : vtx 3 = h₂)
    (hq₁₂ : if isK4 then G.Adj q₁ q₂ ∧ w s(q₁, q₂) = 0 else ¬ G.Adj q₁ q₂)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (i : ℕ) (hi : i < 4) (j : ℕ) (hj : j < 4)
    (hlt : specB4N isK4 3 3 3 3 i j < 3) :
    G.Adj (vtx i) (vtx j) ∧
      w s(vtx i, vtx j) = c * (specB4N isK4 3 3 3 3 i j : ZMod 3) := by
  match i, j with
  | 0, 1 =>
    cases isK4 <;> simp only [specB4N, Bool.false_eq_true, ↓reduceIte] at hlt hq₁₂ ⊢
    · omega
    · rw [hv0, hv1]; exact ⟨hq₁₂.1, by rw [hq₁₂.2]; simp⟩
  | 1, 0 =>
    cases isK4 <;> simp only [specB4N, Bool.false_eq_true, ↓reduceIte] at hlt hq₁₂ ⊢
    · omega
    · rw [hv1, hv0]; exact ⟨hq₁₂.1.symm, by rw [Sym2.eq_swap, hq₁₂.2]; simp⟩
  | 2, 3 => simp only [specB4N, hv2, hv3]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [specB4N, hv3, hv2]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 0, 2 => simp only [specB4N, hv0, hv2]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [specB4N, hv2, hv0]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [specB4N, hv0, hv3]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [specB4N, hv3, hv0]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [specB4N, hv1, hv2]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [specB4N, hv2, hv1]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [specB4N, hv1, hv3]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [specB4N, hv3, hv1]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => change 3 < 3 at hlt; omega
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma corePocket_inner_hadj {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {q₁ q₂ h₁ h₂ p : V} {c : ZMod 3} {vtx : ℕ → V}
    (hv0 : vtx 0 = q₁) (hv1 : vtx 1 = q₂) (hv2 : vtx 2 = h₁) (hv3 : vtx 3 = h₂)
    (hv4 : vtx 4 = p)
    (hh₁₂ : G.Adj h₁ h₂) (hwh : w s(h₁, h₂) = 0)
    (hpq₁ : G.Adj p q₁) (hwp1 : w s(p, q₁) = 0) (hpq₂ : G.Adj p q₂) (hwp2 : w s(p, q₂) = 0)
    (h11 : G.Adj q₁ h₁) (h12 : G.Adj q₁ h₂) (h21 : G.Adj q₂ h₁) (h22 : G.Adj q₂ h₂)
    (hw11 : w s(q₁, h₁) = c) (hw12 : w s(q₁, h₂) = c)
    (hw21 : w s(q₂, h₁) = c) (hw22 : w s(q₂, h₂) = c)
    (i : ℕ) (hi : i < 5) (j : ℕ) (hj : j < 5)
    (hlt : specBPocketN 3 3 3 3 3 i j < 3) :
    G.Adj (vtx i) (vtx j) ∧
      w s(vtx i, vtx j) = c * (specBPocketN 3 3 3 3 3 i j : ZMod 3) := by
  match i, j with
  | 2, 3 => simp only [specBPocketN, hv2, hv3]; exact ⟨hh₁₂, by rw [hwh]; simp⟩
  | 3, 2 => simp only [specBPocketN, hv3, hv2]; exact ⟨hh₁₂.symm, by rw [Sym2.eq_swap, hwh]; simp⟩
  | 4, 0 => simp only [specBPocketN, hv4, hv0]; exact ⟨hpq₁, by rw [hwp1]; simp⟩
  | 0, 4 => simp only [specBPocketN, hv0, hv4]; exact ⟨hpq₁.symm, by rw [Sym2.eq_swap, hwp1]; simp⟩
  | 4, 1 => simp only [specBPocketN, hv4, hv1]; exact ⟨hpq₂, by rw [hwp2]; simp⟩
  | 1, 4 => simp only [specBPocketN, hv1, hv4]; exact ⟨hpq₂.symm, by rw [Sym2.eq_swap, hwp2]; simp⟩
  | 0, 2 => simp only [specBPocketN, hv0, hv2]; exact ⟨h11, by rw [hw11]; simp⟩
  | 2, 0 => simp only [specBPocketN, hv2, hv0]; exact ⟨h11.symm, by rw [Sym2.eq_swap, hw11]; simp⟩
  | 0, 3 => simp only [specBPocketN, hv0, hv3]; exact ⟨h12, by rw [hw12]; simp⟩
  | 3, 0 => simp only [specBPocketN, hv3, hv0]; exact ⟨h12.symm, by rw [Sym2.eq_swap, hw12]; simp⟩
  | 1, 2 => simp only [specBPocketN, hv1, hv2]; exact ⟨h21, by rw [hw21]; simp⟩
  | 2, 1 => simp only [specBPocketN, hv2, hv1]; exact ⟨h21.symm, by rw [Sym2.eq_swap, hw21]; simp⟩
  | 1, 3 => simp only [specBPocketN, hv1, hv3]; exact ⟨h22, by rw [hw22]; simp⟩
  | 3, 1 => simp only [specBPocketN, hv3, hv1]; exact ⟨h22.symm, by rw [Sym2.eq_swap, hw22]; simp⟩
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 =>
    change 3 < 3 at hlt; omega
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma specC1_4N_lt4 {isK4 : Bool} {wrl wvl a0 a1 a2 a3 i j : ℕ}
    (hi : i < 4) (hj : j < 4) :
    specC1_4N isK4 wrl wvl a0 a1 a2 a3 i j = specB4N isK4 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma specC2_4N_lt4 {isK4 : Bool} {wt wpl wvp wvl a0 a1 a2 a3 i j : ℕ}
    (hi : i < 4) (hj : j < 4) :
    specC2_4N isK4 wt wpl wvp wvl a0 a1 a2 a3 i j = specB4N isK4 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | n + 4, _ => omega
  | _, n + 4 => omega

private lemma specC1_PocketN_lt5 {wrl wvl a0 a1 a2 a3 a4 i j : ℕ}
    (hi : i < 5) (hj : j < 5) :
    specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j = specBPocketN 3 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | n + 5, _ => omega
  | _, n + 5 => omega

private lemma specC2_PocketN_lt5 {wt wpl wvp wvl a0 a1 a2 a3 a4 i j : ℕ}
    (hi : i < 5) (hj : j < 5) :
    specC2_PocketN wt wpl wvp wvl a0 a1 a2 a3 a4 i j = specBPocketN 3 3 3 3 3 i j := by
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | n + 5, _ => omega
  | _, n + 5 => omega


private lemma degIn_insert_of_not_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {leaf u : V} (hn : ¬ G.Adj u leaf) :
    degIn G (insert leaf S) u = degIn G S u := by
  simp [degIn, Finset.filter_insert, hn]

private lemma degIn_leaf_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V_core : Finset V} {r leaf : V}
    (honly : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf) :
    degIn G (insert leaf V_core) leaf ≤ 1 := by
  have hsub : (insert leaf V_core).filter (G.Adj leaf) ⊆ ({r} : Finset V) := by
    intro u hu; rw [Finset.mem_filter, Finset.mem_insert] at hu; rw [Finset.mem_singleton]
    rcases hu.1 with rfl | huV
    · exact (G.loopless.irrefl u hu.2).elim
    · by_contra hne; exact honly u huV hne hu.2.symm
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma nodup4_swap01 {V : Type*} {a b d e : V} (h : ([a, b, d, e] : List V).Nodup) :
    ([b, a, d, e] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨ha, hb, hd, _⟩
  refine ⟨?_, ?_, hd, not_false, by simp⟩
  · rintro (rfl | rfl | rfl); exact ha (Or.inl rfl); exact hb (Or.inl rfl); exact hb (Or.inr rfl)
  · rintro (rfl | rfl); exact ha (Or.inr (Or.inl rfl)); exact ha (Or.inr (Or.inr rfl))

private lemma nodup4_swap_pairs {V : Type*} {a b d e : V} (h : ([a, b, d, e] : List V).Nodup) :
    ([d, e, a, b] : List V).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨ha, hb, hd, _⟩
  refine ⟨?_, ?_, fun e' => ha (Or.inl e'), not_false, by simp⟩
  · rintro (rfl | rfl | rfl); exact hd rfl; exact ha (Or.inr (Or.inl rfl)); exact hb (Or.inl rfl)
  · rintro (rfl | rfl); exact ha (Or.inr (Or.inr rfl)); exact hb (Or.inr rfl)

private lemma core4_norm_root {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {V_core : Finset V} {r : V} {isK4 : Bool}
    (h : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r) :
    ∃ q₂ h₁ h₂ : V, ∃ c : ZMod 3, c ≠ 0 ∧
      ([r, q₂, h₁, h₂] : List V).Nodup ∧ V_core = {r, q₂, h₁, h₂} ∧
      (if isK4 then G.Adj r q₂ ∧ w s(r, q₂) = 0 else ¬ G.Adj r q₂) ∧
      G.Adj h₁ h₂ ∧ w s(h₁, h₂) = 0 ∧
      G.Adj r h₁ ∧ G.Adj r h₂ ∧ G.Adj q₂ h₁ ∧ G.Adj q₂ h₂ ∧
      w s(r, h₁) = c ∧ w s(r, h₂) = c ∧ w s(q₂, h₁) = c ∧ w s(q₂, h₂) = c := by
  cases isK4
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases h with ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, hnq, hh₁₂, h11, h12, h21, h22, hwh,
      c, hc, hw11, hw12, hw21, hw22⟩
    rcases hr with rfl | rfl
    · exact ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hnq, hh₁₂, hwh, h11, h12, h21, h22,
        hw11, hw12, hw21, hw22⟩
    · refine ⟨q₁, h₁, h₂, c, hc, nodup4_swap01 hnd, ?_, fun ha => hnq ha.symm, hh₁₂, hwh,
        h21, h22, h11, h12, hw21, hw22, hw11, hw12⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  · simp only [↓reduceIte] at h ⊢
    rcases h with ⟨q₁, q₂, h₁, h₂, hnd, hVc, hr, hq₁₂, hh₁₂, h11, h12, h21, h22, hwq, hwh,
      c, hc, hw11, hw12, hw21, hw22⟩
    have hr' : r ∈ ({q₁, q₂, h₁, h₂} : Finset V) := hVc ▸ hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨q₂, h₁, h₂, c, hc, hnd, hVc, ⟨hq₁₂, hwq⟩, hh₁₂, hwh, h11, h12, h21, h22,
        hw11, hw12, hw21, hw22⟩
    · refine ⟨q₁, h₁, h₂, c, hc, nodup4_swap01 hnd, ?_,
        ⟨hq₁₂.symm, by rw [Sym2.eq_swap]; exact hwq⟩, hh₁₂, hwh,
        h21, h22, h11, h12, hw21, hw22, hw11, hw12⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · refine ⟨h₂, q₁, q₂, c, hc, nodup4_swap_pairs hnd, ?_, ⟨hh₁₂, hwh⟩, hq₁₂, hwq,
        h11.symm, h21.symm, h12.symm, h22.symm,
        by rw [Sym2.eq_swap]; exact hw11, by rw [Sym2.eq_swap]; exact hw21,
        by rw [Sym2.eq_swap]; exact hw12, by rw [Sym2.eq_swap]; exact hw22⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · refine ⟨h₁, q₁, q₂, c, hc, nodup4_swap01 (nodup4_swap_pairs hnd), ?_,
        ⟨hh₁₂.symm, by rw [Sym2.eq_swap]; exact hwh⟩, hq₁₂, hwq,
        h12.symm, h22.symm, h11.symm, h21.symm,
        by rw [Sym2.eq_swap]; exact hw12, by rw [Sym2.eq_swap]; exact hw22,
        by rw [Sym2.eq_swap]; exact hw11, by rw [Sym2.eq_swap]; exact hw21⟩
      rw [hVc]; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private lemma c1_4_closeN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ} {r leaf v : V} {isK4 : Bool}
    (h4 : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r)
    (hleaf_not : leaf ∉ V_core) (hC_eq : C = insert leaf V_core) (hr_leaf : G.Adj r leaf)
    (hleaf_only : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v) (hv_leaf : G.Adj v leaf)
    (hv_core : ∃ z ∈ V_core, G.Adj v z) (hno : NoZeroEdgeCycle G w)
    (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hq₁₂, hh₁₂, hwh, h11, h12, h21, h22,
    hw11, hw12, hw21, hw22⟩ := core4_norm_root h4
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  let wrl := (c * w s(r, leaf)).val; let wvl := (c * w s(v, leaf)).val
  let o0 := codeEdge G w c v r; let o1 := codeEdge G w c v q₂
  let o2 := codeEdge G w c v h₁; let o3 := codeEdge G w c v h₂
  have hnot3 : ¬ (((o0 == 3) && (o1 == 3) && (o2 == 3) && (o3 == 3)) = true) := by
    intro hall3; dsimp only [o0, o1, o2, o3] at hall3
    simp only [Bool.and_eq_true, codeEdge_eq3_iff] at hall3
    obtain ⟨z, hzV, hvz⟩ := hv_core; rw [hVc] at hzV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
    rcases hzV with rfl | rfl | rfl | rfl
    · exact hall3.1.1.1 hvz
    · exact hall3.1.1.2 hvz
    · exact hall3.1.2 hvz
    · exact hall3.2 hvz
  have hnd5 : ([r, q₂, h₁, h₂, leaf] : List V).Nodup := nodup_snoc hnd (by
    intro hm; apply hleaf_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
  have hnd6 : ([r, q₂, h₁, h₂, leaf, v] : List V).Nodup := nodup_snoc hnd5 (by
    intro hm; apply hv_not
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [hC_eq, hVc])
  let vtx := nthDef v [r, q₂, h₁, h₂, leaf, v]
  have hinj := nthDef_inj v hnd6
  have hvU_fn : ∀ k < 6, vtx k ∈ U := by
    intro k hk; match k with
    | 0 | 1 | 2 | 3 =>
      exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq, hVc]))
    | 4 => exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq]))
    | 5 => exact hvU
  have hc4 : V_core.card = 4 := hVc ▸ card_four_of_nodup hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
  rcases hnd' with ⟨hrn, _, _⟩
  have hdl : degIn G C leaf ≤ 1 := hC_eq ▸ degIn_leaf_le_one G hleaf_only
  have hdgl := hdeg leaf (by simp [hC_eq]); simp only [hv_leaf, ↓reduceIte] at hdgl
  have hmle : ∀ k < 6, mC1_4N isK4 o1 o2 o3 k ≤ m (vtx k) := by
    intro k hk
    match k with
    | 0 => exact Nat.zero_le _
    | 1 =>
      change mC1_4N isK4 o1 o2 o3 1 ≤ m q₂
      have hne : q₂ ≠ r := fun e => hrn (Or.inl e.symm)
      have hdC : degIn G C q₂ = degIn G V_core q₂ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₂ (by simp [hVc]) hne)
      have hdg := hdeg q₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      cases isK4
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁₂
        have hd := degIn_le_card_sub_two G V_core
          (by simp [hVc] : q₂ ∈ V_core) (by simp [hVc] : r ∈ V_core)
          hne.symm fun ha => hq₁₂ ha.symm
        exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core q₂ ≤ 2)
      · have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : q₂ ∈ V_core)
        exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core q₂ ≤ 3)
    | 2 =>
      change mC1_4N isK4 o1 o2 o3 2 ≤ m h₁
      have hdC : degIn G C h₁ = degIn G V_core h₁ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₁ (by simp [hVc]) h11.ne')
      have hdg := hdeg h₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₁ ∈ V_core)
      exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core h₁ ≤ 3)
    | 3 =>
      change mC1_4N isK4 o1 o2 o3 3 ≤ m h₂
      have hdC : degIn G C h₂ = degIn G V_core h₂ :=
        hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₂ (by simp [hVc]) h12.ne')
      have hdg := hdeg h₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
      have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₂ ∈ V_core)
      exact m_bound_codeEdge G w c hdg (by omega : degIn G V_core h₂ ≤ 3)
    | 4 => change 2 ≤ m leaf; omega
    | 5 =>
      have hmv := hvmax leaf (Finset.mem_of_mem_erase (hC_sub (by simp [hC_eq])))
      change 2 ≤ m v; omega
  have hadj : ∀ i < 6, ∀ j < 6, specC1_4N isK4 wrl wvl o0 o1 o2 o3 i j < 3 →
      G.Adj (vtx i) (vtx j) ∧
        w s(vtx i, vtx j) = c * (specC1_4N isK4 wrl wvl o0 o1 o2 o3 i j : ZMod 3) := by
    intro i hi j hj hlt
    by_cases hij : i < 4 ∧ j < 4
    · rw [specC1_4N_lt4 hij.1 hij.2] at hlt ⊢
      exact core4_inner_hadj (vtx := vtx) rfl rfl rfl rfl hq₁₂ hh₁₂ hwh
        h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
    · match i, j with
    | 0, 4 => simp only [vtx, nthDef, specC1_4N, wrl, ZMod.natCast_zmod_val]
              exact ⟨hr_leaf, (zmod3_inv_mul hc).symm⟩
    | 4, 0 => simp only [vtx, nthDef, specC1_4N, wrl, ZMod.natCast_zmod_val, Sym2.eq_swap]
              exact ⟨hr_leaf.symm, (zmod3_inv_mul hc).symm⟩
    | 5, 4 => simp only [vtx, nthDef, specC1_4N, wvl, ZMod.natCast_zmod_val]
              exact ⟨hv_leaf, (zmod3_inv_mul hc).symm⟩
    | 4, 5 => simp only [vtx, nthDef, specC1_4N, wvl, ZMod.natCast_zmod_val, Sym2.eq_swap]
              exact ⟨hv_leaf.symm, (zmod3_inv_mul hc).symm⟩
    | 5, 0 => simp only [vtx, nthDef, specC1_4N, o0] at hlt ⊢; exact codeEdge_spec hc hlt
    | 0, 5 => simp only [vtx, nthDef, specC1_4N, o0] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 1 => simp only [vtx, nthDef, specC1_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
    | 1, 5 => simp only [vtx, nthDef, specC1_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 2 => simp only [vtx, nthDef, specC1_4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
    | 2, 5 => simp only [vtx, nthDef, specC1_4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 5, 3 => simp only [vtx, nthDef, specC1_4N, o3] at hlt ⊢; exact codeEdge_spec hc hlt
    | 3, 5 => simp only [vtx, nthDef, specC1_4N, o3] at hlt ⊢; exact codeEdge_spec_symm hc hlt
    | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 | 4, 4 | 5, 5 => simp [specC1_4N] at hlt
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
      2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact (hij ⟨by decide, by decide⟩).elim
    | n + 6, _ => omega
    | _, n + 6 => omega
  cases isK4
  · have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat3_iff _).mp ((allNat3_iff _).mp c1D_okN wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _))
      o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1D_v (hcov.resolve_left hnot3) with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone
  · have hcov := (allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp ((allNat4_iff _).mp
      ((allNat3_iff _).mp ((allNat3_iff _).mp c1K_okN wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _))
      o0 (codeEdge_lt4 G w c v _)) o1 (codeEdge_lt4 G w c v _))
      o2 (codeEdge_lt4 G w c v _)) o3 (codeEdge_lt4 G w c v _)
    rw [Bool.or_eq_true] at hcov
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1K_v (hcov.resolve_left hnot3) with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone

private lemma specC1_PocketN_mono {wrl wvl a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (h0 : a0 < 3 → b0 = a0) (h1 : a1 < 3 → b1 = a1) (h2 : a2 < 3 → b2 = a2)
    (h3 : a3 < 3 → b3 = a3) (h4 : a4 < 3 → b4 = a4) :
    ∀ i j, specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j < 3 →
      specC1_PocketN wrl wvl b0 b1 b2 b3 b4 i j = specC1_PocketN wrl wvl a0 a1 a2 a3 a4 i j := by
  intro i j hlt
  match i, j with
  | 4, 5 | 5, 4 | 6, 5 | 5, 6 => rfl
  | 6, 0 | 0, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h0 hlt
  | 6, 1 | 1, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h1 hlt
  | 6, 2 | 2, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h2 hlt
  | 6, 3 | 3, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h3 hlt
  | 6, 4 | 4, 6 => simp only [specC1_PocketN] at hlt ⊢; exact h4 hlt
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
    2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
    4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
  | 5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 5, 5 | 6, 6 =>
    change 3 < 3 at hlt; omega
  | n + 7, _ => change 3 < 3 at hlt; omega
  | 0, n + 7 | 1, n + 7 | 2, n + 7 | 3, n + 7 | 4, n + 7 | 5, n + 7 | 6, n + 7 =>
    change 3 < 3 at hlt; omega

private lemma mC1P_zero_le (o0 o1 o2 o3 i : ℕ) :
    mC1_PocketN 0 0 0 0 i ≤ mC1_PocketN o0 o1 o2 o3 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact Nat.zero_le _
  | 5 | 6 => exact le_rfl
  | n + 7 => exact le_rfl

/-- **Theorem C1 (`escapingCore_L1_multi_hit`):**
For `L = 1` (`C = insert leaf V_core` with `leaf` attached only to `r ∈ V_core`), if `v` is
adjacent to `leaf` and at least one vertex of `V_core`, then `(U, m)` closes into
`ConfigB / ConfigC2 / ConfigC3`. -/
theorem escapingCore_L1_multi_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r leaf : V}
    (hcore : EscapingCore G w V_core r) (hleaf_not : leaf ∉ V_core)
    (hC_eq : C = insert leaf V_core) (hr_leaf : G.Adj r leaf)
    (hleaf_only : ∀ u ∈ V_core, u ≠ r → ¬ G.Adj u leaf)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_core : ∃ z ∈ V_core, G.Adj v z)
    (hno : NoZeroEdgeCycle G w) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hdeg : ∀ u ∈ C, 4 ≤ degIn G C u + (if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  rcases hcore with hD | hK | hP
  · exact c1_4_closeN (isK4 := false) (by simpa using hD) hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · exact c1_4_closeN (isK4 := true) (by simpa using hK) hleaf_not hC_eq hr_leaf hleaf_only
      hvU hC_sub hv_leaf hv_core hno hvmax hdeg
  · have hcore' : EscapingCore G w V_core r := Or.inr (Or.inr hP)
    have hd3 := escapingCore_degIn_le_three hcore'
    rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, hnq, hh₁₂, h11, h12, h21, h22,
      hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
    subst hrp
    have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
    let wrl := (c * w s(r, leaf)).val
    let wvl := (c * w s(v, leaf)).val
    let o0 := codeEdge G w c v q₁
    let o1 := codeEdge G w c v q₂
    let o2 := codeEdge G w c v h₁
    let o3 := codeEdge G w c v h₂
    let o4 := codeEdge G w c v r
    have c1P_at : ∀ ox < 3,
        (witsC1P.any (checkWitN (specC1_PocketN wrl wvl ox 3 3 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 ox 3 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 ox 3 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 ox 3) (mC1_PocketN 0 0 0 0)) &&
         witsC1P.any (checkWitN (specC1_PocketN wrl wvl 3 3 3 3 ox) (mC1_PocketN 3 3 3 3))) =
          true := fun ox hox =>
      (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c1P_okN
        wrl (ZMod.val_lt _)) wvl (ZMod.val_lt _)) ox hox
    have hany : witsC1P.any
        (checkWitN (specC1_PocketN wrl wvl o0 o1 o2 o3 o4) (mC1_PocketN o0 o1 o2 o3)) = true := by
      by_cases h0 : o0 < 3
      · have hi := c1P_at o0 h0; simp only [Bool.and_eq_true] at hi
        exact any_checkWitN_mono (specC1_PocketN_mono (fun _ => rfl) (by omega) (by omega)
          (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.1.1
      · by_cases h1 : o1 < 3
        · have hi := c1P_at o1 h1; simp only [Bool.and_eq_true] at hi
          exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (fun _ => rfl) (by omega)
            (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.1.2
        · by_cases h2 : o2 < 3
          · have hi := c1P_at o2 h2; simp only [Bool.and_eq_true] at hi
            exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (by omega) (fun _ => rfl)
              (by omega) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.1.2
          · by_cases h3 : o3 < 3
            · have hi := c1P_at o3 h3; simp only [Bool.and_eq_true] at hi
              exact any_checkWitN_mono (specC1_PocketN_mono (by omega) (by omega) (by omega)
                (fun _ => rfl) (by omega)) (mC1P_zero_le o0 o1 o2 o3) hi.1.2
            · have e0 : o0 = 3 := by have := codeEdge_lt4 G w c v q₁; omega
              have e1 : o1 = 3 := by have := codeEdge_lt4 G w c v q₂; omega
              have e2 : o2 = 3 := by have := codeEdge_lt4 G w c v h₁; omega
              have e3 : o3 = 3 := by have := codeEdge_lt4 G w c v h₂; omega
              have h4 : o4 < 3 := by
                by_contra hn4
                have e4 : o4 = 3 := by have := codeEdge_lt4 G w c v r; omega
                have hn0 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e0)
                have hn1 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e1)
                have hn2 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e2)
                have hn3 := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e3)
                have hnr := (codeEdge_eq3_iff (w := w) (c := c)).mp (beq_iff_eq.mpr e4)
                obtain ⟨z, hzV, hvz⟩ := hv_core; rw [hVc] at hzV
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzV
                rcases hzV with rfl | rfl | rfl | rfl | rfl
                · exact hn0 hvz
                · exact hn1 hvz
                · exact hn2 hvz
                · exact hn3 hvz
                · exact hnr hvz
              have hi := c1P_at o4 h4; simp only [Bool.and_eq_true] at hi
              rw [e0, e1, e2, e3]; exact hi.2
    have hnd6 : ([q₁, q₂, h₁, h₂, r, leaf] : List V).Nodup := nodup_snoc hnd (by
      intro hm; apply hleaf_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
    have hnd7 : ([q₁, q₂, h₁, h₂, r, leaf, v] : List V).Nodup := nodup_snoc hnd6 (by
      intro hm; apply hv_not
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hC_eq, hVc])
    let vtx := nthDef v [q₁, q₂, h₁, h₂, r, leaf, v]
    have hinj := nthDef_inj v hnd7
    have hvU_fn : ∀ k < 7, vtx k ∈ U := by
      intro k hk; match k with
      | 0 | 1 | 2 | 3 | 4 =>
        exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq, hVc]))
      | 5 => exact Finset.mem_of_mem_erase (hC_sub (by simp [vtx, nthDef, hC_eq]))
      | 6 => exact hvU
    have hdl : degIn G C leaf ≤ 1 := hC_eq ▸ degIn_leaf_le_one G hleaf_only
    have hdgl := hdeg leaf (by simp [hC_eq])
    simp only [hv_leaf, ↓reduceIte] at hdgl
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
    rcases hnd' with ⟨_, _, hh₁n, hh₂n, _⟩
    have hmle : ∀ k < 7, mC1_PocketN o0 o1 o2 o3 k ≤ m (vtx k) := by
      intro k hk
      match k with
      | 0 =>
        change mC1_PocketN o0 o1 o2 o3 0 ≤ m q₁
        have hdC : degIn G C q₁ = degIn G V_core q₁ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₁ (by simp [hVc]) hpq₁.ne')
        have hdg := hdeg q₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 q₁ (by simp [hVc]))
      | 1 =>
        change mC1_PocketN o0 o1 o2 o3 1 ≤ m q₂
        have hdC : degIn G C q₂ = degIn G V_core q₂ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only q₂ (by simp [hVc]) hpq₂.ne')
        have hdg := hdeg q₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 q₂ (by simp [hVc]))
      | 2 =>
        change mC1_PocketN o0 o1 o2 o3 2 ≤ m h₁
        have hdC : degIn G C h₁ = degIn G V_core h₁ :=
          hC_eq ▸ degIn_insert_of_not_adj G
            (hleaf_only h₁ (by simp [hVc]) fun e => hh₁n (Or.inr e))
        have hdg := hdeg h₁ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 h₁ (by simp [hVc]))
      | 3 =>
        change mC1_PocketN o0 o1 o2 o3 3 ≤ m h₂
        have hdC : degIn G C h₂ = degIn G V_core h₂ :=
          hC_eq ▸ degIn_insert_of_not_adj G (hleaf_only h₂ (by simp [hVc]) hh₂n)
        have hdg := hdeg h₂ (by simp [hC_eq, hVc]); rw [hdC] at hdg
        exact m_bound_codeEdge G w c hdg (hd3 h₂ (by simp [hVc]))
      | 4 => exact Nat.zero_le _
      | 5 => change 2 ≤ m leaf; omega
      | 6 =>
        have hmv := hvmax leaf (Finset.mem_of_mem_erase (hC_sub (by simp [hC_eq])))
        change 2 ≤ m v; omega
    have hadj : ∀ i < 7, ∀ j < 7, specC1_PocketN wrl wvl o0 o1 o2 o3 o4 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC1_PocketN wrl wvl o0 o1 o2 o3 o4 i j : ZMod 3) := by
      intro i hi j hj hlt
      by_cases hij : i < 5 ∧ j < 5
      · rw [specC1_PocketN_lt5 hij.1 hij.2] at hlt ⊢
        exact corePocket_inner_hadj (vtx := vtx) rfl rfl rfl rfl rfl hh₁₂ hwh
          hpq₁ hwp1 hpq₂ hwp2 h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 5 => simp only [vtx, nthDef, specC1_PocketN, wrl, ZMod.natCast_zmod_val]
                exact ⟨hr_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC1_PocketN, wrl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hr_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC1_PocketN, wvl, ZMod.natCast_zmod_val]
                exact ⟨hv_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 6 => simp only [vtx, nthDef, specC1_PocketN, wvl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 0 => simp only [vtx, nthDef, specC1_PocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
      | 0, 6 => simp only [vtx, nthDef, specC1_PocketN, o0] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 1 => simp only [vtx, nthDef, specC1_PocketN, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC1_PocketN, o1] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 2 => simp only [vtx, nthDef, specC1_PocketN, o2] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 6 => simp only [vtx, nthDef, specC1_PocketN, o2] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 3 => simp only [vtx, nthDef, specC1_PocketN, o3] at hlt ⊢; exact codeEdge_spec hc hlt
      | 3, 6 => simp only [vtx, nthDef, specC1_PocketN, o3] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 6, 4 => simp only [vtx, nthDef, specC1_PocketN, o4] at hlt ⊢; exact codeEdge_spec hc hlt
      | 4, 6 => simp only [vtx, nthDef, specC1_PocketN, o4] at hlt ⊢
                exact codeEdge_spec_symm hc hlt
      | 5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 5, 5 | 6, 6 =>
        simp [specC1_PocketN] at hlt
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
        4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    rcases sound_checkWitN_list hno hc (Finset.Subset.refl U) hinj hvU_fn hmle hadj
        witsC1P_v hany with ⟨hf, _⟩ | hC2 | hC3 | ⟨_, _, hnone, _⟩
    · simp at hf
    · exact Or.inr (Or.inl hC2)
    · exact Or.inr (Or.inr hC3)
    · simp at hnone

/-! ## 8. Collapsed `P_tail` Segment Soundness and Theorem C2 -/

private lemma nodup_append_of_disj {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l₂, h1, h2, hd => by
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a List.mem_cons_self⟩,
      nodup_append_of_disj h1.2 h2 fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩

private def InTailEnv {V : Type*} {G : SimpleGraph V} {p0 r0 : ℕ} {vtx : ℕ → V}
    (P_tail : G.Walk (vtx p0) (vtx r0)) (verts : List ℕ) (z : V) : Prop :=
  (∃ k ∈ verts, z = vtx k) ∨
    (p0 ∈ verts ∧ r0 ∈ verts ∧ z ∈ P_tail.support ∧ z ≠ vtx p0 ∧ z ≠ vtx r0)

private lemma inTailEnv_cons {V : Type*} {G : SimpleGraph V} {p0 r0 cur : ℕ} {vtx : ℕ → V}
    {P_tail : G.Walk (vtx p0) (vtx r0)} {vs : List ℕ} {z : V}
    (h : InTailEnv P_tail vs z) : InTailEnv P_tail (cur :: vs) z :=
  h.elim (fun ⟨k, hk, heq⟩ => Or.inl ⟨k, List.mem_cons_of_mem _ hk, heq⟩)
    fun ⟨hp, hr, hz, h1, h2⟩ =>
      Or.inr ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hr, hz, h1, h2⟩

private lemma not_inTailEnv_of_not_mem {V : Type*} {G : SimpleGraph V} {N p0 r0 cur : ℕ}
    {vtx : ℕ → V} {P_tail : G.Walk (vtx p0) (vtx r0)} {vs : List ℕ}
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hcur : cur < N) (hall : ∀ x ∈ vs, x < N) (hnot : cur ∉ vs) :
    ¬ InTailEnv P_tail vs (vtx cur) := by
  rintro (⟨k, hk, heq⟩ | ⟨_, _, hzPt, hne0, hner⟩)
  · exact hnot (hinj cur hcur k (hall k hk) heq ▸ hk)
  · rcases hPt_disj (vtx cur) hzPt cur hcur rfl with rfl | rfl
    · exact hne0 rfl
    · exact hner rfl

private lemma walk_pos_len_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (Q : G.Walk a b) : 1 ≤ Q.length := by
  cases Q with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

private theorem buildTailWalkN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {N p0 r0 : ℕ} {vtx : ℕ → V} {c : ZMod 3} {wt_tail : ℕ} {spec : ℕ → ℕ → ℕ}
    (P_tail : G.Walk (vtx p0) (vtx r0))
    (hp0 : p0 < N) (hr0 : r0 < N) (hpr_ne : p0 ≠ r0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hPt_path : P_tail.IsPath)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hPt_wt : edgePathWeight w P_tail = c * (wt_tail : ZMod 3))
    (hsp_tail : ∀ i j, ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) → spec i j = wt_tail)
    (hadj_non : ∀ i < N, ∀ j < N, ¬ ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) →
      spec i j < 3 → G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3)) :
    ∀ (cur dst : ℕ) (l : List ℕ),
      cur < N → (∀ x ∈ l, x < N) → (cur :: l).Nodup → evalWalkN spec cur dst l < 3 →
      ∃ P : G.Walk (vtx cur) (vtx dst),
        P.IsPath ∧ (∀ z ∈ P.support, InTailEnv P_tail (cur :: l) z) ∧
          l.length ≤ P.length ∧ edgePathWeight w P = c * (evalWalkN spec cur dst l : ZMod 3)
  | cur, dst, [], _, _, _, hev => by
    simp only [evalWalkN] at hev
    split_ifs at hev with heq
    · rw [Nat.beq_eq] at heq; subst heq
      refine ⟨Walk.nil, Walk.IsPath.nil, ?_, by simp, by simp [evalWalkN, Nat.beq_refl]⟩
      intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨cur, List.mem_cons_self, hz⟩
    · omega
  | cur, dst, nxt :: rest, hcur, hall, hnd, hev => by
    have hnxt : nxt < N := hall nxt List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < N := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨hcur_not, hnd_tail⟩
    simp only [evalWalkN] at hev
    split_ifs at hev with hlt
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hlt
      have hw1_lt : spec cur nxt < 3 := by omega
      have hw2_lt : evalWalkN spec nxt dst rest < 3 := by omega
      obtain ⟨P', hP', henv', hlen', hwt'⟩ :=
        buildTailWalkN P_tail hp0 hr0 hpr_ne hinj hPt_path hPt_disj hPt_wt hsp_tail hadj_non
          nxt dst rest hnxt hrest hnd_tail hw2_lt
      by_cases hpair : (cur = p0 ∧ nxt = r0) ∨ (cur = r0 ∧ nxt = p0)
      · have hw1 : spec cur nxt = wt_tail := hsp_tail cur nxt hpair
        have hQ_ex : ∃ Q : G.Walk (vtx cur) (vtx nxt),
            Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ P_tail.support) ∧
              1 ≤ Q.length ∧ edgePathWeight w Q = c * (spec cur nxt : ZMod 3) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨P_tail, hPt_path, fun _ h => h,
              walk_pos_len_of_ne (fun e => hpr_ne (hinj cur hcur nxt hnxt e)) P_tail,
              by rw [hw1, hPt_wt]⟩
          · refine ⟨P_tail.reverse, ?_, ?_,
              walk_pos_len_of_ne (fun e => hpr_ne.symm (hinj cur hcur nxt hnxt e)) P_tail.reverse,
              by rw [edgePathWeight_reverse, hw1, hPt_wt]⟩
            · rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse]
              rwa [← Walk.isPath_def]
            · intro z hz; rwa [Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨Q, hQp, hQsub, hQlen, hQwt⟩ := hQ_ex
        refine ⟨Q.append P', ?_, ?_, ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_append]
          have hndQ : Q.support.Nodup := by rwa [← Walk.isPath_def]
          have hndP : P'.support.Nodup := by rwa [← Walk.isPath_def]
          rw [← Walk.cons_tail_support P', List.nodup_cons] at hndP
          refine nodup_append_of_disj hndQ hndP.2 fun z hzQ hzT => ?_
          have hzP : z ∈ P'.support := by
            rw [← Walk.cons_tail_support P']; exact List.mem_cons_of_mem _ hzT
          rcases henv' z hzP with ⟨k, hk, hzk⟩ | ⟨hp_in, hr_in, _⟩
          · rcases hPt_disj z (hQsub z hzQ) k (hall k hk) hzk with rfl | rfl
            · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hcur_not hk
              · exact hndP.1 (hzk ▸ hzT)
            · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hndP.1 (hzk ▸ hzT)
              · exact hcur_not hk
          · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hcur_not hp_in
            · exact hcur_not hr_in
        · intro z hz; rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzQ | hzT
          · have hzPt := hQsub z hzQ
            by_cases hz0 : z = vtx p0
            · refine Or.inl ⟨p0, ?_, hz0⟩; rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
            · by_cases hzr : z = vtx r0
              · refine Or.inl ⟨r0, ?_, hzr⟩; rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp
              · refine Or.inr ⟨?_, ?_, hzPt, hz0, hzr⟩ <;>
                  (rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
          · have hzP : z ∈ P'.support := by
              rw [← Walk.cons_tail_support P']; exact List.mem_cons_of_mem _ hzT
            exact inTailEnv_cons (henv' z hzP)
        · rw [Walk.length_append]; simp only [List.length_cons]; omega
        · simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2,
            Bool.and_self, ↓reduceIte]
          change edgePathWeight w (Q.append P') =
            c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
          rw [edgePathWeight_append, hQwt, hwt', ← mul_add, ← zmod3_cast_mod_add hw1_lt hw2_lt]
      · obtain ⟨hst, hwst⟩ := hadj_non cur hcur nxt hnxt hpair hw1_lt
        refine ⟨Walk.cons hst P', ?_, ?_, ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]
          exact ⟨hP', fun hm => not_inTailEnv_of_not_mem hinj hPt_disj hcur hall hcur_not
            (henv' _ hm)⟩
        · intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
          exact hz.elim (fun h => Or.inl ⟨cur, List.mem_cons_self, h⟩)
            fun hz' => inTailEnv_cons (henv' z hz')
        · simp only [Walk.length_cons, List.length_cons]; omega
        · simp only [evalWalkN, Nat.ble_eq.mpr hlt.1, Nat.ble_eq.mpr hlt.2,
            Bool.and_self, ↓reduceIte]
          change edgePathWeight w (Walk.cons hst P') =
            c * (((spec cur nxt + evalWalkN spec nxt dst rest) % 3 : ℕ) : ZMod 3)
          rw [edgePathWeight_cons, hwst, hwt', ← mul_add, ← zmod3_cast_mod_add hw1_lt hw2_lt]
    · omega

private theorem sound_checkWitTailN {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ZMod 3}
    {U : Finset V} {m : V → ℕ} {N p0 r0 : ℕ} {vtx : ℕ → V} {c : ZMod 3} {wt_tail : ℕ}
    {spec : ℕ → ℕ → ℕ} {m_idx : ℕ → ℕ}
    (P_tail : G.Walk (vtx p0) (vtx r0))
    (hno : NoZeroEdgeCycle G w) (hc : c ≠ 0)
    (hp0 : p0 < N) (hr0 : r0 < N) (hpr_ne : p0 ≠ r0)
    (hinj : ∀ i < N, ∀ j < N, vtx i = vtx j → i = j)
    (hvtx_U : ∀ k < N, vtx k ∈ U) (hm_le : ∀ k < N, m_idx k ≤ m (vtx k))
    (hPt_path : P_tail.IsPath) (hPt_U : ∀ z ∈ P_tail.support, z ∈ U)
    (hPt_disj : ∀ z ∈ P_tail.support, ∀ k < N, z = vtx k → k = p0 ∨ k = r0)
    (hPt_wt : edgePathWeight w P_tail = c * (wt_tail : ZMod 3))
    (hsp_tail : ∀ i j, ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) → spec i j = wt_tail)
    (hadj_non : ∀ i < N, ∀ j < N, ¬ ((i = p0 ∧ j = r0) ∨ (i = r0 ∧ j = p0)) →
      spec i j < 3 → G.Adj (vtx i) (vtx j) ∧ w s(vtx i, vtx j) = c * (spec i j : ZMod 3))
    {wits : List Wit} (hval : wits.all (validWitTailStruct N p0 r0) = true)
    (hany : wits.any (checkWitN spec m_idx) = true) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨wit, hw_mem, hcw⟩ := List.any_eq_true.mp hany
  have hv := (List.all_eq_true.mp hval) wit hw_mem
  have realize : ∀ {i j : ℕ} {l : List ℕ},
      validWalkStruct N i l = true → evalWalkN spec i j l < 3 →
      ∃ P : G.Walk (vtx i) (vtx j), P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧
        l.length ≤ P.length ∧ edgePathWeight w P = c * (evalWalkN spec i j l : ZMod 3) := by
    intro i j l hvs hev
    obtain ⟨hi, hl, hnd⟩ := validWalkStruct_iff.mp hvs
    obtain ⟨P, hP, henv, hlen, hwt⟩ :=
      buildTailWalkN P_tail hp0 hr0 hpr_ne hinj hPt_path hPt_disj hPt_wt hsp_tail hadj_non
        i j l hi hl hnd hev
    refine ⟨P, hP, ?_, hlen, hwt⟩
    intro z hz
    rcases henv z hz with ⟨k, hk, rfl⟩ | ⟨_, _, hzPt, _⟩
    · rw [List.mem_cons] at hk
      exact hk.elim (fun e => e ▸ hvtx_U i hi) fun hk' => hvtx_U k (hl k hk')
    · exact hPt_U z hzPt
  cases wit with
  | zeroCyc a b rest =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨hnprB, ⟨hb, hvw⟩, hlen2⟩
    have hnpr : ¬ ((a = p0 ∧ b = r0) ∨ (a = r0 ∧ b = p0)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnprB
    have ha : a < N := (validWalkStruct_iff.mp hvw).1
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨hw1', hw2'⟩, hmod⟩
    have hw1 : spec a b < 3 := by omega
    have hw2 : evalWalkN spec a b rest < 3 := by omega
    have hmod' : (spec a b + evalWalkN spec a b rest) % 3 = 0 := hmod
    obtain ⟨hab, hwab⟩ := hadj_non a ha b hb hnpr hw1
    obtain ⟨P, hP, _, hPlen, hPwt⟩ := realize (j := b) hvw hw2
    have hcyc := cons_rev_isCycle hab P (by rwa [← Walk.isPath_def]) (by omega)
    have hwz : ((Walk.cons hab P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hab P.reverse) = 0
      rw [edgePathWeight_cons, edgePathWeight_reverse, hwab, hPwt, ← mul_add,
        ← zmod3_cast_mod_add hw1 hw2, hmod']
      simp
    exact (hno (vtx a) _ hcyc hwz).elim
  | cfgB _ _ => simp [validWitTailStruct, validWitStruct] at hv
  | twoPaths _ _ _ _ => simp [validWitTailStruct, validWitStruct] at hv
  | cfgC2 i j l1 l2 =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨hi, hj⟩, hne⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, not_beq_nat_iff] at hcw
    rcases hcw with ⟨⟨hmi, hmj⟩, ⟨⟨hw1', hw2'⟩, hne_w⟩⟩
    have hw1 : evalWalkN spec i j l1 < 3 := by omega
    have hw2 : evalWalkN spec i j l2 < 3 := by omega
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize (j := j) hv1 hw1
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize (j := j) hv2 hw2
    refine Or.inl ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), P₁, P₂, hP₁, hP₂, hs₁, hs₂, ?_⟩
    rw [hwt1, hwt2]; exact zmod3_mul_cast_ne hc hw1 hw2 hne_w
  | cfgC3 i j l0 l1 l2 =>
    simp only [validWitTailStruct, validWitStruct, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨hi, hj⟩, hne⟩, hv0⟩, hv1⟩, hv2⟩
    simp only [checkWitN, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcw
    rcases hcw with ⟨⟨⟨⟨hmi, hmj⟩, he0⟩, he1⟩, he2⟩
    obtain ⟨P₀, hP₀, hs₀, _, hwt0⟩ := realize (j := j) hv0 (by omega)
    obtain ⟨P₁, hP₁, hs₁, _, hwt1⟩ := realize (j := j) hv1 (by omega)
    obtain ⟨P₂, hP₂, hs₂, _, hwt2⟩ := realize (j := j) hv2 (by omega)
    refine Or.inr ⟨vtx i, hvtx_U i hi, vtx j, hvtx_U j hj,
      fun e => hne (hinj i hi j hj e), le_trans hmi (hm_le i hi),
      le_trans hmj (hm_le j hj), fun t => ?_⟩
    rcases zmod3_mul_surj hc t with rfl | rfl | rfl
    · exact ⟨P₀, hP₀, hs₀, by rw [hwt0, he0]⟩
    · exact ⟨P₁, hP₁, hs₁, by rw [hwt1, he1]⟩
    · exact ⟨P₂, hP₂, hs₂, by rw [hwt2, he2]⟩

private lemma c2_triangle_fast {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ZMod 3} {U : Finset V} {m : V → ℕ} {v prev leaf : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hpU : prev ∈ U) (hlU : leaf ∈ U)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v) :
    ConfigC2 G w U m ∨
      (w s(v, leaf) = w s(v, prev) + w s(prev, leaf) ∧
        w s(v, prev) + w s(prev, leaf) ≠ 0) := by
  by_cases hneq : w s(v, leaf) ≠ w s(v, prev) + w s(prev, leaf)
  · left
    obtain ⟨P₁, hP₁, hs₁, hw₁⟩ := path1_spec (w := w) (S := U) hv_leaf hvU hlU
    obtain ⟨P₂, hP₂, hs₂, hw₂⟩ := path2_spec (w := w) (S := U) hv_prev hprev_leaf
      hv_leaf.ne hvU hpU hlU
    exact ⟨v, hvU, leaf, hlU, hv_leaf.ne, hm_v, hm_leaf, P₁, P₂, hP₁, hP₂, hs₁, hs₂,
      by rw [hw₁, hw₂]; exact hneq⟩
  · rw [not_ne_iff] at hneq; right; refine ⟨hneq, ?_⟩
    intro hsum
    let P : G.Walk v leaf := Walk.cons hv_prev (Walk.cons hprev_leaf Walk.nil)
    have hPnd : P.support.Nodup := by
      simp only [P, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨by rintro (rfl | rfl); exact hv_prev.ne rfl; exact hv_leaf.ne rfl,
        hprev_leaf.ne, not_false, by simp⟩
    have hcyc := cons_rev_isCycle hv_leaf P hPnd (by simp [P])
    have hwz : ((Walk.cons hv_leaf P.reverse).edges.map w).sum = 0 := by
      change edgePathWeight w (Walk.cons hv_leaf P.reverse) = 0
      simp only [P, edgePathWeight_cons, edgePathWeight_reverse, edgePathWeight_nil, add_zero]
      rw [hneq, hsum, add_zero]
    exact hno v _ hcyc hwz

private lemma c2_tri_weights {c a b l : ZMod 3} (hc : c ≠ 0)
    (heq : l = a + b) (hnz : a + b ≠ 0) :
    let wvp := (c * a).val
    let wpl := (c * b).val
    let wvl := Nat.mod (Nat.add wvp wpl) 3
    l = c * (wvl : ZMod 3) ∧ Nat.beq wvl 0 = false := by
  intro wvp wpl wvl
  have hcast : (wvl : ZMod 3) = c * l := by
    change (((wvp + wpl) % 3 : ℕ) : ZMod 3) = c * l
    rw [zmod3_cast_mod_add (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← mul_add, heq]
  refine ⟨by rw [hcast, zmod3_inv_mul hc], ?_⟩
  cases hb : Nat.beq wvl 0
  · rfl
  · exfalso
    have hz : wvl = 0 := Nat.beq_eq.mp hb
    have hcl : c * l = 0 := by rw [← hcast, hz]; simp
    have hl0 : l = 0 := by rw [← zmod3_inv_mul (a := l) hc, hcl, mul_zero]
    exact hnz (heq ▸ hl0)

private lemma c2_4_closeN {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ} {v r leaf prev : V}
    {isK4 : Bool} (h4 : if isK4 then CoreK4 G w V_core r else CoreDiamond G w V_core r)
    (hVc_sub : V_core ⊆ C) (hleaf_C : leaf ∈ C) (hleaf_not : leaf ∉ V_core)
    (hprev_C : prev ∈ C) (hprev_not : prev ∉ V_core) (hlp_ne : leaf ≠ prev)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v)
    (P_tail : G.Walk prev r) (hPt_path : P_tail.IsPath)
    (hPt_C : ∀ z ∈ P_tail.support, z ∈ C) (hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r)
    (hPt_nleaf : leaf ∉ P_tail.support)
    (hdeg_core : ∀ u ∈ V_core, u ≠ r →
      4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w) (hw_eq : w s(v, leaf) = w s(v, prev) + w s(prev, leaf))
    (hw_nz : w s(v, prev) + w s(prev, leaf) ≠ 0) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  obtain ⟨q₂, h₁, h₂, c, hc, hnd, hVc, hq₁₂, hh₁₂, hwh, h11, h12, h21, h22,
    hw11, hw12, hw21, hw22⟩ := core4_norm_root h4
  have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
  obtain ⟨hwvl_eq, hbeq0⟩ := c2_tri_weights hc hw_eq hw_nz
  let wt := (c * edgePathWeight w P_tail).val
  let wpl := (c * w s(prev, leaf)).val
  let wvp := (c * w s(v, prev)).val
  let wvl := Nat.mod (Nat.add wvp wpl) 3
  let o1 := codeEdge G w c v q₂
  let o2 := codeEdge G w c v h₁
  have hnd5 : ([r, q₂, h₁, h₂, prev] : List V).Nodup := nodup_snoc hnd (by
    intro hm; apply hprev_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
  have hnd6 : ([r, q₂, h₁, h₂, prev, leaf] : List V).Nodup := nodup_snoc hnd5 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hleaf_not (by simp [hVc])
    · exact hlp_ne rfl)
  have hnd7 : ([r, q₂, h₁, h₂, prev, leaf, v] : List V).Nodup := nodup_snoc hnd6 (by
    intro hm; apply hv_not
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hVc_sub (by simp [hVc])
    · exact hprev_C
    · exact hleaf_C)
  let vtx := nthDef v [r, q₂, h₁, h₂, prev, leaf, v]
  have hinj := nthDef_inj v hnd7
  have hvtx_U : ∀ k < 7, vtx k ∈ U := by
    intro k hk; match k with
    | 0 | 1 | 2 | 3 =>
      exact Finset.mem_of_mem_erase (hC_sub (hVc_sub (by simp [vtx, nthDef, hVc])))
    | 4 => exact Finset.mem_of_mem_erase (hC_sub hprev_C)
    | 5 => exact Finset.mem_of_mem_erase (hC_sub hleaf_C)
    | 6 => exact hvU
  have hPt_U : ∀ z ∈ P_tail.support, z ∈ U :=
    fun z hz => Finset.mem_of_mem_erase (hC_sub (hPt_C z hz))
  have hPt_wt : edgePathWeight w P_tail = c * (wt : ZMod 3) := by
    simp only [wt, ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
  have hc4 : V_core.card = 4 := hVc ▸ card_four_of_nodup hnd
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
  rcases hnd' with ⟨hrn, _, _⟩
  have hq2_ne : q₂ ≠ r := fun e => hrn (Or.inl e.symm)
  have hPt_disj : ∀ z ∈ P_tail.support, ∀ k < 7, z = vtx k → k = 4 ∨ k = 0 := by
    intro z hzPt k hk hzk; match k with
    | 0 => exact Or.inr rfl
    | 1 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (hq2_ne (hPt_core _ hzPt (by simp [hVc]))).elim
    | 2 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (h11.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
    | 3 => dsimp only [vtx, nthDef] at hzk; subst hzk
           exact (h12.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
    | 4 => exact Or.inl rfl
    | 5 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hPt_nleaf hzPt).elim
    | 6 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hv_not (hPt_C _ hzPt)).elim
  have hadj_in := core4_inner_hadj (isK4 := isK4) (vtx := vtx) rfl rfl rfl rfl hq₁₂ hh₁₂ hwh
    h11 h12 h21 h22 hw11 hw12 hw21 hw22
  cases isK4
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq₁₂
    have hm_le : ∀ k < 7, mC2_4N false o1 o2 0 k ≤ m (vtx k) := by
      intro k hk; match k with
      | 0 | 3 | 4 => exact Nat.zero_le _
      | 1 =>
        change mC2_4N false o1 o2 0 1 ≤ m q₂
        have hd := degIn_le_card_sub_two G V_core
          (by simp [hVc] : q₂ ∈ V_core) (by simp [hVc] : r ∈ V_core)
          hq2_ne.symm fun ha => hq₁₂ ha.symm
        exact m_bound_codeEdge G w c (hdeg_core q₂ (by simp [hVc]) hq2_ne)
          (by omega : degIn G V_core q₂ ≤ 2)
      | 2 =>
        change mC2_4N false o1 o2 0 2 ≤ m h₁
        have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : h₁ ∈ V_core)
        exact m_bound_codeEdge G w c (hdeg_core h₁ (by simp [hVc]) h11.ne')
          (by omega : degIn G V_core h₁ ≤ 3)
      | 5 => exact hm_leaf
      | 6 => exact hm_v
    have hadj_non : ∀ i < 7, ∀ j < 7, ¬ ((i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4)) →
        specC2_4N false wt wpl wvp wvl 3 o1 o2 3 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC2_4N false wt wpl wvp wvl 3 o1 o2 3 i j : ZMod 3) := by
      intro i hi j hj hpair hlt
      by_cases hij : i < 4 ∧ j < 4
      · rw [specC2_4N_lt4 hij.1 hij.2] at hlt ⊢; exact hadj_in i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 0 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
      | 0, 4 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
      | 4, 5 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val]
                exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 4 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val]
                exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
      | 4, 6 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC2_4N]; exact ⟨hv_leaf, hwvl_eq⟩
      | 5, 6 => simp only [vtx, nthDef, specC2_4N, Sym2.eq_swap]; exact ⟨hv_leaf.symm, hwvl_eq⟩
      | 6, 1 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 2 => simp only [vtx, nthDef, specC2_4N, o2] at hlt ⊢; exact codeEdge_spec hc hlt
      | 2, 6 => simp only [vtx, nthDef, specC2_4N, o2] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 0 | 0, 6 | 6, 3 | 3, 6 | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 |
        5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 4, 4 | 5, 5 | 6, 6 =>
        change 3 < 3 at hlt; omega
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2D_okN
      wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
    dsimp only at h0
    rw [hbeq0, Bool.false_or] at h0
    have hany := (allNat4_iff _).mp ((allNat4_iff _).mp h0
      o1 (codeEdge_lt4 G w c v _)) o2 (codeEdge_lt4 G w c v _)
    exact sound_checkWitTailN (P_tail : G.Walk (vtx 4) (vtx 0)) hno hc
      (show 4 < 7 by decide) (show 0 < 7 by decide) (by decide) hinj hvtx_U hm_le hPt_path
      hPt_U hPt_disj hPt_wt
      (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2D_v hany
  · have hm_le : ∀ k < 7, mC2_4N true o1 0 0 k ≤ m (vtx k) := by
      intro k hk; match k with
      | 0 | 2 | 3 | 4 => exact Nat.zero_le _
      | 1 =>
        change mC2_4N true o1 0 0 1 ≤ m q₂
        have hd := degIn_le_card_sub_one G V_core (by simp [hVc] : q₂ ∈ V_core)
        exact m_bound_codeEdge G w c (hdeg_core q₂ (by simp [hVc]) hq2_ne)
          (by omega : degIn G V_core q₂ ≤ 3)
      | 5 => exact hm_leaf
      | 6 => exact hm_v
    have hadj_non : ∀ i < 7, ∀ j < 7, ¬ ((i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4)) →
        specC2_4N true wt wpl wvp wvl 3 o1 3 3 i j < 3 →
        G.Adj (vtx i) (vtx j) ∧
          w s(vtx i, vtx j) = c * (specC2_4N true wt wpl wvp wvl 3 o1 3 3 i j : ZMod 3) := by
      intro i hi j hj hpair hlt
      by_cases hij : i < 4 ∧ j < 4
      · rw [specC2_4N_lt4 hij.1 hij.2] at hlt ⊢; exact hadj_in i hij.1 j hij.2 hlt
      · match i, j with
      | 4, 0 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
      | 0, 4 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
      | 4, 5 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val]
                exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
      | 5, 4 => simp only [vtx, nthDef, specC2_4N, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 4 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val]
                exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
      | 4, 6 => simp only [vtx, nthDef, specC2_4N, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
      | 6, 5 => simp only [vtx, nthDef, specC2_4N]; exact ⟨hv_leaf, hwvl_eq⟩
      | 5, 6 => simp only [vtx, nthDef, specC2_4N, Sym2.eq_swap]; exact ⟨hv_leaf.symm, hwvl_eq⟩
      | 6, 1 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec hc hlt
      | 1, 6 => simp only [vtx, nthDef, specC2_4N, o1] at hlt ⊢; exact codeEdge_spec_symm hc hlt
      | 6, 0 | 0, 6 | 6, 2 | 2, 6 | 6, 3 | 3, 6 | 4, 1 | 1, 4 | 4, 2 | 2, 4 | 4, 3 | 3, 4 |
        5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 | 4, 4 | 5, 5 | 6, 6 =>
        change 3 < 3 at hlt; omega
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 |
        2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
        exact (hij ⟨by decide, by decide⟩).elim
      | n + 7, _ => omega
      | _, n + 7 => omega
    have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2K_okN
      wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
    dsimp only at h0
    rw [hbeq0, Bool.false_or] at h0
    have hany := (allNat4_iff _).mp h0 o1 (codeEdge_lt4 G w c v _)
    exact sound_checkWitTailN (P_tail : G.Walk (vtx 4) (vtx 0)) hno hc
      (show 4 < 7 by decide) (show 0 < 7 by decide) (by decide) hinj hvtx_U hm_le hPt_path
      hPt_U hPt_disj hPt_wt
      (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2K_v hany

/-- **Theorem C2 (`escapingCore_tail_adj_prev_all_hit`):**
For `L ≥ 2`, whenever `v` is adjacent to both `leaf` and `prev` at the tip of pendant path
`P_tail : G.Walk prev r` attached to `EscapingCore G w V_core r`, `(U, m)` closes unconditionally
into `ConfigC2 G w U m ∨ ConfigC3 G w U m`. -/
theorem escapingCore_tail_adj_prev_all_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : Sym2 V → ZMod 3} {U C V_core : Finset V} {m : V → ℕ}
    {v r leaf prev : V}
    (hcore : EscapingCore G w V_core r) (hVc_sub : V_core ⊆ C)
    (hleaf_C : leaf ∈ C) (hleaf_not : leaf ∉ V_core)
    (hprev_C : prev ∈ C) (hprev_not : prev ∉ V_core) (hlp_ne : leaf ≠ prev)
    (hvU : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hv_leaf : G.Adj v leaf) (hv_prev : G.Adj v prev) (hprev_leaf : G.Adj prev leaf)
    (hm_leaf : 2 ≤ m leaf) (hm_v : 2 ≤ m v)
    (P_tail : G.Walk prev r) (hPt_path : P_tail.IsPath)
    (hPt_C : ∀ z ∈ P_tail.support, z ∈ C) (hPt_core : ∀ z ∈ P_tail.support, z ∈ V_core → z = r)
    (hPt_nleaf : leaf ∉ P_tail.support)
    (hdeg_core : ∀ u ∈ V_core, u ≠ r →
      4 ≤ degIn G V_core u + (if G.Adj v u then m u + 1 else m u))
    (hno : NoZeroEdgeCycle G w) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m := by
  have hpU : prev ∈ U := Finset.mem_of_mem_erase (hC_sub hprev_C)
  have hlU : leaf ∈ U := Finset.mem_of_mem_erase (hC_sub hleaf_C)
  rcases c2_triangle_fast hno hvU hpU hlU hv_leaf hv_prev hprev_leaf hm_leaf hm_v with
    hC2 | ⟨hw_eq, hw_nz⟩
  · exact Or.inl hC2
  · rcases hcore with hD | hK | hP
    · exact c2_4_closeN (isK4 := false) (by simpa using hD) hVc_sub hleaf_C hleaf_not
        hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf hm_leaf hm_v
        P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno hw_eq hw_nz
    · exact c2_4_closeN (isK4 := true) (by simpa using hK) hVc_sub hleaf_C hleaf_not
        hprev_C hprev_not hlp_ne hvU hC_sub hv_leaf hv_prev hprev_leaf hm_leaf hm_v
        P_tail hPt_path hPt_C hPt_core hPt_nleaf hdeg_core hno hw_eq hw_nz
    · have hcore' : EscapingCore G w V_core r := Or.inr (Or.inr hP)
      have hd3 := escapingCore_degIn_le_three hcore'
      rcases hP with ⟨q₁, q₂, h₁, h₂, p, hnd, hVc, hrp, hnq, hh₁₂, h11, h12, h21, h22,
        hpq₁, hpq₂, hnph₁, hnph₂, hwh, hwp1, hwp2, c, hc, hw11, hw12, hw21, hw22⟩
      subst hrp
      have hv_not : v ∉ C := fun hvC => (Finset.mem_erase.mp (hC_sub hvC)).1 rfl
      obtain ⟨hwvl_eq, hbeq0⟩ := c2_tri_weights hc hw_eq hw_nz
      let wt := (c * edgePathWeight w P_tail).val
      let wpl := (c * w s(prev, leaf)).val
      let wvp := (c * w s(v, prev)).val
      let wvl := Nat.mod (Nat.add wvp wpl) 3
      let o0 := codeEdge G w c v q₁
      have hnd6 : ([q₁, q₂, h₁, h₂, r, prev] : List V).Nodup := nodup_snoc hnd (by
        intro hm; apply hprev_not; rw [hVc]; simpa [Finset.mem_insert] using hm)
      have hnd7 : ([q₁, q₂, h₁, h₂, r, prev, leaf] : List V).Nodup := nodup_snoc hnd6 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hleaf_not (by simp [hVc])
        · exact hlp_ne rfl)
      have hnd8 : ([q₁, q₂, h₁, h₂, r, prev, leaf, v] : List V).Nodup := nodup_snoc hnd7 (by
        intro hm; apply hv_not
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hVc_sub (by simp [hVc])
        · exact hprev_C
        · exact hleaf_C)
      let vtx := nthDef v [q₁, q₂, h₁, h₂, r, prev, leaf, v]
      have hinj := nthDef_inj v hnd8
      have hvtx_U : ∀ k < 8, vtx k ∈ U := by
        intro k hk; match k with
        | 0 | 1 | 2 | 3 | 4 =>
          exact Finset.mem_of_mem_erase (hC_sub (hVc_sub (by simp [vtx, nthDef, hVc])))
        | 5 => exact hpU
        | 6 => exact hlU
        | 7 => exact hvU
      have hPt_U : ∀ z ∈ P_tail.support, z ∈ U :=
        fun z hz => Finset.mem_of_mem_erase (hC_sub (hPt_C z hz))
      have hPt_wt : edgePathWeight w P_tail = c * (wt : ZMod 3) := by
        simp only [wt, ZMod.natCast_zmod_val]; exact (zmod3_inv_mul hc).symm
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd'
      rcases hnd' with ⟨_, _, hh₁n, hh₂n, _⟩
      have hPt_disj : ∀ z ∈ P_tail.support, ∀ k < 8, z = vtx k → k = 5 ∨ k = 4 := by
        intro z hzPt k hk hzk; match k with
        | 0 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hpq₁.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
        | 1 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hpq₂.ne' (hPt_core _ hzPt (by simp [hVc]))).elim
        | 2 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact ((fun e => hh₁n (Or.inr e)) (hPt_core _ hzPt (by simp [hVc]))).elim
        | 3 => dsimp only [vtx, nthDef] at hzk; subst hzk
               exact (hh₂n (hPt_core _ hzPt (by simp [hVc]))).elim
        | 4 => exact Or.inr rfl
        | 5 => exact Or.inl rfl
        | 6 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hPt_nleaf hzPt).elim
        | 7 => dsimp only [vtx, nthDef] at hzk; subst hzk; exact (hv_not (hPt_C _ hzPt)).elim
      have hm_le : ∀ k < 8, mC2_PocketN o0 0 0 0 k ≤ m (vtx k) := by
        intro k hk; match k with
        | 0 =>
          change mC2_PocketN o0 0 0 0 0 ≤ m q₁
          exact m_bound_codeEdge G w c (hdeg_core q₁ (by simp [hVc]) hpq₁.ne')
            (hd3 q₁ (by simp [hVc]))
        | 1 | 2 | 3 | 4 | 5 => exact Nat.zero_le _
        | 6 => exact hm_leaf
        | 7 => exact hm_v
      have hadj_non : ∀ i < 8, ∀ j < 8, ¬ ((i = 5 ∧ j = 4) ∨ (i = 4 ∧ j = 5)) →
          specC2_PocketN wt wpl wvp wvl o0 3 3 3 3 i j < 3 →
          G.Adj (vtx i) (vtx j) ∧
            w s(vtx i, vtx j) = c * (specC2_PocketN wt wpl wvp wvl o0 3 3 3 3 i j : ZMod 3) := by
        intro i hi j hj hpair hlt
        by_cases hij : i < 5 ∧ j < 5
        · rw [specC2_PocketN_lt5 hij.1 hij.2] at hlt ⊢
          exact corePocket_inner_hadj (vtx := vtx) rfl rfl rfl rfl rfl hh₁₂ hwh
            hpq₁ hwp1 hpq₂ hwp2 h11 h12 h21 h22 hw11 hw12 hw21 hw22 i hij.1 j hij.2 hlt
        · match i, j with
        | 5, 4 => exact (hpair (Or.inl ⟨rfl, rfl⟩)).elim
        | 4, 5 => exact (hpair (Or.inr ⟨rfl, rfl⟩)).elim
        | 5, 6 => simp only [vtx, nthDef, specC2_PocketN, wpl, ZMod.natCast_zmod_val]
                  exact ⟨hprev_leaf, (zmod3_inv_mul hc).symm⟩
        | 6, 5 => simp only [vtx, nthDef, specC2_PocketN, wpl, ZMod.natCast_zmod_val, Sym2.eq_swap]
                  exact ⟨hprev_leaf.symm, (zmod3_inv_mul hc).symm⟩
        | 7, 5 => simp only [vtx, nthDef, specC2_PocketN, wvp, ZMod.natCast_zmod_val]
                  exact ⟨hv_prev, (zmod3_inv_mul hc).symm⟩
        | 5, 7 => simp only [vtx, nthDef, specC2_PocketN, wvp, ZMod.natCast_zmod_val, Sym2.eq_swap]
                  exact ⟨hv_prev.symm, (zmod3_inv_mul hc).symm⟩
        | 7, 6 => simp only [vtx, nthDef, specC2_PocketN]; exact ⟨hv_leaf, hwvl_eq⟩
        | 6, 7 => simp only [vtx, nthDef, specC2_PocketN, Sym2.eq_swap]
                  exact ⟨hv_leaf.symm, hwvl_eq⟩
        | 7, 0 => simp only [vtx, nthDef, specC2_PocketN, o0] at hlt ⊢; exact codeEdge_spec hc hlt
        | 0, 7 => simp only [vtx, nthDef, specC2_PocketN, o0] at hlt ⊢
                  exact codeEdge_spec_symm hc hlt
        | 7, 1 | 1, 7 | 7, 2 | 2, 7 | 7, 3 | 3, 7 | 7, 4 | 4, 7 |
          5, 0 | 0, 5 | 5, 1 | 1, 5 | 5, 2 | 2, 5 | 5, 3 | 3, 5 |
          6, 0 | 0, 6 | 6, 1 | 1, 6 | 6, 2 | 2, 6 | 6, 3 | 3, 6 | 6, 4 | 4, 6 |
          5, 5 | 6, 6 | 7, 7 =>
          change 3 < 3 at hlt; omega
        | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 |
          2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 |
          4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
          exact (hij ⟨by decide, by decide⟩).elim
        | n + 8, _ => omega
        | _, n + 8 => omega
      have h0 := (allNat3_iff _).mp ((allNat3_iff _).mp ((allNat3_iff _).mp c2P_okN
        wt (ZMod.val_lt _)) wpl (ZMod.val_lt _)) wvp (ZMod.val_lt _)
      dsimp only at h0
      rw [hbeq0, Bool.false_or] at h0
      have hany := (allNat4_iff _).mp h0 o0 (codeEdge_lt4 G w c v _)
      exact sound_checkWitTailN (P_tail : G.Walk (vtx 5) (vtx 4)) hno hc
        (show 5 < 8 by decide) (show 4 < 8 by decide) (by decide) hinj hvtx_U hm_le hPt_path
        hPt_U hPt_disj hPt_wt
        (by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl) hadj_non witsC2P_v hany

end S1Graphs.CoreClosureK3
