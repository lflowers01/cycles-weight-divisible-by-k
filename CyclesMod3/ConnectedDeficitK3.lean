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
# Connected Deficit Infrastructure, `ZMod 3` Lifts, and Cut-Vertex Bridges (`k = 3`)

Connected `Finset V` deficit machinery over `ZMod 3` (`Arxiv/2407.01198`):

1. **Connected `Finset V` infrastructure:**
   - `degIn`, `IsConnSet`, `isConnSet_univ_of_connected`, and `degIn_erase_add_ite`.
   - `compOf` and `comp_erase_dichotomy`: given a surviving neighbor `u₀ ∈ U.erase v` of `v`,
     erasing `v ∈ U` from a connected vertex set `U` either leaves a single connected component
     `C = U.erase v`, or splits `U.erase v` into at least two disjoint connected components
     `C, C₂ ⊆ U.erase v`, each containing a neighbor of `v` and preserving
     `degIn G C_i u + m' u = degIn G U u + m u`.
2. **`ZMod 3` deficit configurations & lifts:**
   - `NoZeroEdgeCycle`, `ConfigA`, `ConfigB`, `ConfigC2`, `ConfigC3`, and `StalledC2`.
   - `lift_configA`, `lift_configB`, `lift_configC3`, `lift_configC2`, and
     `stalledC2_hasTwoPathWeights`.
3. **Cut-vertex bridge lemmas:**
   - `HasTwoPathWeights` (aliased as `TwoPathsFromV`), `cut_bridge_configC3`, and
     `cut_bridge_configC2`.
-/

@[expose] public section

namespace S1Graphs.ConnectedDeficitK3

open SimpleGraph

/-! ## 1. Connected `Finset V` Infrastructure and Component Decomposition -/

/-- Degree of `u` inside a finite vertex set `U : Finset V`. -/
def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) : ℕ :=
  (U.filter (G.Adj u)).card

/-- A `Finset V` is connected in `G` if it is nonempty and every pair of vertices in `U` is
joined by a simple path whose support lies entirely in `U`. -/
def IsConnSet {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, ∃ P : G.Walk x y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ U

theorem isConnSet_univ_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : IsConnSet G Finset.univ := by
  have _ : Nonempty V := hconn.nonempty
  refine ⟨Finset.univ_nonempty, fun x _ y _ => ?_⟩
  obtain ⟨P, hP⟩ := (hconn x y).exists_isPath
  exact ⟨P, hP, fun z _ => Finset.mem_univ z⟩

theorem degIn_erase_add_ite {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {v u : V} (hv : v ∈ U) (_hu : u ∈ U.erase v) (m : V → ℕ) :
    degIn G (U.erase v) u + (if G.Adj v u then m u + 1 else m u) = degIn G U u + m u := by
  have hfilt : (U.erase v).filter (G.Adj u) = (U.filter (G.Adj u)).erase v :=
    Finset.filter_erase _ _ _
  dsimp only [degIn]
  rw [hfilt]
  by_cases hvu : G.Adj v u
  · have hvmem : v ∈ U.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hv, hvu.symm⟩
    have hpos : 1 ≤ (U.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hvmem⟩
    rw [Finset.card_erase_of_mem hvmem]
    simp only [hvu, ↓reduceIte]
    omega
  · have hvnot : v ∉ U.filter (G.Adj u) := by
      rw [Finset.mem_filter]
      exact fun h => hvu h.2.symm
    rw [Finset.erase_eq_of_notMem hvnot]
    simp only [hvu, ↓reduceIte]

/-- The connected component of `u₀` inside `S : Finset V`, defined as the set of vertices in `S`
reachable from `u₀` by a simple path contained in `S`. -/
noncomputable def compOf {V : Type*} (G : SimpleGraph V) (S : Finset V) (u₀ : V) : Finset V :=
  @Finset.filter V (fun y => ∃ P : G.Walk u₀ y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ S)
    (Classical.decPred _) S

theorem mem_compOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ y : V} :
    y ∈ compOf G S u₀ ↔
      y ∈ S ∧ ∃ P : G.Walk u₀ y, P.IsPath ∧ ∀ z ∈ P.support, z ∈ S := by
  unfold compOf
  exact @Finset.mem_filter V _ (Classical.decPred _) S y

theorem compOf_subset {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ : V} :
    compOf G S u₀ ⊆ S := by
  intro y hy
  exact (mem_compOf.mp hy).1

theorem self_mem_compOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u₀ : V} (hu₀ : u₀ ∈ S) :
    u₀ ∈ compOf G S u₀ := by
  rw [mem_compOf]
  refine ⟨hu₀, Walk.nil, Walk.IsPath.nil, ?_⟩
  intro z hz
  simp only [Walk.support_nil, List.mem_singleton] at hz
  exact hz ▸ hu₀

theorem adj_mem_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u₀ x y : V} (hx : x ∈ compOf G S u₀) (hyS : y ∈ S) (hxy : G.Adj x y) :
    y ∈ compOf G S u₀ := by
  obtain ⟨_, P, _, hPS⟩ := mem_compOf.mp hx
  rw [mem_compOf]
  refine ⟨hyS, (P.concat hxy).bypass, (P.concat hxy).bypass_isPath, ?_⟩
  intro z hz
  have hz' := (P.concat hxy).support_bypass_subset_support hz
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz'
  rcases hz' with hz' | rfl
  · exact hPS z hz'
  · exact hyS

theorem not_adj_of_mem_compOf_of_mem_sdiff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u₀ : V} :
    ∀ x ∈ compOf G S u₀, ∀ y ∈ S \ compOf G S u₀, ¬ G.Adj x y := by
  intro x hx y hy hadj
  rw [Finset.mem_sdiff] at hy
  exact hy.2 (adj_mem_compOf hx hy.1 hadj)

private lemma walk_support_mem_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u₀ a b : V} (W : G.Walk a b)
    (ha : a ∈ compOf G S u₀) (hWS : ∀ z ∈ W.support, z ∈ S) :
    ∀ z ∈ W.support, z ∈ compOf G S u₀ := by
  induction W with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a a' b hadj W' ih =>
    have ha'S : a' ∈ S := hWS a' (by simp)
    have ha' : a' ∈ compOf G S u₀ := adj_mem_compOf ha ha'S hadj
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih ha' (fun w hw => hWS w (by simp [hw])) z hz

theorem isConnSet_compOf {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {u₀ : V}
    (hu₀ : u₀ ∈ S) : IsConnSet G (compOf G S u₀) := by
  refine ⟨⟨u₀, self_mem_compOf hu₀⟩, fun x hx y hy => ?_⟩
  obtain ⟨_, Px, _, hPxS⟩ := mem_compOf.mp hx
  obtain ⟨_, Py, _, hPyS⟩ := mem_compOf.mp hy
  let W : G.Walk x y := Px.reverse.append Py
  have hWS : ∀ z ∈ W.support, z ∈ S := by
    intro z hz
    simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hPxS z hz
    · exact hPyS z hz
  have hWC : ∀ z ∈ W.support, z ∈ compOf G S u₀ := walk_support_mem_compOf W hx hWS
  exact ⟨W.bypass, W.bypass_isPath, fun z hz => hWC z (W.support_bypass_subset_support hz)⟩

theorem degIn_eq_of_isolated_in_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U C : Finset V} {v : V} (hv : v ∈ U) (hC_sub : C ⊆ U.erase v)
    (hno_cross : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y) (m : V → ℕ) :
    ∀ u ∈ C, degIn G C u + (if G.Adj v u then m u + 1 else m u) = degIn G U u + m u := by
  intro u hu
  have huE : u ∈ U.erase v := hC_sub hu
  have hfilt : C.filter (G.Adj u) = (U.erase v).filter (G.Adj u) := by
    ext y
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hyC, hadj⟩ => ⟨hC_sub hyC, hadj⟩, fun ⟨hyE, hadj⟩ => ⟨?_, hadj⟩⟩
    by_contra hyC
    exact hno_cross u hu y (Finset.mem_sdiff.mpr ⟨hyE, hyC⟩) hadj
  have hdeg_eq : degIn G C u = degIn G (U.erase v) u := congrArg Finset.card hfilt
  rw [hdeg_eq]
  exact degIn_erase_add_ite G hv huE m

private lemma exists_adj_v_outside_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C : Finset V} {v a b : V}
    (hno_cross : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y)
    (W : G.Walk a b) (hWU : ∀ z ∈ W.support, z ∈ U)
    (ha : a ∈ (U.erase v) \ C) (hb : b ∈ C) :
    ∃ u₂ ∈ (U.erase v) \ C, G.Adj v u₂ := by
  induction W with
  | nil =>
    exact ((Finset.mem_sdiff.mp ha).2 hb).elim
  | @cons a a' b hadj W' ih =>
    by_cases ha'v : a' = v
    · subst ha'v
      exact ⟨a, ha, hadj.symm⟩
    · have ha'U : a' ∈ U := hWU a' (by simp)
      have ha'E : a' ∈ U.erase v := Finset.mem_erase.mpr ⟨ha'v, ha'U⟩
      have ha'notC : a' ∉ C := fun ha'C => hno_cross a' ha'C a ha hadj.symm
      have ha'S : a' ∈ (U.erase v) \ C := Finset.mem_sdiff.mpr ⟨ha'E, ha'notC⟩
      exact ih (fun z hz => hWU z (by simp [hz])) ha'S hb

/-- **Connected component dichotomy of `U.erase v`:**
Given a connected `U : Finset V`, `v ∈ U`, and a neighbor `u₀ ∈ U.erase v` of `v`, the component
`C` of `u₀` in `U.erase v` is either all of `U.erase v`, or there is a second neighbor `u₂` of `v`
in `(U.erase v) \ C` generating a disjoint connected component `C₂ ⊆ (U.erase v) \ C`, with both
`C` and `C₂` preserving `degIn + m' = degIn + m`. -/
theorem comp_erase_dichotomy {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v u₀ : V} (hconn : IsConnSet G U) (hv : v ∈ U)
    (hu₀ : u₀ ∈ U.erase v) (_hadj₀ : G.Adj v u₀) (m : V → ℕ) :
    let m' : V → ℕ := fun u => if G.Adj v u then m u + 1 else m u
    ∃ C : Finset V,
      C ⊆ U.erase v ∧
      u₀ ∈ C ∧
      IsConnSet G C ∧
      (∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y) ∧
      (∀ u ∈ C, degIn G C u + m' u = degIn G U u + m u) ∧
      (C = U.erase v ∨
        ∃ u₂ ∈ (U.erase v) \ C, G.Adj v u₂ ∧
          ∃ C₂ : Finset V,
            C₂ ⊆ (U.erase v) \ C ∧
            Disjoint C C₂ ∧
            u₂ ∈ C₂ ∧
            IsConnSet G C₂ ∧
            (∀ x ∈ C₂, ∀ y ∈ (U.erase v) \ C₂, ¬ G.Adj x y) ∧
            (∀ u ∈ C₂, degIn G C₂ u + m' u = degIn G U u + m u)) := by
  intro m'
  let C : Finset V := compOf G (U.erase v) u₀
  have hC_sub : C ⊆ U.erase v := compOf_subset
  have hu₀C : u₀ ∈ C := self_mem_compOf hu₀
  have hC_conn : IsConnSet G C := isConnSet_compOf hu₀
  have hC_iso : ∀ x ∈ C, ∀ y ∈ (U.erase v) \ C, ¬ G.Adj x y := not_adj_of_mem_compOf_of_mem_sdiff
  have hC_deg : ∀ u ∈ C, degIn G C u + m' u = degIn G U u + m u :=
    degIn_eq_of_isolated_in_erase G hv hC_sub hC_iso m
  refine ⟨C, hC_sub, hu₀C, hC_conn, hC_iso, hC_deg, ?_⟩
  by_cases hCE : C = U.erase v
  · exact Or.inl hCE
  · right
    have hsdiff_ne : ((U.erase v) \ C).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hsub => hCE (Finset.Subset.antisymm hC_sub hsub))
    obtain ⟨w₀, hw₀⟩ := hsdiff_ne
    have hw₀U : w₀ ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw₀).1
    have hu₀U : u₀ ∈ U := Finset.mem_of_mem_erase hu₀
    obtain ⟨P, _, hPU⟩ := hconn.2 w₀ hw₀U u₀ hu₀U
    obtain ⟨u₂, hu₂_sdiff, hadj₂⟩ := exists_adj_v_outside_of_walk hC_iso P hPU hw₀ hu₀C
    have hu₂E : u₂ ∈ U.erase v := (Finset.mem_sdiff.mp hu₂_sdiff).1
    have hu₂_notC : u₂ ∉ C := (Finset.mem_sdiff.mp hu₂_sdiff).2
    let C₂ : Finset V := compOf G (U.erase v) u₂
    have hC₂_subE : C₂ ⊆ U.erase v := compOf_subset
    have hu₂C₂ : u₂ ∈ C₂ := self_mem_compOf hu₂E
    have hC₂_conn : IsConnSet G C₂ := isConnSet_compOf hu₂E
    have hC₂_iso : ∀ x ∈ C₂, ∀ y ∈ (U.erase v) \ C₂, ¬ G.Adj x y :=
      not_adj_of_mem_compOf_of_mem_sdiff
    have hC₂_deg : ∀ u ∈ C₂, degIn G C₂ u + m' u = degIn G U u + m u :=
      degIn_eq_of_isolated_in_erase G hv hC₂_subE hC₂_iso m
    have hC₂_sub_sdiff : C₂ ⊆ (U.erase v) \ C := by
      intro z hzC₂
      rw [Finset.mem_sdiff]
      refine ⟨hC₂_subE hzC₂, fun hzC => ?_⟩
      obtain ⟨Q, _, hQC₂⟩ := hC₂_conn.2 z hzC₂ u₂ hu₂C₂
      have hQE : ∀ y ∈ Q.support, y ∈ U.erase v := fun y hy => hC₂_subE (hQC₂ y hy)
      exact hu₂_notC (walk_support_mem_compOf Q hzC hQE u₂ Q.end_mem_support)
    have hdisj : Disjoint C C₂ := by
      rw [Finset.disjoint_left]
      intro z hzC hzC₂
      exact (Finset.mem_sdiff.mp (hC₂_sub_sdiff hzC₂)).2 hzC
    exact ⟨u₂, hu₂_sdiff, hadj₂, C₂, hC₂_sub_sdiff, hdisj, hu₂C₂, hC₂_conn, hC₂_iso, hC₂_deg⟩

/-! ## 2. `ZMod 3` Deficit Configurations and Exact Lifts -/

/-- Hypothesis that `G` contains no simple cycle of pure `ZMod 3` edge-weight sum `0`. -/
def NoZeroEdgeCycle {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → (c.edges.map w).sum ≠ 0

/-- Type A configuration (`k = 3, D = 4`): a vertex in `U` with deficit `4 ≤ m x`. -/
def ConfigA {V : Type*} (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, 4 ≤ m x

/-- Type B configuration (`k = 3, D = 4`): two distinct vertices in `U` with `3 ≤ m x` and
`3 ≤ m y`. -/
def ConfigB {V : Type*} (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 3 ≤ m x ∧ 3 ≤ m y

/-- Type C(2) configuration (`k = 3, D = 4`): two distinct vertices in `U` with `2 ≤ m x`,
`2 ≤ m y`, and two simple `x--y` paths in `U` of distinct `ZMod 3` edge weights. -/
def ConfigC2 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 ≤ m x ∧ 2 ≤ m y ∧
    ∃ P₁ P₂ : G.Walk x y, P₁.IsPath ∧ P₂.IsPath ∧
      (∀ z ∈ P₁.support, z ∈ U) ∧ (∀ z ∈ P₂.support, z ∈ U) ∧
      edgePathWeight w P₁ ≠ edgePathWeight w P₂

/-- Type C(3) configuration (`k = 3, D = 4`): two distinct vertices in `U` with `1 ≤ m x`,
`1 ≤ m y`, and simple `x--y` paths in `U` realizing every residue `t : ZMod 3`. -/
def ConfigC3 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (U : Finset V) (m : V → ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 1 ≤ m x ∧ 1 ≤ m y ∧
    ∀ t : ZMod 3, ∃ P : G.Walk x y, P.IsPath ∧ (∀ z ∈ P.support, z ∈ U) ∧ edgePathWeight w P = t

/-- Unique rigid stalled C(2) state when `v` attaches to both `x, y ∈ C` without creating a zero
cycle or advancing to `ConfigC2 U m` / `ConfigC3 U m`. -/
def StalledC2 {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (m : V → ℕ) (v : V) (C : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ m x = 1 ∧ m y = 1 ∧
    ∃ c : ZMod 3, c ≠ 0 ∧ w s(v, x) = c ∧ w s(v, y) = c ∧
      ∃ P₀ P₂ : G.Walk x y, P₀.IsPath ∧ P₂.IsPath ∧
        (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂.support, z ∈ C) ∧
        edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂ = 2 * c

/-- Existence of two simple `a--b` paths in `S` with distinct `ZMod 3` edge weights. -/
def HasTwoPathWeights {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ZMod 3)
    (S : Finset V) (a b : V) : Prop :=
  ∃ P₁ P₂ : G.Walk a b, P₁.IsPath ∧ P₂.IsPath ∧
    (∀ z ∈ P₁.support, z ∈ S) ∧ (∀ z ∈ P₂.support, z ∈ S) ∧
    edgePathWeight w P₁ ≠ edgePathWeight w P₂

/-- Alias matching the `TwoPathsFromV` name for `HasTwoPathWeights`. -/
abbrev TwoPathsFromV {V : Type*} := @HasTwoPathWeights V

private lemma zmod3_triad_zero (wP wvx wvy : ZMod 3)
    (h1 : wP = wvx + wvy) (h2 : wvy = wvx + wP) (h3 : wvx = wP + wvy) :
    wP + wvx + wvy = 0 := by
  revert wP wvx wvy
  decide +kernel

private lemma zmod3_eq_of_three_distinct {u₁ u₂ u₃ : ZMod 3}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (t : ZMod 3) :
    t = u₁ ∨ t = u₂ ∨ t = u₃ := by
  revert u₁ u₂ u₃ t
  decide +kernel

private def c2StallBool (a₁ a₂ ex ey : ZMod 3) : Bool :=
  (a₁ == a₂) ||
  (a₁ + ex + ey == 0) ||
  (a₂ + ex + ey == 0) ||
  ((ex + ey != a₁) && (ex + ey != a₂)) ||
  ((ey != ex + a₁) && (ey != ex + a₂)) ||
  ((ex != a₁ + ey) && (ex != a₂ + ey)) ||
  ((ex != 0) && (ex == ey) &&
    (((a₁ == 0) && (a₂ == 2 * ex)) || ((a₂ == 0) && (a₁ == 2 * ex))))

private lemma c2StallBool_true : ∀ a₁ a₂ ex ey : ZMod 3, c2StallBool a₁ a₂ ex ey = true := by
  decide +kernel

private lemma zmod3_c2_stall_classification (a₁ a₂ ex ey : ZMod 3)
    (hne : a₁ ≠ a₂)
    (hc1 : a₁ + ex + ey ≠ 0) (hc2 : a₂ + ex + ey ≠ 0)
    (hxy_stall : ¬ (ex + ey ≠ a₁ ∧ ex + ey ≠ a₂))
    (hvy_stall : ¬ (ey ≠ ex + a₁ ∧ ey ≠ ex + a₂))
    (hxv_stall : ¬ (ex ≠ a₁ + ey ∧ ex ≠ a₂ + ey)) :
    ex ≠ 0 ∧ ex = ey ∧ ((a₁ = 0 ∧ a₂ = 2 * ex) ∨ (a₂ = 0 ∧ a₁ = 2 * ex)) := by
  have h := c2StallBool_true a₁ a₂ ex ey
  unfold c2StallBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | ⟨⟨h1, h2⟩, h3⟩
  · exact (hne h).elim
  · exact (hc1 h).elim
  · exact (hc2 h).elim
  · exact (hxy_stall h).elim
  · exact (hvy_stall h).elim
  · exact (hxv_stall h).elim
  · exact ⟨h1, h2, h3⟩

private lemma zmod3_two_mul_add_self (c : ZMod 3) : 2 * c + c = 0 ∧ c + 2 * c = 0 := by
  revert c
  decide +kernel

private lemma zmod3_cauchy_davenport (a₁ a₂ b₁ b₂ t : ZMod 3)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    t = a₁ + b₁ ∨ t = a₁ + b₂ ∨ t = a₂ + b₁ ∨ t = a₂ + b₂ := by
  revert a₁ a₂ b₁ b₂ t
  decide +kernel

/-- Lifting `ConfigA C m'` to `ConfigA U m ∨ ConfigB U m`. -/
theorem lift_configA {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U C : Finset V} {m : V → ℕ} {v : V}
    (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v) (hC_sub : C ⊆ U.erase v)
    (hA : ConfigA C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigA U m ∨ ConfigB U m := by
  rcases hA with ⟨x, hxC, hx4⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hmx_le : m x ≤ m v := hvmax x hxU
  by_cases hvx : G.Adj v x
  · simp only [hvx, ↓reduceIte] at hx4
    exact Or.inr ⟨v, hvU, x, hxU, hxv.symm, by omega, by omega⟩
  · simp only [hvx, ↓reduceIte] at hx4
    exact Or.inl ⟨x, hxU, hx4⟩

/-- Lifting `ConfigB C m'` to `ConfigB U m ∨ ConfigC2 G w U m` using connectivity of `C`. -/
theorem lift_configB {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v) (hC_conn : IsConnSet G C)
    (hB : ConfigB C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigB U m ∨ ConfigC2 G w U m := by
  rcases hB with ⟨x, hxC, y, hyC, hxy, hmx', hmy'⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmx2 : 2 ≤ m x := by omega
    have hmy2 : 2 ≤ m y := by omega
    have hmv2 : 2 ≤ m v := le_trans hmx2 (hvmax x hxU)
    obtain ⟨P, hP, hPC⟩ := hC_conn.2 x hxC y hyC
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    have hPU : ∀ z ∈ P.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hPC z hz))
    have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
    have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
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
    by_cases hne1 : edgePathWeight w P ≠ edgePathWeight w P₂
    · exact Or.inr ⟨x, hxU, y, hyU, hxy, hmx2, hmy2, P, P₂, hP, hP₂_path, hPU, hP₂_U, hne1⟩
    let Q₁ : G.Walk v y := Walk.cons hvy Walk.nil
    let Q₂ : G.Walk v y := Walk.cons hvx P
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
    by_cases hne2 : edgePathWeight w Q₁ ≠ edgePathWeight w Q₂
    · exact Or.inr ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy2, Q₁, Q₂,
        hvy.isPath_toWalk, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, hQ₁_U, hQ₂_U, hne2⟩
    let R₁ : G.Walk x v := Walk.cons hvx.symm Walk.nil
    let R₂ : G.Walk x v := P.concat hvy.symm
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
    by_cases hne3 : edgePathWeight w R₁ ≠ edgePathWeight w R₂
    · exact Or.inr ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, R₁, R₂,
        hvx.symm.isPath_toWalk, hP.concat hvP hvy.symm, hR₁_U, hR₂_U, hne3⟩
    rw [not_ne_iff] at hne1 hne2 hne3
    simp only [P₂, edgePathWeight_cons, edgePathWeight_nil, add_zero, hsx] at hne1
    simp only [Q₁, Q₂, edgePathWeight_cons, edgePathWeight_nil, add_zero] at hne2
    simp only [R₁, R₂, edgePathWeight_cons, edgePathWeight_nil, edgePathWeight_concat,
      add_zero, hsx, hsy] at hne3
    let cyc : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
    have hcyc : cyc.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
    have hsum : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hsy]
      exact zmod3_triad_zero _ _ _ hne1 hne2 hne3
    exact (hno v cyc hcyc hsum).elim
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, le_trans hmy' (hvmax y hyU), hmy'⟩
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, v, hvU, hxv, hmx', le_trans hmx' (hvmax x hxU)⟩
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy'⟩

/-- Lifting `ConfigC3 G w C m'` to `ConfigC3 G w U m` (closing through `v` when
`G.Adj v x ∧ G.Adj v y` contradicts `NoZeroEdgeCycle`). -/
theorem lift_configC3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hC3 : ConfigC3 G w C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigC3 G w U m := by
  rcases hC3 with ⟨x, hxC, y, hyC, hxy, hmx', hmy', hpaths⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · obtain ⟨P, hP, hPC, hwP⟩ := hpaths (-(w s(v, x) + w s(y, v)))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    let cyc : G.Walk v v := Walk.cons hvx (P.concat hvy.symm)
    have hcyc : cyc.IsCycle := cons_concat_isCycle hP hxy hvP hvx hvy.symm
    have hsum : (cyc.edges.map w).sum = 0 := by
      rw [sum_edges_cons_concat, hwP, add_assoc, neg_add_cancel]
    exact (hno v cyc hcyc hsum).elim
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨v, hvU, y, hyU, hyv_ne.symm, le_trans hmy' (hvmax y hyU), hmy', fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths (t - w s(v, x))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    refine ⟨Walk.cons hvx P, (Walk.cons_isPath_iff hvx P).mpr ⟨hP, hvP⟩, ?_, ?_⟩
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC_sub (hPC z hz))
    · rw [edgePathWeight_cons, hwP, add_sub_cancel]
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨x, hxU, v, hvU, hxv, hmx', le_trans hmx' (hvmax x hxU), fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths (t - w s(y, v))
    have hvP : v ∉ P.support := fun hm => (Finset.mem_erase.mp (hC_sub (hPC v hm))).1 rfl
    refine ⟨P.concat hvy.symm, hP.concat hvP hvy.symm, ?_, ?_⟩
    · intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Finset.mem_of_mem_erase (hC_sub (hPC z hz))
      · exact hvU
    · rw [edgePathWeight_concat, hwP, sub_add_cancel]
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    refine ⟨x, hxU, y, hyU, hxy, hmx', hmy', fun t => ?_⟩
    obtain ⟨P, hP, hPC, hwP⟩ := hpaths t
    exact ⟨P, hP, fun z hz => Finset.mem_of_mem_erase (hC_sub (hPC z hz)), hwP⟩

/-- Lifting `ConfigC2 G w C m'` to `ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ StalledC2 G w m v C`. -/
theorem lift_configC2 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ZMod 3} {U C : Finset V} {m : V → ℕ} {v : V}
    (hno : NoZeroEdgeCycle G w) (hvU : v ∈ U) (hvmax : ∀ u ∈ U, m u ≤ m v)
    (hC_sub : C ⊆ U.erase v)
    (hC2 : ConfigC2 G w C (fun u => if G.Adj v u then m u + 1 else m u)) :
    ConfigC2 G w U m ∨ ConfigC3 G w U m ∨ StalledC2 G w m v C := by
  rcases hC2 with ⟨x, hxC, y, hyC, hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, hneP⟩
  have hxE : x ∈ U.erase v := hC_sub hxC
  have hyE : y ∈ U.erase v := hC_sub hyC
  have hxU : x ∈ U := Finset.mem_of_mem_erase hxE
  have hyU : y ∈ U := Finset.mem_of_mem_erase hyE
  have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
  have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyE).1
  have hvP₁ : v ∉ P₁.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₁C v hm))).1 rfl
  have hvP₂ : v ∉ P₂.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₂C v hm))).1 rfl
  have hP₁U : ∀ z ∈ P₁.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hP₁C z hz))
  have hP₂U : ∀ z ∈ P₂.support, z ∈ U := fun z hz => Finset.mem_of_mem_erase (hC_sub (hP₂C z hz))
  by_cases hvx : G.Adj v x <;> by_cases hvy : G.Adj v y
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmx1 : 1 ≤ m x := by omega
    have hmy1 : 1 ≤ m y := by omega
    have hmv1 : 1 ≤ m v := le_trans hmx1 (hvmax x hxU)
    have hsx : s(x, v) = s(v, x) := Sym2.eq_swap
    have hsy : s(y, v) = s(v, y) := Sym2.eq_swap
    let ex : ZMod 3 := w s(v, x)
    let ey : ZMod 3 := w s(v, y)
    let a₁ : ZMod 3 := edgePathWeight w P₁
    let a₂ : ZMod 3 := edgePathWeight w P₂
    have hc1 : a₁ + ex + ey ≠ 0 := by
      intro hsum
      let cyc : G.Walk v v := Walk.cons hvx (P₁.concat hvy.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP₁ hxy hvP₁ hvx hvy.symm
      have heq : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hsy]
        exact hsum
      exact hno v cyc hcyc heq
    have hc2 : a₂ + ex + ey ≠ 0 := by
      intro hsum
      let cyc : G.Walk v v := Walk.cons hvx (P₂.concat hvy.symm)
      have hcyc : cyc.IsCycle := cons_concat_isCycle hP₂ hxy hvP₂ hvx hvy.symm
      have heq : (cyc.edges.map w).sum = 0 := by
        rw [sum_edges_cons_concat, hsy]
        exact hsum
      exact hno v cyc hcyc heq
    let P₃ : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hP₃ : P₃.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hvy.isPath_toWalk, ?_⟩
      simp [hxv, hxy]
    have hP₃U : ∀ z ∈ P₃.support, z ∈ U := by
      intro z hz
      simp only [P₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxU
      · exact hvU
      · exact hyU
    have hwP₃ : edgePathWeight w P₃ = ex + ey := by simp [P₃, hsx, ex, ey]
    by_cases hxy3 : ex + ey ≠ a₁ ∧ ex + ey ≠ a₂
    · refine Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx1, hmy1, fun t => ?_⟩)
      rcases zmod3_eq_of_three_distinct hneP hxy3.1.symm hxy3.2.symm t with rfl | rfl | rfl
      · exact ⟨P₁, hP₁, hP₁U, rfl⟩
      · exact ⟨P₂, hP₂, hP₂U, rfl⟩
      · exact ⟨P₃, hP₃, hP₃U, hwP₃⟩
    let Q₁ : G.Walk v y := Walk.cons hvx P₁
    let Q₂ : G.Walk v y := Walk.cons hvx P₂
    let Q₃ : G.Walk v y := Walk.cons hvy Walk.nil
    have hQ₁U : ∀ z ∈ Q₁.support, z ∈ U := by
      intro z hz
      simp only [Q₁, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₁U z hz
    have hQ₂U : ∀ z ∈ Q₂.support, z ∈ U := by
      intro z hz
      simp only [Q₂, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvU
      · exact hP₂U z hz
    have hQ₃U : ∀ z ∈ Q₃.support, z ∈ U := by
      intro z hz
      simp only [Q₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hvU
      · exact hyU
    by_cases hvy3 : ey ≠ ex + a₁ ∧ ey ≠ ex + a₂
    · refine Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv1, hmy1, fun t => ?_⟩)
      have hQ12 : ex + a₁ ≠ ex + a₂ := fun h => hneP (add_left_cancel h)
      rcases zmod3_eq_of_three_distinct hQ12 hvy3.1.symm hvy3.2.symm t with rfl | rfl | rfl
      · exact ⟨Q₁, (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩, hQ₁U, by simp [Q₁, ex, a₁]⟩
      · exact ⟨Q₂, (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩, hQ₂U, by simp [Q₂, ex, a₂]⟩
      · exact ⟨Q₃, hvy.isPath_toWalk, hQ₃U, by simp [Q₃, ey]⟩
    let R₁ : G.Walk x v := P₁.concat hvy.symm
    let R₂ : G.Walk x v := P₂.concat hvy.symm
    let R₃ : G.Walk x v := Walk.cons hvx.symm Walk.nil
    have hR₁U : ∀ z ∈ R₁.support, z ∈ U := by
      intro z hz
      simp only [R₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₁U z hz
      · exact hvU
    have hR₂U : ∀ z ∈ R₂.support, z ∈ U := by
      intro z hz
      simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₂U z hz
      · exact hvU
    have hR₃U : ∀ z ∈ R₃.support, z ∈ U := by
      intro z hz
      simp only [R₃, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hxU
      · exact hvU
    by_cases hxv3 : ex ≠ a₁ + ey ∧ ex ≠ a₂ + ey
    · refine Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx1, hmv1, fun t => ?_⟩)
      have hR12 : a₁ + ey ≠ a₂ + ey := fun h => hneP (add_right_cancel h)
      rcases zmod3_eq_of_three_distinct hR12 hxv3.1.symm hxv3.2.symm t with rfl | rfl | rfl
      · exact ⟨R₁, hP₁.concat hvP₁ hvy.symm, hR₁U, by simp [R₁, hsy, a₁, ey]⟩
      · exact ⟨R₂, hP₂.concat hvP₂ hvy.symm, hR₂U, by simp [R₂, hsy, a₂, ey]⟩
      · exact ⟨R₃, hvx.symm.isPath_toWalk, hR₃U, by simp [R₃, hsx, ex]⟩
    -- All three 3-path upgrades stalled: apply ZMod 3 classification
    obtain ⟨hex_ne, hex_ey, hpair⟩ :=
      zmod3_c2_stall_classification a₁ a₂ ex ey hneP hc1 hc2 hxy3 hvy3 hxv3
    have ⟨P₀, P₂', hP₀, hP₂', hP₀C, hP₂'C, hwP₀, hwP₂'⟩ :
        ∃ P₀ P₂' : G.Walk x y, P₀.IsPath ∧ P₂'.IsPath ∧
          (∀ z ∈ P₀.support, z ∈ C) ∧ (∀ z ∈ P₂'.support, z ∈ C) ∧
          edgePathWeight w P₀ = 0 ∧ edgePathWeight w P₂' = 2 * ex := by
      rcases hpair with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact ⟨P₁, P₂, hP₁, hP₂, hP₁C, hP₂C, h1, h2⟩
      · exact ⟨P₂, P₁, hP₂, hP₁, hP₂C, hP₁C, h2, h1⟩
    have hvP₂' : v ∉ P₂'.support := fun hm => (Finset.mem_erase.mp (hC_sub (hP₂'C v hm))).1 rfl
    have hP₂'U : ∀ z ∈ P₂'.support, z ∈ U := fun z hz =>
      Finset.mem_of_mem_erase (hC_sub (hP₂'C z hz))
    by_cases hmx2 : 2 ≤ m x
    · -- 2 ≤ m x ≤ m v: (x, v) already has weights ex ≠ 0 and 2 * ex + ex = 0
      have hmv2 : 2 ≤ m v := le_trans hmx2 (hvmax x hxU)
      let W₂ : G.Walk x v := P₂'.concat hvy.symm
      have hW₂U : ∀ z ∈ W₂.support, z ∈ U := by
        intro z hz
        simp only [W₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hP₂'U z hz
        · exact hvU
      have hneW : edgePathWeight w R₃ ≠ edgePathWeight w W₂ := by
        have hwR₃ : edgePathWeight w R₃ = ex := by simp [R₃, hsx, ex]
        have hwW₂ : edgePathWeight w W₂ = 0 := by
          rw [edgePathWeight_concat, hwP₂', hsy]
          change 2 * ex + ey = 0
          rw [← hex_ey]
          exact (zmod3_two_mul_add_self ex).1
        rw [hwR₃, hwW₂]
        exact hex_ne
      exact Or.inl ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, R₃, W₂,
        hvx.symm.isPath_toWalk, hP₂'.concat hvP₂' hvy.symm, hR₃U, hW₂U, hneW⟩
    by_cases hmy2 : 2 ≤ m y
    · -- 2 ≤ m y ≤ m v: (v, y) already has weights ex ≠ 0 and ex + 2 * ex = 0
      have hmv2 : 2 ≤ m v := le_trans hmy2 (hvmax y hyU)
      let Y₂ : G.Walk v y := Walk.cons hvx P₂'
      have hY₂U : ∀ z ∈ Y₂.support, z ∈ U := by
        intro z hz
        simp only [Y₂, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hvU
        · exact hP₂'U z hz
      have hneY : edgePathWeight w Q₃ ≠ edgePathWeight w Y₂ := by
        have hwQ₃ : edgePathWeight w Q₃ = ex := by
          simp only [Q₃, edgePathWeight_cons, edgePathWeight_nil, add_zero]
          exact hex_ey.symm
        have hwY₂ : edgePathWeight w Y₂ = 0 := by
          rw [edgePathWeight_cons, hwP₂']
          exact (zmod3_two_mul_add_self ex).2
        rw [hwQ₃, hwY₂]
        exact hex_ne
      exact Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy2, Q₃, Y₂,
        hvy.isPath_toWalk, (Walk.cons_isPath_iff hvx P₂').mpr ⟨hP₂', hvP₂'⟩, hQ₃U, hY₂U, hneY⟩
    -- Both m x = 1 and m y = 1: exact StalledC2 state
    have hmx_eq : m x = 1 := by omega
    have hmy_eq : m y = 1 := by omega
    exact Or.inr (Or.inr ⟨x, hxC, y, hyC, hxy, hvx, hvy, hmx_eq, hmy_eq,
      ex, hex_ne, rfl, hex_ey.symm, P₀, P₂', hP₀, hP₂', hP₀C, hP₂'C, hwP₀, hwP₂'⟩)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmv2 : 2 ≤ m v := le_trans hmy' (hvmax y hyU)
    let Q₁ : G.Walk v y := Walk.cons hvx P₁
    let Q₂ : G.Walk v y := Walk.cons hvx P₂
    refine Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy', Q₁, Q₂,
      (Walk.cons_isPath_iff hvx P₁).mpr ⟨hP₁, hvP₁⟩,
      (Walk.cons_isPath_iff hvx P₂).mpr ⟨hP₂, hvP₂⟩, ?_, ?_, ?_⟩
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
    · simp only [Q₁, Q₂, edgePathWeight_cons]
      exact fun h => hneP (add_left_cancel h)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    have hmv2 : 2 ≤ m v := le_trans hmx' (hvmax x hxU)
    let R₁ : G.Walk x v := P₁.concat hvy.symm
    let R₂ : G.Walk x v := P₂.concat hvy.symm
    refine Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2, R₁, R₂,
      hP₁.concat hvP₁ hvy.symm, hP₂.concat hvP₂ hvy.symm, ?_, ?_, ?_⟩
    · intro z hz
      simp only [R₁, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₁U z hz
      · exact hvU
    · intro z hz
      simp only [R₂, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hP₂U z hz
      · exact hvU
    · simp only [R₁, R₂, edgePathWeight_concat]
      exact fun h => hneP (add_right_cancel h)
  · simp only [hvx, hvy, ↓reduceIte] at hmx' hmy'
    exact Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P₁, P₂, hP₁, hP₂, hP₁U, hP₂U, hneP⟩

/-- Every `StalledC2 G w m v C` state (`v ∉ C`) yields a terminal `x ∈ C` with `1 ≤ m x` and
`HasTwoPathWeights G w (insert v C) v x` (weights `c ≠ 0` and `0`). -/
theorem stalledC2_hasTwoPathWeights {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {m : V → ℕ} {v : V} {C : Finset V}
    (hvC : v ∉ C) (hst : StalledC2 G w m v C) :
    ∃ x ∈ C, 1 ≤ m x ∧ HasTwoPathWeights G w (insert v C) v x := by
  rcases hst with ⟨x, hxC, _, _, _, hvx, hvy, hmx1, _, c, hc_ne, hwvx, hwvy,
    _, P₂, _, hP₂, _, hP₂C, _, hwP₂⟩
  refine ⟨x, hxC, by omega, ?_⟩
  let Q₁ : G.Walk v x := Walk.cons hvx Walk.nil
  let Q₂ : G.Walk v x := Walk.cons hvy P₂.reverse
  have hv_not_rev : v ∉ P₂.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact fun hm => hvC (hP₂C v hm)
  refine ⟨Q₁, Q₂, hvx.isPath_toWalk,
    (Walk.cons_isPath_iff hvy P₂.reverse).mpr ⟨hP₂.reverse, hv_not_rev⟩, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_self _ C
    · exact Finset.mem_insert_of_mem hxC
  · intro z hz
    simp only [Q₂, Walk.support_cons, Walk.support_reverse, List.mem_cons,
      List.mem_reverse] at hz
    rcases hz with rfl | hz
    · exact Finset.mem_insert_self _ C
    · exact Finset.mem_insert_of_mem (hP₂C z hz)
  · have hw1 : edgePathWeight w Q₁ = c := by
      simp [Q₁, hwvx]
    have hw2 : edgePathWeight w Q₂ = 0 := by
      simp only [Q₂, edgePathWeight_cons, edgePathWeight_reverse, hwvy, hwP₂]
      exact (zmod3_two_mul_add_self c).2
    rw [hw1, hw2]
    exact hc_ne

/-! ## 3. Cut-Vertex Bridge Lemmas Across Disjoint `C₁, C₂ ⊆ U.erase v` -/

private lemma glue_paths_across_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U C₁ C₂ : Finset V} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂) (hvU : v ∈ U)
    {P₁ : G.Walk v x₁} {P₂ : G.Walk v x₂}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hP₁_supp : ∀ z ∈ P₁.support, z ∈ insert v C₁)
    (hP₂_supp : ∀ z ∈ P₂.support, z ∈ insert v C₂) :
    (P₁.reverse.append P₂).IsPath ∧
      (∀ z ∈ (P₁.reverse.append P₂).support, z ∈ U) := by
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_append]
    refine ⟨hP₁.reverse, hP₂.tail, ?_⟩
    intro z hz₁ hz₂
    have hv_not_tail : v ∉ P₂.support.tail := by
      have hnd := hP₂.support_nodup
      rw [← Walk.cons_tail_support P₂, List.nodup_cons] at hnd
      exact hnd.1
    have hzv : z ≠ v := fun heq => hv_not_tail (heq ▸ hz₂)
    have hzP₁ : z ∈ P₁.support := by simpa [Walk.support_reverse] using hz₁
    have hzP₂ : z ∈ P₂.support := (Walk.mem_support_iff P₂).mpr (Or.inr hz₂)
    have hzC₁ : z ∈ C₁ := (Finset.mem_insert.mp (hP₁_supp z hzP₁)).resolve_left hzv
    have hzC₂ : z ∈ C₂ := (Finset.mem_insert.mp (hP₂_supp z hzP₂)).resolve_left hzv
    exact Finset.disjoint_left.mp hdisj hzC₁ hzC₂
  · intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · rcases Finset.mem_insert.mp (hP₁_supp z hz) with rfl | hzC₁
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC₁ hzC₁)
    · rcases Finset.mem_insert.mp (hP₂_supp z hz) with rfl | hzC₂
      · exact hvU
      · exact Finset.mem_of_mem_erase (hC₂ hzC₂)

/-- **Cut-vertex `ConfigC3` bridge (`ZMod 3` Cauchy-Davenport across `v`):**
If disjoint subsets `C₁, C₂ ⊆ U.erase v` contain terminals `x₁ ∈ C₁`, `x₂ ∈ C₂` with
`1 ≤ m x₁`, `1 ≤ m x₂` and two distinct-weight `v--x_i` paths in `insert v C_i` on each side,
then gluing across `v` realizes all three `ZMod 3` weights between `x₁` and `x₂` (`ConfigC3`). -/
theorem cut_bridge_configC3 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hvU : v ∈ U) (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hm₁ : 1 ≤ m x₁) (hm₂ : 1 ≤ m x₂)
    (h1 : HasTwoPathWeights G w (insert v C₁) v x₁)
    (h2 : HasTwoPathWeights G w (insert v C₂) v x₂) :
    ConfigC3 G w U m := by
  rcases h1 with ⟨P₁, P₂, hP₁, hP₂, hP₁S, hP₂S, ha⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hb⟩
  have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC₁ hx₁)
  have hx₂U : x₂ ∈ U := Finset.mem_of_mem_erase (hC₂ hx₂)
  have hx12 : x₁ ≠ x₂ := fun heq => Finset.disjoint_left.mp hdisj hx₁ (heq ▸ hx₂)
  refine ⟨x₁, hx₁U, x₂, hx₂U, hx12, hm₁, hm₂, fun t => ?_⟩
  rcases zmod3_cauchy_davenport _ _ _ _ t ha hb with ht | ht | ht | ht
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₁ hQ₁ hP₁S hQ₁S
    exact ⟨P₁.reverse.append Q₁, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₁ hQ₂ hP₁S hQ₂S
    exact ⟨P₁.reverse.append Q₂, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₂ hQ₁ hP₂S hQ₁S
    exact ⟨P₂.reverse.append Q₁, hp, hu, by simp [ht]⟩
  · obtain ⟨hp, hu⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP₂ hQ₂ hP₂S hQ₂S
    exact ⟨P₂.reverse.append Q₂, hp, hu, by simp [ht]⟩

/-- **Cut-vertex `ConfigC2` bridge:**
If disjoint subsets `C₁, C₂ ⊆ U.erase v` contain `x₁ ∈ C₁`, `x₂ ∈ C₂` with `2 ≤ m x₁`,
`2 ≤ m x₂`, one simple `v--x₁` path in `insert v C₁`, and `HasTwoPathWeights` from `v` to `x₂` in
`insert v C₂`, then gluing across `v` yields `ConfigC2 G w U m`. -/
theorem cut_bridge_configC2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ZMod 3} {U C₁ C₂ : Finset V} {m : V → ℕ} {v x₁ x₂ : V}
    (hC₁ : C₁ ⊆ U.erase v) (hC₂ : C₂ ⊆ U.erase v) (hdisj : Disjoint C₁ C₂)
    (hvU : v ∈ U) (hx₁ : x₁ ∈ C₁) (hx₂ : x₂ ∈ C₂)
    (hm₁ : 2 ≤ m x₁) (hm₂ : 2 ≤ m x₂)
    (h1 : ∃ P : G.Walk v x₁, P.IsPath ∧ ∀ z ∈ P.support, z ∈ insert v C₁)
    (h2 : HasTwoPathWeights G w (insert v C₂) v x₂) :
    ConfigC2 G w U m := by
  rcases h1 with ⟨P, hP, hPS⟩
  rcases h2 with ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁S, hQ₂S, hneQ⟩
  have hx₁U : x₁ ∈ U := Finset.mem_of_mem_erase (hC₁ hx₁)
  have hx₂U : x₂ ∈ U := Finset.mem_of_mem_erase (hC₂ hx₂)
  have hx12 : x₁ ≠ x₂ := fun heq => Finset.disjoint_left.mp hdisj hx₁ (heq ▸ hx₂)
  obtain ⟨hp1, hu1⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP hQ₁ hPS hQ₁S
  obtain ⟨hp2, hu2⟩ := glue_paths_across_cut hC₁ hC₂ hdisj hvU hP hQ₂ hPS hQ₂S
  refine ⟨x₁, hx₁U, x₂, hx₂U, hx12, hm₁, hm₂,
    P.reverse.append Q₁, P.reverse.append Q₂, hp1, hp2, hu1, hu2, ?_⟩
  simp only [edgePathWeight_append, edgePathWeight_reverse]
  exact fun heq => hneQ (add_left_cancel heq)

end S1Graphs.ConnectedDeficitK3
