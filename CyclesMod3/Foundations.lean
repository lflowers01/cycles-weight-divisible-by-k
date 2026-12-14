/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Copyright 2026 Lucas Daniel Flowers.

Portions adapted from `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean`, commit
`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`) and `lefttosolve2/open-math-agents`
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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.ZMod.Basic

/-!
# Foundational Definitions, Reductions, and Sharpness for Weighted Cycles Modulo `k`

Shared Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) foundations for `Arxiv/2407.01198`
(*Cycles of weight divisible by `k`*, Ajit A. Diwan):

1. `cycleWeight`: verbatim definition matching upstream `Arxiv.«2407.01198».cycleWeight`.
2. `cycleWeightGroup` and `dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero`: general
   `AddCommGroup` formulation and exact `ZMod k` equivalence.
3. `map_cycleWeight`, `isCycle_map_iff_of_injective`, and `exists_connected_fin_reduction`:
   walk/cycle transport along graph homomorphisms/embeddings and universe-polymorphic reduction
   from `{V : Type*} [Fintype V]` (without `[DecidableEq V]`) to a connected `SimpleGraph (Fin n)`.
4. `absorbedEdgeWeight` and `odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero`: vertex-weight
   absorption into pure `ZMod k` edge weights for all odd `k` (in particular `k = 3`).
5. `sharpnessGraph` (`K_{k-1} ∨ K_{1, m}` of order `k + m`) and `completeGraph (Fin (k + 1))`:
   kernel-checked counterexamples at minimum degree `k` for every `k ≥ 2` and arbitrarily large
   order.
6. *Provenance:* `cycleWeight` is copied verbatim from `google-deepmind/formal-conjectures`
   (`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`); `map_cycleWeightGroup` adapts `@minimumnz`'s
   `map_cycleWeight` (`lefttosolve2/open-math-agents`, `b2932978eb761a65453e8e626dc4d79e4d92a58e`),
   while `exists_connected_fin_reduction` re-implements the connected `Fin n` reduction via
   `SimpleGraph.ConnectedComponent` without `[DecidableEq V]`; odd-`k` edge absorption and
   `sharpnessGraph` are independently implemented following Diwan (`arXiv:2407.01198v1`).
-/

@[expose] public section

namespace S1Graphs

open SimpleGraph

/-! ## 1. Verbatim `cycleWeight` and Abelian-Group Generalization -/

/-- The weight of a closed walk `c` in a graph with vertex weights `wv` and edge weights `we`:
the sum of `wv` over `c.support.tail` plus the sum of `we` over `c.edges` (counting list
occurrences; under `c.IsCycle`, each cycle vertex and undirected cycle edge is counted once).
Copied verbatim from `FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean`
(`Arxiv.«2407.01198».cycleWeight`). -/
def cycleWeight {V : Type*} {G : SimpleGraph V} {v : V} (wv : V → ℤ) (we : Sym2 V → ℤ)
    (c : G.Walk v v) : ℤ :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

/-- General abelian-group version of `cycleWeight` over any `[AddCommGroup A]`. -/
def cycleWeightGroup {V : Type*} {A : Type*} [AddCommGroup A] {G : SimpleGraph V} {v : V}
    (wv : V → A) (we : Sym2 V → A) (c : G.Walk v v) : A :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

@[simp]
theorem cycleWeightGroup_int_eq_cycleWeight {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    cycleWeightGroup wv we c = cycleWeight wv we c :=
  rfl

theorem map_addMonoidHom_cycleWeightGroup {V A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {G : SimpleGraph V} {v : V} (φ : A →+ B) (wv : V → A) (we : Sym2 V → A)
    (c : G.Walk v v) :
    φ (cycleWeightGroup wv we c) = cycleWeightGroup (φ ∘ wv) (φ ∘ we) c := by
  simp [cycleWeightGroup, map_list_sum, List.map_map]

@[simp]
theorem cast_cycleWeight_eq_cycleWeightGroup {V : Type*} {G : SimpleGraph V} {v : V}
    (k : ℕ) (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (cycleWeight wv we c : ZMod k) =
      cycleWeightGroup (fun x => (wv x : ZMod k)) (fun e => (we e : ZMod k)) c := by
  simpa [Function.comp_def] using
    map_addMonoidHom_cycleWeightGroup (Int.castAddHom (ZMod k)) wv we c

/-- Exact equivalence between integer divisibility `(k : ℤ) ∣ cycleWeight wv we c` and vanishing of
`cycleWeightGroup` in `ZMod k`. -/
theorem dvd_cycleWeight_iff_cycleWeightGroup_zmod_eq_zero {V : Type*} {G : SimpleGraph V} {v : V}
    (k : ℕ) (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (k : ℤ) ∣ cycleWeight wv we c ↔
      cycleWeightGroup (fun x => (wv x : ZMod k)) (fun e => (we e : ZMod k)) c = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_cycleWeight_eq_cycleWeightGroup]

/-! ## 2. Walk/Cycle Embedding Transport and Connected `Fin n` Reduction -/

@[simp]
theorem map_cycleWeightGroup {V V' A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G →g G') {v : V}
    (wv : V' → A) (we : Sym2 V' → A) (c : G.Walk v v) :
    cycleWeightGroup wv we (c.map f) =
      cycleWeightGroup (wv ∘ f) (we ∘ Sym2.map f) c := by
  simp [cycleWeightGroup, Walk.support_map, ← List.map_tail, Walk.edges_map, List.map_map]

@[simp]
theorem map_cycleWeight {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G →g G') {v : V} (wv : V' → ℤ) (we : Sym2 V' → ℤ) (c : G.Walk v v) :
    cycleWeight wv we (c.map f) =
      cycleWeight (wv ∘ f) (we ∘ Sym2.map f) c :=
  map_cycleWeightGroup f wv we c

theorem isCycle_map_iff_of_injective {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {f : G →g G'} (hinj : Function.Injective f) {v : V} {c : G.Walk v v} :
    (c.map f).IsCycle ↔ c.IsCycle :=
  Walk.isCycle_map_iff_of_injective hinj

/-- Any finite simple graph `{V : Type*} [Fintype V]` with `1 ≤ G.minDegree` (without assuming
`[DecidableEq V]`) contains an induced connected component isomorphic to a connected
`G₂ : SimpleGraph (Fin n)` with `G.minDegree ≤ G₂.minDegree`. -/
theorem exists_connected_fin_reduction {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 1 ≤ G.minDegree) :
    ∃ (n : ℕ) (G₂ : SimpleGraph (Fin n)) (inst : DecidableRel G₂.Adj) (_ : G₂ ↪g G),
      G₂.Connected ∧ G.minDegree ≤ @SimpleGraph.minDegree (Fin n) G₂ _ inst := by
  have hne : Nonempty V := by
    by_contra! h
    have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
    omega
  obtain ⟨v₀⟩ := hne
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  let s : Set V := C.supp
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidableEq s := Classical.decEq s
  let H : SimpleGraph s := G.induce s
  have _ : Nonempty s := C.nonempty_supp.to_subtype
  have hdeg_s : ∀ u : s, H.degree u = G.degree u.1 := by
    intro u
    exact G.degree_induce_of_neighborSet_subset (fun _ hw => C.mem_supp_of_adj_mem_supp u.2 hw)
  have hmin_H : G.minDegree ≤ H.minDegree := by
    refine H.le_minDegree_of_forall_le_degree G.minDegree (fun u => ?_)
    rw [hdeg_s u]
    exact G.minDegree_le_degree u.1
  let n : ℕ := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let G₂ : SimpleGraph (Fin n) := H.comap e
  let iso : G₂ ≃g H := Iso.comap e H
  let emb : G₂ ↪g G := (Embedding.induce s).comp iso.toEmbedding
  refine ⟨n, G₂, inferInstance, emb, ?_, ?_⟩
  · exact iso.connected_iff.mpr C.connected_toSimpleGraph
  · rw [iso.minDegree_eq]
    exact hmin_H

/-- Direct reduction of cycle-weight divisibility from arbitrary universe-polymorphic finite graphs
`{V : Type*} [Fintype V]` (without `[DecidableEq V]`) to connected graphs on `Fin n`. -/
theorem exists_cycle_weight_dvd_of_connected_fin {k d : ℕ} (hd : 1 ≤ d)
    (hfin : ∀ (n : ℕ) (G₂ : SimpleGraph (Fin n)) [DecidableRel G₂.Adj],
      G₂.Connected → d ≤ G₂.minDegree →
      ∀ (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
        ∃ (v : Fin n) (c : G₂.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : d ≤ G.minDegree) (wv : V → ℤ) (we : Sym2 V → ℤ) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c := by
  obtain ⟨n, G₂, inst, f, hconn, hmin⟩ := exists_connected_fin_reduction G (le_trans hd hG)
  let _ := inst
  obtain ⟨v₀, c₀, hc₀, hdvd⟩ :=
    hfin n G₂ hconn (le_trans hG hmin) (wv ∘ f) (we ∘ Sym2.map f)
  refine ⟨f v₀, c₀.map f.toHom, (isCycle_map_iff_of_injective f.injective).mpr hc₀, ?_⟩
  simpa [map_cycleWeight] using hdvd

/-! ## 3. Odd-`k` Vertex-Weight Absorption into Pure Edge Weights -/

private lemma list_sum_map_add {α M : Type*} [AddCommMonoid M] (l : List α)
    (f g : α → M) : (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

private lemma list_sum_map_mul {α R : Type*} [Semiring R] (l : List α) (r : R) (f : α → R) :
    (l.map (fun x => r * f x)).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

/-- Along any closed walk, summing a vertex function over dart sources equals summing over
`support.tail`. -/
theorem sum_darts_fst_eq_sum_support_tail {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v : V} (f : V → A) (c : G.Walk v v) :
    (c.darts.map (fun d => f d.fst)).sum = (c.support.tail.map f).sum := by
  have h1 := congrArg (fun l : List V => (l.map f).sum) (Walk.map_fst_darts_append c)
  have h2 := congrArg (fun l : List V => (l.map f).sum) (Walk.cons_tail_support c)
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at h1 h2
  have h3 : (c.darts.map (f ∘ fun d => d.fst)).sum + f v = (c.support.tail.map f).sum + f v := by
    rw [h1, ← h2, add_comm]
  exact add_right_cancel h3

/-- Along any closed walk, summing `f u + f w` over edges `s(u, w) ∈ c.edges` equals twice the sum
of `f` over `c.support.tail`. -/
theorem sum_edges_endpoint_add_eq_two_nsmul {V A : Type*} [AddCommGroup A]
    {G : SimpleGraph V} {v : V} (f : V → A) (c : G.Walk v v) :
    (c.edges.map (Sym2.lift ⟨fun u w => f u + f w, fun u w => add_comm (f u) (f w)⟩)).sum =
      (c.support.tail.map f).sum + (c.support.tail.map f).sum := by
  rw [Walk.edges_eq_map_darts, List.map_map]
  have hfun :
      (Sym2.lift ⟨fun u w => f u + f w, fun u w => add_comm (f u) (f w)⟩ ∘ Dart.edge) =
        (fun d : G.Dart => f d.fst + f d.snd) := by
    funext d
    rfl
  rw [hfun, list_sum_map_add, sum_darts_fst_eq_sum_support_tail]
  congr 1
  rw [← Walk.map_snd_darts, List.map_map]
  rfl

/-- Twice the integer `cycleWeight` of any closed walk is a pure edge-weight sum. -/
theorem two_mul_cycleWeight {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    2 * cycleWeight wv we c =
      (c.edges.map (fun e => 2 * we e +
        Sym2.lift ⟨fun x y => wv x + wv y, fun x y => add_comm (wv x) (wv y)⟩ e)).sum := by
  rw [list_sum_map_add, list_sum_map_mul, sum_edges_endpoint_add_eq_two_nsmul]
  unfold cycleWeight
  omega

/-- Pure `ZMod k` edge weights absorbing vertex weights via `(k + 1) / 2 ≡ 2⁻¹ (mod k)` for odd `k`.
Uses `Sym2.lift` for orientation-independent undirected edge weights. -/
def absorbedEdgeWeight (k : ℕ) {V : Type*} (wv : V → ℤ) (we : Sym2 V → ℤ) : Sym2 V → ZMod k :=
  Sym2.lift ⟨fun u v =>
    (we s(u, v) : ZMod k) + ((k + 1) / 2 : ℕ) * ((wv u : ZMod k) + (wv v : ZMod k)),
    fun u v => by
      dsimp only
      rw [Sym2.eq_swap, add_comm (wv u : ZMod k)]⟩

/-- For odd `k`, the pure edge-weight sum of `absorbedEdgeWeight k wv we` along any closed walk
equals `(cycleWeight wv we c : ZMod k)`. -/
theorem sum_absorbedEdgeWeight_eq_cast_cycleWeight {k : ℕ} (hk : Odd k)
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) (c : G.Walk v v) :
    (c.edges.map (absorbedEdgeWeight k wv we)).sum = (cycleWeight wv we c : ZMod k) := by
  let ep : Sym2 V → ZMod k :=
    Sym2.lift ⟨fun u w => (wv u : ZMod k) + (wv w : ZMod k), fun u w => add_comm _ _⟩
  have hdecomp : absorbedEdgeWeight k wv we =
      fun e => (we e : ZMod k) + ((k + 1) / 2 : ℕ) * ep e := by
    funext e
    induction e using Sym2.ind with
    | _ u w => rfl
  rw [hdecomp, list_sum_map_add, list_sum_map_mul]
  have hep : (c.edges.map ep).sum =
      2 * (c.support.tail.map (fun u => (wv u : ZMod k))).sum := by
    rw [sum_edges_endpoint_add_eq_two_nsmul, two_mul]
  rw [hep, ← mul_assoc]
  have hnat : ((k + 1) / 2) * 2 = k + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have hinv : (((k + 1) / 2 : ℕ) : ZMod k) * 2 = 1 := by
    have hcast : ((((k + 1) / 2) * 2 : ℕ) : ZMod k) = ((k + 1 : ℕ) : ZMod k) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  rw [hinv, one_mul, cast_cycleWeight_eq_cycleWeightGroup, cycleWeightGroup, add_comm]

/-- **Odd-`k` vertex-weight absorption theorem:** for odd `k`, every simple cycle `c` has
`(k : ℤ) ∣ cycleWeight wv we c` if and only if `(c.edges.map (absorbedEdgeWeight k wv we)).sum = 0`
in `ZMod k`. -/
theorem odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero {k : ℕ} (hk : Odd k)
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) {c : G.Walk v v} (_hc : c.IsCycle) :
    (k : ℤ) ∣ cycleWeight wv we c ↔ (c.edges.map (absorbedEdgeWeight k wv we)).sum = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sum_absorbedEdgeWeight_eq_cast_cycleWeight hk]

/-- Specialization of vertex-weight absorption to `k = 3`. -/
theorem three_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero
    {V : Type*} {G : SimpleGraph V} {v : V}
    (wv : V → ℤ) (we : Sym2 V → ℤ) {c : G.Walk v v} (hc : c.IsCycle) :
    (3 : ℤ) ∣ cycleWeight wv we c ↔ (c.edges.map (absorbedEdgeWeight 3 wv we)).sum = 0 :=
  odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero ⟨1, rfl⟩ wv we hc

/-! ## 4. Sharpness at Minimum Degree `k`: `K_{k-1} ∨ K_{1, m}` and `completeGraph (Fin (k + 1))` -/

/-- The graph join `K_{k-1} ∨ K_{1, m}` on `Fin (k + m)`:
- vertices `0, ..., k - 2` form the `K_{k-1}` clique (universal to the rest of the graph),
- vertex `k - 1` is the center of the star `K_{1, m}` (also universal),
- vertices `k, ..., k + m - 1` are the `m` independent leaves of `K_{1, m}`, each of degree `k`.
When `m = 1`, `sharpnessGraph k 1 = completeGraph (Fin (k + 1))`. -/
def sharpnessGraph (k m : ℕ) : SimpleGraph (Fin (k + m)) where
  Adj u v := u ≠ v ∧ (u.val < k ∨ v.val < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem sharpnessGraph_adj {k m : ℕ} {u v : Fin (k + m)} :
    (sharpnessGraph k m).Adj u v ↔ u ≠ v ∧ (u.val < k ∨ v.val < k) :=
  Iff.rfl

instance instDecidableRelSharpnessGraph (k m : ℕ) : DecidableRel (sharpnessGraph k m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val < k ∨ v.val < k)))

/-- At `m = 1`, `K_{k-1} ∨ K_{1, 1}` is literally `completeGraph (Fin (k + 1))`. -/
theorem sharpnessGraph_one_eq_completeGraph (k : ℕ) :
    sharpnessGraph k 1 = completeGraph (Fin (k + 1)) := by
  ext u v
  simp only [sharpnessGraph_adj, top_adj]
  refine ⟨fun h => h.1, fun hne => ⟨hne, ?_⟩⟩
  have hu : u.val < k + 1 := u.isLt
  have hv : v.val < k + 1 := v.isLt
  have hval : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
  omega

theorem sharpnessGraph_connected {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (sharpnessGraph k m).Connected := by
  have hk0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have _ : 0 < m := hm
  let h₀ : Fin (k + m) := ⟨0, by omega⟩
  refine (sharpnessGraph k m).connected_iff_exists_forall_reachable.mpr ⟨h₀, fun w => ?_⟩
  by_cases hw : h₀ = w
  · subst hw
    exact Reachable.rfl
  · exact Adj.reachable ⟨hw, Or.inl hk0⟩

theorem sharpnessGraph_degree_of_lt {k m : ℕ} {v : Fin (k + m)} (hv : v.val < k) :
    (sharpnessGraph k m).degree v = k + m - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (sharpnessGraph k m).neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    exact ⟨fun h => h.1.symm, fun h => ⟨Ne.symm h, Or.inl hv⟩⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem sharpnessGraph_degree_of_ge {k m : ℕ} {v : Fin (k + m)} (hv : k ≤ v.val) :
    (sharpnessGraph k m).degree v = k := by
  rw [← card_neighborFinset_eq_degree]
  let emb : Fin k ↪ Fin (k + m) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  have hset : (sharpnessGraph k m).neighborFinset v = Finset.univ.map emb := by
    ext w
    rw [mem_neighborFinset, sharpnessGraph_adj, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, hlt | hlt⟩
      · omega
      · exact ⟨⟨w.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i.val < k := i.isLt
      refine ⟨fun hvw => ?_, Or.inr hi⟩
      have : v.val = i.val := congrArg Fin.val hvw
      omega
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem sharpnessGraph_minDegree {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (sharpnessGraph k m).minDegree = k := by
  have _ : 2 ≤ k := hk
  have hne : Nonempty (Fin (k + m)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · let leaf : Fin (k + m) := ⟨k, by omega⟩
    calc (sharpnessGraph k m).minDegree
        ≤ (sharpnessGraph k m).degree leaf := (sharpnessGraph k m).minDegree_le_degree leaf
      _ = k := sharpnessGraph_degree_of_ge (v := leaf) (le_refl k)
  · refine (sharpnessGraph k m).le_minDegree_of_forall_le_degree k (fun v => ?_)
    by_cases hv : v.val < k
    · rw [sharpnessGraph_degree_of_lt hv]
      omega
    · rw [sharpnessGraph_degree_of_ge (Nat.le_of_not_lt hv)]

/-- Vertex weights on `sharpnessGraph k m`: `1` on the `K_{k-1}` clique (`val < k - 1`) and `0`
on the star `K_{1, m}` (`val ≥ k - 1`). -/
def sharpnessVertexWeight (k m : ℕ) (v : Fin (k + m)) : ℤ :=
  if v.val < k - 1 then 1 else 0

/-- Edge weights on `sharpnessGraph k m`: identically `0`. -/
def sharpnessEdgeWeight (k m : ℕ) (_ : Sym2 (Fin (k + m))) : ℤ := 0

private lemma list_sum_ite_one_zero {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun x => if p x then (1 : ℤ) else 0)).sum =
      ((l.filter (fun x => decide (p x))).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : p a <;> simp [ha, ih, add_comm]

private lemma mem_tail_support_of_mem_support_of_ne_nil {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hne : c ≠ Walk.nil) {u : V} (hu : u ∈ c.support) :
    u ∈ c.support.tail := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons h p =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact p.end_mem_support
    · exact hu

/-- Every simple cycle in `sharpnessGraph k m` visits at least one vertex of `K_{k-1}`
(since the complement `K_{1, m}` is a star, hence acyclic). -/
theorem exists_mem_tail_lt_pred_of_isCycle_sharpnessGraph {k m : ℕ} (hk : 2 ≤ k)
    {v : Fin (k + m)} {c : (sharpnessGraph k m).Walk v v} (hc : c.IsCycle) :
    ∃ u ∈ c.support.tail, u.val < k - 1 := by
  have _ : 2 ≤ k := hk
  by_contra! hall
  have hsupp : ∀ u ∈ c.support, k - 1 ≤ u.val := fun u hu =>
    hall u (mem_tail_support_of_mem_support_of_ne_nil hc.ne_nil hu)
  have hlen : 3 ≤ c.length := hc.three_le_length
  let v0 := c.getVert 0
  let v1 := c.getVert 1
  let v2 := c.getVert 2
  let v3 := c.getVert 3
  have hv0 : k - 1 ≤ v0.val := hsupp v0 (c.getVert_mem_support 0)
  have hv1 : k - 1 ≤ v1.val := hsupp v1 (c.getVert_mem_support 1)
  have hv2 : k - 1 ≤ v2.val := hsupp v2 (c.getVert_mem_support 2)
  have hv3 : k - 1 ≤ v3.val := hsupp v3 (c.getVert_mem_support 3)
  have h01 : (sharpnessGraph k m).Adj v0 v1 := c.adj_getVert_succ (by omega)
  have h12 : (sharpnessGraph k m).Adj v1 v2 := c.adj_getVert_succ (by omega)
  have h23 : (sharpnessGraph k m).Adj v2 v3 := c.adj_getVert_succ (by omega)
  have hne01 : v0.val ≠ v1.val := fun h => h01.1 (Fin.ext h)
  have hne12 : v1.val ≠ v2.val := fun h => h12.1 (Fin.ext h)
  have hne23 : v2.val ≠ v3.val := fun h => h23.1 (Fin.ext h)
  have hor01 : v0.val < k ∨ v1.val < k := h01.2
  have hor12 : v1.val < k ∨ v2.val < k := h12.2
  have hor23 : v2.val < k ∨ v3.val < k := h23.2
  by_cases h1 : v1.val = k - 1
  · have hv3_eq : v3.val = k - 1 := by omega
    have heq13 : c.getVert 1 = c.getVert 3 := Fin.ext (h1.trans hv3_eq.symm)
    have hinj := hc.getVert_injOn
      (show 1 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      (show 3 ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
      heq13
    omega
  · have hv0_eq : v0.val = k - 1 := by omega
    have hv2_eq : v2.val = k - 1 := by omega
    have heq02 : c.getVert 0 = c.getVert 2 := Fin.ext (hv0_eq.trans hv2_eq.symm)
    have hinj := hc.getVert_injOn'
      (show 0 ∈ {i | i ≤ c.length - 1} by simp)
      (show 2 ∈ {i | i ≤ c.length - 1} by simp; omega)
      heq02
    omega

/-- Every simple cycle in `sharpnessGraph k m` has weight strictly between `0` and `k`, hence
not divisible by `k`. -/
theorem sharpnessGraph_no_cycle_weight_dvd {k m : ℕ} (hk : 2 ≤ k)
    {v : Fin (k + m)} {c : (sharpnessGraph k m).Walk v v} (hc : c.IsCycle) :
    ¬ ((k : ℤ) ∣ cycleWeight (sharpnessVertexWeight k m) (sharpnessEdgeWeight k m) c) := by
  let pred : Fin (k + m) → Bool := fun u => decide (u.val < k - 1)
  let filt : List (Fin (k + m)) := c.support.tail.filter pred
  have hw : cycleWeight (sharpnessVertexWeight k m) (sharpnessEdgeWeight k m) c =
      (filt.length : ℤ) := by
    unfold cycleWeight sharpnessVertexWeight sharpnessEdgeWeight
    have he0 : (c.edges.map (fun _ => (0 : ℤ))).sum = 0 := by simp
    rw [he0, add_zero, list_sum_ite_one_zero]
  obtain ⟨u, hu_mem, hu_lt⟩ := exists_mem_tail_lt_pred_of_isCycle_sharpnessGraph hk hc
  have hpos : 1 ≤ filt.length := by
    have hu_filt : u ∈ filt := List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_lt⟩
    exact List.length_pos_of_mem hu_filt
  have hle : filt.length ≤ k - 1 := by
    let vals : List ℕ := filt.map Fin.val
    have hnodup : vals.Nodup := (hc.support_nodup.filter pred).map Fin.val_injective
    have hsub : vals.toFinset ⊆ Finset.range (k - 1) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [List.mem_filter] at hw
      exact Finset.mem_range.mpr (of_decide_eq_true hw.2)
    calc filt.length
        = vals.length := (List.length_map _).symm
      _ = vals.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
      _ = k - 1 := Finset.card_range (k - 1)
  rw [hw]
  intro hdvd
  have hdvd_nat : k ∣ filt.length := Int.ofNat_dvd.mp hdvd
  have hk_le : k ≤ filt.length := Nat.le_of_dvd (by omega) hdvd_nat
  omega

/-- **Sharpness at minimum order `k + 1` (`completeGraph (Fin (k + 1))`):**
For every `k ≥ 2`, `completeGraph (Fin (k + 1))` is connected, has `minDegree = k`, and admits
integer vertex and edge weights such that no simple cycle has weight divisible by `k`. -/
theorem completeGraph_sharpness {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin (k + 1))).Connected ∧
    (completeGraph (Fin (k + 1))).minDegree = k ∧
    ∃ (wv : Fin (k + 1) → ℤ) (we : Sym2 (Fin (k + 1)) → ℤ),
      ∀ (v : Fin (k + 1)) (c : (completeGraph (Fin (k + 1))).Walk v v),
        c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) := by
  have hne : Nonempty (Fin (k + 1)) := ⟨⟨0, by omega⟩⟩
  let iso : completeGraph (Fin (k + 1)) ≃g sharpnessGraph k 1 :=
    ⟨Equiv.refl _, by simp [sharpnessGraph_one_eq_completeGraph]⟩
  refine ⟨connected_top, ?_, sharpnessVertexWeight k 1, sharpnessEdgeWeight k 1, ?_⟩
  · simp [minDegree_top]
  · intro v c hc
    have hc' : (c.map iso.toHom).IsCycle :=
      (isCycle_map_iff_of_injective iso.injective).mpr hc
    have hndvd := sharpnessGraph_no_cycle_weight_dvd hk hc'
    rw [map_cycleWeight] at hndvd
    exact hndvd

/-- **Sharpness for the infinite family `K_{k-1} ∨ K_{1, m}` of order `k + m` (`m ≥ 1`):**
For every `k ≥ 2` and `m ≥ 1`, `sharpnessGraph k m` on `Fin (k + m)` is connected, has
`minDegree = k`, and has integer weights with no simple cycle of weight divisible by `k`. -/
theorem sharpnessGraph_family_sharpness {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    Fintype.card (Fin (k + m)) = k + m ∧
    (sharpnessGraph k m).Connected ∧
    (sharpnessGraph k m).minDegree = k ∧
    ∃ (wv : Fin (k + m) → ℤ) (we : Sym2 (Fin (k + m)) → ℤ),
      ∀ (v : Fin (k + m)) (c : (sharpnessGraph k m).Walk v v),
        c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) :=
  ⟨Fintype.card_fin (k + m),
   sharpnessGraph_connected hk hm,
   sharpnessGraph_minDegree hk hm,
   sharpnessVertexWeight k m,
   sharpnessEdgeWeight k m,
   fun _ _ hc => sharpnessGraph_no_cycle_weight_dvd hk hc⟩

/-- **Arbitrarily large sharpness theorem at `minDegree = k`:**
For every `k ≥ 2` and every size threshold `N : ℕ`, there exist `n ≥ N`, a connected simple graph
`G : SimpleGraph (Fin n)` with `G.minDegree = k`, and integer weights `(wv, we)` such that no
simple cycle has weight divisible by `k`. -/
theorem exists_arbitrarily_large_sharpness {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (wv : Fin n → ℤ) (we : Sym2 (Fin n) → ℤ),
      G.Connected ∧
      @SimpleGraph.minDegree (Fin n) G _ inst = k ∧
      ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → ¬ ((k : ℤ) ∣ cycleWeight wv we c) := by
  let m : ℕ := max 1 N
  have hm : 1 ≤ m := le_max_left 1 N
  have hN : N ≤ k + m := by
    have : N ≤ m := le_max_right 1 N
    omega
  exact ⟨k + m, hN, sharpnessGraph k m, inferInstance,
    sharpnessVertexWeight k m, sharpnessEdgeWeight k m,
    sharpnessGraph_connected hk hm,
    sharpnessGraph_minDegree hk hm,
    fun _ _ hc => sharpnessGraph_no_cycle_weight_dvd hk hc⟩

end S1Graphs
