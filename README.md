# Lean 4 Proof of Diwan's Modulo-3 Weighted Cycle Conjecture at Minimum Degree 4

[![Palomar Mechanical Preflight](https://github.com/lflowers01/cycles-weight-divisible-by-k/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/cycles-weight-divisible-by-k/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** AI assistance (not co-authorship) from Google Antigravity (`gemini-4-carbon`, Google DeepMind, via T3 Code; read-only agent reviews by `gemini-4-neon` and OpenAI Codex CLI `gpt-6.2-sol`)  
**Paper (PDF):** [`paper/cycles-weight-divisible-by-3.pdf`](paper/cycles-weight-divisible-by-3.pdf) ([LaTeX source](paper/cycles-weight-divisible-by-3.tex))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean` and `CyclesMod3/*.lean`  

---

## At a Glance (Plain-English Summary)

- **Background & status:** Give each vertex and each edge of a finite simple undirected graph `G` an integer weight, and define the weight of a simple cycle as the sum of all vertex and edge weights along the cycle. Motivated by Noga Alon and Michael Krivelevich's directed zero-sum cycle problem ([`doi:10.1002/jgt.22716`](https://doi.org/10.1002/jgt.22716), 2021), Ajit A. Diwan ([`arXiv:2407.01198v1`](https://arxiv.org/abs/2407.01198v1), July 1, 2024, Theorem 2) proved that minimum degree `2k − 1` forces a simple cycle of weight divisible by `k` for every `k ≥ 2`, constructed connected graphs `K_{k−1} ∨ T` of minimum degree `k` with `0/1` vertex weights admitting no such cycle (Sections 1 and 4), and asked in Question 2 (p. 14; catalogued in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322/FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean) at commit `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`) whether minimum degree `k + 1` suffices for all `k ≥ 2`. (In contrast to the unweighted cycle-length problem `wv = 0, we = 1`, where Guantao Chen and Akira Saito, [`doi:10.1006/jctb.1994.1019`](https://doi.org/10.1006/jctb.1994.1019), 1994, proved that minimum degree `3` forces a cycle of length divisible by `3`, see also Luo, Ma, and Zhao, [`arXiv:2601.13552v1`](https://arxiv.org/abs/2601.13552v1), arbitrary integer labels fail at minimum degree `3`.) While Diwan's `2k − 1 = 3` settles `k = 2` (previously formalized in Lean 4 by `@minimumnz` in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/arxiv-2407.01198.R1.lean) at commit `b2932978eb761a65453e8e626dc4d79e4d92a58e`), no resolution for any modulus `k ≥ 3` below `2k − 1` was found across the public literature and Lean catalogues surveyed on December 13, 2026 (including Varun Sivashankar, [`arXiv:2608.14515v1`](https://arxiv.org/abs/2608.14515v1), August 2026, Section 1.3, p. 2, which summarizes Diwan's `2|Γ| − 1` theorem and `|Γ| + 1` conjecture; coverage across unindexed, private, or concurrent work is undetermined).
- **Contribution of this repository:** **Lucas Daniel Flowers** (with AI assistance from **Google Antigravity**, `gemini-4-carbon`, Google DeepMind) proves and formalizes in **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`): (1) **Resolution of `k = 3` at sharp minimum degree `4`** (`exists_cycle_weight_dvd_three`) for arbitrary integer vertex and edge weights, together with the **unified `2 ≤ k ≤ 3` theorem** (`exists_cycle_weight_dvd_le_three`) at minimum degree `k + 1`; (2) **Formalization of the sufficient minimum-degree bound `|A| + 1` for elementary abelian `2`-groups** (`exists_zero_edge_cycle_of_two_torsion`) under pure edge weights in any finite group `A` (`|A| ≥ 2`) satisfying `a + a = 0` (an elementary bound also obtainable by longest-path prefix-sum pigeonhole; at `|A| = 2` sharing degree bound `3` with Diwan's stronger vertex-plus-edge `k = 2` theorem, and at `|A| = 4` exceeded by classical `δ(G) ≥ 3` via `K_4`-subdivision binary cycle-space dimension, cf. Diwan [`arXiv:2004.08528v1`](https://arxiv.org/abs/2004.08528v1)); (3) **Sufficient minimum-degree bound `5` for even-vertex-weight `k = 4`** (`exists_cycle_weight_dvd_four_of_even_vertex_weights`) whenever every vertex weight is even; and (4) Lean 4 formalizations of Diwan's **`2k − 1` baseline** (`exists_cycle_weight_dvd_of_two_mul_sub_one`) and **unrestricted-weight `δ(G) = k` counterexample family** (`exists_arbitrarily_large_sharpness`, instantiated on `K_{k−1} ∨ K_{1,m}`). Diwan's Question 2 for `k ≥ 4` with unrestricted integer vertex weights remains open.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects the six `Arxiv2407_01198.*` declarations in [`Challenge.lean`](Challenge.lean) against `Solution.lean` for [`leanprover/comparator`](https://github.com/leanprover/comparator), using only Lean's three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). Unselected internal modules under `CyclesMod3/` also kernel-check order-`5` classification of `K₅`, the `9`-edge counterexamples on `K₅ − e` (both vertex-weighted and pure-edge) versus `10`-edge `K₅` at `k = 3`, and the cycle-avoidance clique-removal barrier `(K_{2k−4} ⊔ 2K₁) ∨ tK₁` at minimum degree `2k − 2` (accompanied in the manuscript by an informal mathematical proof that `(G, K)` also violates all four clauses A, B, C(`r`), and three-legged D(`r`) of Diwan's Lemma 3 when `δ(G)` is lowered to `2k − 2` with Diwan's configuration thresholds retained). Independently, [`verify/verify_cycles_div_k.py`](verify/verify_cycles_div_k.py) checks finite cycle, core-escaping, and algebraic stall invariants ([`verify/expected_output.json`](verify/expected_output.json)), and [`paper/cycles-weight-divisible-by-3.pdf`](paper/cycles-weight-divisible-by-3.pdf) presents the human-readable proofs, core figure, invariant table, and open problems.

---

## Mathematical Statement and Scope of Evidence

For a finite simple graph `G = (V, E)` with vertex weights `wv : V → ℤ` and undirected edge weights `we : Sym2 V → ℤ`, [`Challenge.lean`](Challenge.lean) defines the weight of a closed walk `c : G.Walk v v` (`cycleWeight`) by:

> `cycleWeight wv we c := (c.support.tail.map wv).sum + (c.edges.map we).sum`

**Question 2** of Ajit A. Diwan ([`arXiv:2407.01198v1`](https://arxiv.org/abs/2407.01198v1), Section 4, p. 14) asks whether for every integer `k ≥ 2` and every finite simple graph `G` satisfying `k + 1 ≤ G.minDegree`:

> `∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (k : ℤ) ∣ cycleWeight wv we c`

where:
- `G : SimpleGraph V` is a finite loopless undirected simple graph with minimum vertex degree `G.minDegree`;
- `cycleWeight wv we c` sums `wv` over `c.support.tail` and `we` over `c.edges` (counting list occurrences on general walks);
- `c.IsCycle` asserts that `c` is a simple closed cycle (`c.edges.Nodup` and `c.support.tail.Nodup`, of length at least `3`), as a consequence of which each cycle vertex and undirected cycle edge is counted once.

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. `Arxiv2407_01198.exists_cycle_weight_dvd_three` — Every finite simple graph `G` with `4 ≤ G.minDegree` and arbitrary `wv : V → ℤ`, `we : Sym2 V → ℤ` contains a simple cycle `c` with `(3 : ℤ) ∣ cycleWeight wv we c`.
2. `Arxiv2407_01198.exists_cycle_weight_dvd_le_three` — For every `k : ℕ` with `2 ≤ k ≤ 3`, every finite simple graph `G` with `k + 1 ≤ G.minDegree` and arbitrary `wv : V → ℤ`, `we : Sym2 V → ℤ` contains a simple cycle `c` with `(k : ℤ) ∣ cycleWeight wv we c` (`k = 2` is due to Diwan 2024, Theorem 2, and previously formalized by `@minimumnz`).
3. `Arxiv2407_01198.exists_zero_edge_cycle_of_two_torsion` — Sufficient bound `|A| + 1`: for every finite additive commutative group `A` of order `2 ≤ Fintype.card A` satisfying `∀ a : A, a + a = 0`, every finite simple graph `G` with `Fintype.card A + 1 ≤ G.minDegree` and pure edge weights `we : Sym2 V → A` contains a simple cycle `c` with `(c.edges.map we).sum = 0`.
4. `Arxiv2407_01198.exists_cycle_weight_dvd_four_of_even_vertex_weights` — Sufficient bound `5`: every finite simple graph `G` with `5 ≤ G.minDegree`, even vertex weights `∀ u, 2 ∣ wv u`, and arbitrary `we : Sym2 V → ℤ` contains a simple cycle `c` with `(4 : ℤ) ∣ cycleWeight wv we c`.
5. `Arxiv2407_01198.exists_cycle_weight_dvd_of_two_mul_sub_one` — Known baseline (Diwan 2024, Theorem 2): for every `k ≥ 2`, `2 * k - 1 ≤ G.minDegree` forces a simple cycle `c` with `(k : ℤ) ∣ cycleWeight wv we c`.
6. `Arxiv2407_01198.exists_arbitrarily_large_sharpness` — Known unrestricted-weight counterexample baseline (Diwan 2024, Sections 1 and 4, specialized to star trees `T = K_{1,m}`): for every `k ≥ 2` and `N : ℕ`, there exists a connected simple graph `G` on `n ≥ N` vertices (`Fin n`) with `G.minDegree = k` and integer weights `(wv, we)` (using `wv ∈ {0, 1}`) admitting no simple cycle `c` with `(k : ℤ) ∣ cycleWeight wv we c`.

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected:** `Foundations` and `WalkCycleAlgebra` (`CyclesMod3/Foundations.lean`, `CyclesMod3/WalkCycleAlgebra.lean`) — Abelian-group `cycleWeightGroup`, universe-polymorphic connected `Fin n` reduction (`exists_connected_fin_reduction`, without `[DecidableEq V]`), odd-`k` pure-edge absorption (`odd_dvd_cycleWeight_iff_sum_absorbedEdgeWeight_eq_zero`), the `K_{k−1} ∨ K_{1,m}` family (`sharpnessGraph`), the `k = 2` base case, and standalone `K₅` zero-sum cycle existence via a `20`-cycle hitting set (`completeGraph_fin5_exists_cycle_weight_dvd_three`, used for unselected order-`5` companions).
- **Lean, not selected:** `ConnectedDeficitK3`, `PendantTailK3`, `CoreClosureK3`, `StalledC2LargeK3`, and `CycleMod3MinDeg4` (`CyclesMod3/*.lean`) — Connected `Finset` component splitting (`comp_erase_dichotomy`), the `ℤ/3ℤ` 3-arc triad lemma (`three_arc_cycle_configC2`), `ℤ/3ℤ` Cauchy–Davenport cut-vertex bridges (`cut_bridge_configC3`, `cut_bridge_configC2`), arbitrary-length pendant-tail decomposition (`PendantDecomp`), kernel-checked finite witness tables (`CoreClosureK3`, `StalledC2LargeK3`), and 5-state connected deficit closure across the three escaping cores `C^ = K₄ − e`, `C~ = K₄`, and `D]w = K_{2,3} + e`.
- **Lean, not selected:** `EvenParityK4` and `Diwan2kMinus1` (`CyclesMod3/EvenParityK4.lean`, `CyclesMod3/Diwan2kMinus1.lean`) — `NoPureEdgeStall` deficit induction omitting Type `D` and polymorphic finite-abelian-group `2|A| − 1` theorem (`exists_zero_cycle_of_two_card_sub_one_le_minDegree`).
- **Lean, not selected:** `ExtremalAndBarriers` (`CyclesMod3/ExtremalAndBarriers.lean`) — Order-`5` classification (`eq_top_of_card_eq_succ_of_le_minDegree`), `9`-edge `K₅ − e` counterexamples (`k5MinusEdge_sharpness`, both vertex-weighted and pure-edge) versus `10`-edge `K₅`, and `diwanBarrierGraph_clique_removal_barrier` on `(K_{2k−4} ⊔ 2K₁) ∨ tK₁` (proving connectedness, `minDegree = 2k − 2`, `(2k − 4)`-clique `K`, and weight `2` on every `K`-avoiding cycle; the companion manuscript supplies an informal proof that Diwan's full Type A/B/C/D alternative fails on `(G, K)`).
- **Computational:** [`verify/verify_cycles_div_k.py`](verify/verify_cycles_div_k.py) ([`verify/expected_output.json`](verify/expected_output.json)) — Standalone Python stdlib replay (not part of the Lean proof) checking `0 / 59,049` zero-cycle-free `ℤ/3ℤ` edge weightings on `K₅`, `24 / 19,683` plus both explicit vertex-weighted and pure-edge witnesses on `K₅ − e`, `42 / 729` (`6` escaping, `4` allowed roots checked) on `K₄`, `72 / 243` (`2` escaping, `2` allowed roots checked) on `K₄ − e`, `126 / 2,187` (`2` escaping, `1` allowed root checked) on `3`-part-joined `D]w = K_{2,3} + e`, `270 / 2,187` (`270` satisfying `ConfigC2`, `0` escaping, `0` allowed roots) on hub-joined `K₂ ∨ K̄₃`, `160,500` cycle checks across `20` `(k, m)` pairs of `K_{k−1} ∨ K_{1,m}`, `0 / 16` pure-edge `(ℤ/4ℤ)²` stalls vs. `48 / 128` binary-vertex `{0,1}³ × (ℤ/4ℤ)²` and `384 / 1,024` full `(ℤ/4ℤ)⁵` algebraic rank-`3` stalls, and `3` finite `(G, K)` barrier instances (`k ∈ {3, 4, 5}, t = 2k − 2`) with their clique-avoiding cycle weights.

---

## Prior Work and Provenance

- **Noga Alon & Michael Krivelevich (2021) and Ajit A. Diwan (2024):** Alon and Krivelevich ([`doi:10.1002/jgt.22716`](https://doi.org/10.1002/jgt.22716), *J. Graph Theory* 98(4), 623–629; [`arXiv:2012.05112v3`](https://arxiv.org/abs/2012.05112v3)) initiated the modern zero-sum cycle problem in weighted complete digraphs to construct `q`-divisible subdivisions (followed in complete digraphs by Mészáros–Steiner 2021, [`doi:10.1016/j.ejc.2021.103399`](https://doi.org/10.1016/j.ejc.2021.103399); Berendsohn–Boyadzhiyska–Kozma 2022, [`doi:10.4230/LIPIcs.MFCS.2022.17`](https://doi.org/10.4230/LIPIcs.MFCS.2022.17); Akrami et al. 2022, [`arXiv:2205.07638`](https://arxiv.org/abs/2205.07638); Letzter–Morrison 2024, *J. Combin. Theory Ser. B* 168, 192–207, [`arXiv:2306.09033`](https://arxiv.org/abs/2306.09033); and Campbell–Gollin–Hendrey–Steiner 2025, [`doi:10.1016/j.jctb.2025.04.003`](https://doi.org/10.1016/j.jctb.2025.04.003)). Diwan ([`arXiv:2407.01198v1`](https://arxiv.org/abs/2407.01198v1), July 1, 2024) initiated the sparse undirected minimum-degree theory, proving `δ(G) ≥ 2|A| − 1` over any finite abelian group `A` (Theorem 2), noting even-vertex-weight absorption (Section 1, p. 2), constructing `K_{k−1} ∨ T` at `δ(G) = k` (Sections 1 and 4), and posing Question 2 (`δ(G) ≥ k + 1`). In August 2026, Varun Sivashankar ([`arXiv:2608.14515v1`](https://arxiv.org/abs/2608.14515v1), Section 1.3, p. 2) proved a `d ≥ e³(|Γ| − 1)` zero-sum cycle bound for regular digraphs and summarized Diwan's `2|Γ| − 1` undirected theorem, `|Γ| + 1` conjecture, and `δ(G) = |Γ|` counterexamples.
- **Upstream `google-deepmind/formal-conjectures` (`PR #10020`):** [`FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322/FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean) (added December 12, 2026 in commit `24a00e46d6c29e85bcae9db8e0b86bdc298aa118`, PR `#10020` by `Arav-Bhandari` and Paul Lezeau; pinned at `e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`, git blob `691f5dc33cd408d1e65406c4ab35ded7f2dc4be2`) states Diwan's Question 2 using `cycleWeight`. [`Challenge.lean`](Challenge.lean) copies `cycleWeight` character-for-character inside plain ASCII namespace `Arxiv2407_01198` (flattened from `Arxiv.«2407.01198»` for `leanexport` and `comparator` identifier compatibility; documented in [`formalization.yaml`](formalization.yaml)).
- **Prior Lean 4 `k = 2` proof in `lefttosolve2/open-math-agents`:** At repository commit `b2932978eb761a65453e8e626dc4d79e4d92a58e`, building on [`statements/arxiv-2407.01198.lean`](https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/statements/arxiv-2407.01198.lean) (`@max-otc`, PR `#68117`, commit `cd45e05e6943bc6f19cb9f9d7d3fa09a04b71c7f`, file blob `d8b96e510aa6f8a13e3dc1ecf7ec554b1d447a10`), `@minimumnz` formalized the connected `Fin n` reduction and proved the `|A| = 2` (`k = 2, δ(G) ≥ 3`) case via `K`-free `Finset.exists_max_image` vertex-deficit induction in [`reductions/arxiv-2407.01198.R1.lean`](https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/arxiv-2407.01198.R1.lean) (file blob `92c3293a61fb1d8421e2041250bb587ccbaf4d9d`), reducing `|A| ≥ 3` to leaf definitions `OMA.R_arxiv_2407_01198_R1.H1` (`δ(G) ≥ 2|A| − 1`) and `OMA.R_arxiv_2407_01198_R1.H2` (`|A| + 1 ≤ δ(G) ≤ 2|A| − 2`). Neither `proofs/arxiv-2407.01198.R1.H1.lean` nor `proofs/arxiv-2407.01198.R1.H2.lean` is present at commit `b2932978eb761a65453e8e626dc4d79e4d92a58e` (or at `main` commit `906d85cf60bba8a74f31010a4a3fcda51ea8f352`, tree `2edd6085a1f7eca0b3cb53536086f15af4fd8e98`); in a GitHub pull-request search of `lefttosolve2/open-math-agents` for `"2407.01198"` on December 13, 2026, open PR `#188331` ([commit `969ea88328094a1e3b1419625c671840507ee2ae`](https://github.com/lefttosolve2/open-math-agents/blob/969ea88328094a1e3b1419625c671840507ee2ae/proofs/arxiv-2407.01198.R1.H1.lean)) treats `|A| = 2` and open PRs `#288058` (commit `9df1d59bad65ea3b3e53e3f70554210a6ca12e0e`) and `#288562` (commit `1a08f9568c0eac80647bc6549aee35e6bf3b1fff`) target `H1` (`2|A| − 1`), with no PR found for `H2`.
- **Scope boundary:** This repository proves its theorems in standalone namespace `Arxiv2407_01198` (aligned with `google-deepmind/formal-conjectures`, not as an `OMA` leaf module): the primary mathematical result is the `k = 3, δ(G) ≥ 4` resolution, accompanied by the sufficient even-vertex-weight `k = 4, δ(G) ≥ 5` bound, the `2k − 2` `(G, K)` barrier analysis, and Lean 4 formalizations of pure-edge `2`-torsion `|A| + 1` and Diwan's `2k − 1` and `K_{k−1} ∨ K_{1,m}` (`δ(G) = k`) baselines. Beyond the documented search above, coverage across private, unindexed, or concurrent work is undetermined, and no priority assertion is made.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Frozen `cycleWeight` definition (copied verbatim from `formal-conjectures@e9d6584f`) and 6 target declarations (`Arxiv2407_01198`) |
| [`Solution.lean`](Solution.lean) | Top-level `sorry`-free, `native_decide`-free Lean 4 proofs of all six `Challenge.lean` theorems |
| `CyclesMod3/*.lean` | Internal modules (`Foundations`, `WalkCycleAlgebra`, `ConnectedDeficitK3`, `PendantTailK3`, `CoreClosureK3`, `StalledC2LargeK3`, `CycleMod3MinDeg4`, `EvenParityK4`, `Diwan2kMinus1`, `ExtremalAndBarriers`) |
| [`Audit.lean`](Audit.lean) | Axiom-footprint audit harness (`#print axioms`) for all six comparator targets and companion theorems |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration selecting the six `Arxiv2407_01198.*` targets |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`verify/verify_cycles_div_k.py`](verify/verify_cycles_div_k.py) | Standalone Python stdlib verification script and [`verify/expected_output.json`](verify/expected_output.json) |
| [`paper/cycles-weight-divisible-by-3.pdf`](paper/cycles-weight-divisible-by-3.pdf) | Compiled `amsart` mathematical paper |
| [`paper/cycles-weight-divisible-by-3.tex`](paper/cycles-weight-divisible-by-3.tex) | LaTeX source for `cycles-weight-divisible-by-3.pdf` |
| [`paper/cycles-weight-divisible-by-3.md`](paper/cycles-weight-divisible-by-3.md) | Unicode-math Markdown companion to the mathematical paper |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |
| [`LICENSE`](LICENSE) | Apache-2.0 license |

---

## Building and Verifying Locally

```bash
lake exe cache get                 # Mathlib v4.36.0 cache
lake build Challenge Solution Audit # expected: 0 warnings on Solution, CyclesMod3/*, and Audit (6 expected sorry warnings in Challenge)
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
python verify/verify_cycles_div_k.py
```

All six proved declarations in `Solution.lean` depend exclusively on Lean's three foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

**Lucas Daniel Flowers** (Purdue University, `lflowers01`) is the sole human author, research lead, and responsible maintainer of this formalization and companion paper, and directed and reviewed the development. **Google Antigravity** (`gemini-4-carbon`, Google DeepMind, running in T3 Code) provided AI assistance across candidate screening, structural proof construction, computational verification, Lean 4 formalization, manuscript drafting, and isolated read-only Phase P3/P5 checks under the author's direction; **Google Antigravity** (`gemini-4-neon`, Google DeepMind) performed an independent read-only Phase P2 Layer-4 prior-art audit and initial Phase P9 editorial review; and **OpenAI Codex CLI** (`gpt-6.2-sol`) performed read-only Phase P9 pre-submission editorial review (distinct from independent external human peer review, which has not yet occurred). Per Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list only the human author while `automation` and `review` document the automated systems' roles.

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
