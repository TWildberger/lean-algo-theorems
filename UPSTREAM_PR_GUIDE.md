# Upstream Submission Guide (`leanprover-community/mathlib4` & `leanprover/cslib`)

This repository (`AlgoTheorems`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) is structured so every module compiles locally with zero warnings (`autoImplicit = false`, `module` / `public import` headers, `≤ 100` character line lengths on all Mathlib drop-in files, `0` `sorry`, `0` `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only) while mapping 1-to-1 onto small, reviewable upstream PRs for **`mathlib4`** and **`leanprover/cslib`**.

---

## 1. Upstream `leanprover-community/mathlib4` PR Sequence (Closes All 3 Open `AkraBazzi.lean` `TODO`s)

`Mathlib/Computability/AkraBazzi/AkraBazzi.lean` (lines 45–53) lists three open `TODO` items:
1. Relax `‖r_i(n) - b_i n‖ ∈ o(n / (log n)^2)` to Tom Leighton's sharp condition `O(n / (log n)^(1 + ε))` (`ε > 0`).
2. Specialize Akra–Bazzi to the Master Theorem (`T(n) = a T(r(n)) + g(n)` and multi-branch generalizations).
3. Add the continuous integral formulation `T(n) ∈ Θ(n^p (1 + ∫_1^n g(x) / x^(p + 1) dx))`.

To keep PR diffs focused (`~200–700` lines per PR) and avoid pulling `MeasureTheory` into discrete recurrence imports, submit in three small PRs:

### PR 1 — Continuous Integral-Form Akra–Bazzi (`298` lines)
* **Source File:** `AlgoTheorems/Mathlib/Computability/AkraBazzi/Integral.lean`
* **Target Path in `mathlib4`:** `Mathlib/Computability/AkraBazzi/Integral.lean` (plus `public import Mathlib.Computability.AkraBazzi.Integral` in `Mathlib.lean` and removing bullet #3 from `AkraBazzi.lean`'s `TODO` block).
* **Drop-In Diff Required:** Zero import edits needed (`Integral.lean` imports only stock `Mathlib.*` modules and defines `AkraBazziRecurrence.isTheta_integral_asympBound` and `AkraBazziRecurrence.isTheta_integral_asympBound_of_continuousOn` directly in `namespace AkraBazziRecurrence`).

### PR 2 — The Master Theorem & Polylog / Harmonic Extensions (`1,427` lines, or split into 2 PRs: `Perturbations + Sums` then `MasterTheorem`)
* **Source File:** `AlgoTheorems/Mathlib/Computability/AkraBazzi/MasterTheorem.lean`
* **Target Path in `mathlib4`:** `Mathlib/Computability/AkraBazzi/MasterTheorem.lean` (removing bullet #2 from `AkraBazzi.lean`'s `TODO` block).
* **Key Design Property for Reviewers:** Zero `MeasureTheory` imports — uses elementary Mean-Value telescoping on `(log x)^(k + 1) / (k + 1)`, `log (log x)`, and `x^δ (log x)^k / δ` so discrete algorithm proofs stay lightweight, while covering:
  * Closed-form exponent `p_const` (`logb (b₀⁻¹) (card α * a₀)`), `p_unique`, and threshold characterizations `p_lt_iff`, `lt_p_iff`, `p_eq_iff`;
  * Floor/ceiling subproblem perturbations (`dist_nat_div_isLittleO`, `dist_nat_add_div_isLittleO`, `dist_nat_floor_mul_isLittleO`);
  * Cases 1 (`t < p`), 1b (`k < -1` log-power gap), 2 (`k > -1` polylog & `k = 0` balanced), 2b (`k = -1` harmonic `Θ(n^p log (log n))`), and 3 (`t > p`, any `k : ℝ`).
* **Drop-In Diff Required:** Zero import edits needed (`MasterTheorem.lean` imports only stock `Mathlib.*` modules).

### PR 3 — Leighton's `O(n / (log n)^(1 + ε))` Akra–Bazzi Relaxation (`1,116` lines)
* **Source File:** `AlgoTheorems/Mathlib/Computability/AkraBazzi/Leighton.lean`
* **Two Upstream Placement Options (depending on Mathlib maintainer preference):**
  1. **Additive (`Mathlib/Computability/AkraBazzi/Leighton.lean`):** Replace `AlgoTheorems.Mathlib.Computability.AkraBazzi.{MasterTheorem,Integral}` with `Mathlib.Computability.AkraBazzi.{MasterTheorem,Integral}`. Preserves backwards compatibility for all existing `AkraBazziRecurrence` callers while providing `LeightonAkraBazziRecurrence.isTheta_asympBound`, `AkraBazziRecurrence.toLeighton`, the strictness witness `not_isLittleO_div_log_rpow_three_halves` (`ε = 1/2`), and 1-line transfers of all Master Theorem and Integral Akra–Bazzi corollaries via `canonicalRecFn`.
  2. **In-Place Replacement in `SumTransform.lean` & `AkraBazzi.lean`:** Swap `AkraBazziRecurrence.dist_r_b` directly to `∀ i, ∃ ε > 0, (fun n => (r i n : ℝ) - b i * n) =O[atTop] fun n => n / (log n) ^ (1 + ε)` and replace `smoothingFn` (`1 / log x`) with `smoothingFnPow δ` (`(log x) ^ (-δ)` at `δ = uniformEps / 2`), eliminating the `p = 0` derivative case split in `AkraBazzi.lean`.

---

## 2. Upstream `leanprover/cslib` PR Sequence

The algorithm, amortized data-structure, graph DP, and decision-tree lower-bound modules are pure stock Lean 4 + Mathlib and interface cleanly with `Cslib.Algorithms.Lean.TimeM`:

1. **`AlgoTheorems/Cslib/TimeM.lean` + `AlgoTheorems/SortingAndComparisonBounds.lean` + `AlgoTheorems/CanonicalRecurrences.lean`:**
   * Verified `TimeM ℕ` top-down Mergesort (`mergesortTimed_spec` + `mergesortWorstCase_isTheta_n_log_n` + matching `comparison_sorting_decision_tree_lower_bound` `Nat.clog 2 n! ≤ t.height`).
   * Verified `TimeM ℕ` Binary Search (`binarySearchTimed_spec` `≤ Nat.log 2 n + 1` + matching exact `search_decision_tree_lower_bound` `Nat.log 2 n + 1 ≤ t.height`).
   * **Zero-Smuggling `OracleProg ↔ DecisionTree` Lower-Bound Bridge (`TimeM.lean`):** `OracleProg.toDecisionTree_sound_and_height_le`, `search_timeM_lower_bound`, and `sorting_timeM_lower_bound`, reifying ticked `TimeM` query programs directly into path-consistent decision trees so unticked pure-helper smuggling is ruled out by stock Lean types.
   * Discrete-to-real logarithm & machine-model bridges (`isTheta_nat_log_log`, `isTheta_nat_clog_log`, `wordRam_honest_width_bitCost_isTheta`, `polylog_halving_depth_isTheta_log_sq`), plus Karatsuba (`Θ(n^(logb 2 3))`), Strassen (`Θ(n^(logb 2 7))`), and BFPRT Median-of-Medians (`Θ(n)` equality + non-asymptotic `≤ max B (20 * c) * n` CLRS §9.3 subcritical inequality).
2. **`AlgoTheorems/AmortizedAndGraphAlgorithms.lean`:**
   * Tarjan's Potential-Method master theorems (`potential_method_exact_telescope`, `potential_method_amortized_bound`) instantiated on Dynamic Array table doubling (exact amortized cost `= 3`), Binary Counter increment (`totalFlips + popcount = 2m`), and Banker's Two-Stack FIFO Queue (`≤ 2m`).
   * Bellman–Ford dynamic programming (`bfIter_sound`, `bfIter_le_walk_of_length_le`, Pigeonhole cycle pruning `walk_compress_of_noNegativeCycles`, `|V| - 1` global optimality & fixed-point stabilization `bellmanFord_optimal_and_fixedPoint`, and `|V|`-th pass negative-cycle certificate `bellmanFord_negative_cycle_certificate`).
