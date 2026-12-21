# Upstream Submission Guide (`leanprover-community/mathlib4` & `leanprover/cslib`)

This repository (`AlgoTheorems v0.4.0`, Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) is structured so every module compiles locally with zero warnings (`autoImplicit = false`, `module` / `public import` headers, `≤ 100` character line lengths on all Mathlib drop-in files, `0` `sorry`, `0` `native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only) while decomposing cleanly into small, reviewable upstream PRs for **`leanprover-community/mathlib4`** and **`leanprover/cslib`**.

---

## 1. Upstream `leanprover-community/mathlib4` PR Architecture

### A. Continuous Integral-Form Akra–Bazzi (`AkraBazzi.lean` `TODO #3` — `277` LOC)
* **Source File:** `AlgoTheorems/Mathlib/Computability/AkraBazzi/Integral.lean`
* **Target Path in `mathlib4`:** `Mathlib/Computability/AkraBazzi/Integral.lean` (upstream PR [`leanprover-community/mathlib4#47594`](https://github.com/leanprover-community/mathlib4/pull/47594)).
* **Main Theorems:** `AkraBazziRecurrence.isTheta_integral_asympBound` and `AkraBazziRecurrence.isTheta_integral_asympBound_of_continuousOn`, derived directly from `GrowsPolynomially g` on unit intervals `[u, u + 1]` without monotonicity assumptions.

### B. Sub-`620`-LOC Seven-PR Decomposition (`upstream_staging/mathlib4_7pr_sub620/`)

To keep individual `mathlib4` pull requests compact (`≤ 594` LOC per library module, `≤ 100` columns per line, canonical `mathlib4` namespaces), the discrete Master Theorem (`1,427` LOC) and Carlson–Ramanujan Master Theorem (`2,671` LOC) suites are decomposed into two independent compiler-verified PR DAGs (audited via `python3 upstream_staging/mathlib4_7pr_sub620/verify_7pr_dag.py`):

#### Track A — Zero-`MeasureTheory` Master Theorem 3-PR DAG (Closes `AkraBazzi.lean` `TODO #2`)
1. **`PR_M1` (`Mathlib.Analysis.Asymptotics.LogPowerSum`, `583` LOC — Standalone Root):**
   * Elementary 1D Mean-Value telescoping asymptotics (`0` `MeasureTheory` imports, `0` `AkraBazzi` imports): `Asymptotics.summable_log_rpow_div_of_lt_neg_one` (`k < -1`), `Asymptotics.isTheta_sum_log_rpow_div` (`k > -1`), critical harmonic `Asymptotics.isTheta_sum_inv_mul_log` (`Θ(log (log n))` at `k = -1`), and `Asymptotics.isBigO_sum_rpow_mul_log_rpow` (`δ > 0`, arbitrary `k : ℝ`).
2. **`PR_M2` (`Mathlib.Computability.AkraBazzi.AkraBazziPerturbations`, `209` LOC — Standalone Root):**
   * Critical exponent characterizations (`p_lt_iff`, `lt_p_iff`, `p_eq_iff`, `p_const`, `p_unique`) and floor/ceiling subproblem perturbations (`isLittleO_of_isBigO_one`, `dist_nat_div_isLittleO`, `dist_nat_add_div_isLittleO`, `dist_nat_floor_mul_isLittleO`).
3. **`PR_M3` (`Mathlib.Computability.AkraBazzi.MasterTheorem`, `594` LOC — Depends on `PR_M1`, `PR_M2`):**
   * Complete `MeasureTheory`-free Master Theorem across Case 1 (`master_case1_of_summable`, `master_case1_rpow`), Log-Gap Case 1b (`master_case1_log_gap`, `k < -1`), Polylog & Balanced Case 2 (`master_case2_polylog` for `k > -1`, `master_case2_balanced`), Critical Harmonic Case 2b (`master_case2_critical_inv_log`, `k = -1`), and Case 3 (`drivingFn_isBigO_T`, `master_case3_rpow_log`, `master_case3_rpow`).

#### Track B — Carlson's Uniqueness Theorem & Hardy's Ramanujan Master Theorem 4-PR DAG
1. **`PR_R1` (`Mathlib.Analysis.Complex.SineAndPhragmenLindelof`, `569` LOC — Standalone Root):**
   * Complex sine modulus bounds (`Complex.norm_sin_sq_eq_sin_sq_add_sinh_sq`, `abs_sinh_im_le_norm_sin`, `abs_sin_re_le_norm_sin`, `norm_sin_le_exp_abs_im`, `norm_sin_pi_half_add_mul_I`, `sinLowerConst_le_norm_sin_pi`), `Complex.IsCarlsonGrowth`, `PhragmenLindelof.anisotropic_right_half_plane`, and `PhragmenLindelof.superpolynomialDecay_of_sin_quotient`.
2. **`PR_R2` (`Mathlib.Analysis.Complex.Carlson`, `496` LOC — Depends on `PR_R1`):**
   * Exponential-type-`π` sharpness falsifiers (`Complex.carlson_boundary_falsifier_sin_pi`, `ramanujan_symbol_nonunique_at_type_pi`) and `dslope`-quotient Carlson half-plane & entire uniqueness (`carlson_eq_zero_on_right_half_plane`, `carlson_eqOn_right_half_plane`, `carlson_entire_eq_of_nat_eq`, `ramanujan_symbol_unique_on_half_plane`, `ramanujan_symbol_unique_entire`).
3. **`PR_R3` (`Mathlib.Analysis.MellinTransform.RamanujanMaster`, `526` LOC — Depends on `PR_R1`):**
   * `mellin_mellinInv_eq`, `IsHardyRamanujanSymbol`, rectangular Cauchy–Goursat contour shifting `hardyMellinBarnes_contour_shift`, and Hardy's Mellin–Barnes strip Ramanujan Master Theorem `hasMellin_hardyRamanujan_strip`.
4. **`PR_R4` (`Mathlib.Analysis.MellinTransform.BorelRamanujan` `436` LOC + `MathlibTest.RamanujanMasterTest` `308` LOC — Depends on `PR_R2`, `PR_R3`):**
   * Compact-support Borel–Laplace series Ramanujan Master Theorem (`hasSum_borelRamanujan_series`, `isCarlsonGrowth_borelSymbol_of_compactSupport`, `hasMellin_borelRamanujan_master`) plus concrete exponential and Beta-ratio witnesses (`exp (-x)`, `exp (-a * x)`, `(1 + x)^(-a)`).

### C. Leighton's `O(n / (log n)^(1 + ε))` Akra–Bazzi Relaxation (`AkraBazzi.lean` `TODO #1` — `1,116` LOC)
* **Source File:** `AlgoTheorems/Mathlib/Computability/AkraBazzi/Leighton.lean`
* Relaxes `‖r_i(n) - b_i n‖ ∈ o(n / (log n)^2)` to `O(n / (log n)^(1 + ε_i))` (`ε_i > 0`) via fractional-power smoothing `smoothingFnPow δ x = (log x)^(-δ)` at `δ = (min_i ε_i) / 2`, includes strictness witness `not_isLittleO_div_log_rpow_three_halves` (`ε = 1/2`), and transfers all Master Theorem and Integral corollaries via `canonicalRecFn`.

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
