# `AlgoTheorems` — Machine-Checked Master Theorems, Akra–Bazzi Extensions, and Algorithmic Complexity in Lean 4

Standalone **Lean `v4.36.0` + Mathlib** formalization library discharging **all three** open `TODO` items in `Mathlib.Computability.AkraBazzi.AkraBazzi` alongside canonical divide-and-conquer recurrences, executable `TimeM`-compatible sorting and searching upper bounds, zero-smuggling `OracleProg → DecisionTree` `TimeM` lower-bound bridges, Tarjan's potential-method amortized data structures, and Bellman–Ford shortest-path dynamic programming.

* **Proof Purity (`101` Full-Mathlib Theorems + `9` Zero-Mathlib 6-Kernel Core Theorems):**
  * `0` `sorry`, `0` `native_decide`, `autoImplicit = false`, standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) verified at compile time by `AlgoTheorems.Audit` (`Lean.collectAxioms`) and replayed independently via `leanchecker`.
  * The self-contained constructive core (`pure_6kernel_core/AlgoPureCore.lean`, `0` external imports, `0` `Classical.choice`) is additionally verified across six independent Lean `v4.36.0` kernel implementations (`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified`).

---

## Module Overview

### 1. Drop-In `mathlib4` Akra–Bazzi Extensions (`AlgoTheorems/Mathlib/Computability/AkraBazzi/`)

Closes all three `TODO` items listed in `Mathlib/Computability/AkraBazzi/AkraBazzi.lean`:

1. **`Integral.lean` (`298` LOC — Continuous Integral-Form Akra–Bazzi):**
   * `AkraBazziRecurrence.isTheta_integral_asympBound`:
     $$T(n) \in \Theta\!\left(n^p \left(1 + \int_1^n \frac{g(x)}{x^{p+1}}\,dx\right)\right)$$
     derived directly from `GrowsPolynomially g` on unit intervals `[u, u + 1]` without monotonicity assumptions on `g`, plus `isTheta_integral_asympBound_of_continuousOn`.
2. **`MasterTheorem.lean` (`1,427` LOC — CLRS, Polylogarithmic & Critical Harmonic Master Theorem, Zero `MeasureTheory` Imports):**
   * Exponent closed forms & threshold comparisons (`p_const`, `p_unique`, `p_lt_iff`, `lt_p_iff`, `p_eq_iff`) and floor/ceiling subproblem perturbations (`dist_nat_div_isLittleO`, `dist_nat_add_div_isLittleO`, `dist_nat_floor_mul_isLittleO`).
   * **Case 1 & Log-Gap Case 1b:** `master_case1_of_summable`, `master_case1_rpow` ($t < p$), and `master_case1_log_gap` ($g(n) = O(n^p (\log n)^k)$ for $k < -1 \implies T(n) \in \Theta(n^p)$).
   * **Case 2 & Critical Harmonic Case 2b:** `master_case2_polylog` ($g(n) \in \Theta(n^p (\log n)^k)$ for all real $k > -1 \implies T(n) \in \Theta(n^p (\log n)^{k+1})$), `master_case2_balanced` ($k = 0$), and `master_case2_critical_inv_log` ($k = -1 \implies T(n) \in \Theta(n^p \log \log n)$).
   * **Case 3:** `drivingFn_isBigO_T`, `master_case3_rpow_log` ($t > p$, any $k \in \mathbb{R}$), and `master_case3_rpow`.
3. **`Leighton.lean` (`1,116` LOC — Tom Leighton's Sharp $O(n / (\log n)^{1+\varepsilon})$ Perturbation Relaxation):**
   * Relaxes `‖r_i(n) - b_i n‖ ∈ o(n / (log n)^2)` to `O(n / (log n)^(1 + ε_i))` (`ε_i > 0`) via fractional-power smoothing `smoothingFnPow δ x = (log x)^(-δ)` at `δ = (min_i ε_i) / 2` and a uniform 1D Mean-Value derivative bound valid across all `p : ℝ` (including `p = 0` without case splits).
   * Includes strictness witness `not_isLittleO_div_log_rpow_three_halves` (`ε = 1 / 2`) and transfers both `isTheta_integral_asympBound` and all Master Theorem regimes via `canonicalRecFn`.

### 2. `leanprover/cslib`-Aligned Algorithms, `TimeM` Lower Bounds, Amortized Analysis & Graph DP

4. **`AlgoTheorems/Cslib/TimeM.lean` (`407` LOC):**
   * Universe-polymorphic `TimeM` (`ret`, `time`, `tick`, `LawfulMonad` over `[AddMonoid T]`) and verified `TimeM ℕ` algorithm wrappers (`mergesortTimed_spec`, `binarySearchTimed_spec`, `dynArrayPushTimed_amortized_eq_three`, `bitCounterIncTimed_spec`, `twoStackDequeueTimed_spec`).
   * **Zero-Smuggling `OracleProg → DecisionTree` Reification:** `toDecisionTree_sound_and_height_le`, `search_timeM_lower_bound` ($\exists \omega,\ \lfloor \log_2 n \rfloor + 1 \le \text{time}(\omega)$), and `sorting_timeM_lower_bound` ($\exists \omega,\ \lceil \log_2(n!) \rceil \le \text{time}(\omega)$).
5. **`AlgoTheorems/CanonicalRecurrences.lean` (`581` LOC):**
   * Binary Search $\Theta(\log n)$, exact two-branch Floor+Ceiling Mergesort $\Theta(n \log n)$, Karatsuba $\Theta(n^{\log_2 3})$, Strassen $\Theta(n^{\log_2 7})$, BFPRT Median-of-Medians ($\Theta(n)$ heterogeneous Akra–Bazzi + non-asymptotic $\le \max(B, 20c)\,n$ CLRS §9.3 bound), `isTheta_nat_log_log`, `isTheta_nat_clog_log`, `wordRam_honest_width_bitCost_isTheta`, and `polylog_halving_depth_isTheta_log_sq` ($D(n) = D(n/2) + \Theta(\log n) \implies \Theta((\log n)^2)$).
6. **`AlgoTheorems/SortingAndComparisonBounds.lean` (`667` LOC):**
   * Executable counted Mergesort (`mergesortCounted`) and Binary Search (`binarySearchCounted`) paired with `DecisionTree` lower bounds (`search_decision_tree_lower_bound`, `comparison_sorting_decision_tree_lower_bound`).
7. **`AlgoTheorems/AmortizedAndGraphAlgorithms.lean` (`806` LOC):**
   * Tarjan's potential method (`potential_method_exact_telescope`, `potential_method_amortized_bound`), Dynamic Array table doubling (exact amortized cost `= 3`), Binary Counter (`totalFlips + popcount = 2m`), Banker's Two-Stack FIFO Queue (`≤ 2m`), and Bellman–Ford shortest-path optimality + `|V|`-th pass negative-cycle certificate (`bellmanFord_optimal_and_fixedPoint`, `bellmanFord_negative_cycle_certificate`).
8. **`pure_6kernel_core/AlgoPureCore.lean` (`510` LOC — Zero-Mathlib Constructive Core):**
   * `Init`-only (`0` external imports, `0` `Classical.choice`) formalization of `TimeM`, `OracleProg → DecisionTree` $2^B$ distinct-outcome lower bound (`timeM_distinct_outcomes_le_two_pow`), Tarjan potential telescoping, Binary Counter, and non-asymptotic BFPRT linear selection.

---

## Quickstart & Verification

Requires Lean `v4.36.0` (managed automatically by `elan` via `lean-toolchain`):

```bash
lake exe cache get
lake build
lake env leanchecker AlgoTheorems.Audit
```

To build and verify the zero-Mathlib (`Init`-only) constructive core standalone:

```bash
cd pure_6kernel_core
lake build
lake env lean Audit.lean
```

See [`UPSTREAM_PR_GUIDE.md`](UPSTREAM_PR_GUIDE.md) for the modular PR breakdown targeting `leanprover-community/mathlib4` and `leanprover/cslib`.

## License

Apache License 2.0 (matching `mathlib4` and `cslib`).
