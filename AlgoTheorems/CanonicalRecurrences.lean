/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import AlgoTheorems.MasterTheorem
public import AlgoTheorems.SortingAndComparisonBounds

/-!
# Canonical Divide-and-Conquer Algorithm Recurrences (Single-Branch, Floor+Ceiling & Heterogeneous)

This module instantiates `AlgoTheorems.MasterTheorem` and direct inductive recurrence inequalities
to establish the exact `Θ`- and `O`-complexities of classic divide-and-conquer algorithms over `ℕ`:

1. **Binary Search Recurrence (`binary_search_recurrence_isTheta_log`):**
   `T(n) = T(n / 2) + g(n)` with `g(n) ∈ Θ(1)` implies `T(n) ∈ Θ(log n)`.
2. **Exact Two-Branch Floor+Ceiling Mergesort Recurrence (`mergesort_floor_ceil_isTheta_n_log_n`):**
   `T(n) = T(⌊n / 2⌋) + T(⌈n / 2⌉) + g(n)` (`r₀(n) = n / 2`, `r₁(n) = (n + 1) / 2`) with
   `g(n) ∈ Θ(n)` implies `T(n) ∈ Θ(n log n)` — and proves directly that our instrumented
   `mergesortWorstCase` comparison count (shifted by `+1` for positive base cases) satisfies
   `(fun n => (mergesortWorstCase n : ℝ)) =Θ[atTop] (fun n => (n : ℝ) * Real.log n)`!
3. **Karatsuba Multiplication Recurrence (`karatsuba_recurrence_isTheta`):**
   `T(n) = 3 * T(n / 2) + g(n)` with `g(n) ∈ Θ(n)` implies `T(n) ∈ Θ(n ^ logb 2 3)`
   (verifying `1 < logb 2 3 < 2`).
4. **Strassen Matrix Multiplication Recurrence (`strassen_recurrence_isTheta`):**
   `T(n) = 7 * T(n / 2) + g(n)` with `g(n) ∈ Θ(n^2)` implies `T(n) ∈ Θ(n ^ logb 2 7)`
   (verifying `2 < logb 2 7 < 3`).
5. **Blum–Floyd–Pratt–Rivest–Tarjan (BFPRT) Deterministic Median-of-Medians Selection:**
   * **Heterogeneous Two-Branch Akra–Bazzi Equality Form (`bfprt_recurrence_isTheta_linear`):**
     `T(n) = T(n / 5) + T(⌊(7 / 10) n⌋₊) + g(n)` with `g(n) ∈ Θ(n)` has critical exponent
     `p < 1` (since `1/5 + 7/10 = 9/10 < 1` via `p_lt_iff`), hence `T(n) ∈ Θ(n)`.
   * **CLRS §9.3 Subcritical Inequality Form (`bfprt_selection_inequality_linear`):**
     For *any* `T : ℕ → ℝ` with `0 ≤ T n` satisfying `T(n) ≤ T(n / 5) + T((7 * n) / 10 + 6) + c * n`
     for all `n ≥ 140`, `T(n) ≤ max B (20 * c) * n` for all `n ≥ 1` (`T =O[atTop] (fun n => (n : ℝ))`).
-/

@[expose] public section

open Finset Real Filter Asymptotics
open scoped Topology

namespace AlgoTheorems

namespace CanonicalRecurrences

open MasterTheorem

/-! ### 1. Helper Constructors for Standard Floor / Floor+Ceiling Akra–Bazzi Instances -/

/-- Convenience constructor for a single-branch `k`-ary floor division recurrence
`T(n) = a₀ * T(n / k) + g(n)` (`k ≥ 2`, `a₀ > 0`, `n₀ ≥ 1`). -/
noncomputable def mkSingleDivRecurrence
    {T : ℕ → ℝ} {g : ℝ → ℝ} (a₀ : ℝ) (k n₀ : ℕ)
    (hn₀ : 1 ≤ n₀) (hk : 2 ≤ k) (ha₀ : 0 < a₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hrec : ∀ n, n₀ ≤ n → T n = a₀ * T (n / k) + g n)
    (hbase : ∀ n < n₀, 0 < T n) :
    AkraBazziRecurrence T g (fun _ : Unit => a₀) (fun _ : Unit => 1 / (k : ℝ))
      (fun _ : Unit => fun n => n / k) where
  n₀ := n₀
  n₀_gt_zero := by omega
  a_pos := fun _ => ha₀
  b_pos := fun _ => by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  b_lt_one := fun _ => by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (by omega : 1 < k)
  g_nonneg := hg_nonneg
  g_grows_poly := hg_poly
  h_rec := fun n hn => by simpa using hrec n hn
  T_gt_zero' := hbase
  r_lt_n := fun _ n hn => Nat.div_lt_self (by omega) (by omega)
  dist_r_b := fun _ => dist_nat_div_isLittleO k (by omega)

theorem p_mkSingleDivRecurrence
    {T : ℕ → ℝ} {g : ℝ → ℝ} {a₀ : ℝ} {k : ℕ}
    (R : AkraBazziRecurrence T g (fun _ : Unit => a₀) (fun _ : Unit => 1 / (k : ℝ))
      (fun _ : Unit => fun n => n / k)) :
    AkraBazziRecurrence.p (fun _ : Unit => a₀) (fun _ : Unit => 1 / (k : ℝ)) =
      Real.logb (k : ℝ) a₀ := by
  rw [p_unique R]
  simp

/-! ### 2. Binary Search: `T(n) = T(n / 2) + Θ(1) ⇒ T(n) ∈ Θ(log n)` -/

/-- **Binary Search Master Theorem Corollary:**
Any positive-base recurrence `T(n) = T(n / 2) + c` (`c > 0`, `n ≥ n₀ ≥ 1`) satisfies
`T(n) ∈ Θ(log n)`. -/
theorem binary_search_recurrence_isTheta_log
    {T : ℕ → ℝ} {c : ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hc : 0 < c)
    (hrec : ∀ n, n₀ ≤ n → T n = T (n / 2) + c)
    (hbase : ∀ n < n₀, 0 < T n) :
    T =Θ[atTop] fun n : ℕ => Real.log (n : ℝ) := by
  let R := mkSingleDivRecurrence (T := T) (g := fun _ : ℝ => c) 1 2 n₀ hn₀ (by omega)
    zero_lt_one (fun _ _ => le_of_lt hc) AkraBazziRecurrence.growsPolynomially_const
    (fun n hn => by simp [hrec n hn]) hbase
  have hp : AkraBazziRecurrence.p (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) = 0 := by
    rw [p_mkSingleDivRecurrence R]
    simp
  have hg_theta : (fun _ : ℕ => c) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) := by
    rw [hp]
    simp only [Real.rpow_zero]
    exact isTheta_const_const hc.ne' one_ne_zero
  have hmain := master_case2_balanced R hg_theta
  rw [hp] at hmain
  simpa using hmain

/-! ### 3. Exact Floor+Ceiling Two-Branch Mergesort & `mergesortWorstCase ∈ Θ(n log n)` -/

/-- **Exact Two-Branch Floor+Ceiling Mergesort Master Theorem:**
Any recurrence `T(n) = T(n / 2) + T((n + 1) / 2) + g(n)` (`n ≥ n₀ ≥ 2`) with positive base cases,
non-negative `GrowsPolynomially g`, and `g(n) ∈ Θ(n)` satisfies `T(n) ∈ Θ(n log n)`. -/
theorem mergesort_floor_ceil_isTheta_n_log_n
    {T : ℕ → ℝ} {g : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : 2 ≤ n₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hg_theta : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ))
    (hrec : ∀ n, n₀ ≤ n → T n = T (n / 2) + T ((n + 1) / 2) + g n)
    (hbase : ∀ n < n₀, 0 < T n) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) := by
  let r : Fin 2 → ℕ → ℕ := ![fun n => n / 2, fun n => (n + 1) / 2]
  let R : AkraBazziRecurrence T g (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (1 / 2 : ℝ)) r := {
    n₀ := n₀
    n₀_gt_zero := by omega
    a_pos := fun _ => zero_lt_one
    b_pos := fun _ => by norm_num
    b_lt_one := fun _ => by norm_num
    g_nonneg := hg_nonneg
    g_grows_poly := hg_poly
    h_rec := fun n hn => by
      rw [Fin.sum_univ_two]
      dsimp [r]
      simp [hrec n hn]
    T_gt_zero' := hbase
    r_lt_n := fun i n hn => by
      fin_cases i <;> dsimp [r] <;> omega
    dist_r_b := fun i => by
      fin_cases i
      · dsimp [r]
        simpa using dist_nat_div_isLittleO 2 (by omega)
      · dsimp [r]
        simpa using dist_nat_add_div_isLittleO 2 1 (by omega)
  }
  have hp : AkraBazziRecurrence.p (fun _ : Fin 2 => (1 : ℝ))
      (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 := by
    rw [p_eq_iff R]
    rw [Fin.sum_univ_two]
    norm_num
  have hg_p : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    rw [hp]
    simpa using hg_theta
  have hmain := master_case2_balanced R hg_p
  rw [hp] at hmain
  simpa using hmain

/-- **Exact Asymptotic Complexity of Instrumented `mergesortWorstCase`:**
Connects our executable top-down mergesort recurrence `mergesortWorstCase` from
`SortingAndComparisonBounds.lean` directly to `mergesort_floor_ceil_isTheta_n_log_n`:
`(fun n => (mergesortWorstCase n : ℝ)) =Θ[atTop] (fun n => (n : ℝ) * Real.log n)`!
(Hint: `W(n) + 1` satisfies `(W(n) + 1) = (W(n / 2) + 1) + (W((n + 1) / 2) + 1) + (n - 2)` for `n ≥ 2`!) -/
theorem mergesortWorstCase_isTheta_n_log_n :
    (fun n : ℕ => (mergesortWorstCase n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) := by
  -- Shift `T(n) := mergesortWorstCase n + 1` so `T(0) = T(1) = 1 > 0` and for `n ≥ 2`,
  -- `T(n) = T(n / 2) + T((n + 1) / 2) + (n - 2)`!
  let T : ℕ → ℝ := fun n => (mergesortWorstCase n : ℝ) + 1
  let g : ℝ → ℝ := fun x => max 0 (x - 2)
  have hg_nonneg : ∀ x ≥ 0, 0 ≤ g x := fun _ _ => le_max_left 0 _
  have hg_eq_id : g ~[atTop] fun x : ℝ => x := by
    -- `g x - x = -2 = o(x)` for `x ≥ 2`
    rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
    refine ⟨fun x => if x < 2 then 1 else (x - 2) / x, ?_, ?_⟩
    · -- `(x - 2) / x → 1` as `x → ∞`
      have hev : (fun x : ℝ => if x < 2 then 1 else (x - 2) / x) =ᶠ[atTop]
          fun x : ℝ => 1 - 2 * x⁻¹ := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        have hnot : ¬ (x < 2) := not_lt.mpr hx
        have hx_ne : x ≠ 0 := by linarith
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
        field_simp [hx_ne]
      rw [tendsto_congr' hev]
      have hlim : Tendsto (fun x : ℝ => (1 : ℝ) - 2 * x⁻¹) atTop (𝓝 ((1 : ℝ) - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul 2)
      simpa using hlim
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hnot : ¬ (x < 2) := not_lt.mpr hx
      have hx_ne : x ≠ 0 := by linarith
      dsimp [g]
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), max_eq_right (by linarith)]
      field_simp [hx_ne]
  have hg_poly : AkraBazziRecurrence.GrowsPolynomially g :=
    AkraBazziRecurrence.GrowsPolynomially.of_isEquivalent
      AkraBazziRecurrence.growsPolynomially_id hg_eq_id
  have hg_theta : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) :=
    (hg_eq_id.comp_tendsto tendsto_natCast_atTop_atTop).isTheta
  have hrec : ∀ n, 2 ≤ n → T n = T (n / 2) + T ((n + 1) / 2) + g n := by
    intro n hn
    dsimp [T, g]
    have hw := mergesortWorstCase_of_ge_two hn
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [max_eq_right (by linarith)]
    have hcast : (mergesortWorstCase n : ℝ) =
        (mergesortWorstCase (n / 2) : ℝ) + (mergesortWorstCase ((n + 1) / 2) : ℝ) +
          ((n : ℝ) - 1) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hw
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n))
      push_cast at hc
      rw [hsub] at hc
      exact hc
    linarith
  have hbase : ∀ n < 2, 0 < T n := by
    intro n _
    dsimp [T]
    positivity
  have hT_theta : T =Θ[atTop] fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) :=
    mergesort_floor_ceil_isTheta_n_log_n (by omega) hg_nonneg hg_poly hg_theta hrec hbase
  -- Subtract `1 = o(n log n)` from `T(n) = mergesortWorstCase n + 1`!
  have h1_o : (fun _ : ℕ => (-1 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) := by
    apply const_isLittleO_of_tendsto_atTop
    exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1_o_T : (fun _ : ℕ => (-1 : ℝ)) =o[atTop] T := h1_o.trans_isTheta hT_theta.symm
  have hW_eq : (fun n : ℕ => (mergesortWorstCase n : ℝ)) = fun n : ℕ => (-1 : ℝ) + T n := by
    ext n; dsimp [T]; ring
  rw [hW_eq]
  exact (h1_o_T.add_isTheta isTheta_rfl).trans hT_theta

/-! ### 4. Karatsuba (`Θ(n^{log₂ 3})`) & Strassen (`Θ(n^{log₂ 7})`) -/

/-- **Karatsuba Multiplication Master Theorem (`T(n) = 3 T(n / 2) + Θ(n)`):**
Proves `1 < logb 2 3 < 2` and `T(n) ∈ Θ(n ^ logb 2 3)`. -/
theorem karatsuba_recurrence_isTheta
    {T : ℕ → ℝ} {g : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hg_O : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ))
    (hrec : ∀ n, n₀ ≤ n → T n = 3 * T (n / 2) + g n)
    (hbase : ∀ n < n₀, 0 < T n) :
    1 < Real.logb 2 3 ∧ Real.logb 2 3 < 2 ∧
    (T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ Real.logb 2 3) := by
  have hlogb2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos one_lt_two).ne'
  have hgt1 : 1 < Real.logb 2 3 := by
    calc (1 : ℝ) = Real.logb 2 2 := hlogb2.symm
      _ < Real.logb 2 3 := Real.logb_lt_logb one_lt_two zero_lt_two (by norm_num)
  have hlt2 : Real.logb 2 3 < 2 := by
    have h4 : Real.logb 2 4 = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, hlogb2]; ring
    calc Real.logb 2 3
        < Real.logb 2 4 :=
          Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
      _ = 2 := h4
  let R := mkSingleDivRecurrence (T := T) (g := g) 3 2 n₀ hn₀ (by omega)
    (by norm_num) hg_nonneg hg_poly hrec hbase
  have hp : AkraBazziRecurrence.p (fun _ : Unit => (3 : ℝ))
      (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) = Real.logb 2 3 := by
    simpa using p_mkSingleDivRecurrence R
  have hg_rpow : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa using hg_O
  have hmain := master_case1_rpow R (t := 1) (by rw [hp]; exact hgt1) hg_rpow
  rw [hp] at hmain
  exact ⟨hgt1, hlt2, hmain⟩

/-- **Strassen Matrix Multiplication Master Theorem (`T(n) = 7 T(n / 2) + Θ(n^2)`):**
Proves `2 < logb 2 7 < 3` and `T(n) ∈ Θ(n ^ logb 2 7)`. -/
theorem strassen_recurrence_isTheta
    {T : ℕ → ℝ} {g : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hg_O : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 : ℝ))
    (hrec : ∀ n, n₀ ≤ n → T n = 7 * T (n / 2) + g n)
    (hbase : ∀ n < n₀, 0 < T n) :
    2 < Real.logb 2 7 ∧ Real.logb 2 7 < 3 ∧
    (T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ Real.logb 2 7) := by
  have hlogb2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos one_lt_two).ne'
  have hgt2 : 2 < Real.logb 2 7 := by
    have h4 : Real.logb 2 4 = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, hlogb2]; ring
    calc (2 : ℝ) = Real.logb 2 4 := h4.symm
      _ < Real.logb 2 7 :=
          Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 7)
  have hlt3 : Real.logb 2 7 < 3 := by
    have h8 : Real.logb 2 8 = 3 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.logb_pow, hlogb2]; ring
    calc Real.logb 2 7
        < Real.logb 2 8 :=
          Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 8)
      _ = 3 := h8
  let R := mkSingleDivRecurrence (T := T) (g := g) 7 2 n₀ hn₀ (by omega)
    (by norm_num) hg_nonneg hg_poly hrec hbase
  have hp : AkraBazziRecurrence.p (fun _ : Unit => (7 : ℝ))
      (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) = Real.logb 2 7 := by
    simpa using p_mkSingleDivRecurrence R
  have hmain := master_case1_rpow R (t := 2) (by rw [hp]; exact hgt2) hg_O
  rw [hp] at hmain
  exact ⟨hgt2, hlt3, hmain⟩

/-! ### 5. BFPRT Median-of-Medians Deterministic Linear-Time Selection (`1/5 + 7/10 < 1`) -/

/-- **BFPRT Heterogeneous Two-Branch Akra–Bazzi Theorem:**
Any recurrence `T(n) = T(n / 5) + T(⌊(7 / 10) * n⌋₊) + g(n)` (`n ≥ n₀ ≥ 1`) with `g(n) ∈ Θ(n)`
has Akra–Bazzi exponent `p < 1` (since `1/5 + 7/10 = 9/10 < 1`) and therefore satisfies
`T(n) ∈ Θ(n)` by Case 3 of our multi-branch Master Theorem! -/
theorem bfprt_recurrence_isTheta_linear
    {T : ℕ → ℝ} {g : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hg_theta : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ))
    (hrec : ∀ n, n₀ ≤ n → T n = T (n / 5) + T ⌊(7 / 10 : ℝ) * (n : ℝ)⌋₊ + g n)
    (hbase : ∀ n < n₀, 0 < T n) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) := by
  let a : Fin 2 → ℝ := fun _ => 1
  let b : Fin 2 → ℝ := ![(1 / 5 : ℝ), (7 / 10 : ℝ)]
  let r : Fin 2 → ℕ → ℕ := ![fun n => n / 5, fun n => ⌊(7 / 10 : ℝ) * (n : ℝ)⌋₊]
  let R : AkraBazziRecurrence T g a b r := {
    n₀ := n₀
    n₀_gt_zero := by omega
    a_pos := fun _ => zero_lt_one
    b_pos := fun i => by fin_cases i <;> dsimp [b] <;> norm_num
    b_lt_one := fun i => by fin_cases i <;> dsimp [b] <;> norm_num
    g_nonneg := hg_nonneg
    g_grows_poly := hg_poly
    h_rec := fun n hn => by
      rw [Fin.sum_univ_two]
      dsimp [a, r]
      linarith [hrec n hn]
    T_gt_zero' := hbase
    r_lt_n := fun i n hn => by
      fin_cases i
      · dsimp [r]; omega
      · dsimp [r]
        have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlt_real : (⌊(7 / 10 : ℝ) * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith)
        exact_mod_cast hlt_real
    dist_r_b := fun i => by
      fin_cases i
      · dsimp [r, b]
        simpa using dist_nat_div_isLittleO 5 (by omega)
      · dsimp [r, b]
        exact dist_nat_floor_mul_isLittleO (by norm_num)
  }
  have hp_lt_one : AkraBazziRecurrence.p a b < 1 := by
    rw [p_lt_iff R 1, Fin.sum_univ_two]
    dsimp [a, b]
    norm_num
  have hg1 : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa using hg_theta
  simpa using master_case3_rpow R hp_lt_one hg1

/-- **CLRS §9.3 BFPRT Selection Subcritical Recurrence Inequality (`O(n)` Direct Inductive Bound):**
Unlike equality recurrences, worst-case deterministic Quickselect (Median-of-Medians) satisfies the
*inequality* `T(n) ≤ T(n / 5) + T((7 * n) / 10 + 6) + c * n` for `n ≥ 140` (`0 ≤ T n`).
We prove non-asymptotically for every `n ≥ 1` that `T(n) ≤ max B (20 * c) * n` (where `B ≥ 0` bounds
`T(k)` on `k < 140`), and hence `T =O[atTop] (fun n => (n : ℝ))`. -/
theorem bfprt_selection_inequality_linear
    {T : ℕ → ℝ} {c B : ℝ}
    (hT_nonneg : ∀ n, 0 ≤ T n) (hB : 0 ≤ B)
    (hbase : ∀ n < 140, T n ≤ B)
    (hrec : ∀ n, 140 ≤ n → T n ≤ T (n / 5) + T ((7 * n) / 10 + 6) + c * (n : ℝ)) :
    (∀ n : ℕ, 1 ≤ n → T n ≤ max B (20 * c) * (n : ℝ)) ∧
    (T =O[atTop] fun n : ℕ => (n : ℝ)) := by
  let M : ℝ := max B (20 * c)
  have hM_nonneg : 0 ≤ M := le_trans hB (le_max_left _ _)
  have hM_ge_B : B ≤ M := le_max_left _ _
  have hM_ge_20c : 20 * c ≤ M := le_max_right _ _
  -- Also note `T 0 ≤ B`, and for `k ≥ 1` inductive hypothesis gives `T k ≤ M * k`;
  -- actually for `n ≥ 140`, BOTH `n / 5 ≥ 28 ≥ 1` and `(7 * n) / 10 + 6 ≥ 104 ≥ 1`!
  have hlin : ∀ n : ℕ, 1 ≤ n → T n ≤ M * (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases lt_or_ge n 140 with hlt | hge
      · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        calc T n ≤ B := hbase n hlt
          _ ≤ M := hM_ge_B
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge1 hM_nonneg
      · have h1_lt : n / 5 < n := by omega
        have h1_pos : 1 ≤ n / 5 := by omega
        have h2_lt : (7 * n) / 10 + 6 < n := by omega
        have h2_pos : 1 ≤ (7 * n) / 10 + 6 := by omega
        have ih1 := ih (n / 5) h1_lt h1_pos
        have ih2 := ih ((7 * n) / 10 + 6) h2_lt h2_pos
        have hdiv1 : ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) / 5 := by
          have : 5 * (n / 5) ≤ n := Nat.mul_div_le n 5
          have hcast : (5 : ℝ) * ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hdiv2 : (((7 * n) / 10 + 6 : ℕ) : ℝ) ≤ (7 * (n : ℝ)) / 10 + 6 := by
          have : 10 * ((7 * n) / 10) ≤ 7 * n := Nat.mul_div_le (7 * n) 10
          have hcast : (10 : ℝ) * (((7 * n) / 10 : ℕ) : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast this
          push_cast
          linarith
        have hn140 : (140 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        -- Key BFPRT margin: `(n / 5) + (7 n / 10 + 6) = (9 / 10) n + 6 ≤ (19 / 20) n` for `n ≥ 120`!
        have hsum_sub : ((n / 5 : ℕ) : ℝ) + (((7 * n) / 10 + 6 : ℕ) : ℝ) ≤ (19 / 20 : ℝ) * (n : ℝ) := by
          linarith
        calc T n ≤ T (n / 5) + T ((7 * n) / 10 + 6) + c * (n : ℝ) := hrec n hge
          _ ≤ M * ((n / 5 : ℕ) : ℝ) + M * (((7 * n) / 10 + 6 : ℕ) : ℝ) + c * (n : ℝ) := by linarith
          _ = M * (((n / 5 : ℕ) : ℝ) + (((7 * n) / 10 + 6 : ℕ) : ℝ)) + c * (n : ℝ) := by ring
          _ ≤ M * ((19 / 20 : ℝ) * (n : ℝ)) + c * (n : ℝ) := by
              linarith [mul_le_mul_of_nonneg_left hsum_sub hM_nonneg]
          _ = M * (n : ℝ) - ((M - 20 * c) / 20) * (n : ℝ) := by ring
          _ ≤ M * (n : ℝ) := by
              have : 0 ≤ ((M - 20 * c) / 20) * (n : ℝ) :=
                mul_nonneg (by linarith) (by positivity)
              linarith
  refine ⟨hlin, ?_⟩
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (hT_nonneg n),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact hlin n hn

/-! ### 6. Discrete `Nat.log` / `Nat.clog` Bridges, Word-RAM Bit-Cost & Polylog Circuit Depth -/

/-- **Discrete Floor-Logarithm Asymptotic Bridge (`Nat.log b n ∈ Θ(log n)`):**
For every integer base `b ≥ 2`, `(fun n : ℕ => (Nat.log b n : ℝ)) =Θ[atTop] Real.log`. -/
theorem isTheta_nat_log_log {b : ℕ} (hb : 2 ≤ b) :
    (fun n : ℕ => (Nat.log b n : ℝ)) =Θ[atTop] fun n : ℕ => Real.log (n : ℝ) := by
  have hb1 : 1 < b := by omega
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one hb_real
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_real
  constructor
  · refine IsBigO.of_bound (1 / Real.log (b : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_le : ((b ^ Nat.log b n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self b hn_ne
    have hlog_pow : (Nat.log b n : ℝ) * Real.log (b : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_le
      push_cast at h1
      rwa [Real.log_pow] at h1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos hlogn_pos]
    rw [one_div_mul_eq_div, le_div_iff₀ hlogb_pos]
    exact hlog_pow
  · refine IsBigO.of_bound (2 * Real.log (b : ℝ)) ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_ge1 : 1 ≤ Nat.log b n := by
      have : b ^ 1 ≤ n := by simpa using hn
      exact Nat.le_log_of_pow_le hb1 this
    have hlt_pow : (n : ℝ) < ((b ^ (Nat.log b n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self hb1 n
    have hlog_lt : Real.log (n : ℝ) ≤ ((Nat.log b n : ℝ) + 1) * Real.log (b : ℝ) := by
      have h1 := Real.log_le_log hn_pos (le_of_lt hlt_pow)
      push_cast at h1
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have h1_le : (1 : ℝ) ≤ (Nat.log b n : ℝ) := by exact_mod_cast hlog_ge1
    simp only [Real.norm_eq_abs, abs_of_pos hlogn_pos,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    nlinarith

/-- **Discrete Ceiling-Logarithm Asymptotic Bridge (`Nat.clog b n ∈ Θ(log n)`):**
For every integer base `b ≥ 2`, `(fun n : ℕ => (Nat.clog b n : ℝ)) =Θ[atTop] Real.log`. -/
theorem isTheta_nat_clog_log {b : ℕ} (hb : 2 ≤ b) :
    (fun n : ℕ => (Nat.clog b n : ℝ)) =Θ[atTop] fun n : ℕ => Real.log (n : ℝ) := by
  have hb1 : 1 < b := by omega
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (Nat.log b n : ℝ) ≤ (Nat.clog b n : ℝ) ∧
      (Nat.clog b n : ℝ) ≤ 2 * (Nat.log b n : ℝ) := by
    filter_upwards [eventually_ge_atTop b] with n hn
    have hn_ne : n ≠ 0 := by omega
    have hlog_ge1 : 1 ≤ Nat.log b n := by
      have : b ^ 1 ≤ n := by simpa using hn
      exact Nat.le_log_of_pow_le hb1 this
    have h_le_clog : Nat.log b n ≤ Nat.clog b n := by
      have h1 : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn_ne
      have h2 : n ≤ b ^ Nat.clog b n := Nat.le_pow_clog hb1 n
      exact (Nat.pow_le_pow_iff_right hb1).mp (le_trans h1 h2)
    have h_clog_le : Nat.clog b n ≤ Nat.log b n + 1 :=
      (Nat.clog_le_iff_le_pow hb1).mpr (le_of_lt (Nat.lt_pow_succ_log_self hb1 n))
    exact ⟨by exact_mod_cast h_le_clog,
      by exact_mod_cast (by omega : Nat.clog b n ≤ 2 * Nat.log b n)⟩
  have h_eq_log : (fun n : ℕ => (Nat.clog b n : ℝ)) =Θ[atTop]
      fun n : ℕ => (Nat.log b n : ℝ) := by
    constructor
    · refine IsBigO.of_bound 2 ?_
      filter_upwards [hbounds] with n hn
      simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact hn.2
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [hbounds] with n hn
      simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact hn.1
  exact h_eq_log.trans (isTheta_nat_log_log hb)

/-- **Honest Word-RAM Bit-Cost Accounting (`T(n) * W(n) ∈ Θ(f(n) * log n)`):**
Connects `Cslib`/`AlgoTheorems` unit-cost step bounds `T =Θ[atTop] f` to bit-level Word-RAM cost
under honest logarithmic word width `W(n) = w * (Nat.log 2 n + 1)` (`w ≥ 1`, contrasting against
unbounded existential word-width `∃ W` SWAR models). -/
theorem wordRam_honest_width_bitCost_isTheta
    {T f : ℕ → ℝ} {w : ℕ} (hw : 1 ≤ w)
    (hT : T =Θ[atTop] f) :
    (fun n : ℕ => T n * ((w * (Nat.log 2 n + 1) : ℕ) : ℝ)) =Θ[atTop]
      fun n : ℕ => f n * Real.log (n : ℝ) := by
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : (fun n : ℕ => (Nat.log 2 n : ℝ)) =Θ[atTop] fun n : ℕ => Real.log (n : ℝ) :=
    isTheta_nat_log_log (by omega)
  have h1_o : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => (Nat.log 2 n : ℝ) :=
    (const_isLittleO_of_tendsto_atTop 1
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).trans_isTheta hlog.symm
  have hplus1 : (fun n : ℕ => (Nat.log 2 n : ℝ) + 1) =Θ[atTop]
      fun n : ℕ => Real.log (n : ℝ) := by
    have heq : (fun n : ℕ => (Nat.log 2 n : ℝ) + 1) =
        fun n : ℕ => (1 : ℝ) + (Nat.log 2 n : ℝ) := by ext n; ring
    rw [heq]
    exact (h1_o.add_isTheta isTheta_rfl).trans hlog
  have hW : (fun n : ℕ => ((w * (Nat.log 2 n + 1) : ℕ) : ℝ)) =Θ[atTop]
      fun n : ℕ => Real.log (n : ℝ) := by
    have hcast : (fun n : ℕ => ((w * (Nat.log 2 n + 1) : ℕ) : ℝ)) =
        fun n : ℕ => (w : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
      ext n; push_cast; ring
    rw [hcast]
    exact ((isTheta_const_const hw_ne one_ne_zero).mul hplus1).trans (by simpa using isTheta_rfl)
  exact hT.mul hW

/-- **Polylogarithmic Halving Depth Recurrence (`D(n) = D(n / 2) + Θ(log n) ⇒ D(n) ∈ Θ((log n)^2)`):**
Captures parallel Bitonic Sort depth and Valiant–Skyum–Berkowitz–Rackoff (`VP` algebraic circuit
depth-reduction) recurrences via `master_case2_polylog` at `p = 0, k = 1`. -/
theorem polylog_halving_depth_isTheta_log_sq
    {D : ℕ → ℝ} {g : ℝ → ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀)
    (hg_nonneg : ∀ x ≥ 0, 0 ≤ g x)
    (hg_poly : AkraBazziRecurrence.GrowsPolynomially g)
    (hg_theta : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => Real.log (n : ℝ))
    (hrec : ∀ n, n₀ ≤ n → D n = D (n / 2) + g n)
    (hbase : ∀ n < n₀, 0 < D n) :
    D =Θ[atTop] fun n : ℕ => (Real.log (n : ℝ)) ^ 2 := by
  let R := mkSingleDivRecurrence (T := D) (g := g) 1 2 n₀ hn₀ (by omega)
    zero_lt_one hg_nonneg hg_poly (fun n hn => by simp [hrec n hn]) hbase
  have hp : AkraBazziRecurrence.p (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) = 0 := by
    rw [p_mkSingleDivRecurrence R]; simp
  have hg1 : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => 1 / ((2 : ℕ) : ℝ)) * (Real.log (n : ℝ)) ^ (1 : ℝ) := by
    rw [hp]
    simpa using hg_theta
  have hmain := master_case2_polylog R (k := 1) (by norm_num) hg1
  rw [hp] at hmain
  have hev : (fun n : ℕ => (n : ℝ) ^ (0 : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1)) =ᶠ[atTop]
      fun n : ℕ => (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h11 : ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [Real.rpow_zero, one_mul, h11, Real.rpow_natCast]
  exact (AkraBazziRecurrence.isTheta_congr_eventuallyEq EventuallyEq.rfl hev).mp hmain

end CanonicalRecurrences

end AlgoTheorems
