/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.MasterTheorem
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.Integral

/-!
# Leighton's Sharp Perturbation Relaxation of the Akra–Bazzi Theorem

This file discharges the remaining open `TODO` in `Mathlib.Computability.AkraBazzi.AkraBazzi`:
relaxing the subproblem rounding hypothesis from `‖r_i(n) - b_i n‖ ∈ o(n / (log n)^2)` to Tom
Leighton's sharp condition `‖r_i(n) - b_i n‖ ∈ O(n / (log n)^(1 + ε_i))` for some `ε_i > 0` on
each branch (`LeightonAkraBazziRecurrence`).

The proof replaces `smoothingFn x = (log x)⁻¹` with the fractional-power smoothing family
`smoothingFnPow δ x = (log x) ^ (-δ)` at `δ = (min_i ε_i) / 2 > 0`, combining:
1. A Mean-Value lower bound `δ (-log b_i) / (log n)^(1 + δ) ≤ ε_δ(b_i n) - ε_δ(n)`;
2. A uniform 1D Mean-Value derivative bound on `[b' n, n]` valid for **all** `p : ℝ` (including
   `p = 0` without case splits), bounding `|q_s(r_i(n)) - q_s(b_i n)|` by
   `O(n^p / (log n)^(1 + 2δ)) = o(n^p / (log n)^(1 + δ))`; and
3. A canonical floor-recurrence bridge `auxRec` transferring the continuous integral-form
   Akra–Bazzi theorem and all Master Theorem regimes directly to `LeightonAkraBazziRecurrence`.

## Main definitions and results

* `LeightonAkraBazziRecurrence`: Divide-and-conquer recurrence under `O(n / (log n)^(1 + ε))`
  subproblem perturbations.
* `AkraBazziRecurrence.toLeighton` & `not_isLittleO_div_log_rpow_three_halves`: Strict inclusion
  of standard `AkraBazziRecurrence` (`o(n / (log n)^2)`) inside `LeightonAkraBazziRecurrence`
  (witnessed at `n / (log n)^(3/2)`, `ε = 1/2`).
* `LeightonAkraBazziRecurrence.isTheta_asympBound`: `T ∈ Θ(n^p (1 + ∑_{u < n} g(u) / u^(p + 1)))`.
* `LeightonAkraBazziRecurrence.isTheta_integral_asympBound` and Master Theorem transfers
  (`master_case1_rpow`, `master_case1_log_gap`, `master_case2_polylog`, `master_case2_balanced`,
  `master_case2_critical_inv_log`, `master_case3_rpow_log`, `master_case3_rpow`).
-/

@[expose] public section

open Finset Real Filter Asymptotics MeasureTheory
open scoped Topology

/-- Divide-and-conquer recurrence `T(n) = ∑ i, a_i T(r_i(n)) + g(n)` satisfying Leighton's
relaxed `O(n / (log n)^(1 + ε))` subproblem perturbation condition (`ε > 0`). -/
structure LeightonAkraBazziRecurrence {α : Type*} [Fintype α] [Nonempty α]
    (T : ℕ → ℝ) (g : ℝ → ℝ) (a : α → ℝ) (b : α → ℝ) (r : α → ℕ → ℕ) where
  /-- Threshold below which `T` is in the base case. -/
  n₀ : ℕ
  /-- `n₀` is strictly positive. -/
  n₀_gt_zero : 0 < n₀
  /-- Branch weights `a i` are positive. -/
  a_pos : ∀ i, 0 < a i
  /-- Scale factors `b i` are positive. -/
  b_pos : ∀ i, 0 < b i
  /-- Scale factors `b i` are strictly less than `1`. -/
  b_lt_one : ∀ i, b i < 1
  /-- Driving function `g` is nonnegative on `[0, ∞)`. -/
  g_nonneg : ∀ x ≥ 0, 0 ≤ g x
  /-- Driving function `g` satisfies the polynomial-growth regularity condition. -/
  g_grows_poly : AkraBazziRecurrence.GrowsPolynomially g
  /-- Recurrence equation for `n ≥ n₀`. -/
  h_rec (n : ℕ) (hn₀ : n₀ ≤ n) : T n = (∑ i, a i * T (r i n)) + g n
  /-- Positivity on base cases `n < n₀`. -/
  T_gt_zero' (n : ℕ) (hn : n < n₀) : 0 < T n
  /-- Subproblem sizes strictly decrease for `n ≥ n₀`. -/
  r_lt_n : ∀ i n, n₀ ≤ n → r i n < n
  /-- Leighton's perturbation condition: `r_i(n) - b_i n = O(n / (log n)^(1 + ε_i))` (`ε_i > 0`). -/
  dist_r_b : ∀ i, ∃ ε : ℝ, 0 < ε ∧
    (fun n : ℕ => (r i n : ℝ) - b i * (n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + ε)

/-- Every standard `AkraBazziRecurrence` (`o(n / (log n)^2)`) is a `LeightonAkraBazziRecurrence`
with `ε = 1`. -/
def AkraBazziRecurrence.toLeighton {α : Type*} [Fintype α] [Nonempty α]
    {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}
    (R : AkraBazziRecurrence T g a b r) :
    LeightonAkraBazziRecurrence T g a b r where
  n₀ := R.n₀
  n₀_gt_zero := R.n₀_gt_zero
  a_pos := R.a_pos
  b_pos := R.b_pos
  b_lt_one := R.b_lt_one
  g_nonneg := R.g_nonneg
  g_grows_poly := R.g_grows_poly
  h_rec := R.h_rec
  T_gt_zero' := R.T_gt_zero'
  r_lt_n := R.r_lt_n
  dist_r_b := fun i => by
    refine ⟨1, zero_lt_one, ?_⟩
    have hev : (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =ᶠ[atTop]
        fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1) := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hlog : 0 ≤ Real.log (n : ℝ) :=
        le_of_lt (Real.log_pos (by exact_mod_cast hn))
      have h11 : ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h11, Real.rpow_natCast]
    exact (R.dist_r_b i).isBigO.trans (Asymptotics.isBigO_refl _ _ |>.congr' EventuallyEq.rfl hev)

/-- **Strictness Witness (`ε = 1 / 2`):** The perturbation profile `n / (log n)^(3 / 2)` satisfies
Leighton's `O(n / (log n)^(1 + 1/2))` bound while strictly violating `o(n / (log n)^2)`. -/
theorem not_isLittleO_div_log_rpow_three_halves :
    ((fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + (1 / 2 : ℝ))) ∧
    ¬ ((fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  constructor
  · have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32]
  · intro hlo
    rw [Asymptotics.isLittleO_iff] at hlo
    have h1 := hlo zero_lt_one
    have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (h1.and ((eventually_gt_atTop 2).and (ht.eventually (eventually_gt_atTop 2))))
    obtain ⟨hbound, hN2, hpow_gt2⟩ := hN N le_rfl
    have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    simp only [Real.norm_eq_abs, one_mul,
      abs_of_pos (div_pos hn_pos (Real.rpow_pos_of_pos hlog_pos _)),
      abs_of_pos (div_pos hn_pos (sq_pos_of_pos hlog_pos))] at hbound
    have hprod : ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) =
        (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
      calc ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
          = (N : ℝ) * ((Real.log (N : ℝ)) ^ (-2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2, div_eq_mul_inv, mul_assoc,
              ← Real.rpow_neg (le_of_lt hlog_pos)]
            norm_num
        _ = (N : ℝ) * (Real.log (N : ℝ)) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add hlog_pos]; norm_num
        _ = (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [Real.rpow_neg (le_of_lt hlog_pos), ← div_eq_mul_inv]
    have hlt_rhs : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 <
        (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← hprod]
      have hbase_pos : 0 < (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_pos hn_pos (sq_pos_of_pos hlog_pos)
      nlinarith
    linarith

namespace LeightonAkraBazziRecurrence

section Helpers

/-- Symmetric 1D Mean-Value Lipschitz bound on a closed interval `[A, B]`. -/
lemma abs_sub_le_of_hasDerivAt_le {q q' : ℝ → ℝ} {A B C : ℝ}
    (hderiv : ∀ x ∈ Set.Icc A B, HasDerivAt q (q' x) x)
    (hbound : ∀ x ∈ Set.Icc A B, |q' x| ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
    |q x - q y| ≤ C * |x - y| := by
  have haux : ∀ {u v : ℝ}, u ∈ Set.Icc A B → v ∈ Set.Icc A B → u < v →
      |q v - q u| ≤ C * (v - u) := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc A B :=
      fun z hz => ⟨le_trans hu.1 hz.1, le_trans hz.2 hv.2⟩
    have hcont : ContinuousOn q (Set.Icc u v) :=
      fun z hz => (hderiv z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope q q' huv hcont
      (fun z hz => hderiv z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hξ_mem : ξ ∈ Set.Icc A B := hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have heq : q v - q u = q' ξ * (v - u) := (div_eq_iff (ne_of_gt hpos)).mp hslope.symm
    rw [heq, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (hbound ξ hξ_mem) (le_of_lt hpos)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (q x) (q y), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact haux hx hy hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact haux hy hx hgt

/-- Generalized fractional-power smoothing function `ε_δ(x) = (log x)^(-δ)` (`δ > 0`). -/
noncomputable def smoothingFnPow (δ x : ℝ) : ℝ :=
  (Real.log x) ^ (-δ)

lemma tendsto_smoothingFnPow_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (smoothingFnPow δ) atTop (𝓝 0) := by
  have hev : smoothingFnPow δ =ᶠ[atTop] fun x : ℝ => ((Real.log x) ^ δ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    dsimp [smoothingFnPow]
    exact Real.rpow_neg (le_of_lt (Real.log_pos hx)) δ
  rw [tendsto_congr' hev]
  exact ((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).inv_tendsto_atTop

lemma strictAntiOn_smoothingFnPow {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (smoothingFnPow δ) (Set.Ioi 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : 0 < Real.log y := Real.log_pos hy
  have hlog_lt : Real.log x < Real.log y :=
    Real.log_lt_log (lt_trans zero_lt_one hx) hxy
  dsimp [smoothingFnPow]
  rw [Real.rpow_neg (le_of_lt hlx), Real.rpow_neg (le_of_lt hly)]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hlx δ)
    (Real.rpow_lt_rpow (le_of_lt hlx) hlog_lt hδ)

/-- Mean-Value lower bound on `ε_δ(b₀ * x) - ε_δ(x)` for `b₀ ∈ (0, 1)` and `δ > 0`. -/
lemma smoothingFnPow_sub_ge {δ b₀ x : ℝ} (hδ : 0 < δ) (hb0 : 0 < b₀) (hb1 : b₀ < 1)
    (hx_pos : 0 < x) (hx_log : max 2 (-2 * Real.log b₀) ≤ Real.log x) :
    δ * (-Real.log b₀) / (Real.log x) ^ (1 + δ) ≤
      smoothingFnPow δ (b₀ * x) - smoothingFnPow δ x := by
  have hlog_ge2 : 2 ≤ Real.log x := le_trans (le_max_left _ _) hx_log
  have hlog_b_bound : -2 * Real.log b₀ ≤ Real.log x := le_trans (le_max_right _ _) hx_log
  have hlog_b_neg : Real.log b₀ < 0 := Real.log_neg hb0 hb1
  have hlog_bx : Real.log (b₀ * x) = Real.log b₀ + Real.log x :=
    Real.log_mul (ne_of_gt hb0) (ne_of_gt hx_pos)
  have hu1_pos : 0 < Real.log (b₀ * x) := by linarith
  have hu_lt : Real.log (b₀ * x) < Real.log x := by linarith
  let F : ℝ → ℝ := fun u => u ^ (-δ)
  let F' : ℝ → ℝ := fun u => -δ * u ^ (-δ - 1)
  have hderiv : ∀ u ∈ Set.Icc (Real.log (b₀ * x)) (Real.log x), HasDerivAt F (F' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hu1_pos hu.1
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_pos))
  have hcont : ContinuousOn F (Set.Icc (Real.log (b₀ * x)) (Real.log x)) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' hu_lt hcont
    (fun u hu => hderiv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
  have hdiff_u : Real.log x - Real.log (b₀ * x) = -Real.log b₀ := by linarith
  have hpos_diff : 0 < -Real.log b₀ := neg_pos.mpr hlog_b_neg
  have heq : smoothingFnPow δ (b₀ * x) - smoothingFnPow δ x =
      δ * (-Real.log b₀) * ξ ^ (-(1 + δ)) := by
    have h1 : F (Real.log x) - F (Real.log (b₀ * x)) = F' ξ * (-Real.log b₀) := by
      rw [hdiff_u] at hslope
      exact (div_eq_iff (ne_of_gt hpos_diff)).mp hslope.symm
    dsimp [smoothingFnPow, F, F'] at h1 ⊢
    have hexp : -δ - 1 = -(1 + δ) := by ring
    rw [hexp] at h1
    linarith
  rw [heq]
  have hξ_pos : 0 < ξ := lt_trans hu1_pos hξ.1
  have hlogx_pos : 0 < Real.log x := by linarith
  have hrpow_ge : (Real.log x) ^ (-(1 + δ)) ≤ ξ ^ (-(1 + δ)) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos (le_of_lt hξ.2) (by linarith)
  calc δ * (-Real.log b₀) / (Real.log x) ^ (1 + δ)
      = δ * (-Real.log b₀) * (Real.log x) ^ (-(1 + δ)) := by
        rw [Real.rpow_neg (le_of_lt hlogx_pos), div_eq_mul_inv]
    _ ≤ δ * (-Real.log b₀) * ξ ^ (-(1 + δ)) :=
        mul_le_mul_of_nonneg_left hrpow_ge (by positivity)

lemma div_log_rpow_isLittleO_id {γ : ℝ} (hγ : 0 < γ) :
    (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ γ) =o[atTop] fun n : ℕ => (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 2,
    ht.eventually (eventually_ge_atTop (1 / c))] with n hn2 hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos hn_pos hrpow_pos), abs_of_pos hn_pos]
  rw [div_le_iff₀ hrpow_pos]
  have h1 : 1 ≤ c * (Real.log (n : ℝ)) ^ γ := (div_le_iff₀' hc).mp hpow
  nlinarith

/-- Canonical exact-floor recurrence sharing `(g, a, b)` so `AkraBazziRecurrence`'s exponent,
`asympBound` positivity, Master Theorem, and integral-form theorems transfer cleanly. -/
noncomputable def canonicalRecFn {α : Type*} [Fintype α]
    (g : ℝ → ℝ) (a b : α → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i < 1) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    if hn : n = 0 then 1
    else
      (∑ i : α, a i * ih ⌊b i * (n : ℝ)⌋₊ (by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hbn : 0 ≤ b i * (n : ℝ) := mul_nonneg (le_of_lt (hb0 i)) (le_of_lt hn_pos)
        have hlt : (⌊b i * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le hbn) (by nlinarith [hb1 i])
        exact_mod_cast hlt)) + g (n : ℝ)

lemma canonicalRecFn_zero {α : Type*} [Fintype α]
    (g : ℝ → ℝ) (a b : α → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i < 1) :
    canonicalRecFn g a b hb0 hb1 0 = 1 := by
  unfold canonicalRecFn
  rw [WellFounded.fix_eq]
  simp

lemma canonicalRecFn_of_pos {α : Type*} [Fintype α]
    (g : ℝ → ℝ) (a b : α → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    canonicalRecFn g a b hb0 hb1 n =
      (∑ i : α, a i * canonicalRecFn g a b hb0 hb1 ⌊b i * (n : ℝ)⌋₊) + g (n : ℝ) := by
  have hne : n ≠ 0 := by omega
  conv_lhs =>
    unfold canonicalRecFn
    rw [WellFounded.fix_eq]
  simp [hne, canonicalRecFn]

end Helpers

section MainProof

variable {α : Type*} [Fintype α] [Nonempty α]
variable {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}
variable (L : LeightonAkraBazziRecurrence T g a b r)

/-- Associated standard `AkraBazziRecurrence` on `(g, a, b)` using exact floor subproblems
`⌊b i * n⌋₊`. -/
noncomputable def auxRec :
    AkraBazziRecurrence (canonicalRecFn g a b L.b_pos L.b_lt_one) g a b
      (fun i n => ⌊b i * (n : ℝ)⌋₊) where
  n₀ := 1
  n₀_gt_zero := zero_lt_one
  a_pos := L.a_pos
  b_pos := L.b_pos
  b_lt_one := L.b_lt_one
  g_nonneg := L.g_nonneg
  g_grows_poly := L.g_grows_poly
  h_rec := fun _ hn => canonicalRecFn_of_pos g a b L.b_pos L.b_lt_one hn
  T_gt_zero' := fun n hn => by
    have : n = 0 := by omega
    subst this
    rw [canonicalRecFn_zero]
    exact zero_lt_one
  r_lt_n := fun i n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbn : 0 ≤ b i * (n : ℝ) := mul_nonneg (le_of_lt (L.b_pos i)) (le_of_lt hn_pos)
    have hlt : (⌊b i * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le hbn) (by nlinarith [L.b_lt_one i])
    exact_mod_cast hlt
  dist_r_b := fun i => AkraBazziRecurrence.dist_nat_floor_mul_isLittleO (le_of_lt (L.b_pos i))

/-- Minimum branch scale factor divided by `2`, lying in `(0, 1)`. -/
noncomputable def bHalfMin (_L : LeightonAkraBazziRecurrence T g a b r) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty b) / 2

include L

lemma T_pos (n : ℕ) : 0 < T n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n L.n₀ with hn | hn
    · exact L.T_gt_zero' n hn
    · rw [L.h_rec n hn]
      refine add_pos_of_pos_of_nonneg ?_ (L.g_nonneg n (Nat.cast_nonneg n))
      exact Finset.sum_pos (fun i _ => mul_pos (L.a_pos i) (ih (r i n) (L.r_lt_n i n hn)))
        Finset.univ_nonempty

lemma T_nonneg (n : ℕ) : 0 ≤ T n := le_of_lt (L.T_pos n)

/-- Uniform Leighton exponent `η = min_i ε_i > 0` across all finitely many branches. -/
noncomputable def uniformEps : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => Classical.choose (L.dist_r_b i))

lemma uniformEps_pos : 0 < L.uniformEps := by
  dsimp [uniformEps]
  rw [Finset.lt_inf'_iff]
  intro i _
  exact (Classical.choose_spec (L.dist_r_b i)).1

lemma dist_r_b_uniform (i : α) :
    (fun n : ℕ => (r i n : ℝ) - b i * (n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + L.uniformEps) := by
  refine (Classical.choose_spec (L.dist_r_b i)).2.trans ?_
  refine IsBigO.of_bound 1 ?_
  have hle : L.uniformEps ≤ Classical.choose (L.dist_r_b i) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have h1_pos : 0 < 1 + L.uniformEps := by linarith [L.uniformEps_pos]
  have h2_pos : 0 < 1 + Classical.choose (L.dist_r_b i) := by linarith
  filter_upwards [eventually_ge_atTop (⌈Real.exp 1⌉₊ + 1)] with n hn
  have hn_gt_exp : Real.exp 1 < (n : ℝ) := by
    calc Real.exp 1 ≤ (⌈Real.exp 1⌉₊ : ℝ) := Nat.le_ceil _
      _ < (n : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos 1) hn_gt_exp
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_of_lt hn_gt_exp)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  simp only [Real.norm_eq_abs, one_mul,
    abs_of_pos (div_pos hn_pos (Real.rpow_pos_of_pos hlog_pos _))]
  exact div_le_div_of_nonneg_left (le_of_lt hn_pos)
    (Real.rpow_pos_of_pos hlog_pos _)
    (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith))

lemma dist_r_b_isLittleO_id (i : α) :
    (fun n : ℕ => (r i n : ℝ) - b i * (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) :=
  (L.dist_r_b_uniform i).trans_isLittleO
    (div_log_rpow_isLittleO_id (by linarith [L.uniformEps_pos]))

lemma bHalfMin_pos : 0 < L.bHalfMin := by
  dsimp [bHalfMin]
  have : 0 < Finset.univ.inf' Finset.univ_nonempty b :=
    (Finset.lt_inf'_iff _).mpr fun i _ => L.b_pos i
  linarith

lemma bHalfMin_le (i : α) : L.bHalfMin ≤ b i := by
  dsimp [bHalfMin]
  have h1 : Finset.univ.inf' Finset.univ_nonempty b ≤ b i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have h2 : 0 < b i := L.b_pos i
  linarith

lemma bHalfMin_lt_one : L.bHalfMin < 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  exact lt_of_le_of_lt (L.bHalfMin_le i₀) (L.b_lt_one i₀)

lemma eventually_linear_sandwich_r :
    ∃ c_hi ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᶠ n : ℕ in atTop, ∀ i,
        L.bHalfMin * (n : ℝ) ≤ (r i n : ℝ) ∧ (r i n : ℝ) ≤ c_hi * (n : ℝ) := by
  let b_max : ℝ := Finset.univ.sup' Finset.univ_nonempty b
  have hb_max_pos : 0 < b_max := by
    obtain ⟨i₀⟩ := ‹Nonempty α›
    exact lt_of_lt_of_le (L.b_pos i₀) (Finset.le_sup' b (Finset.mem_univ i₀))
  have hb_max_lt1 : b_max < 1 :=
    (Finset.sup'_lt_iff _).mpr fun i _ => L.b_lt_one i
  let c_hi : ℝ := (b_max + 1) / 2
  refine ⟨c_hi, ⟨by dsimp [c_hi]; linarith, by dsimp [c_hi]; linarith⟩, ?_⟩
  rw [Filter.eventually_all]
  intro i
  have hlo := L.dist_r_b_isLittleO_id i
  rw [Asymptotics.isLittleO_iff] at hlo
  have h1 := hlo L.bHalfMin_pos
  have h2 := hlo (show 0 < (1 - b_max) / 2 by linarith)
  filter_upwards [h1, h2] with n hn1 hn2
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [Real.norm_eq_abs, abs_of_nonneg hn_nn] at hn1 hn2
  have hbi_ge : Finset.univ.inf' Finset.univ_nonempty b ≤ b i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hbi_le : b i ≤ b_max := Finset.le_sup' b (Finset.mem_univ i)
  have hlow := (abs_le.mp hn1).1
  have hhigh := (abs_le.mp hn2).2
  constructor
  · have : L.bHalfMin * (n : ℝ) ≤ (b i - L.bHalfMin) * (n : ℝ) := by
      dsimp [bHalfMin]; nlinarith
    linarith
  · have : (b i + (1 - b_max) / 2) * (n : ℝ) ≤ c_hi * (n : ℝ) := by
      dsimp [c_hi]; nlinarith
    linarith

/-- Two-sided `sumTransform` comparison with `g n` under Leighton perturbations. -/
lemma eventually_sumTransform_bounds :
    ∃ (c_low c_high : ℝ), 0 < c_low ∧ 0 < c_high ∧
      ∀ᶠ n : ℕ in atTop, ∀ i,
        c_low * g (n : ℝ) ≤
          AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i n) n ∧
        AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i n) n ≤
          c_high * g (n : ℝ) := by
  obtain ⟨c_hi, ⟨hc_hi_pos, hc_hi_lt1⟩, hsand⟩ := L.eventually_linear_sandwich_r
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hgp⟩ :=
    L.g_grows_poly L.bHalfMin ⟨L.bHalfMin_pos, L.bHalfMin_lt_one⟩
  set p₀ := AkraBazziRecurrence.p a b
  let p₁ : ℝ := -(p₀ + 1)
  let m_low : ℝ := min 1 (L.bHalfMin ^ p₁)
  let m_high : ℝ := max 1 (L.bHalfMin ^ p₁)
  have hm_low_pos : 0 < m_low :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos L.bHalfMin_pos p₁)
  have hm_high_pos : 0 < m_high := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1_sub_pos : 0 < 1 - c_hi := sub_pos.mpr hc_hi_lt1
  refine ⟨(1 - c_hi) * c₁ * m_low, c₂ * m_high, by positivity, by positivity, ?_⟩
  have ht_bmin : Tendsto (fun n : ℕ => L.bHalfMin * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop L.bHalfMin_pos tendsto_natCast_atTop_atTop
  filter_upwards [hsand, tendsto_natCast_atTop_atTop.eventually hgp,
    eventually_ge_atTop L.n₀, ht_bmin.eventually (eventually_ge_atTop 1)]
    with n hsand_n hgp_n hn_n₀ hbmin_ge1 i
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ L.bHalfMin * (n : ℝ) := hbmin_ge1
    have hbpos := L.bHalfMin_pos
    by_contra hnp; push Not at hnp
    have : L.bHalfMin * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hbpos) hnp
    linarith
  have hr_lt_n : r i n < n := L.r_lt_n i n hn_n₀
  have hgn_nn : 0 ≤ g (n : ℝ) := L.g_nonneg (n : ℝ) (le_of_lt hn_pos')
  have hterm_bounds : ∀ u ∈ Finset.Ico (r i n) n,
      (c₁ * m_low * g (n : ℝ) * (n : ℝ) ^ p₁) ≤ g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) ∧
      g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) ≤ (c₂ * m_high * g (n : ℝ) * (n : ℝ) ^ p₁) := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    have hu_ge_b : L.bHalfMin * (n : ℝ) ≤ (u : ℝ) :=
      le_trans (hsand_n i).1 (by exact_mod_cast hu.1)
    have hu_le_n : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hu.2)
    have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans hbmin_ge1 hu_ge_b)
    have hgu_bounds := hgp_n (u : ℝ) ⟨hu_ge_b, hu_le_n⟩
    have hgu_nn : 0 ≤ g (u : ℝ) := L.g_nonneg (u : ℝ) (le_of_lt hu_pos)
    have hb_n_pos : 0 < L.bHalfMin * (n : ℝ) := lt_of_lt_of_le zero_lt_one hbmin_ge1
    have hpow : m_low * (n : ℝ) ^ p₁ ≤ (u : ℝ) ^ p₁ ∧ (u : ℝ) ^ p₁ ≤ m_high * (n : ℝ) ^ p₁ := by
      rcases le_or_gt 0 p₁ with hp1 | hp1
      · constructor
        · calc m_low * (n : ℝ) ^ p₁ ≤ L.bHalfMin ^ p₁ * (n : ℝ) ^ p₁ := by
                gcongr; exact min_le_right _ _
            _ = (L.bHalfMin * (n : ℝ)) ^ p₁ :=
                (Real.mul_rpow (le_of_lt L.bHalfMin_pos) (le_of_lt hn_pos')).symm
            _ ≤ (u : ℝ) ^ p₁ := Real.rpow_le_rpow (le_of_lt hb_n_pos) hu_ge_b hp1
        · calc (u : ℝ) ^ p₁ ≤ (n : ℝ) ^ p₁ := Real.rpow_le_rpow (le_of_lt hu_pos) hu_le_n hp1
            _ = 1 * (n : ℝ) ^ p₁ := (one_mul _).symm
            _ ≤ m_high * (n : ℝ) ^ p₁ := by gcongr; exact le_max_left _ _
      · constructor
        · calc m_low * (n : ℝ) ^ p₁ ≤ 1 * (n : ℝ) ^ p₁ := by gcongr; exact min_le_left _ _
            _ = (n : ℝ) ^ p₁ := one_mul _
            _ ≤ (u : ℝ) ^ p₁ := Real.rpow_le_rpow_of_nonpos hu_pos hu_le_n (le_of_lt hp1)
        · calc (u : ℝ) ^ p₁ ≤ (L.bHalfMin * (n : ℝ)) ^ p₁ :=
                Real.rpow_le_rpow_of_nonpos hb_n_pos hu_ge_b (le_of_lt hp1)
            _ = L.bHalfMin ^ p₁ * (n : ℝ) ^ p₁ :=
                Real.mul_rpow (le_of_lt L.bHalfMin_pos) (le_of_lt hn_pos')
            _ ≤ m_high * (n : ℝ) ^ p₁ := by gcongr; exact le_max_right _ _
    have hdiv_eq : g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) = g (u : ℝ) * (u : ℝ) ^ p₁ := by
      dsimp [p₁]; rw [Real.rpow_neg (le_of_lt hu_pos), div_eq_mul_inv]
    rw [hdiv_eq]
    constructor
    · calc c₁ * m_low * g (n : ℝ) * (n : ℝ) ^ p₁
          = (c₁ * g (n : ℝ)) * (m_low * (n : ℝ) ^ p₁) := by ring
        _ ≤ g (u : ℝ) * (u : ℝ) ^ p₁ :=
            mul_le_mul hgu_bounds.1 hpow.1 (by positivity) hgu_nn
    · calc g (u : ℝ) * (u : ℝ) ^ p₁
          ≤ (c₂ * g (n : ℝ)) * (m_high * (n : ℝ) ^ p₁) :=
            mul_le_mul hgu_bounds.2 hpow.2 (by positivity) (by positivity)
        _ = c₂ * m_high * g (n : ℝ) * (n : ℝ) ^ p₁ := by ring
  have hcancel : (n : ℝ) ^ p₀ * (n : ℝ) * (n : ℝ) ^ p₁ = 1 := by
    dsimp [p₁]
    rw [← Real.rpow_add_one (ne_of_gt hn_pos') p₀, ← Real.rpow_add hn_pos',
      add_neg_cancel, Real.rpow_zero]
  have hcard : ((Finset.Ico (r i n) n).card : ℝ) = (n : ℝ) - (r i n : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (le_of_lt hr_lt_n)]
  rw [AkraBazziRecurrence.sumTransform_def]
  constructor
  · have hsum_ge :
        ((n : ℝ) - (r i n : ℝ)) * (c₁ * m_low * g (n : ℝ) * (n : ℝ) ^ p₁) ≤
          ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) := by
      rw [← hcard, ← nsmul_eq_mul]
      exact le_trans (by simp [Finset.sum_const])
        (Finset.sum_le_sum fun u hu => (hterm_bounds u hu).1)
    have hdiff_ge : (1 - c_hi) * (n : ℝ) ≤ (n : ℝ) - (r i n : ℝ) := by
      linarith [(hsand_n i).2]
    calc (1 - c_hi) * c₁ * m_low * g (n : ℝ)
        = (1 - c_hi) * c₁ * m_low * g (n : ℝ) * ((n : ℝ) ^ p₀ * (n : ℝ) * (n : ℝ) ^ p₁) := by
          rw [hcancel, mul_one]
      _ = (n : ℝ) ^ p₀ * (((1 - c_hi) * (n : ℝ)) *
            (c₁ * m_low * g (n : ℝ) * (n : ℝ) ^ p₁)) := by ring
      _ ≤ (n : ℝ) ^ p₀ * (((n : ℝ) - (r i n : ℝ)) *
            (c₁ * m_low * g (n : ℝ) * (n : ℝ) ^ p₁)) := by
          gcongr
      _ ≤ (n : ℝ) ^ p₀ * ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  · have hsum_le :
        ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) ≤
          ((n : ℝ) - (r i n : ℝ)) * (c₂ * m_high * g (n : ℝ) * (n : ℝ) ^ p₁) := by
      rw [← hcard, ← nsmul_eq_mul]
      exact le_trans (Finset.sum_le_sum fun u hu => (hterm_bounds u hu).2)
        (by simp [Finset.sum_const])
    have hdiff_le : (n : ℝ) - (r i n : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ (r i n : ℝ) := Nat.cast_nonneg _
      linarith
    calc (n : ℝ) ^ p₀ * ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)
        ≤ (n : ℝ) ^ p₀ * (((n : ℝ) - (r i n : ℝ)) *
            (c₂ * m_high * g (n : ℝ) * (n : ℝ) ^ p₁)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (n : ℝ) ^ p₀ * ((n : ℝ) * (c₂ * m_high * g (n : ℝ) * (n : ℝ) ^ p₁)) := by
          gcongr
      _ = c₂ * m_high * g (n : ℝ) * ((n : ℝ) ^ p₀ * (n : ℝ) * (n : ℝ) ^ p₁) := by ring
      _ = c₂ * m_high * g (n : ℝ) := by rw [hcancel, mul_one]

/-- Unified two-sign smoothing step at `δ = uniformEps / 2`: for any `s ∈ [-1, 1]`,
`|q_s(r_i(n)) - q_s(b_i n)| ≤ b_i^p n^p (ε_δ(b_i n) - ε_δ(n))` eventually. -/
lemma eventually_abs_q_sub_le (s : ℝ) (hs : |s| ≤ 1) :
    let δ := L.uniformEps / 2
    let p₀ := AkraBazziRecurrence.p a b
    let q : ℝ → ℝ := fun x => x ^ p₀ * (1 + s * smoothingFnPow δ x)
    ∀ᶠ n : ℕ in atTop, ∀ i,
      |q (r i n : ℝ) - q (b i * (n : ℝ))| ≤
        (b i) ^ p₀ * (n : ℝ) ^ p₀ *
          (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ)) := by
  intro δ p₀ q
  have hδ : 0 < δ := half_pos L.uniformEps_pos
  rw [Filter.eventually_all]
  intro i
  obtain ⟨M, hM_pos, hM⟩ := (L.dist_r_b_uniform i).exists_pos
  rw [Asymptotics.isBigOWith_iff] at hM
  obtain ⟨_, _, hsand⟩ := L.eventually_linear_sandwich_r
  let K : ℝ := (2 * |p₀| + δ) * max 1 (L.bHalfMin ^ (p₀ - 1))
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 < 2 * |p₀| + δ := by positivity
    have h2 : 0 < max 1 (L.bHalfMin ^ (p₀ - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hlog_bi_neg : Real.log (b i) < 0 := Real.log_neg (L.b_pos i) (L.b_lt_one i)
  let c_gap : ℝ := (b i) ^ p₀ * δ * (-Real.log (b i))
  have hc_gap_pos : 0 < c_gap := by
    dsimp [c_gap]
    have : 0 < (b i) ^ p₀ := Real.rpow_pos_of_pos (L.b_pos i) p₀
    have : 0 < -Real.log (b i) := neg_pos.mpr hlog_bi_neg
    positivity
  have ht_bmin : Tendsto (fun n : ℕ => L.bHalfMin * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop L.bHalfMin_pos tendsto_natCast_atTop_atTop
  have ht_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_powδ : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp ht_log
  filter_upwards [hM, hsand, eventually_ge_atTop L.n₀,
    ht_bmin.eventually (eventually_ge_atTop (Real.exp 1 + 1)),
    ht_log.eventually (eventually_ge_atTop (max 2 (-2 * Real.log (b i)))),
    ht_powδ.eventually (eventually_ge_atTop (K * M / c_gap))]
    with n hM_n hsand_n hn_n₀ hbmin_exp hlog_n hpowδ_n
  have hbmin_pos_n : 0 < L.bHalfMin * (n : ℝ) :=
    lt_of_lt_of_le (add_pos (Real.exp_pos 1) zero_lt_one) hbmin_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hnp; push Not at hnp
    have : L.bHalfMin * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt L.bHalfMin_pos) hnp
    linarith
  have hr_mem : (r i n : ℝ) ∈ Set.Icc (L.bHalfMin * (n : ℝ)) (n : ℝ) :=
    ⟨(hsand_n i).1, by exact_mod_cast le_of_lt (L.r_lt_n i n hn_n₀)⟩
  have hbn_mem : b i * (n : ℝ) ∈ Set.Icc (L.bHalfMin * (n : ℝ)) (n : ℝ) :=
    ⟨mul_le_mul_of_nonneg_right (L.bHalfMin_le i) (le_of_lt hn_pos),
     by nlinarith [L.b_lt_one i]⟩
  let q' : ℝ → ℝ := fun z =>
    z ^ (p₀ - 1) * (p₀ * (1 + s * (Real.log z) ^ (-δ)) - s * δ * (Real.log z) ^ (-δ - 1))
  have hderiv : ∀ z ∈ Set.Icc (L.bHalfMin * (n : ℝ)) (n : ℝ), HasDerivAt q (q' z) z := by
    intro z hz
    have hz_gt_exp : Real.exp 1 < z :=
      lt_of_lt_of_le (by linarith [Real.exp_pos 1]) (le_trans hbmin_exp hz.1)
    have hz_pos : 0 < z := lt_trans (Real.exp_pos 1) hz_gt_exp
    have hlogz_pos : 0 < Real.log z := by
      have : 1 < Real.log z := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hz_gt_exp
      linarith
    have hd1 : HasDerivAt (fun x : ℝ => x ^ p₀) (p₀ * z ^ (p₀ - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz_pos))
    have hd_sm : HasDerivAt (smoothingFnPow δ) (-δ * (Real.log z) ^ (-δ - 1) * z⁻¹) z := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ (-δ)) (-δ * (Real.log z) ^ (-δ - 1)) (Real.log z) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlogz_pos))
      exact h1.comp z (Real.hasDerivAt_log (ne_of_gt hz_pos))
    have hd2 : HasDerivAt (fun x : ℝ => 1 + s * smoothingFnPow δ x)
        (s * (-δ * (Real.log z) ^ (-δ - 1) * z⁻¹)) z := by
      simpa using (hd_sm.const_mul s).const_add 1
    have hmul := hd1.mul hd2
    have hval : (p₀ * z ^ (p₀ - 1)) * (1 + s * smoothingFnPow δ z) +
        z ^ p₀ * (s * (-δ * (Real.log z) ^ (-δ - 1) * z⁻¹)) = q' z := by
      have hzp : z ^ p₀ * z⁻¹ = z ^ (p₀ - 1) := by
        rw [← Real.rpow_neg_one z, ← Real.rpow_add hz_pos, sub_eq_add_neg]
      dsimp [q', smoothingFnPow]
      calc (p₀ * z ^ (p₀ - 1)) * (1 + s * (Real.log z) ^ (-δ)) +
            z ^ p₀ * (s * (-δ * (Real.log z) ^ (-δ - 1) * z⁻¹))
          = z ^ (p₀ - 1) * (p₀ * (1 + s * (Real.log z) ^ (-δ))) -
              (z ^ p₀ * z⁻¹) * (s * δ * (Real.log z) ^ (-δ - 1)) := by ring
        _ = z ^ (p₀ - 1) *
              (p₀ * (1 + s * (Real.log z) ^ (-δ)) - s * δ * (Real.log z) ^ (-δ - 1)) := by
            rw [hzp]; ring
    rwa [hval] at hmul
  have hq'_bound : ∀ z ∈ Set.Icc (L.bHalfMin * (n : ℝ)) (n : ℝ),
      |q' z| ≤ K * (n : ℝ) ^ (p₀ - 1) := by
    intro z hz
    have hz_gt_exp : Real.exp 1 < z :=
      lt_of_lt_of_le (by linarith [Real.exp_pos 1]) (le_trans hbmin_exp hz.1)
    have hz_pos : 0 < z := lt_trans (Real.exp_pos 1) hz_gt_exp
    have hlogz_ge1 : 1 ≤ Real.log z := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_of_lt hz_gt_exp)
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le zero_lt_one hlogz_ge1
    have hr1_le : (Real.log z) ^ (-δ) ≤ 1 := by
      calc (Real.log z) ^ (-δ) ≤ (1 : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hlogz_ge1 (by linarith)
        _ = 1 := Real.one_rpow _
    have hr2_le : (Real.log z) ^ (-δ - 1) ≤ 1 := by
      calc (Real.log z) ^ (-δ - 1) ≤ (1 : ℝ) ^ (-δ - 1) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hlogz_ge1 (by linarith)
        _ = 1 := Real.one_rpow _
    have hr1_pos : 0 < (Real.log z) ^ (-δ) := Real.rpow_pos_of_pos hlogz_pos _
    have hr2_pos : 0 < (Real.log z) ^ (-δ - 1) := Real.rpow_pos_of_pos hlogz_pos _
    have hfac1 : |1 + s * (Real.log z) ^ (-δ)| ≤ 2 := by
      calc |1 + s * (Real.log z) ^ (-δ)|
          ≤ |1| + |s * (Real.log z) ^ (-δ)| := abs_add_le _ _
        _ = 1 + |s| * (Real.log z) ^ (-δ) := by
            rw [abs_one, abs_mul, abs_of_pos hr1_pos]
        _ ≤ 1 + 1 * 1 := by gcongr
        _ = 2 := by norm_num
    have hfac2 : |s * δ * (Real.log z) ^ (-δ - 1)| ≤ δ := by
      rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos hr2_pos]
      calc |s| * δ * (Real.log z) ^ (-δ - 1) ≤ 1 * δ * 1 := by gcongr
        _ = δ := by ring
    have hinner : |p₀ * (1 + s * (Real.log z) ^ (-δ)) - s * δ * (Real.log z) ^ (-δ - 1)| ≤
        2 * |p₀| + δ := by
      calc |p₀ * (1 + s * (Real.log z) ^ (-δ)) - s * δ * (Real.log z) ^ (-δ - 1)|
          ≤ |p₀ * (1 + s * (Real.log z) ^ (-δ))| + |s * δ * (Real.log z) ^ (-δ - 1)| :=
            abs_sub _ _
        _ = |p₀| * |1 + s * (Real.log z) ^ (-δ)| + |s * δ * (Real.log z) ^ (-δ - 1)| := by
            rw [abs_mul]
        _ ≤ |p₀| * 2 + δ := by gcongr
        _ = 2 * |p₀| + δ := by ring
    have hz_pow : z ^ (p₀ - 1) ≤ max 1 (L.bHalfMin ^ (p₀ - 1)) * (n : ℝ) ^ (p₀ - 1) := by
      rcases le_or_gt 0 (p₀ - 1) with hp | hp
      · calc z ^ (p₀ - 1) ≤ (n : ℝ) ^ (p₀ - 1) :=
              Real.rpow_le_rpow (le_of_lt hz_pos) hz.2 hp
          _ = 1 * (n : ℝ) ^ (p₀ - 1) := (one_mul _).symm
          _ ≤ max 1 (L.bHalfMin ^ (p₀ - 1)) * (n : ℝ) ^ (p₀ - 1) := by
              gcongr; exact le_max_left _ _
      · calc z ^ (p₀ - 1) ≤ (L.bHalfMin * (n : ℝ)) ^ (p₀ - 1) :=
              Real.rpow_le_rpow_of_nonpos hbmin_pos_n hz.1 (le_of_lt hp)
          _ = L.bHalfMin ^ (p₀ - 1) * (n : ℝ) ^ (p₀ - 1) :=
              Real.mul_rpow (le_of_lt L.bHalfMin_pos) (le_of_lt hn_pos)
          _ ≤ max 1 (L.bHalfMin ^ (p₀ - 1)) * (n : ℝ) ^ (p₀ - 1) := by
              gcongr; exact le_max_right _ _
    dsimp [q']
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    calc z ^ (p₀ - 1) *
          |p₀ * (1 + s * (Real.log z) ^ (-δ)) - s * δ * (Real.log z) ^ (-δ - 1)|
        ≤ (max 1 (L.bHalfMin ^ (p₀ - 1)) * (n : ℝ) ^ (p₀ - 1)) * (2 * |p₀| + δ) :=
          mul_le_mul hz_pow hinner (abs_nonneg _) (by positivity)
      _ = K * (n : ℝ) ^ (p₀ - 1) := by dsimp [K]; ring
  have hlip := abs_sub_le_of_hasDerivAt_le hderiv hq'_bound hr_mem hbn_mem
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_left _ _) hlog_n)
  have hdiv_pos : 0 < (n : ℝ) / (Real.log (n : ℝ)) ^ (1 + L.uniformEps) :=
    div_pos hn_pos (Real.rpow_pos_of_pos hlogn_pos _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdiv_pos] at hM_n
  have hgap := smoothingFnPow_sub_ge hδ (L.b_pos i) (L.b_lt_one i) hn_pos hlog_n
  have hlog_split : (Real.log (n : ℝ)) ^ (1 + L.uniformEps) =
      (Real.log (n : ℝ)) ^ δ * (Real.log (n : ℝ)) ^ (1 + δ) := by
    rw [← Real.rpow_add hlogn_pos]
    congr 1
    change 1 + L.uniformEps = L.uniformEps / 2 + (1 + L.uniformEps / 2)
    ring
  have hnp_split : (n : ℝ) ^ (p₀ - 1) * (n : ℝ) = (n : ℝ) ^ p₀ := by
    have := (Real.rpow_add_one (ne_of_gt hn_pos) (p₀ - 1)).symm
    ring_nf at this ⊢
    exact this
  have hKM_le : K * M / (Real.log (n : ℝ)) ^ δ ≤ c_gap := by
    have hpow_pos : 0 < (Real.log (n : ℝ)) ^ δ := Real.rpow_pos_of_pos hlogn_pos δ
    rw [div_le_iff₀ hpow_pos]
    have := (div_le_iff₀ hc_gap_pos).mp hpowδ_n
    linarith
  calc |q (r i n : ℝ) - q (b i * (n : ℝ))|
      ≤ K * (n : ℝ) ^ (p₀ - 1) * |(r i n : ℝ) - b i * (n : ℝ)| := hlip
    _ ≤ K * (n : ℝ) ^ (p₀ - 1) * (M * ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 + L.uniformEps))) :=
        mul_le_mul_of_nonneg_left hM_n (by positivity)
    _ = (K * M / (Real.log (n : ℝ)) ^ δ) *
          ((n : ℝ) ^ p₀ / (Real.log (n : ℝ)) ^ (1 + δ)) := by
        rw [hlog_split]
        calc K * (n : ℝ) ^ (p₀ - 1) *
              (M * ((n : ℝ) / ((Real.log (n : ℝ)) ^ δ * (Real.log (n : ℝ)) ^ (1 + δ))))
            = (K * M) * ((n : ℝ) ^ (p₀ - 1) * (n : ℝ)) /
                ((Real.log (n : ℝ)) ^ δ * (Real.log (n : ℝ)) ^ (1 + δ)) := by ring
          _ = (K * M / (Real.log (n : ℝ)) ^ δ) *
                ((n : ℝ) ^ p₀ / (Real.log (n : ℝ)) ^ (1 + δ)) := by
              rw [hnp_split, div_mul_div_comm]
    _ ≤ c_gap * ((n : ℝ) ^ p₀ / (Real.log (n : ℝ)) ^ (1 + δ)) :=
        mul_le_mul_of_nonneg_right hKM_le (by positivity)
    _ = (b i) ^ p₀ * (n : ℝ) ^ p₀ *
          (δ * (-Real.log (b i)) / (Real.log (n : ℝ)) ^ (1 + δ)) := by
        dsimp [c_gap]; ring
    _ ≤ (b i) ^ p₀ * (n : ℝ) ^ p₀ *
          (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hgap
          (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (L.b_pos i) p₀))
            (le_of_lt (Real.rpow_pos_of_pos hn_pos p₀)))

lemma eventually_rpow_p_mul_one_sub_le :
    let δ := L.uniformEps / 2
    let p₀ := AkraBazziRecurrence.p a b
    ∀ᶠ n : ℕ in atTop, ∀ i,
      (r i n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (r i n : ℝ)) ≤
        (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) := by
  intro δ p₀
  filter_upwards [L.eventually_abs_q_sub_le (-1) (by norm_num)] with n hn i
  have h1 := (abs_le.mp (hn i)).2
  have hbi_nn : 0 ≤ b i := le_of_lt (L.b_pos i)
  have hmul : (b i * (n : ℝ)) ^ p₀ = (b i) ^ p₀ * (n : ℝ) ^ p₀ :=
    Real.mul_rpow hbi_nn (Nat.cast_nonneg n)
  change (r i n : ℝ) ^ p₀ * (1 + (-1 : ℝ) * smoothingFnPow δ (r i n : ℝ)) -
      (b i * (n : ℝ)) ^ p₀ * (1 + (-1 : ℝ) * smoothingFnPow δ (b i * (n : ℝ))) ≤
      (b i) ^ p₀ * (n : ℝ) ^ p₀ *
        (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ)) at h1
  rw [hmul] at h1
  linarith [show (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + (-1 : ℝ) * smoothingFnPow δ (b i * (n : ℝ))) +
      (b i) ^ p₀ * (n : ℝ) ^ p₀ *
        (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ)) =
      (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) by ring,
    show (r i n : ℝ) ^ p₀ * (1 + (-1 : ℝ) * smoothingFnPow δ (r i n : ℝ)) =
      (r i n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (r i n : ℝ)) by ring]

lemma eventually_rpow_p_mul_one_add_ge :
    let δ := L.uniformEps / 2
    let p₀ := AkraBazziRecurrence.p a b
    ∀ᶠ n : ℕ in atTop, ∀ i,
      (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ)) ≤
        (r i n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (r i n : ℝ)) := by
  intro δ p₀
  filter_upwards [L.eventually_abs_q_sub_le 1 (by norm_num)] with n hn i
  have h1 := (abs_le.mp (hn i)).1
  have hbi_nn : 0 ≤ b i := le_of_lt (L.b_pos i)
  have hmul : (b i * (n : ℝ)) ^ p₀ = (b i) ^ p₀ * (n : ℝ) ^ p₀ :=
    Real.mul_rpow hbi_nn (Nat.cast_nonneg n)
  change -((b i) ^ p₀ * (n : ℝ) ^ p₀ *
        (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ))) ≤
      (r i n : ℝ) ^ p₀ * (1 + (1 : ℝ) * smoothingFnPow δ (r i n : ℝ)) -
      (b i * (n : ℝ)) ^ p₀ * (1 + (1 : ℝ) * smoothingFnPow δ (b i * (n : ℝ))) at h1
  rw [hmul] at h1
  linarith [show (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + (1 : ℝ) * smoothingFnPow δ (b i * (n : ℝ))) -
      (b i) ^ p₀ * (n : ℝ) ^ p₀ *
        (smoothingFnPow δ (b i * (n : ℝ)) - smoothingFnPow δ (n : ℝ)) =
      (b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ)) by ring,
    show (r i n : ℝ) ^ p₀ * (1 + (1 : ℝ) * smoothingFnPow δ (r i n : ℝ)) =
      (r i n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (r i n : ℝ)) by ring]

/-- Inductive upper bound `T = O(asympBound g a b)` under Leighton's condition. -/
theorem isBigO_asympBound : T =O[atTop] AkraBazziRecurrence.asympBound g a b := by
  let δ := L.uniformEps / 2
  have hδ : 0 < δ := half_pos L.uniformEps_pos
  set p₀ := AkraBazziRecurrence.p a b
  have ht_sm : Tendsto (fun n : ℕ => smoothingFnPow δ (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_smoothingFnPow_zero hδ).comp tendsto_natCast_atTop_atTop
  have hev_half : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < 1 - smoothingFnPow δ (n : ℝ) := by
    have : Tendsto (fun n : ℕ => 1 - smoothingFnPow δ (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht_sm
    exact (tendsto_order.mp this).1 (1 / 2) (by norm_num)
  have h_ind_O : T =O[atTop]
      fun n : ℕ => (1 - smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n := by
    refine isBigO_nat_atTop_induction_of_eventually_pos
      (Eventually.of_forall L.T_nonneg) ?_ ?_
    · filter_upwards [hev_half, L.auxRec.eventually_asympBound_pos] with n h1 h2
      have : 0 < 1 - smoothingFnPow δ (n : ℝ) := by linarith
      positivity
    · obtain ⟨c_low, _, hc_low_pos, _, hst⟩ := L.eventually_sumTransform_bounds
      obtain ⟨_, _, hsand⟩ := L.eventually_linear_sandwich_r
      filter_upwards [eventually_ge_atTop L.n₀] with n₀ hn₀_ge
      refine ⟨2 * c_low⁻¹, ?_⟩
      filter_upwards [eventually_ge_atTop n₀, L.eventually_rpow_p_mul_one_sub_le,
        hev_half, hst, hsand,
        eventually_ge_atTop ⌈(n₀ : ℝ) / L.bHalfMin⌉₊]
        with n hn hsub_le hhalf hst_n hsand_n hn_div C hC h_ih
      have h1_sm_pos : 0 < 1 - smoothingFnPow δ (n : ℝ) := by linarith
      have hC_nonneg : 0 ≤ C := le_trans (by positivity) hC
      have hgn_nn : 0 ≤ g (n : ℝ) := L.g_nonneg (n : ℝ) (Nat.cast_nonneg n)
      have hn₀_le_r : ∀ i, n₀ ≤ r i n := by
        intro i
        have h1 : (n₀ : ℝ) / L.bHalfMin ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hn_div)
        have h2 : (n₀ : ℝ) ≤ L.bHalfMin * (n : ℝ) := by
          have := (div_le_iff₀ L.bHalfMin_pos).mp h1
          linarith
        exact_mod_cast le_trans h2 (hsand_n i).1
      have hr_lt_n : ∀ i, r i n < n := fun i => L.r_lt_n i n (le_trans hn₀_ge hn)
      have hterm_nn : ∀ u : ℕ, 0 ≤ g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) := fun u =>
        div_nonneg (L.g_nonneg u (Nat.cast_nonneg u)) (Real.rpow_nonneg (Nat.cast_nonneg u) _)
      calc T n
          = (∑ i, a i * T (r i n)) + g (n : ℝ) := L.h_rec n (le_trans hn₀_ge hn)
        _ ≤ (∑ i, a i * (C * ((1 - smoothingFnPow δ (r i n : ℝ)) *
              AkraBazziRecurrence.asympBound g a b (r i n)))) + g (n : ℝ) := by
            gcongr with i
            · exact le_of_lt (L.a_pos i)
            · exact h_ih (r i n) (Finset.mem_Ico.mpr ⟨hn₀_le_r i, hr_lt_n i⟩)
        _ ≤ (∑ i, C * a i * ((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
              (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))) + g (n : ℝ) := by
            refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
            have hsum_nn : 0 ≤ 1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) :=
              add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => hterm_nn u)
            rw [AkraBazziRecurrence.asympBound_def']
            calc a i * (C * ((1 - smoothingFnPow δ (r i n : ℝ)) *
                  ((r i n : ℝ) ^ p₀ *
                    (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))))
                = C * a i * (((r i n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (r i n : ℝ))) *
                    (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1))) := by ring
              _ ≤ C * a i * (((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ))) *
                    (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1))) := by
                  have hca : 0 ≤ C * a i := mul_nonneg hC_nonneg (le_of_lt (L.a_pos i))
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hsub_le i) hsum_nn) hca
        _ = (∑ i, C * a i * ((b i) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
              (AkraBazziRecurrence.asympBound g a b n -
                AkraBazziRecurrence.sumTransform p₀ g (r i n) n))) + g (n : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            have hsplit : ∑ u ∈ Finset.range n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) =
                (∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)) +
                  ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) :=
              (Finset.sum_range_add_sum_Ico _ (le_of_lt (hr_lt_n i))).symm
            rw [AkraBazziRecurrence.asympBound_def', AkraBazziRecurrence.sumTransform_def]
            change C * a i * ((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
                  (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1))) =
                C * a i * ((b i) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
                  ((n : ℝ) ^ p₀ * (1 + ∑ u ∈ Finset.range n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)) -
                    (n : ℝ) ^ p₀ * ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))
            rw [hsplit]; ring
        _ ≤ (∑ i, C * a i * ((b i) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
              (AkraBazziRecurrence.asympBound g a b n - c_low * g (n : ℝ)))) + g (n : ℝ) := by
            gcongr with i
            · exact mul_nonneg hC_nonneg (le_of_lt (L.a_pos i))
            · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (L.b_pos i) p₀))
                (le_of_lt h1_sm_pos)
            · exact (hst_n i).1
        _ = C * (1 - smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n +
              (1 - C * c_low * (1 - smoothingFnPow δ (n : ℝ))) * g (n : ℝ) := by
            have hsum_p : ∑ i, a i * (b i) ^ p₀ = 1 := L.auxRec.sumCoeffsExp_p_eq_one
            have hfactor : (∑ i, C * a i * ((b i) ^ p₀ * (1 - smoothingFnPow δ (n : ℝ)) *
                (AkraBazziRecurrence.asympBound g a b n - c_low * g (n : ℝ)))) =
                C * (1 - smoothingFnPow δ (n : ℝ)) *
                  (AkraBazziRecurrence.asympBound g a b n - c_low * g (n : ℝ)) *
                  ∑ i, a i * (b i) ^ p₀ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hfactor, hsum_p, mul_one]; ring
        _ ≤ C * ((1 - smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n) := by
            have hprod_ge1 : 1 ≤ C * c_low * (1 - smoothingFnPow δ (n : ℝ)) := by
              calc (1 : ℝ) = (2 * c_low⁻¹) * c_low * (1 / 2) := by
                    field_simp [ne_of_gt hc_low_pos]
                _ ≤ C * c_low * (1 - smoothingFnPow δ (n : ℝ)) := by
                    have h1 : 2 * c_low⁻¹ * c_low ≤ C * c_low :=
                      mul_le_mul_of_nonneg_right hC (le_of_lt hc_low_pos)
                    exact mul_le_mul h1 (le_of_lt hhalf) (by norm_num)
                      (mul_nonneg hC_nonneg (le_of_lt hc_low_pos))
            have hrem_nonpos : (1 - C * c_low * (1 - smoothingFnPow δ (n : ℝ))) * g (n : ℝ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hgn_nn
            linarith
  refine h_ind_O.trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hev_half, eventually_gt_atTop 1, L.auxRec.eventually_asympBound_pos]
    with n hhalf hn1 hasymp
  have hsm_pos : 0 < smoothingFnPow δ (n : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) _
  have h1_sm_pos : 0 < 1 - smoothingFnPow δ (n : ℝ) := by linarith
  simp only [Real.norm_eq_abs, one_mul,
    abs_of_pos (mul_pos h1_sm_pos hasymp), abs_of_pos hasymp]
  nlinarith

/-- Inductive lower bound `asympBound g a b = O(T)` under Leighton's condition. -/
theorem isBigO_symm_asympBound : AkraBazziRecurrence.asympBound g a b =O[atTop] T := by
  let δ := L.uniformEps / 2
  have hδ : 0 < δ := half_pos L.uniformEps_pos
  set p₀ := AkraBazziRecurrence.p a b
  have ht_sm : Tendsto (fun n : ℕ => smoothingFnPow δ (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_smoothingFnPow_zero hδ).comp tendsto_natCast_atTop_atTop
  have hev_lt2 : ∀ᶠ n : ℕ in atTop, 1 + smoothingFnPow δ (n : ℝ) < 2 := by
    have : Tendsto (fun n : ℕ => 1 + smoothingFnPow δ (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ht_sm
    exact (tendsto_order.mp this).2 2 one_lt_two
  have h_lead : AkraBazziRecurrence.asympBound g a b =O[atTop]
      fun n : ℕ => (1 + smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 1, L.auxRec.eventually_asympBound_pos] with n hn1 hasymp
    have hsm_pos : 0 < smoothingFnPow δ (n : ℝ) :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) _
    have h1_pos : 0 < 1 + smoothingFnPow δ (n : ℝ) := by linarith
    have hprod_pos :
        0 < (1 + smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n :=
      mul_pos h1_pos hasymp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hasymp, abs_of_pos hprod_pos]
    nlinarith
  refine h_lead.trans ?_
  refine isBigO_nat_atTop_induction_of_eventually_pos ?_ (Eventually.of_forall L.T_pos) ?_
  · filter_upwards [eventually_gt_atTop 1, L.auxRec.eventually_asympBound_pos] with n hn1 hasymp
    have hsm_pos : 0 < smoothingFnPow δ (n : ℝ) :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) _
    exact le_of_lt (mul_pos (by linarith) hasymp)
  · obtain ⟨_, c_high, _, hc_high_pos, hst⟩ := L.eventually_sumTransform_bounds
    obtain ⟨_, _, hsand⟩ := L.eventually_linear_sandwich_r
    filter_upwards [eventually_ge_atTop L.n₀] with n₀ hn₀_ge
    refine ⟨2 * c_high, ?_⟩
    filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 1,
      L.eventually_rpow_p_mul_one_add_ge, hev_lt2, hst, hsand,
      eventually_ge_atTop ⌈(n₀ : ℝ) / L.bHalfMin⌉₊]
      with n hn hn1 hadd_ge hlt2 hst_n hsand_n hn_div C hC h_ih
    have h1_sm_pos : 0 < 1 + smoothingFnPow δ (n : ℝ) := by
      have : 0 < smoothingFnPow δ (n : ℝ) :=
        Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) _
      linarith
    have hgn_nn : 0 ≤ g (n : ℝ) := L.g_nonneg (n : ℝ) (Nat.cast_nonneg n)
    have hn₀_le_r : ∀ i, n₀ ≤ r i n := by
      intro i
      have h1 : (n₀ : ℝ) / L.bHalfMin ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hn_div)
      have h2 : (n₀ : ℝ) ≤ L.bHalfMin * (n : ℝ) := by
        have := (div_le_iff₀ L.bHalfMin_pos).mp h1
        linarith
      exact_mod_cast le_trans h2 (hsand_n i).1
    have hr_lt_n : ∀ i, r i n < n := fun i => L.r_lt_n i n (le_trans hn₀_ge hn)
    have hterm_nn : ∀ u : ℕ, 0 ≤ g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) := fun u =>
      div_nonneg (L.g_nonneg u (Nat.cast_nonneg u)) (Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have hsum_p : ∑ i, a i * (b i) ^ p₀ = 1 := L.auxRec.sumCoeffsExp_p_eq_one
    have hrem_nn : 0 ≤ (C - c_high * (1 + smoothingFnPow δ (n : ℝ))) * g (n : ℝ) := by
      refine mul_nonneg ?_ hgn_nn
      have : c_high * (1 + smoothingFnPow δ (n : ℝ)) ≤ 2 * c_high := by nlinarith
      linarith
    calc (1 + smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n
        ≤ (1 + smoothingFnPow δ (n : ℝ)) * AkraBazziRecurrence.asympBound g a b n +
            (C - c_high * (1 + smoothingFnPow δ (n : ℝ))) * g (n : ℝ) :=
          le_add_of_nonneg_right hrem_nn
      _ = (1 + smoothingFnPow δ (n : ℝ)) *
            (AkraBazziRecurrence.asympBound g a b n - c_high * g (n : ℝ)) *
            (∑ i, a i * (b i) ^ p₀) + C * g (n : ℝ) := by
          rw [hsum_p, mul_one]; ring
      _ = (∑ i, a i * ((b i) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ)) *
            (AkraBazziRecurrence.asympBound g a b n - c_high * g (n : ℝ)))) + C * g (n : ℝ) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i, a i * ((b i) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ)) *
            (AkraBazziRecurrence.asympBound g a b n -
              AkraBazziRecurrence.sumTransform p₀ g (r i n) n))) + C * g (n : ℝ) := by
          gcongr with i
          · exact le_of_lt (L.a_pos i)
          · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (L.b_pos i) p₀))
              (le_of_lt h1_sm_pos)
          · exact (hst_n i).2
      _ = (∑ i, a i * (((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ))) *
            (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))) +
            C * g (n : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          have hsplit : ∑ u ∈ Finset.range n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) =
              (∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)) +
                ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) :=
            (Finset.sum_range_add_sum_Ico _ (le_of_lt (hr_lt_n i))).symm
          rw [AkraBazziRecurrence.asympBound_def', AkraBazziRecurrence.sumTransform_def]
          change a i * ((b i) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ)) *
                ((n : ℝ) ^ p₀ * (1 + ∑ u ∈ Finset.range n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)) -
                  (n : ℝ) ^ p₀ * ∑ u ∈ Finset.Ico (r i n) n, g (u : ℝ) / (u : ℝ) ^ (p₀ + 1))) =
              a i * (((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ))) *
                (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))
          rw [hsplit]; ring
      _ ≤ (∑ i, a i * ((1 + smoothingFnPow δ (r i n : ℝ)) *
            AkraBazziRecurrence.asympBound g a b (r i n))) + C * g (n : ℝ) := by
          refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
          have hsum_nn : 0 ≤ 1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1) :=
            add_nonneg zero_le_one (Finset.sum_nonneg fun u _ => hterm_nn u)
          rw [AkraBazziRecurrence.asympBound_def']
          calc a i * (((b i) ^ p₀ * (n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (n : ℝ))) *
                (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))
              ≤ a i * (((r i n : ℝ) ^ p₀ * (1 + smoothingFnPow δ (r i n : ℝ))) *
                (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hadd_ge i) hsum_nn) (le_of_lt (L.a_pos i))
            _ = a i * ((1 + smoothingFnPow δ (r i n : ℝ)) *
                ((r i n : ℝ) ^ p₀ *
                  (1 + ∑ u ∈ Finset.range (r i n), g (u : ℝ) / (u : ℝ) ^ (p₀ + 1)))) := by ring
      _ ≤ (∑ i, a i * (C * T (r i n))) + C * g (n : ℝ) := by
          refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
          exact mul_le_mul_of_nonneg_left
            (h_ih (r i n) (Finset.mem_Ico.mpr ⟨hn₀_le_r i, hr_lt_n i⟩))
            (le_of_lt (L.a_pos i))
      _ = C * T n := by
          rw [L.h_rec n (le_trans hn₀_ge hn), mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- **Leighton's Generalized Akra–Bazzi Theorem:**
Under `|r_i(n) - b_i n| = O(n / (log n)^(1 + ε_i))` (`ε_i > 0`),
`T ∈ Θ(n^p (1 + ∑_{u < n} g(u) / u^(p + 1)))`. -/
theorem isTheta_asympBound : T =Θ[atTop] AkraBazziRecurrence.asympBound g a b :=
  ⟨L.isBigO_asympBound, L.isBigO_symm_asympBound⟩

/-- Bridge equivalence: `T` has the exact same `Θ`-asymptotics as the canonical floor recurrence
`L.auxRec`. -/
theorem isTheta_canonicalRecFn :
    T =Θ[atTop] canonicalRecFn g a b L.b_pos L.b_lt_one :=
  L.isTheta_asympBound.trans L.auxRec.isTheta_asympBound.symm

/-! ### Continuous Integral-Form & Master Theorem Corollaries Under Leighton Perturbations -/

theorem isTheta_integral_asympBound
    (hint : ∀ u : ℕ, 1 ≤ u →
      IntervalIntegrable (fun x : ℝ => g x / x ^ (AkraBazziRecurrence.p a b + 1))
        volume (u : ℝ) ((u + 1 : ℕ) : ℝ)) :
    T =Θ[atTop] fun n : ℕ =>
      (n : ℝ) ^ AkraBazziRecurrence.p a b *
        (1 + ∫ x in (1 : ℝ)..(n : ℝ), g x / x ^ (AkraBazziRecurrence.p a b + 1)) :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.isTheta_integral_asympBound hint)

theorem isTheta_integral_asympBound_of_continuousOn
    (hg_cont : ContinuousOn g (Set.Ici 1)) :
    T =Θ[atTop] fun n : ℕ =>
      (n : ℝ) ^ AkraBazziRecurrence.p a b *
        (1 + ∫ x in (1 : ℝ)..(n : ℝ), g x / x ^ (AkraBazziRecurrence.p a b + 1)) :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.isTheta_integral_asympBound_of_continuousOn hg_cont)

theorem master_case1_of_summable
    (hsum : Summable (fun u : ℕ => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1))) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case1_of_summable hsum)

theorem master_case1_rpow {t : ℝ} (ht : t < AkraBazziRecurrence.p a b)
    (hg : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case1_rpow ht hg)

theorem master_case1_log_gap {k : ℝ} (hk : k < -1)
    (hg : (fun n : ℕ => g n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case1_log_gap hk hg)

theorem master_case2_polylog {k : ℝ} (hk : -1 < k)
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ (k + 1) :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case2_polylog hk hg)

theorem master_case2_balanced
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log n :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case2_balanced hg)

theorem master_case2_critical_inv_log
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b / Real.log n) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log (Real.log n) :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case2_critical_inv_log hg)

theorem drivingFn_isBigO_T : (fun n : ℕ => g n) =O[atTop] T :=
  L.auxRec.drivingFn_isBigO_T.trans L.isTheta_canonicalRecFn.isBigO_symm

theorem master_case3_rpow_log {t : ℝ} (ht : AkraBazziRecurrence.p a b < t) (k : ℝ)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => g n :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case3_rpow_log ht k hg)

theorem master_case3_rpow {t : ℝ} (ht : AkraBazziRecurrence.p a b < t)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t :=
  L.isTheta_canonicalRecFn.trans (L.auxRec.master_case3_rpow ht hg)

end MainProof

end LeightonAkraBazziRecurrence
