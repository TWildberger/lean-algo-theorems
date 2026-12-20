/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Computability.AkraBazzi.AkraBazzi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.PSeries

/-!
# The Master Theorem (CLRS, Polylogarithmic, and Critical Harmonic Extensions)

This file specializes `AkraBazziRecurrence.isTheta_asympBound` to the **Master Theorem** across
all standard CLRS regimes as well as polylogarithmic (`k > -1`), critical harmonic (`k = -1`,
yielding `Θ(n^p log (log n))`), and log-power Case-1 gap (`k < -1`) driving functions, discharging
the Master Theorem `TODO` in `Mathlib.Computability.AkraBazzi.AkraBazzi`:

* **Akra–Bazzi Exponent Closed Forms & Comparisons:** `p_lt_iff`, `lt_p_iff`, `p_eq_iff`,
  `p_const` (`p = logb (b₀⁻¹) (card α * a₀)`), and `p_unique`.
* **Floor/Ceiling Perturbation Constructors:** `isLittleO_of_isBigO_one`, `dist_nat_div_isLittleO`
  (`n / k`), `dist_nat_add_div_isLittleO` (`(n + d) / k`), and `dist_nat_floor_mul_isLittleO`
  (`⌊b * n⌋₊`).
* **Case 1 (Leaf-dominated):** `master_case1_of_summable`, `master_case1_rpow` (`t < p`), and
  beyond-CLRS `master_case1_log_gap` (`g(n) = O(n^p (log n)^k)` for `k < -1`).
* **Case 2 (Balanced & Polylogarithmic):** `master_case2_polylog` (`g(n) ∈ Θ(n^p (log n)^k)` for
  every real `k > -1` implies `T(n) ∈ Θ(n^p (log n)^(k + 1))`), `master_case2_balanced` (`k = 0`),
  and `master_case2_critical_inv_log` (`k = -1`, `g(n) ∈ Θ(n^p / log n)` implies
  `T(n) ∈ Θ(n^p log (log n))`).
* **Case 3 (Root-dominated):** `drivingFn_isBigO_T`, `master_case3_rpow_log`
  (`g(n) ∈ Θ(n^t (log n)^k)` for `t > p` and any `k : ℝ`), and `master_case3_rpow`.
-/

@[expose] public section

open Finset Real Filter Asymptotics
open scoped Topology

namespace AkraBazziRecurrence

/-- Local congruence helper for `Asymptotics.IsTheta` under `EventuallyEq`. -/
lemma isTheta_congr_eventuallyEq {ι : Type*} {l : Filter ι} {f₁ f₂ g₁ g₂ : ι → ℝ}
    (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) :
    (f₁ =Θ[l] g₁) ↔ (f₂ =Θ[l] g₂) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(isBigO_congr hf hg).mp h1, (isBigO_congr hg hf).mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(isBigO_congr hf hg).mpr h1, (isBigO_congr hg hf).mpr h2⟩⟩

lemma const_isLittleO_of_tendsto_atTop (c : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    (fun _ : ℕ => c) =o[atTop] f := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hf.eventually (eventually_ge_atTop (max 1 (|c| / ε)))] with n hn
  have hf_pos : 0 < f n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn)
  have hdiv : |c| / ε ≤ f n := le_trans (le_max_right _ _) hn
  simp only [Real.norm_eq_abs, abs_of_pos hf_pos]
  have := (div_le_iff₀ hε).mp hdiv
  linarith

/-! ### 1. Akra–Bazzi Exponent Closed Forms & Order Characterizations -/

section Exponent

variable {α : Type*} [Fintype α] [Nonempty α]
variable {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}

/-- Order characterization of the Akra–Bazzi exponent: `p a b < q` iff `∑ i, a i * b i ^ q < 1`. -/
theorem p_lt_iff (R : AkraBazziRecurrence T g a b r) (q : ℝ) :
    AkraBazziRecurrence.p a b < q ↔ ∑ i, a i * (b i) ^ q < 1 := by
  rw [← R.sumCoeffsExp_p_eq_one]
  exact ⟨fun h => R.strictAnti_sumCoeffsExp h,
    fun h => R.strictAnti_sumCoeffsExp.lt_iff_gt.mp h⟩

/-- Order characterization of the Akra–Bazzi exponent: `q < p a b` iff `1 < ∑ i, a i * b i ^ q`. -/
theorem lt_p_iff (R : AkraBazziRecurrence T g a b r) (q : ℝ) :
    q < AkraBazziRecurrence.p a b ↔ 1 < ∑ i, a i * (b i) ^ q := by
  rw [← R.sumCoeffsExp_p_eq_one]
  exact ⟨fun h => R.strictAnti_sumCoeffsExp h,
    fun h => R.strictAnti_sumCoeffsExp.lt_iff_gt.mp h⟩

/-- Equality characterization of the Akra–Bazzi exponent:
`p a b = q` iff `∑ i, a i * b i ^ q = 1`. -/
theorem p_eq_iff (R : AkraBazziRecurrence T g a b r) (q : ℝ) :
    AkraBazziRecurrence.p a b = q ↔ ∑ i, a i * (b i) ^ q = 1 := by
  constructor
  · rintro rfl; exact R.sumCoeffsExp_p_eq_one
  · intro h
    apply R.injective_sumCoeffsExp
    dsimp only
    rw [R.sumCoeffsExp_p_eq_one, h]

/-- Closed-form Akra–Bazzi exponent for `k = Fintype.card α` homogeneous branches of weight `a₀`
and scale factor `b₀ ∈ (0, 1)`: `p = logb (b₀⁻¹) (card α * a₀)`. -/
theorem p_const {a₀ b₀ : ℝ}
    (R : AkraBazziRecurrence T g (fun _ : α => a₀) (fun _ : α => b₀) r) :
    AkraBazziRecurrence.p (fun _ : α => a₀) (fun _ : α => b₀) =
      Real.logb (b₀⁻¹) ((Fintype.card α : ℝ) * a₀) := by
  rw [p_eq_iff R]
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have ha₀ : 0 < a₀ := R.a_pos i₀
  have hb₀ : 0 < b₀ := R.b_pos i₀
  have hb₁ : b₀ < 1 := R.b_lt_one i₀
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : 0 < (Fintype.card α : ℝ) * a₀ := mul_pos hcard ha₀
  have hlogb : Real.log b₀ ≠ 0 := ne_of_lt (Real.log_neg hb₀ hb₁)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.logb, Real.log_inv]
  have hpow : b₀ ^ (Real.log ((Fintype.card α : ℝ) * a₀) / -Real.log b₀) =
      ((Fintype.card α : ℝ) * a₀)⁻¹ := by
    rw [Real.rpow_def_of_pos hb₀]
    have hexp : Real.log b₀ * (Real.log ((Fintype.card α : ℝ) * a₀) / -Real.log b₀) =
        -Real.log ((Fintype.card α : ℝ) * a₀) := by
      field_simp [hlogb]
    rw [hexp, Real.exp_neg, Real.exp_log hprod]
  rw [← mul_assoc, hpow, mul_inv_cancel₀ (ne_of_gt hprod)]

/-- Single-branch (`Unique α`) closed-form Akra–Bazzi exponent:
`p (fun _ => a₀) (fun _ => b₀) = logb (b₀⁻¹) a₀`. -/
theorem p_unique [Unique α] {a₀ b₀ : ℝ}
    (R : AkraBazziRecurrence T g (fun _ : α => a₀) (fun _ : α => b₀) r) :
    AkraBazziRecurrence.p (fun _ : α => a₀) (fun _ : α => b₀) = Real.logb (b₀⁻¹) a₀ := by
  rw [p_const R, Fintype.card_unique, Nat.cast_one, one_mul]

end Exponent

/-! ### 2. Floor & Ceiling Subproblem Perturbation Constructors -/

section Perturbations

/-- Any `O(1)` sequence is `o(n / (log n)^2)`, discharging `AkraBazziRecurrence.dist_r_b`
for all bounded-rounding recurrences (`⌊b n⌋`, `⌈b n⌉`, `(n + d) / k`). -/
theorem isLittleO_of_isBigO_one {f : ℕ → ℝ} (hf : f =O[atTop] fun _ : ℕ => (1 : ℝ)) :
    f =o[atTop] fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2 := by
  refine hf.trans_isLittleO ?_
  have h1 : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] fun x : ℝ => x ^ (1 : ℝ) := by
    simpa using isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one
  have h2 : (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) =o[atTop] fun n : ℕ => (n : ℝ) := by
    have hnat := h1.comp_tendsto tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hnat
  rw [Asymptotics.isLittleO_iff] at h2 ⊢
  intro c hc
  filter_upwards [h2 hc, eventually_gt_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  simp only [Real.norm_eq_abs, abs_one] at hn ⊢
  rw [abs_of_pos hsq_pos, abs_of_pos hn_pos] at hn
  rw [abs_of_pos (div_pos hn_pos hsq_pos), ← mul_div_assoc]
  exact (le_div_iff₀ hsq_pos).mpr (by linarith)

/-- Exact floor division `n / k` (`k ≥ 1`) differs from `(1 / k) * n` by at most `1`,
hence satisfies `dist_r_b`. -/
theorem dist_nat_div_isLittleO (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => ((n / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2 := by
  apply isLittleO_of_isBigO_one
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmod_nat : k * (n / k) + (n % k) = n := Nat.div_add_mod n k
  have hmod_lt : ((n % k : ℕ) : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.mod_lt n (by omega : 0 < k)
  have hn_eq : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
    have hcast : ((k * (n / k) + (n % k) : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hmod_nat
    push_cast at hcast
    linarith
  have hdiff : ((n / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ) = -(((n % k : ℕ) : ℝ) / (k : ℝ)) := by
    rw [hn_eq]
    field_simp [ne_of_gt hk_pos]
    ring
  have hdiv_nonneg : 0 ≤ ((n % k : ℕ) : ℝ) / (k : ℝ) :=
    div_nonneg (Nat.cast_nonneg (n % k)) (le_of_lt hk_pos)
  simp only [Real.norm_eq_abs, abs_one, mul_one, hdiff, abs_neg]
  rw [abs_of_nonneg hdiv_nonneg]
  exact (div_le_one hk_pos).mpr (le_of_lt hmod_lt)

/-- Shifted integer division `(n + d) / k` (`k ≥ 1`, covering ceiling `(n + k - 1) / k`)
satisfies `dist_r_b` against `b = 1 / k`. -/
theorem dist_nat_add_div_isLittleO (k d : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => (((n + d) / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2 := by
  apply isLittleO_of_isBigO_one
  refine IsBigO.of_bound ((d : ℝ) + 1) ?_
  filter_upwards with n
  set rem : ℕ := (n + d) % k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmod_nat : k * ((n + d) / k) + rem = n + d := Nat.div_add_mod (n + d) k
  have hmod_lt : (rem : ℝ) < (k : ℝ) := by
    dsimp [rem]
    exact_mod_cast Nat.mod_lt (n + d) (by omega : 0 < k)
  have hn_eq : (n : ℝ) = (k : ℝ) * (((n + d) / k : ℕ) : ℝ) + (rem : ℝ) - (d : ℝ) := by
    have hcast : ((k * ((n + d) / k) + rem : ℕ) : ℝ) = ((n + d : ℕ) : ℝ) :=
      congrArg Nat.cast hmod_nat
    push_cast at hcast
    linarith
  have hdiff : (((n + d) / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ) =
      ((d : ℝ) - (rem : ℝ)) / (k : ℝ) := by
    rw [hn_eq]
    field_simp [ne_of_gt hk_pos]
    ring
  simp only [Real.norm_eq_abs, abs_one, mul_one, hdiff]
  rw [abs_div, abs_of_pos hk_pos]
  have habs : |(d : ℝ) - (rem : ℝ)| ≤ (d : ℝ) + (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h2 : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
    rw [abs_le]
    constructor <;> linarith
  calc |(d : ℝ) - (rem : ℝ)| / (k : ℝ)
      ≤ ((d : ℝ) + (k : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right habs (le_of_lt hk_pos)
    _ = (d : ℝ) / (k : ℝ) + 1 := by field_simp [ne_of_gt hk_pos]
    _ ≤ (d : ℝ) / 1 + 1 := by
        have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        gcongr
    _ = (d : ℝ) + 1 := by ring

/-- Real-scaled floor subproblem `⌊b * n⌋₊` (`0 ≤ b`) satisfies `dist_r_b`. -/
theorem dist_nat_floor_mul_isLittleO {b : ℝ} (hb : 0 ≤ b) :
    (fun n : ℕ => ((⌊b * (n : ℝ)⌋₊ : ℕ) : ℝ) - b * (n : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2 := by
  apply isLittleO_of_isBigO_one
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  have hbn : 0 ≤ b * (n : ℝ) := by positivity
  have h1 : (⌊b * (n : ℝ)⌋₊ : ℝ) ≤ b * (n : ℝ) := Nat.floor_le hbn
  have h2 : b * (n : ℝ) < (⌊b * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (b * (n : ℝ))
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  rw [abs_le]
  constructor <;> linarith

end Perturbations

/-! ### 3. Discrete Asymptotic Sum Engine via Mean-Value Telescoping -/

section DiscreteSums

/-- Helper: telescoping sum `∑ u ∈ Finset.Ico m n, (F (u + 1) - F u) = F n - F m` for `m ≤ n`. -/
lemma sum_Ico_sub_succ (F : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ u ∈ Finset.Ico m n, (F (u + 1) - F u) = F n - F m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    ring

/-- Mean-value step for `(log x)^(k + 1) / (k + 1)` on `[u, u + 1]` (`u ≥ 2`):
for every real `k ≠ -1`, using `u + 1 ≤ u^2 ⇒ log c ≤ 2 * log u`, bounds the discrete
increment above and below by constant multiples of `(log u)^k / u`. -/
lemma mvt_log_rpow_step (k : ℝ) (hk : k ≠ -1) {u : ℕ} (hu : 2 ≤ u) :
    (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) ≤
      (Real.log ((u + 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1) -
        (Real.log (u : ℝ)) ^ (k + 1) / (k + 1) ∧
    (Real.log ((u + 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1) -
        (Real.log (u : ℝ)) ^ (k + 1) / (k + 1) ≤
      max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
  let F : ℝ → ℝ := fun x => (Real.log x) ^ (k + 1) / (k + 1)
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
  have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have hk1 : k + 1 ≠ 0 := by intro h; apply hk; linarith
  have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ),
      HasDerivAt F ((Real.log x) ^ k / x) x := by
    intro x hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
    have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx_pos)
    have hd2 : HasDerivAt (fun y : ℝ => y ^ (k + 1)) ((k + 1) * (Real.log x) ^ (k + 1 - 1))
        (Real.log x) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlog_pos))
    have hd3 : HasDerivAt F (((k + 1) * (Real.log x) ^ (k + 1 - 1) * x⁻¹) / (k + 1)) x :=
      (hd2.comp x hd1).div_const (k + 1)
    have hval : ((k + 1) * (Real.log x) ^ (k + 1 - 1) * x⁻¹) / (k + 1) =
        (Real.log x) ^ k / x := by
      have hsub : k + 1 - 1 = k := by ring
      rw [hsub]
      field_simp [hk1, ne_of_gt hx_pos]
    rwa [hval] at hd3
  have hcont : ContinuousOn F (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun x => (Real.log x) ^ k / x)
    hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
  rw [hlen, div_one] at hc_eq
  change (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) ≤
      F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) ∧
    F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) ≤ max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
  rw [← hc_eq]
  have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
  have hc_le_2u : c ≤ 2 * (u : ℝ) := by
    have : ((u + 1 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      rw [hu1_eq]; exact_mod_cast (by omega : u + 1 ≤ 2 * u)
    exact le_trans (le_of_lt hc_mem.2) this
  have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    nlinarith
  have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
  have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c :=
    Real.log_le_log hu_pos (le_of_lt hc_mem.1)
  have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
    calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
      _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_c_pos : 0 < Real.log c := lt_of_lt_of_le hlog_u_pos hlog_c_ge
  have hrpow_bounds :
      min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k ≤ (Real.log c) ^ k ∧
      (Real.log c) ^ k ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by
    rcases le_or_gt 0 k with hk_nonneg | hk_neg
    · constructor
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ 1 * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_left _ _
          _ = (Real.log (u : ℝ)) ^ k := one_mul _
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow (le_of_lt hlog_u_pos) hlog_c_ge hk_nonneg
      · calc (Real.log c) ^ k ≤ (2 * Real.log (u : ℝ)) ^ k :=
              Real.rpow_le_rpow (le_of_lt hlog_c_pos) hlog_c_le hk_nonneg
          _ = (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k :=
              Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)
          _ ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by gcongr; exact le_max_right _ _
    · constructor
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_right _ _
          _ = (2 * Real.log (u : ℝ)) ^ k :=
              (Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)).symm
          _ ≤ (Real.log c) ^ k :=
              Real.rpow_le_rpow_of_nonpos hlog_c_pos hlog_c_le (le_of_lt hk_neg)
      · calc (Real.log c) ^ k ≤ (Real.log (u : ℝ)) ^ k :=
              Real.rpow_le_rpow_of_nonpos hlog_u_pos hlog_c_ge (le_of_lt hk_neg)
          _ = 1 * (Real.log (u : ℝ)) ^ k := (one_mul _).symm
          _ ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by gcongr; exact le_max_left _ _
  constructor
  · have hc_inv : 1 / (2 * (u : ℝ)) ≤ 1 / c := one_div_le_one_div_of_le hc_pos hc_le_2u
    have hmin_nonneg : 0 ≤ min 1 ((2 : ℝ) ^ k) :=
      le_min zero_le_one (Real.rpow_nonneg zero_le_two k)
    calc (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
        = (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) * (1 / (2 * (u : ℝ))) := by ring
      _ ≤ (Real.log c) ^ k * (1 / c) :=
          mul_le_mul hrpow_bounds.1 hc_inv (by positivity)
            (Real.rpow_nonneg (le_of_lt hlog_c_pos) k)
      _ = (Real.log c) ^ k / c := by ring
  · have hc_inv : 1 / c ≤ 1 / (u : ℝ) := one_div_le_one_div_of_le hu_pos (le_of_lt hc_mem.1)
    calc (Real.log c) ^ k / c = (Real.log c) ^ k * (1 / c) := by ring
      _ ≤ (max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) * (1 / (u : ℝ)) :=
          mul_le_mul hrpow_bounds.2 hc_inv (by positivity)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity))
      _ = max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by ring

/-- For every `k < -1`, the logarithmic series `∑ u, (log u)^k / u` converges. -/
theorem summable_log_rpow_div_of_lt_neg_one {k : ℝ} (hk : k < -1) :
    Summable (fun u : ℕ => (Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
  have hk_ne : k ≠ -1 := by linarith
  have hk1_neg : k + 1 < 0 := by linarith
  let c_min : ℝ := min 1 ((2 : ℝ) ^ k) / 2
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    have : 0 < min 1 ((2 : ℝ) ^ k) := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two k)
    linarith
  suffices hshift : Summable (fun m : ℕ => (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ)) by
    exact (summable_nat_add_iff 2).mp hshift
  refine summable_of_sum_range_le (c := -((Real.log (2 : ℝ)) ^ (k + 1) / (k + 1)) / c_min)
    (fun m => ?_) (fun N => ?_)
  · have hm2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
    have hlog_pos : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos hm2
    positivity
  · let F : ℕ → ℝ := fun u => (Real.log (u : ℝ)) ^ (k + 1) / (k + 1)
    have hsum_bound : c_min * ∑ m ∈ Finset.range N,
        (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ) ≤ F (N + 2) - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.range N, c_min * ((Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ))
          ≤ ∑ m ∈ Finset.range N, (F (m + 2 + 1) - F (m + 2)) := by
            gcongr with m _
            exact (mvt_log_rpow_step k hk_ne (u := m + 2) (by omega)).1
        _ = ∑ u ∈ Finset.Ico 2 (N + 2), (F (u + 1) - F u) := by
            rw [← Finset.sum_Ico_add' (fun u => F (u + 1) - F u) 0 N 2]
            simp
        _ = F (N + 2) - F 2 := sum_Ico_sub_succ F (by omega)
    have hFN_nonpos : F (N + 2) ≤ 0 := by
      dsimp [F]
      have hlog_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N + 2))
      exact div_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (le_of_lt hlog_pos) _) (le_of_lt hk1_neg)
    have hle : c_min * ∑ m ∈ Finset.range N,
        (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ) ≤ -F 2 := by linarith
    exact (le_div_iff₀' hc_min_pos).mpr hle

/-- For every real `k > -1`, `∑_{u < n} (log u)^k / u = Θ((log n)^(k + 1))`. -/
theorem isTheta_sum_log_rpow_div {k : ℝ} (hk : -1 < k) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ)) =Θ[atTop]
      fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
  have hk_ne : k ≠ -1 := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  let F : ℕ → ℝ := fun u => (Real.log (u : ℝ)) ^ (k + 1) / (k + 1)
  let c_min : ℝ := min 1 ((2 : ℝ) ^ k) / 2
  let c_max : ℝ := max 1 ((2 : ℝ) ^ k)
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    have : 0 < min 1 ((2 : ℝ) ^ k) := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two k)
    linarith
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S2 : ℝ := ∑ u ∈ Finset.range 2, (Real.log (u : ℝ)) ^ k / (u : ℝ)
  have h_tendsto : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1)) atTop atTop :=
    (tendsto_rpow_atTop hk1_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  constructor
  · refine IsBigO.of_bound (|S2| + 1 / ((k + 1) * c_min)) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hpow_ge1
    have hsplit : ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) =
        S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ hn).symm
    have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      refine Finset.sum_nonneg fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have hlog_pos : 0 < Real.log (u : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      positivity
    have hIco_ub : c_min * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤
        F n - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ Finset.Ico 2 n, c_min * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
          ≤ ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := by
            gcongr with u hu
            rw [Finset.mem_Ico] at hu
            exact (mvt_log_rpow_step k hk_ne hu.1).1
        _ = F n - F 2 := sum_Ico_sub_succ F hn
    have hF2_nonneg : 0 ≤ F 2 := by
      dsimp [F]
      have : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
      positivity
    have hIco_le : ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤
        (1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by
      have h1 : ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤ F n / c_min :=
        (le_div_iff₀' hc_min_pos).mpr (by linarith)
      calc ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)
          ≤ F n / c_min := h1
        _ = (1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by
          dsimp [F]
          rw [div_div, one_div_mul_eq_div]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hpow_ge1), hsplit]
    have hS2_mul : |S2| ≤ |S2| * (Real.log (n : ℝ)) ^ (k + 1) :=
      le_mul_of_one_le_right (abs_nonneg S2) hpow_ge1
    calc |S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)|
        ≤ |S2| + |∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)| := abs_add_le _ _
      _ = |S2| + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
          rw [abs_of_nonneg hIco_nonneg]
      _ ≤ (|S2| + 1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by linarith
  · refine IsBigO.of_bound (2 * (k + 1) * c_max) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop
        (max 1 (2 * ((Real.log (2 : ℝ)) ^ (k + 1) + (k + 1) * c_max * |S2|))))] with n hn hlarge
    have hpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (k + 1) := le_trans (le_max_left _ _) hlarge
    have hpow_pos : 0 < (Real.log (n : ℝ)) ^ (k + 1) := lt_of_lt_of_le zero_lt_one hpow_ge1
    have hlarge2 : 2 * ((Real.log (2 : ℝ)) ^ (k + 1) + (k + 1) * c_max * |S2|) ≤
        (Real.log (n : ℝ)) ^ (k + 1) := le_trans (le_max_right _ _) hlarge
    have hsplit : ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) =
        S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ hn).symm
    have hIco_lb : F n - F 2 ≤
        c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      rw [Finset.mul_sum]
      calc F n - F 2 = ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) :=
            (sum_Ico_sub_succ F hn).symm
        _ ≤ ∑ u ∈ Finset.Ico 2 n, c_max * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
            gcongr with u hu
            rw [Finset.mem_Ico] at hu
            exact (mvt_log_rpow_step k hk_ne hu.1).2
    have hdiff : (k + 1) * (F n - F 2) =
        (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1) := by
      dsimp [F]; field_simp [ne_of_gt hk1_pos]
    have hneg_S2 : -|S2| ≤ S2 := neg_abs_le S2
    have hstep1 : (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1) ≤
        (k + 1) * c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1)
          = (k + 1) * (F n - F 2) := hdiff.symm
        _ ≤ (k + 1) * (c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hIco_lb (le_of_lt hk1_pos)
        _ = (k + 1) * c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by ring
    have hkc_pos : 0 < (k + 1) * c_max := mul_pos hk1_pos hc_max_pos
    have hS2_term : -((k + 1) * c_max * |S2|) ≤ (k + 1) * c_max * S2 := by
      have := mul_le_mul_of_nonneg_left hneg_S2 (le_of_lt hkc_pos)
      linarith
    have hfull_bound : (Real.log (n : ℝ)) ^ (k + 1) ≤
        (2 * (k + 1) * c_max) * ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      rw [hsplit]
      linarith
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      by_contra hneg
      push Not at hneg
      have : (2 * (k + 1) * c_max) * ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    simp only [Real.norm_eq_abs, abs_of_pos hpow_pos, abs_of_nonneg hsum_nonneg]
    exact hfull_bound

/-- At the critical harmonic-logarithmic boundary `k = -1`,
`∑_{u < n} 1 / (u * log u) = Θ(log (log n))`. -/
theorem isTheta_sum_inv_mul_log :
    (fun n : ℕ => ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ))) =Θ[atTop]
      fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
  let F : ℕ → ℝ := fun u => Real.log (Real.log (u : ℝ))
  have hS2_zero : ∑ u ∈ Finset.range 2, 1 / ((u : ℝ) * Real.log (u : ℝ)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hstep : ∀ {u : ℕ}, 2 ≤ u →
      (1 / 4 : ℝ) * (1 / ((u : ℝ) * Real.log (u : ℝ))) ≤ F (u + 1) - F u ∧
      F (u + 1) - F u ≤ 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
    intro u hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
    have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    let G : ℝ → ℝ := fun x => Real.log (Real.log x)
    have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ),
        HasDerivAt G (1 / (x * Real.log x)) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx_pos)
      have hd2 : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) :=
        Real.hasDerivAt_log (ne_of_gt hlog_pos)
      have hd3 : HasDerivAt G ((Real.log x)⁻¹ * x⁻¹) x := hd2.comp x hd1
      have hval : (Real.log x)⁻¹ * x⁻¹ = 1 / (x * Real.log x) := by
        field_simp [ne_of_gt hx_pos, ne_of_gt hlog_pos]
      rwa [hval] at hd3
    have hcont : ContinuousOn G (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G (fun x => 1 / (x * Real.log x))
      hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
    rw [hlen, div_one] at hc_eq
    have hFG : F (u + 1) - F u = 1 / (c * Real.log c) := hc_eq.symm
    rw [hFG]
    have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
    have hc_le_2u : c ≤ 2 * (u : ℝ) := by
      rw [hu1_eq] at hc_mem
      have : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : u + 1 ≤ 2 * u)
      linarith [hc_mem.2]
    have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      nlinarith
    have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
    have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c := Real.log_le_log hu_pos (le_of_lt hc_mem.1)
    have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
      calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
        _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
    constructor
    · have hprod_le : c * Real.log c ≤ 4 * ((u : ℝ) * Real.log (u : ℝ)) := by
        calc c * Real.log c ≤ (2 * (u : ℝ)) * (2 * Real.log (u : ℝ)) :=
              mul_le_mul hc_le_2u hlog_c_le (le_trans (le_of_lt hlog_u_pos) hlog_c_ge)
                (by positivity)
          _ = 4 * ((u : ℝ) * Real.log (u : ℝ)) := by ring
      have := one_div_le_one_div_of_le
        (mul_pos hc_pos (lt_of_lt_of_le hlog_u_pos hlog_c_ge)) hprod_le
      linarith [show (1 : ℝ) / (4 * ((u : ℝ) * Real.log (u : ℝ))) =
          (1 / 4) * (1 / ((u : ℝ) * Real.log (u : ℝ))) by ring]
    · apply one_div_le_one_div_of_le (mul_pos hu_pos hlog_u_pos)
      exact mul_le_mul (le_of_lt hc_mem.1) hlog_c_ge (le_of_lt hlog_u_pos) (le_of_lt hc_pos)
  have h_tendsto : Tendsto (fun n : ℕ => F n) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  constructor
  · refine IsBigO.of_bound (4 + 4 * |F 2|) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hFn_ge1
    have hsplit : ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) =
        ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hn, hS2_zero, zero_add]
    have hIco_ub : (1 / 4 : ℝ) * ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) ≤
        F n - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ Finset.Ico 2 n, (1 / 4 : ℝ) * (1 / ((u : ℝ) * Real.log (u : ℝ)))
          ≤ ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := by
            gcongr with u hu
            rw [Finset.mem_Ico] at hu
            exact (hstep hu.1).1
        _ = F n - F 2 := sum_Ico_sub_succ F hn
    have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      refine Finset.sum_nonneg fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      positivity
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hFn_ge1), hsplit, abs_of_nonneg hIco_nonneg]
    have hneg_F2 : -F 2 ≤ |F 2| := neg_le_abs (F 2)
    have habs_Fn : |F 2| ≤ |F 2| * F n := le_mul_of_one_le_right (abs_nonneg _) hFn_ge1
    linarith
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop (max 1 (2 * F 2)))] with n hn hFn
    have hFn_ge1 : 1 ≤ F n := le_trans (le_max_left _ _) hFn
    have hFn_ge2F2 : 2 * F 2 ≤ F n := le_trans (le_max_right _ _) hFn
    have hsplit : ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) =
        ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hn, hS2_zero, zero_add]
    have hIco_lb : F n - F 2 ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      calc F n - F 2 = ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := (sum_Ico_sub_succ F hn).symm
        _ ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
            gcongr with u hu
            rw [Finset.mem_Ico] at hu
            exact (hstep hu.1).2
    have hsum_ge : F n / 2 ≤ ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [hsplit]; linarith
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hFn_ge1),
      abs_of_nonneg (le_trans (by linarith) hsum_ge)]
    linarith

/-- Root-dominated sum estimate: for every `δ > 0` and every `k : ℝ`,
`∑_{u < n} u^(δ - 1) * (log u)^k = O(n^δ * (log n)^k)`. -/
theorem isBigO_sum_rpow_mul_log_rpow {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
  let F : ℝ → ℝ := fun x => x ^ δ * (Real.log x) ^ k / δ
  obtain ⟨u₀, hu₀_ge2, hu₀_log⟩ :
      ∃ u₀ : ℕ, 2 ≤ u₀ ∧ 2 * |k| / δ + 1 ≤ Real.log (u₀ : ℝ) := by
    have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * |k| / δ + 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
    exact ⟨max N 2, le_max_right _ _, hN (max N 2) (le_max_left _ _)⟩
  let c_low : ℝ := (1 / 2) * min 1 ((2 : ℝ) ^ (δ - 1)) * min 1 ((2 : ℝ) ^ k)
  have hc_low_pos : 0 < c_low := by
    dsimp [c_low]
    have h1 : 0 < min 1 ((2 : ℝ) ^ (δ - 1)) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    have h2 : 0 < min 1 ((2 : ℝ) ^ k) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    positivity
  have hstep : ∀ {u : ℕ}, u₀ ≤ u →
      c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) ≤
        F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) := by
    intro u hu
    have hu2 : 2 ≤ u := le_trans hu₀_ge2 hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
    have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    let F' : ℝ → ℝ := fun x =>
      x ^ (δ - 1) * (Real.log x) ^ k * (1 + k / (δ * Real.log x))
    have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ), HasDerivAt F (F' x) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hd_pow : HasDerivAt (fun y : ℝ => y ^ δ) (δ * x ^ (δ - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx_pos))
      have hd_log : HasDerivAt (fun y : ℝ => (Real.log y) ^ k)
          (k * (Real.log x) ^ (k - 1) * x⁻¹) x := by
        have h1 : HasDerivAt (fun z : ℝ => z ^ k) (k * (Real.log x) ^ (k - 1)) (Real.log x) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlog_pos))
        exact h1.comp x (Real.hasDerivAt_log (ne_of_gt hx_pos))
      have hd_mul : HasDerivAt F
          ((δ * x ^ (δ - 1) * (Real.log x) ^ k +
            x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)) / δ) x :=
        (hd_pow.mul hd_log).div_const δ
      have hval : (δ * x ^ (δ - 1) * (Real.log x) ^ k +
            x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)) / δ = F' x := by
        dsimp [F']
        have hlog_pow : (Real.log x) ^ k = (Real.log x) ^ (k - 1) * Real.log x := by
          rw [← Real.rpow_add_one (ne_of_gt hlog_pos) (k - 1)]
          ring_nf
        have hx_pow : x ^ δ * x⁻¹ = x ^ (δ - 1) := by
          rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos, sub_eq_add_neg]
        have hterm : x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹) =
            k * x ^ (δ - 1) * (Real.log x) ^ (k - 1) := by
          calc x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)
              = k * (x ^ δ * x⁻¹) * (Real.log x) ^ (k - 1) := by ring
            _ = k * x ^ (δ - 1) * (Real.log x) ^ (k - 1) := by rw [hx_pow]
        rw [hterm, hlog_pow]
        field_simp [ne_of_gt hδ, ne_of_gt hlog_pos]
      rwa [hval] at hd_mul
    have hcont : ContinuousOn F (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F'
      hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
    rw [hlen, div_one] at hc_eq
    rw [← hc_eq]
    dsimp [F']
    have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
    have hc_le_2u : c ≤ 2 * (u : ℝ) := by
      rw [hu1_eq] at hc_mem
      have : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : u + 1 ≤ 2 * u)
      linarith [hc_mem.2]
    have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
      nlinarith
    have hlog_u_ge : 2 * |k| / δ + 1 ≤ Real.log (u : ℝ) :=
      le_trans hu₀_log (Real.log_le_log (by positivity) (by exact_mod_cast hu))
    have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
    have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c :=
      Real.log_le_log hu_pos (le_of_lt hc_mem.1)
    have hlog_c_pos : 0 < Real.log c := lt_of_lt_of_le hlog_u_pos hlog_c_ge
    have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
      calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
        _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
    have hfactor : (1 / 2 : ℝ) ≤ 1 + k / (δ * Real.log c) := by
      have habs_le : |k| / (δ * Real.log c) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos hδ hlog_c_pos) zero_lt_two]
        have h1 : 2 * |k| ≤ δ * Real.log (u : ℝ) := by
          have := (div_le_iff₀ hδ).mp (by linarith : 2 * |k| / δ ≤ Real.log (u : ℝ))
          linarith
        have h2 : δ * Real.log (u : ℝ) ≤ δ * Real.log c :=
          mul_le_mul_of_nonneg_left hlog_c_ge (le_of_lt hδ)
        linarith
      have hneg : -( |k| / (δ * Real.log c) ) ≤ k / (δ * Real.log c) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (neg_abs_le k) (by positivity)
      linarith
    have hc_pow : min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1) ≤ c ^ (δ - 1) := by
      rcases le_or_gt 0 (δ - 1) with hge | hlt
      · calc min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)
            ≤ 1 * (u : ℝ) ^ (δ - 1) := by gcongr; exact min_le_left _ _
          _ = (u : ℝ) ^ (δ - 1) := one_mul _
          _ ≤ c ^ (δ - 1) := Real.rpow_le_rpow (le_of_lt hu_pos) (le_of_lt hc_mem.1) hge
      · calc min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)
            ≤ (2 : ℝ) ^ (δ - 1) * (u : ℝ) ^ (δ - 1) := by gcongr; exact min_le_right _ _
          _ = (2 * (u : ℝ)) ^ (δ - 1) := (Real.mul_rpow zero_le_two (le_of_lt hu_pos)).symm
          _ ≤ c ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hc_pos hc_le_2u (le_of_lt hlt)
    have hlog_pow : min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k ≤ (Real.log c) ^ k := by
      rcases le_or_gt 0 k with hge | hlt
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ 1 * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_left _ _
          _ = (Real.log (u : ℝ)) ^ k := one_mul _
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow (le_of_lt hlog_u_pos) hlog_c_ge hge
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_right _ _
          _ = (2 * Real.log (u : ℝ)) ^ k := (Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)).symm
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow_of_nonpos hlog_c_pos hlog_c_le (le_of_lt hlt)
    have hprod12 :
        (min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)) *
          (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) ≤
          c ^ (δ - 1) * (Real.log c) ^ k :=
      mul_le_mul hc_pow hlog_pow
        (mul_nonneg (le_min zero_le_one (by positivity)) (by positivity))
        (Real.rpow_nonneg (le_of_lt hc_pos) _)
    calc c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k)
        = ((min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)) *
            (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k)) * (1 / 2) := by
          dsimp [c_low]; ring
      _ ≤ (c ^ (δ - 1) * (Real.log c) ^ k) * (1 + k / (δ * Real.log c)) :=
          mul_le_mul hprod12 hfactor (by norm_num) (by positivity)
  let Su₀ : ℝ := ∑ u ∈ Finset.range u₀, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
  have h_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) atTop atTop := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (-k) (half_pos hδ)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
      filter_upwards [hlo.eventuallyLE, eventually_ge_atTop 2] with n hn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      simp only [Function.comp_def, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
        abs_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))] at hn
      have hinv : 1 ≤ (n : ℝ) ^ (δ / 2) * (Real.log (n : ℝ)) ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (le_of_lt hlog_pos) k)
        rw [← Real.rpow_add hlog_pos (-k) k, neg_add_cancel, Real.rpow_zero] at h1
        exact h1
      calc (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (δ / 2) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (δ / 2) * ((n : ℝ) ^ (δ / 2) * (Real.log (n : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) * (Real.log (n : ℝ)) ^ k := by ring
        _ = (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    exact tendsto_atTop_mono' atTop hev
      ((tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop)
  refine IsBigO.of_bound (|Su₀| + 1 / (δ * c_low)) ?_
  filter_upwards [eventually_ge_atTop u₀,
    h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hge1
  have hsplit : ∑ u ∈ Finset.range n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k =
      Su₀ + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k :=
    (Finset.sum_range_add_sum_Ico _ hn).symm
  have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k := by
    refine Finset.sum_nonneg fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    have hu2 : 2 ≤ u := le_trans hu₀_ge2 hu.1
    have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hIco_ub : c_low * ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
      F (n : ℝ) - F (u₀ : ℝ) := by
    rw [Finset.mul_sum]
    let FN : ℕ → ℝ := fun m => F (m : ℝ)
    calc ∑ u ∈ Finset.Ico u₀ n, c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k)
        ≤ ∑ u ∈ Finset.Ico u₀ n, (FN (u + 1) - FN u) := by
          gcongr with u hu
          rw [Finset.mem_Ico] at hu
          exact hstep hu.1
      _ = FN n - FN u₀ := sum_Ico_sub_succ FN hn
  have hFu₀_nonneg : 0 ≤ F (u₀ : ℝ) := by
    dsimp [F]
    have hlog_pos : 0 < Real.log (u₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < u₀))
    have hu₀_pos : (0 : ℝ) < (u₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hIco_le : ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
      (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
    have h1 : ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
        F (n : ℝ) / c_low := (le_div_iff₀' hc_low_pos).mpr (by linarith)
    calc ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
        ≤ F (n : ℝ) / c_low := h1
      _ = (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
          dsimp [F]
          rw [div_div, one_div_mul_eq_div]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hge1), hsplit]
  calc |Su₀ + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k|
      ≤ |Su₀| + |∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k| :=
          abs_add_le _ _
    _ = |Su₀| + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k := by
          rw [abs_of_nonneg hIco_nonneg]
    _ ≤ |Su₀| * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) +
          (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg Su₀) hge1
    _ = (|Su₀| + 1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by ring

end DiscreteSums

/-! ### 4. The Master Theorem Across All Regimes (Cases 1, 1b, 2, 2b, and 3) -/

section MasterCases

variable {α : Type*} [Fintype α] [Nonempty α]
variable {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}

/-- Helper: bridges `IsBigO` on non-negative terms to `1 + ∑_{u < n} φ u`. -/
lemma sum_range_isBigO_of_term_isBigO {f φ : ℕ → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hφ_nonneg : ∀ u, 0 ≤ φ u)
    (hO : f =O[atTop] φ) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, f u) =O[atTop]
      fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, φ u := by
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let S0 : ℝ := ∑ u ∈ Finset.range N, f u
  refine IsBigO.of_bound (S0 + C) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsum_f_nonneg : 0 ≤ ∑ u ∈ Finset.range n, f u :=
    Finset.sum_nonneg fun u _ => hf_nonneg u
  have hsum_φ_nonneg : 0 ≤ ∑ u ∈ Finset.range n, φ u :=
    Finset.sum_nonneg fun u _ => hφ_nonneg u
  simp only [Real.norm_eq_abs, abs_of_nonneg hsum_f_nonneg,
    abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + ∑ u ∈ Finset.range n, φ u)]
  rw [← Finset.sum_range_add_sum_Ico f hn]
  have hIco_le_range : ∑ u ∈ Finset.Ico N n, φ u ≤ ∑ u ∈ Finset.range n, φ u :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2)
      (fun u _ _ => hφ_nonneg u)
  have hIco : ∑ u ∈ Finset.Ico N n, f u ≤ C * ∑ u ∈ Finset.range n, φ u := by
    calc ∑ u ∈ Finset.Ico N n, f u
        ≤ ∑ u ∈ Finset.Ico N n, C * φ u := by
          gcongr with u hu
          rw [Finset.mem_Ico] at hu
          have h := hN u hu.1
          simp only [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg u),
            abs_of_nonneg (hφ_nonneg u)] at h
          exact h
      _ = C * ∑ u ∈ Finset.Ico N n, φ u := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ∑ u ∈ Finset.range n, φ u := mul_le_mul_of_nonneg_left hIco_le_range (le_of_lt hC_pos)
  have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun u _ => hf_nonneg u
  nlinarith

/-- **Master Theorem — Case 1 (General Summable-Tail Form):**
Whenever `∑ u, g(u) / u^(p + 1)` converges, `T(n) ∈ Θ(n^p)`. -/
theorem master_case1_of_summable (R : AkraBazziRecurrence T g a b r)
    (hsum : Summable (fun u : ℕ => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1))) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  refine R.isTheta_asympBound.trans ?_
  have hterm_nonneg : ∀ u : ℕ, 0 ≤ g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := by
    intro u
    exact div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  let M : ℝ := 1 + ∑' u : ℕ, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  constructor
  · refine IsBigO.of_bound M ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    have hpart_le : ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        ∑' u : ℕ, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      hsum.sum_le_tsum (Finset.range n) (fun u _ => hterm_nonneg u)
    have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos hasymp_pos, abs_of_pos hp_pos, AkraBazziRecurrence.asympBound_def']
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b *
          (1 + ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1))
        ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b * M := by
          dsimp [M]; gcongr
      _ = M * (n : ℝ) ^ AkraBazziRecurrence.p a b := mul_comm _ _
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n,
        g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      Finset.sum_nonneg fun u _ => hterm_nonneg u
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_pos hasymp_pos, abs_of_pos hp_pos, AkraBazziRecurrence.asympBound_def']
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b
        = (n : ℝ) ^ AkraBazziRecurrence.p a b * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b *
            (1 + ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)) := by
          gcongr; linarith

/-- **Master Theorem — Case 1 (CLRS Polynomial-Gap Form):**
If `g(n) = O(n^t)` with `t < p a b`, then `T(n) ∈ Θ(n^(p a b))`. -/
theorem master_case1_rpow (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : t < AkraBazziRecurrence.p a b)
    (hg : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  apply master_case1_of_summable R
  have hexp : 1 < AkraBazziRecurrence.p a b + 1 - t := by linarith
  have hpseries : Summable (fun u : ℕ => ((u : ℝ) ^ (AkraBazziRecurrence.p a b + 1 - t))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hexp
  obtain ⟨C, hC_pos, hC⟩ := hg.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  rw [← summable_nat_add_iff (max N 1)]
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((hpseries.comp_injective (add_left_injective (max N 1))).mul_left C)
  · exact div_nonneg (R.g_nonneg _ (by positivity)) (by positivity)
  · dsimp only [Function.comp_def]
    set u := m + max N 1
    have hu_ge_N : N ≤ u := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hu_ge_1 : 1 ≤ u := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgu := hN u hu_ge_N
    simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
      abs_of_pos (Real.rpow_pos_of_pos hu_pos t)] at hgu
    calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
        ≤ (C * (u : ℝ) ^ t) / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := by gcongr
      _ = C * ((u : ℝ) ^ t * ((u : ℝ) ^ (-(AkraBazziRecurrence.p a b + 1)))) := by
          rw [Real.rpow_neg (le_of_lt hu_pos)]; ring
      _ = C * (u : ℝ) ^ (t - (AkraBazziRecurrence.p a b + 1)) := by
          rw [← Real.rpow_add hu_pos, sub_eq_add_neg]
      _ = C * ((u : ℝ) ^ (AkraBazziRecurrence.p a b + 1 - t))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hu_pos)]
          congr 2; ring

/-- **Master Theorem — Case 1b (Beyond-CLRS Log-Power Gap `k < -1`):**
If `g(n) = O(n^(p a b) * (log n)^k)` for `k < -1` (e.g. `Θ(n^p / (log n)^2)`),
then `T(n) ∈ Θ(n^(p a b))`. -/
theorem master_case1_log_gap (R : AkraBazziRecurrence T g a b r) {k : ℝ} (hk : k < -1)
    (hg : (fun n : ℕ => g n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  apply master_case1_of_summable R
  have hlog_sum := summable_log_rpow_div_of_lt_neg_one hk
  obtain ⟨C, hC_pos, hC⟩ := hg.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  rw [← summable_nat_add_iff (max N 2)]
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((hlog_sum.comp_injective (add_left_injective (max N 2))).mul_left C)
  · exact div_nonneg (R.g_nonneg _ (by positivity)) (by positivity)
  · dsimp only [Function.comp_def]
    set u := m + max N 2
    have hu_ge_N : N ≤ u := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hu_ge_2 : 2 ≤ u := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hgu := hN u hu_ge_N
    simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hlog_pos k))] at hgu
    calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
        ≤ (C * ((u : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log u) ^ k)) /
            ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
          rw [Real.rpow_add_one (ne_of_gt hu_pos)]
          gcongr
      _ = C * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
          have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos hu_pos _)
          field_simp [hp_ne, ne_of_gt hu_pos]

/-- **Master Theorem — Case 2 (General Polylogarithmic Form for All Real `k > -1`):**
If `g(n) ∈ Θ(n^(p a b) * (log n)^k)` for any real `k > -1`,
then `T(n) ∈ Θ(n^(p a b) * (log n)^(k + 1))`. -/
theorem master_case2_polylog (R : AkraBazziRecurrence T g a b r) {k : ℝ} (hk : -1 < k)
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ (k + 1) := by
  refine R.isTheta_asympBound.trans ?_
  have hk1_pos : 0 < k + 1 := by linarith
  have hsum_theta := isTheta_sum_log_rpow_div hk
  let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  let model : ℕ → ℝ := fun u => if u < 2 then 0 else (Real.log (u : ℝ)) ^ k / (u : ℝ)
  have hterm_nonneg : ∀ u, 0 ≤ term u := fun u =>
    div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  have hmodel_nonneg : ∀ u, 0 ≤ model u := by
    intro u
    dsimp [model]
    split_ifs with h
    · exact le_rfl
    · have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hterm_theta : term =Θ[atTop] model := by
    have heq1 : term =ᶠ[atTop] fun u : ℕ =>
        g u / ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with u hu
      dsimp [term]
      rw [Real.rpow_add_one (ne_of_gt (Nat.cast_pos.mpr hu))]
    have heq2 : model =ᶠ[atTop] fun u : ℕ =>
        ((u : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log u) ^ k) /
          ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with u hu
      have hnot : ¬ (u < 2) := by omega
      dsimp [model]
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      field_simp [hp_ne]
    exact (isTheta_congr_eventuallyEq heq1 heq2).mpr (hg.div isTheta_rfl)
  have hmodel_sum_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =Θ[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
    let C2 : ℝ := ∑ u ∈ Finset.range 2, (Real.log (u : ℝ)) ^ k / (u : ℝ)
    have hdiff_eq : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =ᶠ[atTop]
        fun n : ℕ => (1 - C2) + ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [← Finset.sum_range_add_sum_Ico model hn,
        ← Finset.sum_range_add_sum_Ico (fun u : ℕ => (Real.log (u : ℝ)) ^ k / (u : ℝ)) hn]
      have h0 : ∑ u ∈ Finset.range 2, model u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hlt : u < 2 := Finset.mem_range.mp hu
        dsimp [model]
        exact ite_eq_left_iff.mpr (fun h => (h hlt).elim)
      have hIco : ∑ u ∈ Finset.Ico 2 n, model u =
          ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : ¬ (u < 2) := by have := (Finset.mem_Ico.mp hu).1; omega
        dsimp [model]
        exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
      rw [h0, hIco]; dsimp [C2]; ring
    refine (isTheta_congr_eventuallyEq hdiff_eq EventuallyEq.rfl).mpr ?_
    have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1)) atTop atTop :=
      (tendsto_rpow_atTop hk1_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hconst_o : (fun _ : ℕ => (1 - C2 : ℝ)) =o[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) :=
      const_isLittleO_of_tendsto_atTop (1 - C2) ht
    have hconst_o_sum : (fun _ : ℕ => (1 - C2 : ℝ)) =o[atTop]
        fun n : ℕ => ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      hconst_o.trans_isTheta hsum_theta.symm
    exact (hconst_o_sum.add_isTheta isTheta_rfl).trans hsum_theta
  have h1_plus_term_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =Θ[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
    have hub : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, model u := Finset.sum_nonneg fun u _ => hmodel_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, model u)]
        linarith
      exact h1.add (sum_range_isBigO_of_term_isBigO hterm_nonneg hmodel_nonneg hterm_theta.isBigO)
    have hlb : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, term u)]
        linarith
      exact h1.add
        (sum_range_isBigO_of_term_isBigO hmodel_nonneg hterm_nonneg hterm_theta.isBigO_symm)
    exact IsTheta.trans ⟨hub, hlb⟩ hmodel_sum_theta
  have hasymp_eq : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ((1 : ℝ) + ∑ u ∈ Finset.range n, term u) := by
    ext n; exact AkraBazziRecurrence.asympBound_def' a b
  rw [hasymp_eq]
  exact isTheta_rfl.mul h1_plus_term_theta

/-- **Master Theorem — Case 2 (Standard Balanced CLRS Form, `k = 0`):**
If `g(n) ∈ Θ(n^(p a b))`, then `T(n) ∈ Θ(n^(p a b) * log n)`. -/
theorem master_case2_balanced (R : AkraBazziRecurrence T g a b r)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log n := by
  have hg0 : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ (0 : ℝ) := by
    simpa using hg
  simpa using master_case2_polylog R (k := 0) (by norm_num) hg0

/-- **Master Theorem — Case 2b (Critical Harmonic Boundary `k = -1`):**
If `g(n) ∈ Θ(n^(p a b) / log n)`, then `T(n) ∈ Θ(n^(p a b) * log (log n))`. -/
theorem master_case2_critical_inv_log (R : AkraBazziRecurrence T g a b r)
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b / Real.log n) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log (Real.log n) := by
  refine R.isTheta_asympBound.trans ?_
  let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  let model : ℕ → ℝ := fun u => if u < 2 then 0 else 1 / ((u : ℝ) * Real.log (u : ℝ))
  have hterm_nonneg : ∀ u, 0 ≤ term u := fun u =>
    div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  have hmodel_nonneg : ∀ u, 0 ≤ model u := by
    intro u; dsimp [model]; split_ifs with h
    · exact le_rfl
    · have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hterm_theta : term =Θ[atTop] model := by
    have heq1 : term =ᶠ[atTop] fun u : ℕ =>
        g u / ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with u hu
      dsimp [term]; rw [Real.rpow_add_one (ne_of_gt (Nat.cast_pos.mpr hu))]
    have heq2 : model =ᶠ[atTop] fun u : ℕ =>
        ((u : ℝ) ^ AkraBazziRecurrence.p a b / Real.log u) /
          ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with u hu
      have hnot : ¬ (u < 2) := by omega
      dsimp [model]
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      have hlog_ne : Real.log (u : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < u)))
      field_simp [hp_ne, hlog_ne]
    exact (isTheta_congr_eventuallyEq heq1 heq2).mpr (hg.div isTheta_rfl)
  have hmodel_sum_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =Θ[atTop]
        fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
    have hdiff_eq : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =ᶠ[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [← Finset.sum_range_add_sum_Ico model hn,
        ← Finset.sum_range_add_sum_Ico (fun u : ℕ => 1 / ((u : ℝ) * Real.log (u : ℝ))) hn]
      have h0 : ∑ u ∈ Finset.range 2, model u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hlt : u < 2 := Finset.mem_range.mp hu
        dsimp [model]
        exact ite_eq_left_iff.mpr (fun h => (h hlt).elim)
      have h0' : ∑ u ∈ Finset.range 2, 1 / ((u : ℝ) * Real.log (u : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      have hIco : ∑ u ∈ Finset.Ico 2 n, model u =
          ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : ¬ (u < 2) := by have := (Finset.mem_Ico.mp hu).1; omega
        dsimp [model]
        exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
      rw [h0, h0', hIco]
    refine (isTheta_congr_eventuallyEq hdiff_eq EventuallyEq.rfl).mpr ?_
    have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hconst_o : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
        fun n : ℕ => Real.log (Real.log (n : ℝ)) :=
      const_isLittleO_of_tendsto_atTop 1 ht
    exact ((hconst_o.trans_isTheta isTheta_sum_inv_mul_log.symm).add_isTheta isTheta_rfl).trans
      isTheta_sum_inv_mul_log
  have h1_plus_term_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =Θ[atTop]
        fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
    have hub : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, model u := Finset.sum_nonneg fun u _ => hmodel_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, model u)]
        linarith
      exact h1.add (sum_range_isBigO_of_term_isBigO hterm_nonneg hmodel_nonneg hterm_theta.isBigO)
    have hlb : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, term u)]
        linarith
      exact h1.add
        (sum_range_isBigO_of_term_isBigO hmodel_nonneg hterm_nonneg hterm_theta.isBigO_symm)
    exact IsTheta.trans ⟨hub, hlb⟩ hmodel_sum_theta
  have hasymp_eq : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ((1 : ℝ) + ∑ u ∈ Finset.range n, term u) := by
    ext n; exact AkraBazziRecurrence.asympBound_def' a b
  rw [hasymp_eq]
  exact isTheta_rfl.mul h1_plus_term_theta

/-- **Universal Akra–Bazzi Driving-Function Lower Bound:**
For *every* Akra–Bazzi recurrence, `g(n) = O(T(n))`. -/
theorem drivingFn_isBigO_T (R : AkraBazziRecurrence T g a b r) :
    (fun n : ℕ => g n) =O[atTop] T := by
  refine IsBigO.trans ?_ R.isTheta_asympBound.isBigO_symm
  obtain ⟨c, hc_pos, hc⟩ := R.eventually_atTop_sumTransform_ge
  obtain ⟨i₀⟩ := ‹Nonempty α›
  refine IsBigO.of_bound (c⁻¹) ?_
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn_pos
  have hgn_nonneg : 0 ≤ g n := R.g_nonneg n (Nat.cast_nonneg n)
  have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn_pos
  have h1 : c * g n ≤ AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i₀ n) n :=
    hn i₀
  have h2 : AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i₀ n) n ≤
      AkraBazziRecurrence.asympBound g a b n := by
    rw [AkraBazziRecurrence.asympBound_def, AkraBazziRecurrence.sumTransform_def,
      AkraBazziRecurrence.sumTransform_def]
    have hp_nonneg : 0 ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b := by positivity
    have hsub : ∑ u ∈ Finset.Ico (r i₀ n) n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        ∑ u ∈ Finset.Ico 0 n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ =>
        div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity))
      intro u hu
      rw [Finset.mem_Ico] at hu ⊢
      exact ⟨Nat.zero_le u, hu.2⟩
    have hmul : (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ∑ u ∈ Finset.Ico (r i₀ n) n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ∑ u ∈ Finset.Ico 0 n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      mul_le_mul_of_nonneg_left hsub hp_nonneg
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hgn_nonneg, abs_of_pos hasymp_pos]
  exact (le_inv_mul_iff₀ hc_pos).mpr (le_trans h1 h2)

/-- **Master Theorem — Case 3 (Root-Dominated Form with Arbitrary Polylog Factor `k : ℝ`):**
If `g(n) ∈ Θ(n^t * (log n)^k)` with `p a b < t` and *any* `k : ℝ`,
then `T(n) ∈ Θ(g(n))` (and hence `T(n) ∈ Θ(n^t * (log n)^k)`). -/
theorem master_case3_rpow_log (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : AkraBazziRecurrence.p a b < t) (k : ℝ)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => g n := by
  refine ⟨?_, drivingFn_isBigO_T R⟩
  refine R.isTheta_asympBound.isBigO.trans ?_
  refine IsBigO.trans ?_ hg.isBigO_symm
  set δ := t - AkraBazziRecurrence.p a b
  have hδ : 0 < δ := sub_pos.mpr ht
  have hlead : (fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k := by
    have hlo := ((isLittleO_log_rpow_rpow_atTop (-k) hδ).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
    obtain ⟨C, hC_pos, hC⟩ := hlo.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Function.comp_def, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
      abs_of_pos (Real.rpow_pos_of_pos hn_pos δ),
      abs_of_pos (Real.rpow_pos_of_pos hn_pos (AkraBazziRecurrence.p a b)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
      at hn ⊢
    have hmul := mul_le_mul_of_nonneg_right hn
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) (AkraBazziRecurrence.p a b))
        (Real.rpow_nonneg (le_of_lt hlog_pos) k))
    have h1 : (Real.log (n : ℝ)) ^ (-k) *
        ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k) =
        (n : ℝ) ^ AkraBazziRecurrence.p a b := by
      calc (Real.log (n : ℝ)) ^ (-k) *
            ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k)
          = (n : ℝ) ^ AkraBazziRecurrence.p a b *
              ((Real.log (n : ℝ)) ^ (-k) * (Real.log (n : ℝ)) ^ k) := by ring
        _ = (n : ℝ) ^ AkraBazziRecurrence.p a b := by
            rw [← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have h2 : C * (n : ℝ) ^ δ *
        ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k) =
        C * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
      calc C * (n : ℝ) ^ δ *
            ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k)
          = C * (((n : ℝ) ^ δ * (n : ℝ) ^ AkraBazziRecurrence.p a b) *
              (Real.log (n : ℝ)) ^ k) := by ring
        _ = C * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
            rw [← Real.rpow_add hn_pos]; dsimp [δ]; ring_nf
    linarith
  have hsum_part : (fun n : ℕ => AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k := by
    let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
    let model : ℕ → ℝ := fun u => (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
    have hterm_nonneg : ∀ u : ℕ, 0 ≤ term u := fun u =>
      div_nonneg (R.g_nonneg u (Nat.cast_nonneg u))
        (Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have hterm_O : term =O[atTop] model := by
      obtain ⟨C, hC_pos, hC⟩ := hg.isBigO.exists_pos
      rw [Asymptotics.isBigOWith_iff] at hC
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, eventually_ge_atTop 2] with u hu hu2
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have hm_pos : 0 < model u :=
        mul_pos (Real.rpow_pos_of_pos hu_pos (δ - 1)) (Real.rpow_pos_of_pos hlog_pos k)
      simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
        at hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg u), abs_of_pos hm_pos]
      dsimp [term, model]
      have hp1_pos : 0 < (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
        Real.rpow_pos_of_pos hu_pos _
      calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
          ≤ (C * ((u : ℝ) ^ t * (Real.log (u : ℝ)) ^ k)) /
              (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
            div_le_div_of_nonneg_right hu (le_of_lt hp1_pos)
        _ = C * (((u : ℝ) ^ t * (u : ℝ) ^ (-(AkraBazziRecurrence.p a b + 1))) *
              (Real.log (u : ℝ)) ^ k) := by
            rw [Real.rpow_neg (le_of_lt hu_pos)]; ring
        _ = C * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) := by
            rw [← Real.rpow_add hu_pos]
            have hexp : t + -(AkraBazziRecurrence.p a b + 1) = δ - 1 := by dsimp [δ]; ring
            rw [hexp]
    have hsum_O : (fun n : ℕ => ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
      obtain ⟨C, hC_pos, hC⟩ := hterm_O.exists_pos
      rw [Asymptotics.isBigOWith_iff] at hC
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
      let N2 := max N 2
      let S0 := ∑ u ∈ Finset.range N2, term u
      have h1 : (fun n : ℕ => ∑ u ∈ Finset.range n, term u) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.Ico N2 n, model u := by
        refine IsBigO.of_bound (S0 + C) ?_
        filter_upwards [eventually_ge_atTop N2] with n hn
        have htn : 0 ≤ ∑ u ∈ Finset.range n, term u :=
          Finset.sum_nonneg fun u _ => hterm_nonneg u
        have hmn : 0 ≤ ∑ u ∈ Finset.Ico N2 n, model u := by
          refine Finset.sum_nonneg fun u hu => ?_
          rw [Finset.mem_Ico] at hu
          have : 2 ≤ u := le_trans (le_max_right _ _) hu.1
          have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
          have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          dsimp [model]; positivity
        simp only [Real.norm_eq_abs, abs_of_nonneg htn,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.Ico N2 n, model u)]
        rw [← Finset.sum_range_add_sum_Ico term hn]
        have hIco : ∑ u ∈ Finset.Ico N2 n, term u ≤ C * ∑ u ∈ Finset.Ico N2 n, model u := by
          rw [Finset.mul_sum]
          gcongr with u hu
          rw [Finset.mem_Ico] at hu
          have h := hN u (le_trans (le_max_left _ _) hu.1)
          have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu.1
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_pos : 0 < Real.log (u : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < u))
          have hm_pos : 0 < model u :=
            mul_pos (Real.rpow_pos_of_pos hu_pos (δ - 1)) (Real.rpow_pos_of_pos hlog_pos k)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg u),
            abs_of_pos hm_pos] at h
          exact h
        have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun u _ => hterm_nonneg u
        nlinarith
      refine h1.trans ?_
      have hconst : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
        have hlo := ((isLittleO_log_rpow_rpow_atTop (-k) hδ).comp_tendsto
          tendsto_natCast_atTop_atTop).isBigO
        obtain ⟨K, hK_pos, hK⟩ := hlo.exists_pos
        rw [Asymptotics.isBigOWith_iff] at hK
        refine IsBigO.of_bound K ?_
        filter_upwards [hK, eventually_ge_atTop 2] with n hn hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        simp only [Function.comp_def, Real.norm_eq_abs, abs_one,
          abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
          abs_of_pos (Real.rpow_pos_of_pos hn_pos δ),
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos δ) (Real.rpow_pos_of_pos hlog_pos k))]
          at hn ⊢
        have hm := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (le_of_lt hlog_pos) k)
        rw [← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero] at hm
        linarith
      have hIco_O : (fun n : ℕ => ∑ u ∈ Finset.Ico N2 n, model u) =O[atTop]
          fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
        have heq : (fun n : ℕ => ∑ u ∈ Finset.Ico N2 n, model u) =ᶠ[atTop]
            fun n : ℕ => (∑ u ∈ Finset.range n, model u) - ∑ u ∈ Finset.range N2, model u := by
          filter_upwards [eventually_ge_atTop N2] with n hn
          rw [← Finset.sum_range_add_sum_Ico model hn]; ring
        refine (Asymptotics.isBigO_congr heq EventuallyEq.rfl).mpr ?_
        have hconst_sum : (fun _ : ℕ => ∑ u ∈ Finset.range N2, model u) =O[atTop]
            fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
          simpa using hconst.const_mul_left (∑ u ∈ Finset.range N2, model u)
        exact (isBigO_sum_rpow_mul_log_rpow hδ k).sub hconst_sum
      exact hconst.add hIco_O
    obtain ⟨B, hB_pos, hB⟩ := hsum_O.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hB
    refine IsBigO.of_bound B ?_
    filter_upwards [hB, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hst_eq : AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n =
        (n : ℝ) ^ AkraBazziRecurrence.p a b * ∑ u ∈ Finset.range n, term u := by
      rw [AkraBazziRecurrence.sumTransform_def, Nat.Ico_zero_eq_range]
    have htn : 0 ≤ ∑ u ∈ Finset.range n, term u :=
      Finset.sum_nonneg fun u _ => hterm_nonneg u
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg htn,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos δ) (Real.rpow_pos_of_pos hlog_pos k))] at hn
    rw [hst_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_of_lt hp_pos) htn),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b * ∑ u ∈ Finset.range n, term u
        ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b *
            (B * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k)) :=
          mul_le_mul_of_nonneg_left hn (le_of_lt hp_pos)
      _ = B * (((n : ℝ) ^ AkraBazziRecurrence.p a b * (n : ℝ) ^ δ) * (Real.log (n : ℝ)) ^ k) := by
          ring
      _ = B * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
          rw [← Real.rpow_add hn_pos]
          have hexp : AkraBazziRecurrence.p a b + δ = t := by dsimp [δ]; ring
          rw [hexp]
  have hasymp : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b +
        AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n := by
    ext n; rfl
  rw [hasymp]
  exact hlead.add hsum_part

/-- **Master Theorem — Case 3 (Standard CLRS Polynomial Form, `k = 0`):**
If `g(n) ∈ Θ(n^t)` with `p a b < t`, then `T(n) ∈ Θ(n^t)`. -/
theorem master_case3_rpow (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : AkraBazziRecurrence.p a b < t)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t := by
  have hg0 : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ (0 : ℝ) := by
    simpa using hg
  exact (master_case3_rpow_log R ht 0 hg0).trans hg

end MasterCases

end AkraBazziRecurrence
