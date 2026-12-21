/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Computability.AkraBazzi.AkraBazzi

/-!
# Akra–Bazzi Exponent Characterizations and Subproblem Floor/Ceiling Perturbations

This file provides `MeasureTheory`-free closed-form characterizations of the Akra–Bazzi exponent
`AkraBazziRecurrence.p a b` alongside subproblem floor and integer-division perturbation lemmas
discharging `AkraBazziRecurrence.dist_r_b`:

* `AkraBazziRecurrence.p_lt_iff`, `lt_p_iff`, `p_eq_iff`, `p_const`, and `p_unique`.
* `AkraBazziRecurrence.isLittleO_of_isBigO_one`, `dist_nat_div_isLittleO` (`n / k`),
  `dist_nat_add_div_isLittleO` (`(n + d) / k`), and `dist_nat_floor_mul_isLittleO` (`⌊b * n⌋₊`).
-/

@[expose] public section

open Finset Real Filter Asymptotics
open scoped Topology

namespace AkraBazziRecurrence

/-- Congruence helper for `Asymptotics.IsTheta` under `EventuallyEq`. -/
lemma isTheta_congr_eventuallyEq {ι : Type*} {l : Filter ι} {f₁ f₂ g₁ g₂ : ι → ℝ}
    (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) :
    (f₁ =Θ[l] g₁) ↔ (f₂ =Θ[l] g₂) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(isBigO_congr hf hg).mp h1, (isBigO_congr hg hf).mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(isBigO_congr hf hg).mpr h1, (isBigO_congr hg hf).mpr h2⟩⟩

/-- Constants are `o(f)` whenever `f` tends to `+∞`. -/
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
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  simp only [Real.norm_eq_abs, abs_one] at hn ⊢
  rw [abs_of_pos hsq_pos, abs_of_pos hn_pos] at hn
  rw [abs_of_pos (div_pos hn_pos hsq_pos), ← mul_div_assoc]
  exact (le_div_iff₀ hsq_pos).mpr (by linarith)

/-- Exact floor division `n / k` (`k ≥ 1`) differs from `(1 / k) * n` by at most `1`. -/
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
    push_cast at hcast; linarith
  have hdiff : ((n / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ) = -(((n % k : ℕ) : ℝ) / (k : ℝ)) := by
    rw [hn_eq]; field_simp [ne_of_gt hk_pos]; ring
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
    dsimp [rem]; exact_mod_cast Nat.mod_lt (n + d) (by omega : 0 < k)
  have hn_eq : (n : ℝ) = (k : ℝ) * (((n + d) / k : ℕ) : ℝ) + (rem : ℝ) - (d : ℝ) := by
    have hcast : ((k * ((n + d) / k) + rem : ℕ) : ℝ) = ((n + d : ℕ) : ℝ) :=
      congrArg Nat.cast hmod_nat
    push_cast at hcast; linarith
  have hdiff : (((n + d) / k : ℕ) : ℝ) - (1 / (k : ℝ)) * (n : ℝ) =
      ((d : ℝ) - (rem : ℝ)) / (k : ℝ) := by
    rw [hn_eq]; field_simp [ne_of_gt hk_pos]; ring
  simp only [Real.norm_eq_abs, abs_one, mul_one, hdiff]
  rw [abs_div, abs_of_pos hk_pos]
  have habs : |(d : ℝ) - (rem : ℝ)| ≤ (d : ℝ) + (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h2 : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
    rw [abs_le]; constructor <;> linarith
  calc |(d : ℝ) - (rem : ℝ)| / (k : ℝ)
      ≤ ((d : ℝ) + (k : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right habs (le_of_lt hk_pos)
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
  rw [abs_le]; constructor <;> linarith

end Perturbations

end AkraBazziRecurrence
