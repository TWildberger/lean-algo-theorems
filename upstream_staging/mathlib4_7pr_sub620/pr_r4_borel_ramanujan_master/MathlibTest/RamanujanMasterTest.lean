/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.MellinTransform.BorelRamanujan
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Concrete Gamma, Exponential, and Beta-Ratio Instantiation Tests for `RamanujanMaster`

Placed in `MathlibTest/` per `mathlib4` review guidelines to keep `Mathlib/Analysis/` `.olean`
dependencies minimal while verifying concrete non-vacuous instantiations:

* `ramanujan_witness_exp_neg_mul`: `f(x) = exp (-a * x)`, `φ(z) = a^z` (`a > 0`).
* `ramanujan_witness_exp_neg`: `f(x) = exp (-x)`, `φ(z) = 1`.
* `ramanujan_witness_one_add_rpow_neg`: `f(x) = (1 + x)^(-a)`, `φ(z) = Γ(a + z) / Γ(a)` on
  `0 < Re s < a`.
* `isHardyRamanujanSymbol_beta_ratio`: `ψ(z) = Γ(a + z) / (Γ(a) * Γ(z + 1))` inhabits
  `IsHardyRamanujanSymbol δ 0 0 ψ` for `0 < δ < a < 1`.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics Metric MeasureTheory Complex
open scoped Topology Real Nat

namespace MathlibTest.RamanujanMaster

/-- **Witness 1 (Scaled Exponential `φ(z) = a^z` for `a > 0`, `f(x) = exp (-a * x)`):**
Instantiates `hasSum_borelRamanujan_series`, `Complex.isCarlsonGrowth_cpow`, and
`hasMellin_borelRamanujan_master` at `μ = Measure.dirac a` (`w = 1`). -/
theorem ramanujan_witness_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) ∧
      Complex.IsCarlsonGrowth (fun z : ℂ => (a : ℂ) ^ z) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ => (((a : ℂ) ^ (k : ℂ)) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
        (Real.exp (-a * x) : ℂ)) ∧
      (∀ s : ℂ, 0 < s.re →
        HasMellin (fun x : ℝ => (Real.exp (-a * x) : ℂ)) s
          (Complex.Gamma s * (a : ℂ) ^ (-s))) := by
  let μ : Measure ℝ := Measure.dirac a
  let w : ℝ → ℂ := fun _ => 1
  have ha_mem : a ∈ Ioi (0 : ℝ) := ha
  have hsym : ∀ z : ℂ, borelSymbol μ w z = (a : ℂ) ^ z := fun z => by
    dsimp only [borelSymbol, μ, w]; rw [setIntegral_dirac]; simp [ha_mem]
  have hfn : ∀ x : ℝ, borelFunction μ w x = (Real.exp (-a * x) : ℂ) := fun x => by
    dsimp only [borelFunction, μ, w]; rw [setIntegral_dirac, Complex.ofReal_exp]
    simp only [ha_mem, ↓reduceIte, mul_one]; congr 1; push_cast; ring
  obtain ⟨hdiff, hcarl⟩ := Complex.isCarlsonGrowth_cpow ha
  refine ⟨hdiff, hcarl, ?_, ?_⟩
  · intro x
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (u * |x|) * ‖w u‖) (Ioi 0) μ :=
      (integrable_dirac eNorm_lt_top).integrableOn
    have hser := hasSum_borelRamanujan_series μ w continuous_const.aestronglyMeasurable hdom
    simpa only [hsym, hfn] using hser
  · intro s hs
    have hint : IntegrableOn (fun u : ℝ => u ^ (-s.re) * ‖w u‖) (Ioi 0) μ :=
      (integrable_dirac eNorm_lt_top).integrableOn
    have hm := hasMellin_borelRamanujan_master μ w hs continuous_const.aestronglyMeasurable hint
    have hfn_eq : borelFunction μ w = fun x : ℝ => (Real.exp (-a * x) : ℂ) := funext hfn
    rwa [hfn_eq, hsym (-s)] at hm

/-- **Witness 2 (Unit Exponential `φ(z) = 1`, `f(x) = exp (-x)`):**
Specializes `ramanujan_witness_exp_neg_mul` to `a = 1`, recovering `M[exp(-x)](s) = Γ(s) * 1`. -/
theorem ramanujan_witness_exp_neg :
    Complex.IsCarlsonGrowth (fun _ : ℂ => (1 : ℂ)) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ => ((1 : ℂ) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
        (Real.exp (-x) : ℂ)) ∧
      (∀ s : ℂ, 0 < s.re →
        HasMellin (fun x : ℝ => (Real.exp (-x) : ℂ)) s (Complex.Gamma s * 1)) := by
  obtain ⟨_, _, hser, hm⟩ := ramanujan_witness_exp_neg_mul zero_lt_one
  exact ⟨Complex.isCarlsonGrowth_const 1, fun x => by simpa using hser x,
    fun s hs => by simpa using hm s hs⟩

/-- **Witness 3 (Binomial / Rising-Factorial Power Law `(1 + x) ^ (-a)` on `0 < Re s < a`):**
Instantiates `hasSum_borelRamanujan_series` and `hasMellin_borelRamanujan_master` with `μ = volume`
and `w(u) = u ^ (a - 1) * exp(-u) / Γ(a)` (`a > 0`), recovering the binomial Taylor series on
`|x| < 1` and Euler's Beta–Gamma Mellin transform `Γ(s) * (Γ(a - s) / Γ(a))`. -/
theorem ramanujan_witness_one_add_rpow_neg {a : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ =>
        ((Complex.Gamma ((a : ℂ) + (k : ℂ)) / Complex.Gamma (a : ℂ)) / (k ! : ℂ)) *
          (-(x : ℂ)) ^ k)
        (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ)) ∧
    (∀ s : ℂ, 0 < s.re → s.re < a →
      HasMellin (fun x : ℝ => (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ)) s
        (Complex.Gamma s * (Complex.Gamma ((a : ℂ) - s) / Complex.Gamma (a : ℂ)))) := by
  have hga_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hga_ne : Real.Gamma a ≠ 0 := hga_pos.ne'
  let w : ℝ → ℂ := fun u => (((u ^ (a - 1) * Real.exp (-u) / Real.Gamma a : ℝ) : ℂ))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)) := by
    refine (continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable measurableSet_Ioi
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ hu => Or.inl (ne_of_gt hu)).mul
      continuous_neg.rexp.continuousOn).div_const _
  have hw_norm : ∀ u : ℝ, 0 < u → ‖w u‖ = u ^ (a - 1) * Real.exp (-u) / Real.Gamma a := by
    intro u hu; dsimp only [w]; rw [Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le) hga_pos.le
  have hsym_eval : ∀ z : ℂ, 0 < a + z.re →
      borelSymbol volume w z = Complex.Gamma ((a : ℂ) + z) / Complex.Gamma (a : ℂ) := by
    intro z hz
    have hre_az : 0 < ((a : ℂ) + z).re := by simp [hz]
    have hcongr : EqOn (fun u : ℝ => (u : ℂ) ^ z * w u)
        (fun u : ℝ => ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (((a : ℂ) + z) - 1)) /
          Complex.Gamma (a : ℂ)) (Ioi 0) := by
      intro u hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      dsimp only [w]
      rw [Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_cpow hu_pos.le]
      have hpow_comb : (u : ℂ) ^ z * (u : ℂ) ^ ((a - 1 : ℝ) : ℂ) =
          (u : ℂ) ^ (((a : ℂ) + z) - 1) := by
        rw [← Complex.cpow_add _ _ hu_ne]; congr 1; push_cast; ring
      calc (u : ℂ) ^ z * ((u : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ) / (Real.Gamma a : ℂ))
          = ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ z * (u : ℂ) ^ ((a - 1 : ℝ) : ℂ))) /
              (Real.Gamma a : ℂ) := by ring
        _ = ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (((a : ℂ) + z) - 1)) /
              (Real.Gamma a : ℂ) := by rw [hpow_comb]
    rw [borelSymbol, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div,
      ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral hre_az]
  have hfn_eval : ∀ x : ℝ, -1 < x →
      borelFunction volume w x = (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ) := by
    intro x hx
    have h1x_pos : 0 < 1 + x := by linarith
    have hcongr : EqOn (fun u : ℝ => Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)
        (fun u : ℝ => (((u ^ (a - 1) * Real.exp (-((1 + x) * u)) : ℝ) : ℂ)) /
          (Real.Gamma a : ℂ)) (Ioi 0) := by
      intro u _; dsimp only [w]
      have hexp_mul : Complex.exp (-(u : ℂ) * (x : ℂ)) * (Real.exp (-u) : ℂ) =
          (Real.exp (-((1 + x) * u)) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_div, Complex.ofReal_mul]
      calc Complex.exp (-(u : ℂ) * (x : ℂ)) *
            (((u ^ (a - 1) : ℝ) : ℂ) * (Real.exp (-u) : ℂ) / (Real.Gamma a : ℂ))
          = (((u ^ (a - 1) : ℝ) : ℂ) *
              (Complex.exp (-(u : ℂ) * (x : ℂ)) * (Real.exp (-u) : ℂ))) /
              (Real.Gamma a : ℂ) := by ring
        _ = (((u ^ (a - 1) : ℝ) : ℂ) * (Real.exp (-((1 + x) * u)) : ℂ)) /
              (Real.Gamma a : ℂ) := by rw [hexp_mul]
        _ = (((u ^ (a - 1) * Real.exp (-((1 + x) * u)) : ℝ) : ℂ)) /
              (Real.Gamma a : ℂ) := by rw [Complex.ofReal_mul]
    have hint_real_cast :
        (∫ u in Ioi (0 : ℝ), (((u ^ (a - 1) * Real.exp (-((1 + x) * u)) : ℝ) : ℂ))) =
          ((∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-((1 + x) * u)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [borelFunction, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div,
      hint_real_cast, Real.integral_rpow_mul_exp_neg_mul_Ioi ha h1x_pos]
    have hdiv_r : ((1 / (1 + x)) ^ a * Real.Gamma a : ℝ) / Real.Gamma a = (1 + x) ^ (-a) := by
      rw [mul_div_cancel_right₀ _ hga_ne, one_div, Real.inv_rpow h1x_pos.le,
        ← Real.rpow_neg h1x_pos.le]
    rw [← Complex.ofReal_div, hdiv_r]
  refine ⟨?_, ?_⟩
  · intro x hx_abs
    have hx_gt : -1 < x := (abs_lt.mp hx_abs).1
    have h1mx_pos : 0 < 1 - |x| := by linarith
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (u * |x|) * ‖w u‖) (Ioi 0) := by
      have hga0 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1))
          (Ioi ((1 - |x|) * 0)) := by
        simpa only [mul_zero] using Real.GammaIntegral_convergent ha
      have hgamma_int := (integrableOn_Ioi_comp_mul_left_iff
        (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) 0 h1mx_pos).mpr hga0
      have hpow_ne : (1 - |x|) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos h1mx_pos _).ne'
      have hscaled := (hgamma_int.const_mul (((1 - |x|) ^ (a - 1))⁻¹)).div_const (Real.Gamma a)
      refine (integrableOn_congr_fun (fun u hu => ?_) measurableSet_Ioi).mp hscaled
      have hu_pos : 0 < u := mem_Ioi.mp hu
      change ((1 - |x|) ^ (a - 1))⁻¹ *
          (Real.exp (-((1 - |x|) * u)) * ((1 - |x|) * u) ^ (a - 1)) / Real.Gamma a =
        Real.exp (u * |x|) * ‖w u‖
      rw [hw_norm u hu_pos, Real.mul_rpow h1mx_pos.le hu_pos.le]
      have hexp_eq : Real.exp (-((1 - |x|) * u)) = Real.exp (u * |x|) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      have hcancel : ((1 - |x|) ^ (a - 1))⁻¹ *
          (Real.exp (u * |x|) * Real.exp (-u) * ((1 - |x|) ^ (a - 1) * u ^ (a - 1))) =
          Real.exp (u * |x|) * (u ^ (a - 1) * Real.exp (-u)) := by
        calc ((1 - |x|) ^ (a - 1))⁻¹ *
              (Real.exp (u * |x|) * Real.exp (-u) * ((1 - |x|) ^ (a - 1) * u ^ (a - 1)))
            = (((1 - |x|) ^ (a - 1))⁻¹ * (1 - |x|) ^ (a - 1)) *
                (Real.exp (u * |x|) * (u ^ (a - 1) * Real.exp (-u))) := by ring
          _ = Real.exp (u * |x|) * (u ^ (a - 1) * Real.exp (-u)) := by
              rw [inv_mul_cancel₀ hpow_ne, one_mul]
      rw [hcancel, mul_div_assoc]
    have hser := hasSum_borelRamanujan_series volume w hw_meas hdom
    rw [hfn_eval x hx_gt] at hser
    refine hser.congr_fun fun k => ?_
    have hk_pos : 0 < a + (k : ℂ).re := by rw [Complex.natCast_re]; positivity
    rw [hsym_eval (k : ℂ) hk_pos]
  · intro s hs_lo hs_hi
    have has_pos : 0 < a - s.re := by linarith
    have hint : IntegrableOn (fun u : ℝ => u ^ (-s.re) * ‖w u‖) (Ioi 0) := by
      have hg := (Real.GammaIntegral_convergent has_pos).div_const (Real.Gamma a)
      refine (integrableOn_congr_fun (fun u hu => ?_) measurableSet_Ioi).mp hg
      have hu_pos : 0 < u := mem_Ioi.mp hu
      change Real.exp (-u) * u ^ (a - s.re - 1) / Real.Gamma a = u ^ (-s.re) * ‖w u‖
      rw [hw_norm u hu_pos, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hu_pos]
      have hexp_alg : Real.exp (-u) * u ^ (a - s.re - 1) =
          u ^ (-s.re + (a - 1)) * Real.exp (-u) := by rw [mul_comm]; congr 2; ring
      rw [hexp_alg]
    have hm := hasMellin_borelRamanujan_master volume w hs_lo hw_meas hint
    have hneg_pos : 0 < a + (-s).re := by simp only [neg_re]; linarith
    rw [hsym_eval (-s) hneg_pos, ← sub_eq_add_neg] at hm
    refine ⟨(integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi).mp hm.1, ?_⟩
    · change (x : ℂ) ^ (s - 1) • borelFunction volume w x =
        (x : ℂ) ^ (s - 1) • (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ)
      rw [hfn_eval x (by linarith [mem_Ioi.mp hx])]
    · rw [← hm.2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change (x : ℂ) ^ (s - 1) • (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ) =
        (x : ℂ) ^ (s - 1) • borelFunction volume w x
      rw [hfn_eval x (by linarith [mem_Ioi.mp hx])]

/-- **Witness 4 (Non-Vacuity of `IsHardyRamanujanSymbol` via the Beta-Ratio Symbol):**
For `0 < δ < a < 1`, `ψ(z) = Γ(a + z) / (Γ(a) * Γ(z + 1))` directly inhabits
`IsHardyRamanujanSymbol δ 0 0 ψ` via Euler's Beta integral representation. -/
theorem isHardyRamanujanSymbol_beta_ratio {δ a : ℝ} (hδ : 0 < δ) (hδa : δ < a) (ha1 : a < 1) :
    IsHardyRamanujanSymbol δ 0 0
      (fun z : ℂ => Complex.Gamma ((a : ℂ) + z) /
        (Complex.Gamma (a : ℂ) * Complex.Gamma (z + 1))) := by
  let ψ : ℂ → ℂ := fun z =>
    Complex.Gamma ((a : ℂ) + z) / (Complex.Gamma (a : ℂ) * Complex.Gamma (z + 1))
  have ha_pos : 0 < a := hδ.trans hδa
  have h1ma_pos : 0 < 1 - a := by linarith
  have hga_ne : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [ha_pos])
  have hg1ma_ne : Complex.Gamma ((1 - a : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [h1ma_pos])
  have hψ_diff_ext : DifferentiableOn ℂ ψ {z : ℂ | -a < z.re} := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have haz_re : 0 < ((a : ℂ) + z).re := by simp only [mem_ofPred_eq] at hz; simp; linarith
    have haz_nom : ∀ m : ℕ, (a : ℂ) + z ≠ -(m : ℂ) := by
      intro m h0; have : ((a : ℂ) + z).re ≤ 0 := by rw [h0]; simp
      linarith
    have hnum_at : DifferentiableAt ℂ (fun w => Complex.Gamma ((a : ℂ) + w)) z :=
      (Complex.differentiableAt_Gamma _ haz_nom).comp z (differentiableAt_id.const_add (a : ℂ))
    have hinv_at : DifferentiableAt ℂ (fun w => (Complex.Gamma (w + 1))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) z
    have hprod_at : DifferentiableAt ℂ
        (fun w => Complex.Gamma ((a : ℂ) + w) * ((Complex.Gamma (a : ℂ))⁻¹ *
          (Complex.Gamma (w + 1))⁻¹)) z :=
      hnum_at.mul ((differentiableAt_const _).mul hinv_at)
    refine hprod_at.congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by dsimp only [ψ]; rw [div_eq_mul_inv, mul_inv])
  refine
    { δ_pos := hδ
      δ_le_one := by linarith
      A_nonneg := le_rfl
      A_lt_pi := Real.pi_pos
      diffCont := ⟨hψ_diff_ext.mono fun z hz => by
          simp only [mem_ofPred_eq] at hz ⊢; linarith,
        hψ_diff_ext.continuousOn.mono <| by
          rw [closure_setOfPred_lt_re]; intro z hz; simp only [mem_ofPred_eq] at hz ⊢; linarith⟩
      bound := ?_ }
  let B_real : ℝ := ∫ x in (0 : ℝ)..1, x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1)
  let C₀ : ℝ := max 1 (B_real / ‖Complex.Gamma (a : ℂ) * Complex.Gamma ((1 - a : ℝ) : ℂ)‖)
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩
  simp only [zero_mul, add_zero, Real.exp_zero, mul_one]
  have hu_re : 0 < ((a : ℂ) + z).re := by simp; linarith
  have hv_re : 0 < (((1 - a : ℝ) : ℂ)).re := by simp [h1ma_pos]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + z) ((1 - a : ℝ) : ℂ) hu_re hv_re
  have hsum_uv : ((a : ℂ) + z) + ((1 - a : ℝ) : ℂ) = z + 1 := by push_cast; ring
  rw [hsum_uv] at hbeta
  have hψ_beta : ψ z = Complex.betaIntegral ((a : ℂ) + z) ((1 - a : ℝ) : ℂ) /
      (Complex.Gamma (a : ℂ) * Complex.Gamma ((1 - a : ℝ) : ℂ)) := by
    rw [hbeta]; dsimp only [ψ]; field_simp [hga_ne, hg1ma_ne]
  have hbeta_norm : ‖Complex.betaIntegral ((a : ℂ) + z) ((1 - a : ℝ) : ℂ)‖ ≤ B_real := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    have hbc := Complex.betaIntegral_convergent
      (u := ((a - δ : ℝ) : ℂ)) (v := ((1 - a : ℝ) : ℂ)) (by simp; linarith) (by simp [h1ma_pos])
    have hbc_ioo := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbc).mono_set
      Ioo_subset_Ioc_self
    have hreal_ioo : IntegrableOn
        (fun x : ℝ => x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1)) (Ioo 0 1) := by
      refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioo).mp hbc_ioo.norm
      change ‖(x : ℂ) ^ (((a - δ : ℝ) : ℂ) - 1) *
          ((1 : ℂ) - (x : ℂ)) ^ (((1 - a : ℝ) : ℂ) - 1)‖ =
        x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      have h1mx : ((1 : ℂ) - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [h1mx, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]; simp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hB_eq : B_real = ∫ x in Ioo (0 : ℝ) 1,
        x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1) := by
      dsimp only [B_real]
      rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [hB_eq]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hreal_ioo ?_)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    have h1mx : ((1 : ℂ) - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [h1mx, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
    have hre1 : (((a : ℂ) + z) - 1).re = a + z.re - 1 := by simp
    have hre2 : ((((1 - a : ℝ) : ℂ)) - 1).re = (1 - a) - 1 := by simp
    rw [hre1, hre2]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith))
      (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  change ‖ψ z‖ ≤ C₀
  rw [hψ_beta, norm_div]
  have hden_pos : 0 < ‖Complex.Gamma (a : ℂ) * Complex.Gamma ((1 - a : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hga_ne hg1ma_ne)
  exact (div_le_div_of_nonneg_right hbeta_norm hden_pos.le).trans (le_max_right _ _)

end MathlibTest.RamanujanMaster
