/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Complex.Carlson
public import Mathlib.Analysis.MellinTransform.RamanujanMaster
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Borel–Laplace Analytic Ramanujan Master Theorem

This file formalizes the **Borel–Laplace Ramanujan Master Theorem**, connecting alternating Taylor
series expansions of Borel–Laplace transforms `borelFunction μ w` to Euler's Gamma function and
Carlson-unique analytic coefficient interpolations `borelSymbol μ w`:

* `hasSum_borelRamanujan_series`: alternating power series expansion
  `∑_{k = 0}^∞ (borelSymbol μ w k / k!) * (-x)^k = borelFunction μ w x`.
* `Complex.isCarlsonGrowth_const`, `Complex.isCarlsonGrowth_cpow`, and
  `isCarlsonGrowth_borelSymbol_of_compactSupport`.
* `hasMellin_borelRamanujan_master`: Fubini–Tonelli Mellin–Gamma identity
  `HasMellin (borelFunction μ w) s (Complex.Gamma s * borelSymbol μ w (-s))`.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics Metric MeasureTheory Complex
open scoped Topology Real Nat

/-- The Borel–Laplace Ramanujan coefficient symbol `φ_{μ, w}(z) = ∫ u in Ioi 0, u^z * w(u) ∂μ`. -/
def borelSymbol (μ : Measure ℝ) (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ z * w u ∂μ

/-- The Borel–Laplace generated function `f_{μ, w}(x) = ∫ u in Ioi 0, exp(-u * x) * w(u) ∂μ`. -/
def borelFunction (μ : Measure ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (x : ℂ)) * w u ∂μ

/-- **Ramanujan Alternating Power Series Expansion for Borel–Laplace Functions:**
Whenever `u ↦ exp(u |x|) * ‖w u‖` is `μ`-integrable on `(0, ∞)`,
`∑_{k = 0}^∞ (borelSymbol μ w k / k!) * (-x)^k = borelFunction μ w x`. -/
theorem hasSum_borelRamanujan_series (μ : Measure ℝ) (w : ℝ → ℂ) {x : ℝ}
    (hw_meas : AEStronglyMeasurable w (μ.restrict (Ioi 0)))
    (hw_dom : IntegrableOn (fun u : ℝ => Real.exp (u * |x|) * ‖w u‖) (Ioi 0) μ) :
    HasSum (fun k : ℕ => (borelSymbol μ w k / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
      (borelFunction μ w x) := by
  let a : ℕ → ℂ := fun k => (borelSymbol μ w k / (k ! : ℂ)) * (-(x : ℂ)) ^ k
  by_cases hx0 : x = 0
  · subst hx0
    have h0_val : a 0 = borelFunction μ w 0 := by
      dsimp only [a, borelSymbol, borelFunction]; simp
    rw [← h0_val]
    exact hasSum_single 0 fun k hk => by simp [zero_pow hk]
  · have hterm_norm : ∀ k : ℕ, ∀ u : ℝ, 0 < u →
        ‖(((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k‖ =
          ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖ := by
      intro k u hu
      rw [cpow_natCast, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, mul_pow]
      ring
    have hterm_int : ∀ k : ℕ,
        IntegrableOn (fun u : ℝ =>
          (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k) (Ioi 0) μ := by
      intro k
      have hpow_m : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (k : ℂ))
          (μ.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_ofReal_cpow_const u (k : ℂ)
            (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
          measurableSet_Ioi
      have hmeas_k : AEStronglyMeasurable
          (fun u : ℝ => (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
          (μ.restrict (Ioi 0)) :=
        (((hpow_m.mul hw_meas).mul_const ((k ! : ℂ)⁻¹)).mul_const ((-(x : ℂ)) ^ k)).congr
          (Eventually.of_forall fun _ => by simp [div_eq_mul_inv])
      refine hw_dom.mono' hmeas_k ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      rw [hterm_norm k u hu]
      have h1 : (u * |x|) ^ k / (k ! : ℝ) ≤ Real.exp (u * |x|) := by
        have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) (k + 1)
        have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        exact (Finset.single_le_sum (f := fun j : ℕ => (u * |x|) ^ j / (j ! : ℝ))
          (fun j _ => div_nonneg (pow_nonneg (mul_nonneg hu.le (abs_nonneg x)) j)
            (Nat.cast_nonneg _)) hmem).trans hsum
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have ha_eq : ∀ k : ℕ, a k =
        ∫ u in Ioi (0 : ℝ),
          (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k ∂μ := fun k => by
      dsimp only [a, borelSymbol]; rw [← integral_div, ← integral_mul_const]
    have hnorm_int : ∀ k : ℕ,
        IntegrableOn (fun u : ℝ => ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖) (Ioi 0) μ := fun k =>
      (integrableOn_congr_fun (fun u hu => hterm_norm k u hu) measurableSet_Ioi).mp
        (hterm_int k).norm
    have hsum_norm : Summable (fun k : ℕ => ‖a k‖) := by
      refine summable_of_sum_range_le (fun _ => norm_nonneg _)
        (c := ∫ u in Ioi (0 : ℝ), Real.exp (u * |x|) * ‖w u‖ ∂μ) fun N => ?_
      calc ∑ k ∈ Finset.range N, ‖a k‖
          ≤ ∑ k ∈ Finset.range N,
              ∫ u in Ioi (0 : ℝ), ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖ ∂μ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [ha_eq k]
            exact (norm_integral_le_integral_norm _).trans <|
              le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => hterm_norm k u hu)
        _ = ∫ u in Ioi (0 : ℝ),
              (∑ k ∈ Finset.range N, ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖) ∂μ := by
            rw [← integral_finsetSum _ fun k _ => hnorm_int k]
        _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (u * |x|) * ‖w u‖ ∂μ := by
            refine setIntegral_mono_on
              (integrable_finsetSum _ fun k _ => hnorm_int k) hw_dom measurableSet_Ioi
              fun u hu => ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) N) (norm_nonneg _)
    let S : ℕ → ℝ → ℂ := fun N u =>
      ∑ k ∈ Finset.range N, (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k
    have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) (μ.restrict (Ioi 0)) := fun N =>
      Finset.aestronglyMeasurable_fun_sum (Finset.range N)
        fun k _ => (hterm_int k).aestronglyMeasurable
    have hS_bound : ∀ N : ℕ, ∀ᵐ u ∂μ.restrict (Ioi 0),
        ‖S N u‖ ≤ Real.exp (u * |x|) * ‖w u‖ := fun N => by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      calc ‖S N u‖ ≤ ∑ k ∈ Finset.range N,
            ‖(((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k‖ := norm_sum_le _ _
        _ = (∑ k ∈ Finset.range N, (u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖ := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => hterm_norm k u hu
        _ ≤ Real.exp (u * |x|) * ‖w u‖ :=
            mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) N) (norm_nonneg _)
    have hS_lim : ∀ᵐ u ∂μ.restrict (Ioi 0),
        Tendsto (fun N : ℕ => S N u) atTop
          (𝓝 (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
      have hexp_has : HasSum (fun k : ℕ => (-(u : ℂ) * (x : ℂ)) ^ k / (k ! : ℂ))
          (Complex.exp (-(u : ℂ) * (x : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (-(u : ℂ) * (x : ℂ))
      refine ((hexp_has.mul_right (w u)).tendsto_sum_nat).congr fun N => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cpow_natCast]; ring
    have hint_tend : Tendsto (fun N : ℕ => ∫ u in Ioi (0 : ℝ), S N u ∂μ) atTop
        (𝓝 (borelFunction μ w x)) :=
      tendsto_integral_of_dominated_convergence _ hS_meas hw_dom hS_bound hS_lim
    have hsum_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop
        (𝓝 (borelFunction μ w x)) := by
      refine hint_tend.congr fun N => ?_
      rw [integral_finsetSum _ fun k _ => hterm_int k]
      exact Finset.sum_congr rfl fun k _ => (ha_eq k).symm
    have hsa : Summable a := Summable.of_norm hsum_norm
    have huniq : ∑' k : ℕ, a k = borelFunction μ w x :=
      tendsto_nhds_unique hsa.hasSum.tendsto_sum_nat hsum_tend
    rw [← huniq]; exact hsa.hasSum

namespace Complex

/-- Constant coefficient symbols `φ(z) = c` satisfy `IsCarlsonGrowth` (imaginary type `0 < π`). -/
theorem isCarlsonGrowth_const (c : ℂ) : IsCarlsonGrowth (fun _ : ℂ => c) where
  diffCont := (differentiable_const c).diffContOnCl
  bound_right := ⟨0, ‖c‖, fun _ _ => by simp⟩
  bound_imag := ⟨0, Real.pi_pos, ‖c‖, fun _ => by simp⟩

alias isCarlsonClass_const := isCarlsonGrowth_const

/-- Pure exponential power symbols `φ(z) = a^z` (`0 < a`) are entire and satisfy `IsCarlsonGrowth`
with imaginary-axis exponential type `0 < π`. -/
theorem isCarlsonGrowth_cpow {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) ∧ IsCarlsonGrowth (fun z : ℂ => (a : ℂ) ^ z) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdiff : Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) :=
    fun _ => differentiableAt_id.const_cpow (Or.inl ha_ne)
  refine ⟨hdiff, ⟨hdiff.diffContOnCl, ?_, ?_⟩⟩
  · refine ⟨|Real.log a|, 1, fun z _ => ?_⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, one_mul, Real.rpow_def_of_pos ha]
    apply Real.exp_le_exp.mpr
    calc Real.log a * z.re ≤ |Real.log a * z.re| := le_abs_self _
      _ = |Real.log a| * |z.re| := abs_mul _ _
      _ ≤ |Real.log a| * ‖z‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)
  · refine ⟨0, Real.pi_pos, 1, fun y => ?_⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]; simp

alias isCarlsonClass_cpow := isCarlsonGrowth_cpow

end Complex

/-- Compactly supported Borel–Laplace symbols supported in `[r, R] ⊂ (0, ∞)` are entire and satisfy
`Complex.IsCarlsonGrowth` with imaginary-axis exponential type `A = 0 < π`. -/
theorem isCarlsonGrowth_borelSymbol_of_compactSupport (μ : Measure ℝ) (w : ℝ → ℂ)
    {r R : ℝ} (hr : 0 < r) (_hrR : r ≤ R)
    (hsupp : ∀ u : ℝ, 0 < u → u ∉ Icc r R → w u = 0)
    (hw_int : IntegrableOn w (Ioi 0) μ) :
    Differentiable ℂ (borelSymbol μ w) ∧ Complex.IsCarlsonGrowth (borelSymbol μ w) := by
  let B₀ : ℝ := max (|Real.log r|) (|Real.log R|)
  have hpow_bound : ∀ (z : ℂ) (u : ℝ), u ∈ Icc r R →
      ‖(u : ℂ) ^ z‖ ≤ Real.exp (B₀ * ‖z‖) := by
    intro z u hu
    have hu_pos : 0 < u := hr.trans_le hu.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Real.rpow_def_of_pos hu_pos]
    apply Real.exp_le_exp.mpr
    have hlog_abs : |Real.log u| ≤ B₀ := by
      rw [abs_le]
      exact ⟨(neg_le_of_abs_le (le_max_left _ _)).trans (Real.log_le_log hr hu.1),
        (Real.log_le_log hu_pos hu.2).trans (le_of_abs_le (le_max_right _ _))⟩
    calc Real.log u * z.re ≤ |Real.log u * z.re| := le_abs_self _
      _ = |Real.log u| * |z.re| := abs_mul _ _
      _ ≤ B₀ * ‖z‖ := mul_le_mul hlog_abs (Complex.abs_re_le_norm z)
          (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
  have hdiff : Differentiable ℂ (borelSymbol μ w) := by
    intro z₀
    let bound : ℝ → ℝ := fun u => (B₀ * Real.exp (B₀ * (‖z₀‖ + 1))) * ‖w u‖
    have hbound_int : IntegrableOn bound (Ioi 0) μ := hw_int.norm.const_mul _
    have h1 : ∀ᶠ z : ℂ in 𝓝 z₀, AEStronglyMeasurable
        (fun u : ℝ => (u : ℂ) ^ z * w u) (μ.restrict (Ioi 0)) :=
      Eventually.of_forall fun z =>
        (ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_ofReal_cpow_const u z
            (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
          measurableSet_Ioi).mul hw_int.aestronglyMeasurable
    have h2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ z₀ * w u) (Ioi 0) μ := by
      have hmeas₀ : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z₀ * w u)
          (μ.restrict (Ioi 0)) :=
        (ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_ofReal_cpow_const u z₀
            (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
          measurableSet_Ioi).mul hw_int.aestronglyMeasurable
      refine (hw_int.norm.const_mul (Real.exp (B₀ * ‖z₀‖))).mono' hmeas₀ ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      by_cases hmem : u ∈ Icc r R
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hpow_bound z₀ u hmem) (norm_nonneg _)
      · simp [hsupp u hu hmem]
    let F' : ℂ → ℝ → ℂ := fun z u => ((u : ℂ) ^ z * (Real.log u : ℂ)) * w u
    have h3 : AEStronglyMeasurable (F' z₀) (μ.restrict (Ioi 0)) := by
      have hlog_m : AEStronglyMeasurable (fun u : ℝ => (Real.log u : ℂ))
          (μ.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun _ hu => ne_of_gt (mem_Ioi.mp hu)))
          measurableSet_Ioi
      have hpow_m : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z₀) (μ.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_ofReal_cpow_const u z₀
            (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
          measurableSet_Ioi
      exact (hpow_m.mul hlog_m).mul hw_int.aestronglyMeasurable
    have h4 : ∀ᵐ u ∂μ.restrict (Ioi 0), ∀ z ∈ ball z₀ 1, ‖F' z u‖ ≤ bound u := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
      by_cases hmem : u ∈ Icc r R
      · have hu_pos : 0 < u := hr.trans_le hmem.1
        have hlog_le : |Real.log u| ≤ B₀ := by
          rw [abs_le]
          exact ⟨(neg_le_of_abs_le (le_max_left _ _)).trans (Real.log_le_log hr hmem.1),
            (Real.log_le_log hu_pos hmem.2).trans (le_of_abs_le (le_max_right _ _))⟩
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          rw [mem_ball, dist_eq_norm] at hz
          have hsub : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
          linarith
        have hpow_z : ‖(u : ℂ) ^ z‖ ≤ Real.exp (B₀ * (‖z₀‖ + 1)) :=
          (hpow_bound z u hmem).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_norm
              (le_trans (abs_nonneg _) (le_max_left _ _))))
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖(u : ℂ) ^ z‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul hlog_le hpow_z (norm_nonneg _)
          (le_trans (abs_nonneg _) (le_max_left _ _))
      · dsimp only [F', bound]; simp [hsupp u hu hmem]
    have h6 : ∀ᵐ u : ℝ ∂μ.restrict (Ioi 0), ∀ z ∈ ball z₀ 1,
        HasDerivAt (fun ζ : ℂ => (u : ℂ) ^ ζ * w u) (F' z u) z := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu z _
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hd1 : HasDerivAt (fun ζ : ℂ => (u : ℂ) ^ ζ) ((u : ℂ) ^ z * (Real.log u : ℂ)) z := by
        convert (hasDerivAt_id' z).const_cpow (Or.inl hu_ne) using 1
        rw [Complex.ofReal_log hu_pos.le]; ring
      exact hd1.mul_const (w u)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds z₀ zero_lt_one) h1 h2 h3 h4 hbound_int h6).2.differentiableAt
  refine ⟨hdiff, ⟨hdiff.diffContOnCl, ?_, ?_⟩⟩
  · refine ⟨B₀, ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ, fun z _ => ?_⟩
    calc ‖borelSymbol μ w z‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(u : ℂ) ^ z * w u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (B₀ * ‖z‖) * ‖w u‖ ∂μ := by
          refine setIntegral_mono_on ?_ (hw_int.norm.const_mul _) measurableSet_Ioi fun u hu => ?_
          · have hmeas_z : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z * w u)
                (μ.restrict (Ioi 0)) :=
              (ContinuousOn.aestronglyMeasurable
                (fun v hv => (continuousAt_ofReal_cpow_const v z
                  (Or.inr (ne_of_gt (mem_Ioi.mp hv)))).continuousWithinAt)
                measurableSet_Ioi).mul hw_int.aestronglyMeasurable
            refine ((hw_int.norm.const_mul (Real.exp (B₀ * ‖z‖))).mono' hmeas_z ?_).norm
            filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
            by_cases hmem : v ∈ Icc r R
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hpow_bound z v hmem) (norm_nonneg _)
            · simp [hsupp v hv hmem]
          · by_cases hmem : u ∈ Icc r R
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hpow_bound z u hmem) (norm_nonneg _)
            · simp [hsupp u hu hmem]
      _ = (∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ) * Real.exp (B₀ * ‖z‖) := by
          rw [integral_const_mul, mul_comm]
  · refine ⟨0, Real.pi_pos, ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ, fun y => ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    calc ‖borelSymbol μ w ((y : ℂ) * I)‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(u : ℂ) ^ ((y : ℂ) * I) * w u‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp

alias isCarlsonClass_borelSymbol_of_compactSupport := isCarlsonGrowth_borelSymbol_of_compactSupport

/-- **Ramanujan's Master Theorem (Borel–Laplace Mellin–Gamma Identity):**
For any sigma-finite Borel measure `μ` on `ℝ`, kernel `w : ℝ → ℂ`, and `0 < s.re` with
`u ↦ u ^ (-s.re) * ‖w u‖` `μ`-integrable on `(0, ∞)`,
`HasMellin (borelFunction μ w) s (Complex.Gamma s * borelSymbol μ w (-s))`. -/
theorem hasMellin_borelRamanujan_master (μ : Measure ℝ) [SigmaFinite μ] (w : ℝ → ℂ) {s : ℂ}
    (hs : 0 < s.re)
    (hw_meas : AEStronglyMeasurable w (μ.restrict (Ioi 0)))
    (hw_int : IntegrableOn (fun u : ℝ => u ^ (-s.re) * ‖w u‖) (Ioi 0) μ) :
    HasMellin (borelFunction μ w) s (Complex.Gamma s * borelSymbol μ w (-s)) := by
  let μ₀ : Measure ℝ := μ.restrict (Ioi 0)
  let ν₀ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ (s - 1) * (Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ)) * w p.1)
  have hK_meas : AEStronglyMeasurable K (μ₀.prod ν₀) := by
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1) * Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ)))
        (Ioi 0 ×ˢ Ioi 0) := fun p hp =>
      ContinuousWithinAt.mul
        ((ContinuousAt.cpow (continuous_ofReal.comp continuous_snd).continuousAt
          continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hp.2)).continuousWithinAt)
        ((((continuous_ofReal.comp continuous_fst).neg.mul
          (continuous_ofReal.comp continuous_snd)).cexp).continuousAt.continuousWithinAt)
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1) * Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ)))
        (μ₀.prod ν₀) := by
      dsimp only [μ₀, ν₀]; rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    exact (h1.mul hw_meas.comp_fst).congr
      (Eventually.of_forall fun p => by dsimp only [K, Pi.mul_apply]; ring)
  have hslice_real : ∀ u : ℝ, 0 < u →
      IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-(u * x))) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), x ^ (s.re - 1) * Real.exp (-(u * x))) =
          u ^ (-s.re) * Real.Gamma s.re := by
    intro u hu
    have hgamma0 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (s.re - 1)) (Ioi (u * 0)) := by
      simpa only [mul_zero] using Real.GammaIntegral_convergent hs
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ => Real.exp (-t) * t ^ (s.re - 1)) 0 hu).mpr hgamma0
    have hpow_ne : u ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have hcomp' : IntegrableOn (fun x : ℝ =>
        u ^ (s.re - 1) * (x ^ (s.re - 1) * Real.exp (-(u * x)))) (Ioi 0) := by
      refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi).mp hcomp
      rw [Real.mul_rpow hu.le (mem_Ioi.mp hx).le]; ring
    have hint_u : IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-(u * x))) (Ioi 0) := by
      refine (integrableOn_congr_fun (fun x _ => ?_) measurableSet_Ioi).mp
        (hcomp'.const_mul ((u ^ (s.re - 1))⁻¹))
      change (u ^ (s.re - 1))⁻¹ * (u ^ (s.re - 1) * (x ^ (s.re - 1) * Real.exp (-(u * x)))) =
        x ^ (s.re - 1) * Real.exp (-(u * x))
      rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    refine ⟨hint_u, ?_⟩
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hu, one_div, Real.inv_rpow hu.le,
      ← Real.rpow_neg hu.le]
  have hK_norm : ∀ u : ℝ, 0 < u → ∀ x : ℝ, 0 < x →
      ‖K (u, x)‖ = (x ^ (s.re - 1) * Real.exp (-(u * x))) * ‖w u‖ := by
    intro u _ x hx
    dsimp only [K]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re,
      Complex.norm_exp]
    have hre_exp : (-(u : ℂ) * (x : ℂ)).re = -(u * x) := by simp
    rw [hre_exp, mul_assoc]
  have hK_prod_int : Integrable K (μ₀.prod ν₀) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      refine ((hslice_real u hu).1.mul_const ‖w u‖).mono' ?_ ?_
      · have hc : ContinuousOn (fun x : ℝ =>
            (x : ℂ) ^ (s - 1) * (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) (Ioi 0) :=
          fun x hx => ContinuousWithinAt.mul
            ((continuousAt_ofReal_cpow_const x (s - 1)
              (Or.inr (ne_of_gt (mem_Ioi.mp hx)))).continuousWithinAt)
            (((((continuous_const.mul continuous_ofReal).cexp).mul
              continuous_const).continuousAt).continuousWithinAt)
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        rw [hK_norm u hu x hx]
    · have hint_val : (fun u : ℝ => Real.Gamma s.re * (u ^ (-s.re) * ‖w u‖)) =ᵐ[μ₀]
          fun u : ℝ => ∫ x, ‖K (u, x)‖ ∂ν₀ := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        have hcongr : (∫ x, ‖K (u, x)‖ ∂ν₀) =
            ∫ x in Ioi (0 : ℝ), (x ^ (s.re - 1) * Real.exp (-(u * x))) * ‖w u‖ :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx => hK_norm u hu x hx
        rw [hcongr, integral_mul_const, (hslice_real u hu).2]; ring
      exact (hw_int.const_mul (Real.Gamma s.re)).congr hint_val
  have hmellin_conv : MellinConvergent (borelFunction μ w) s := by
    have hnorm_right := hK_prod_int.integral_norm_prod_right
    have hf_eq : ∀ x : ℝ, 0 < x →
        (x : ℂ) ^ (s - 1) • borelFunction μ w x = ∫ u, K (u, x) ∂μ₀ := fun x _ => by
      dsimp only [borelFunction, K, smul_eq_mul, μ₀]; rw [← integral_const_mul]
    have hmeas_int := hK_prod_int.aestronglyMeasurable.prod_swap.integral_prod_right'
    refine (hnorm_right.mono' hmeas_int
      (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)).congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact (hf_eq x hx).symm
  refine ⟨hmellin_conv, ?_⟩
  have hmellin_swap : mellin (borelFunction μ w) s = ∫ u, ∫ x, K (u, x) ∂ν₀ ∂μ₀ := by
    have h1 : mellin (borelFunction μ w) s = ∫ x, ∫ u, K (u, x) ∂μ₀ ∂ν₀ := by
      dsimp only [mellin, borelFunction, K, smul_eq_mul, μ₀, ν₀]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => (integral_const_mul _ _).symm
    rw [h1]; exact (integral_integral_swap hK_prod_int).symm
  rw [hmellin_swap]
  have hinner : ∀ u : ℝ, 0 < u →
      (∫ x, K (u, x) ∂ν₀) = Complex.Gamma s * ((u : ℂ) ^ (-s) * w u) := by
    intro u hu
    have h1 : (∫ x, K (u, x) ∂ν₀) =
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) * (x : ℂ)))) * w u := by
      dsimp only [K, ν₀]
      have hfun : (fun x : ℝ => (x : ℂ) ^ (s - 1) * (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) =
          fun x : ℝ => ((x : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) * (x : ℂ)))) * w u := by
        funext x; rw [neg_mul, mul_assoc]
      rw [hfun, integral_mul_const]
    have h2 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hu
    have hpow_inv : (1 / (u : ℂ)) ^ s = (u : ℂ) ^ (-s) := by
      have hmul : (1 / (u : ℂ)) ^ s * (u : ℂ) ^ s = 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div,
          ← Complex.mul_cpow_ofReal_nonneg (by positivity) hu.le, ← Complex.ofReal_mul,
          one_div_mul_cancel hu.ne', Complex.ofReal_one, Complex.one_cpow]
      rw [Complex.cpow_neg]; exact eq_inv_of_mul_eq_one_left hmul
    rw [h1, h2, hpow_inv]; ring
  have hcongr_u : (∫ u, ∫ x, K (u, x) ∂ν₀ ∂μ₀) =
      ∫ u in Ioi (0 : ℝ), Complex.Gamma s * ((u : ℂ) ^ (-s) * w u) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => hinner u hu
  rw [hcongr_u, integral_const_mul, ← borelSymbol]
