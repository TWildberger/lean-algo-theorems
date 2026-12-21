/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.SineAndPhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Carlson's Uniqueness Theorem and Type-`π` Sharpness

This file proves **Carlson's uniqueness theorem** on the right half-plane via `dslope` singularity
removal at positive integers and Phragmén–Lindelöf superexponential decay, together with its sharp
exponential-type `π` boundary falsifier `z ↦ Complex.sin (π * z)`:

* `Complex.carlson_boundary_falsifier_sin_pi` and `Complex.ramanujan_symbol_nonunique_at_type_pi`.
* `Complex.carlson_eq_zero_on_right_half_plane_of_pos_nat`,
  `Complex.carlson_eq_zero_on_right_half_plane`, `Complex.carlson_eqOn_right_half_plane`, and
  `Complex.carlson_entire_eq_of_nat_eq`.
* `Complex.ramanujan_symbol_unique_on_half_plane` and `Complex.ramanujan_symbol_unique_entire`.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics Metric Complex
open scoped Topology Real

namespace Complex

/-- **Critical Boundary Falsifier (`type = π` Sharpness Witness):**
`f(z) = Complex.sin (π * z)` is entire, vanishes on `ℕ`, and satisfies `‖f z‖ ≤ exp (π |Im z|)` and
`‖f z‖ ≤ exp (π ‖z‖)`, yet `f(1 / 2) = 1 ≠ 0`. Thus Carlson's `< π` bound is strictly sharp. -/
theorem carlson_boundary_falsifier_sin_pi :
    let f : ℂ → ℂ := fun z => Complex.sin (Real.pi * z)
    Differentiable ℂ f ∧
      (∀ n : ℕ, f n = 0) ∧
      (∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)) ∧
      (∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * ‖z‖)) ∧
      f (1 / 2) = 1 ∧ f (1 / 2) ≠ 0 := by
  dsimp only
  refine ⟨(differentiable_id.const_mul (Real.pi : ℂ)).csin, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hcast : (Real.pi : ℂ) * (n : ℂ) = ((n * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  · intro z
    have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    calc ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp |((Real.pi : ℂ) * z).im| :=
          norm_sin_le_exp_abs_im _
      _ = Real.exp (Real.pi * |z.im|) := by rw [him, abs_mul, abs_of_pos Real.pi_pos]
  · intro z
    have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    calc ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp |((Real.pi : ℂ) * z).im| :=
          norm_sin_le_exp_abs_im _
      _ = Real.exp (Real.pi * |z.im|) := by rw [him, abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.exp (Real.pi * ‖z‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) Real.pi_pos.le)
  · have hhalf : (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  · have hhalf : (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]; exact one_ne_zero

/-- **Sharpness for Ramanujan's Master Theorem Coefficient Interpolation at Type `π`:**
`φ₁(z) = 1` and `φ₂(z) = 1 + sin(π z)` match on `ℕ` with `‖φᵢ z‖ ≤ 2 exp (π |Im z|)` yet satisfy
`Γ(1 / 2) * φ₁(-1 / 2) ≠ Γ(1 / 2) * φ₂(-1 / 2)`. -/
theorem ramanujan_symbol_nonunique_at_type_pi :
    ∃ φ₁ φ₂ : ℂ → ℂ,
      Differentiable ℂ φ₁ ∧ Differentiable ℂ φ₂ ∧
      (∀ z : ℂ, ‖φ₁ z‖ ≤ 2 * Real.exp (Real.pi * |z.im|)) ∧
      (∀ z : ℂ, ‖φ₂ z‖ ≤ 2 * Real.exp (Real.pi * |z.im|)) ∧
      (∀ k : ℕ, φ₁ k = φ₂ k) ∧
      Complex.Gamma (1 / 2 : ℂ) * φ₁ (-(1 / 2 : ℂ)) ≠
        Complex.Gamma (1 / 2 : ℂ) * φ₂ (-(1 / 2 : ℂ)) := by
  obtain ⟨hdiff, hnat, him, _, hhalf, _⟩ := carlson_boundary_falsifier_sin_pi
  dsimp only at hdiff hnat him hhalf
  refine ⟨fun _ => 1, fun z => 1 + Complex.sin (Real.pi * z),
    differentiable_const 1, (differentiable_const 1).add hdiff, ?_, ?_, fun k => by simp [hnat k],
    ?_⟩
  · intro z
    have h1 := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg z.im))
    rw [norm_one]; linarith
  · intro z
    have h1 := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg z.im))
    calc ‖(1 : ℂ) + Complex.sin (Real.pi * z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.sin (Real.pi * z)‖ :=
          norm_add_le _ _
      _ ≤ 1 + Real.exp (Real.pi * |z.im|) := by rw [norm_one]; linarith [him z]
      _ ≤ 2 * Real.exp (Real.pi * |z.im|) := by linarith
  · dsimp only
    have hsin_neg : Complex.sin ((Real.pi : ℂ) * (-(1 / 2 : ℂ))) = -1 := by
      rw [mul_neg, Complex.sin_neg, hhalf]
    have hgamma_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    rw [hsin_neg, add_neg_cancel, mul_zero, mul_one]; exact hgamma_ne

/-- Removable-singularity quotient `f(z) / sin(π z)` extended across integer zeros via `deriv`. -/
def carlsonQuotient (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if Complex.sin ((Real.pi : ℂ) * z) = 0 then
    deriv f z / ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z))
  else
    f z / Complex.sin ((Real.pi : ℂ) * z)

theorem differentiableOn_carlsonQuotient {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re}) (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0) :
    DifferentiableOn ℂ (carlsonQuotient f) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let sfn : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  have hsfn_diff : Differentiable ℂ sfn := (differentiable_id.const_mul (Real.pi : ℂ)).csin
  by_cases hsin : sfn z₀ = 0
  · obtain ⟨n, hn1, rfl⟩ := sin_pi_mul_eq_zero_pos_re hz₀ hsin
    have hfn : f n = 0 := hnat n hn1
    have hball_sub : ball (n : ℂ) (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
      intro w hw; rw [mem_ball, dist_eq_norm] at hw
      have hre_diff : |(w - (n : ℂ)).re| < 1 / 2 :=
        (Complex.abs_re_le_norm (w - (n : ℂ))).trans_lt hw
      have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by rw [Complex.natCast_re]; exact_mod_cast hn1
      simp only [sub_re] at hre_diff; rw [abs_lt] at hre_diff
      simp only [mem_ofPred_eq]; linarith
    have hd_dslope_f : DifferentiableAt ℂ (dslope f (n : ℂ)) (n : ℂ) :=
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).mpr
        (hd.mono hball_sub)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    have hd_dslope_s : DifferentiableAt ℂ (dslope sfn (n : ℂ)) (n : ℂ) :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hsfn_diff.differentiableOn).differentiableAt Filter.univ_mem
    have hderiv_s : deriv sfn (n : ℂ) = (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ)) := by
      have hhas : HasDerivAt sfn
          (Complex.cos ((Real.pi : ℂ) * (n : ℂ)) * ((Real.pi : ℂ) * 1)) (n : ℂ) :=
        ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)).csin
      rw [hhas.deriv]; ring
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp hsin with hc | hc <;> rw [hc] <;> norm_num
    have hd_denom_ne : dslope sfn (n : ℂ) (n : ℂ) ≠ 0 := by
      rw [dslope_same, hderiv_s]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hcos_ne
    have hq_diff : DifferentiableAt ℂ
        (fun w => dslope f (n : ℂ) w / dslope sfn (n : ℂ) w) (n : ℂ) :=
      hd_dslope_f.div hd_dslope_s hd_denom_ne
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
    rcases eq_or_ne w (n : ℂ) with rfl | hne
    · simp [carlsonQuotient, sfn, hsin, dslope_same, hderiv_s]
    · have hw_pos : 0 < w.re := hball_sub hw
      have hw_sin_ne : sfn w ≠ 0 := by
        intro hw0
        obtain ⟨m, _, rfl⟩ := sin_pi_mul_eq_zero_pos_re hw_pos hw0
        rw [mem_ball, dist_eq_norm] at hw
        have hdist : ‖(m : ℂ) - (n : ℂ)‖ = |(m : ℝ) - (n : ℝ)| := by
          rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hdist] at hw
        have hmn : m = n := by
          by_contra hmn_ne
          have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
            rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
            · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              rw [abs_of_pos (by linarith)]; linarith
          linarith
        exact hne (by simp [hmn])
      have hsub_ne : w - (n : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      simp only [carlsonQuotient, sfn] at hw_sin_ne hsin ⊢
      simp only [hw_sin_ne, ↓reduceIte]
      rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field,
        slope_def_field, hfn, hsin, sub_zero, sub_zero]
      exact (div_div_div_cancel_right₀ hsub_ne (f w) (Complex.sin (↑Real.pi * w))).symm
  · have hnhds : {w : ℂ | 0 < w.re ∧ sfn w ≠ 0} ∈ 𝓝 z₀ :=
      (hopen.inter (isOpen_ne.preimage hsfn_diff.continuous)).mem_nhds ⟨hz₀, hsin⟩
    have hf_at : DifferentiableAt ℂ f z₀ := hd.differentiableAt (hopen.mem_nhds hz₀)
    have hdiv_at : DifferentiableAt ℂ (fun w => f w / sfn w) z₀ :=
      hf_at.div (hsfn_diff z₀) hsin
    refine hdiv_at.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with w hw
    simp [carlsonQuotient, sfn, hw.2]

/-- Global exponential bound on `carlsonQuotient f` across `{z : ℂ | 1 / 2 ≤ z.re}` via Maximum
Modulus on radius-`3 / 8` disks around positive integers. -/
private theorem norm_carlsonQuotient_le_on_half_plane {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re}) (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0)
    {B M : ℝ} (hB : 0 ≤ B) (_hM : 0 < M)
    (hf_bound : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * ‖z‖)) :
    ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖carlsonQuotient f z‖ ≤ (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by
  have hc₀_pos : 0 < sinLowerConst := sinLowerConst_pos
  have hq_diff : DifferentiableOn ℂ (carlsonQuotient f) {z : ℂ | 0 < z.re} :=
    differentiableOn_carlsonQuotient hd hnat
  intro z hz
  let n : ℕ := ⌊z.re + 1 / 2⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff (z.re + 1 / 2)).mpr (by linarith)
  have hdist_re : |z.re - (n : ℝ)| ≤ 1 / 2 := by
    have hfl_le : (n : ℝ) ≤ z.re + 1 / 2 := Nat.floor_le (by linarith)
    have hlt_fl : z.re + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z.re + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  by_cases hfar : (1 / 4 : ℝ) ≤ |z.im| ∨ (1 / 4 : ℝ) ≤ |z.re - (n : ℝ)|
  · have hsin_ge : sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
      rcases hfar with him | hre_lo
      · exact sinLowerConst_le_norm_sin_pi (Or.inl him)
      · exact sinLowerConst_le_norm_sin_pi (Or.inr ⟨(n : ℤ), by simpa using hre_lo,
          by simpa using hdist_re⟩)
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsin_ge; linarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
    calc ‖carlsonQuotient f z‖ = ‖f z‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
          simp [carlsonQuotient, hsin_ne]
      _ ≤ ‖f z‖ / sinLowerConst := div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos hsin_ge
      _ = sinLowerConst⁻¹ * ‖f z‖ := div_eq_inv_mul _ _
      _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * ‖z‖)) := by gcongr; exact hf_bound z (by linarith)
      _ = (sinLowerConst⁻¹ * M * 1) * Real.exp (B * ‖z‖) := by ring
      _ ≤ (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by gcongr
  · push Not at hfar
    rcases hfar with ⟨him_lt, hre_lt⟩
    have hz_mem : z ∈ closedBall (n : ℂ) (3 / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖z - (n : ℂ)‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : (z - (n : ℂ)).re ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          have : |(z - (n : ℂ)).re| < 1 / 4 := by simpa using hre_lt
          nlinarith [abs_lt.mp this]
        have him_sq : (z - (n : ℂ)).im ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          have : |(z - (n : ℂ)).im| < 1 / 4 := by simpa using him_lt
          nlinarith [abs_lt.mp this]
        nlinarith
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simp [sq] at hsq ⊢; linarith)
    have hcb_sub : closedBall (n : ℂ) (3 / 8) ⊆ {w : ℂ | 0 < w.re} := by
      intro w hw; rw [mem_closedBall, dist_eq_norm] at hw
      have hre_w : |(w - (n : ℂ)).re| ≤ 3 / 8 := (Complex.abs_re_le_norm _).trans hw
      have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by rw [Complex.natCast_re]; exact_mod_cast hn1
      simp only [sub_re] at hre_w; rw [abs_le] at hre_w; simp only [mem_ofPred_eq]; linarith
    have hd_ball : DiffContOnCl ℂ (carlsonQuotient f) (ball (n : ℂ) (3 / 8)) :=
      hq_diff.diffContOnCl_ball hcb_sub
    have hfr_bound : ∀ w ∈ frontier (ball (n : ℂ) (3 / 8)),
        ‖carlsonQuotient f w‖ ≤ (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by
      intro w hw
      rw [frontier_ball (n : ℂ) (by norm_num : (3 / 8 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hw_cases : (1 / 4 : ℝ) ≤ |w.im| ∨
          ∃ k : ℤ, (1 / 4 : ℝ) ≤ |w.re - k| ∧ |w.re - k| ≤ 1 / 2 := by
        by_cases him_w : (1 / 4 : ℝ) ≤ |w.im|
        · exact Or.inl him_w
        · push Not at him_w
          refine Or.inr ⟨(n : ℤ), ?_, ?_⟩
          · have hsq_w : (w - (n : ℂ)).re * (w - (n : ℂ)).re +
                (w - (n : ℂ)).im * (w - (n : ℂ)).im = (3 / 8 : ℝ) ^ 2 := by
              rw [← Complex.normSq_apply, ← Complex.sq_norm, hw]
            have him_sq : (w - (n : ℂ)).im ^ 2 < (1 / 4 : ℝ) ^ 2 := by
              have : |(w - (n : ℂ)).im| < 1 / 4 := by simpa using him_w
              nlinarith [abs_lt.mp this]
            have hre_sq : (1 / 4 : ℝ) ^ 2 ≤ |(w - (n : ℂ)).re| ^ 2 := by rw [sq_abs]; nlinarith
            have hre_ge : (1 / 4 : ℝ) ≤ |(w - (n : ℂ)).re| :=
              nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _) (by simp [sq] at hre_sq ⊢; linarith)
            simpa using hre_ge
          · have hre_le : |(w - (n : ℂ)).re| ≤ 3 / 8 := by rw [← hw]; exact Complex.abs_re_le_norm _
            have hre_le' : |w.re - ((n : ℤ) : ℝ)| ≤ 3 / 8 := by simpa using hre_le
            linarith
      have hsin_w : sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ :=
        sinLowerConst_le_norm_sin_pi hw_cases
      have hsin_wne : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hsin_w; linarith
      have hnorm_w : ‖w‖ ≤ ‖z‖ + 1 := by
        have hzn : ‖(n : ℂ) - z‖ ≤ 3 / 8 := by
          rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp hz_mem
        have h1 := norm_add_le (w - (n : ℂ)) ((n : ℂ) - z)
        have h2 := norm_add_le ((w - (n : ℂ)) + ((n : ℂ) - z)) z
        have h3 : ((w - (n : ℂ)) + ((n : ℂ) - z)) + z = w := by ring
        rw [h3] at h2; linarith [hw]
      calc
        ‖carlsonQuotient f w‖ = ‖f w‖ / ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
          simp [carlsonQuotient, hsin_wne]
        _ ≤ ‖f w‖ / sinLowerConst := div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos hsin_w
        _ = sinLowerConst⁻¹ * ‖f w‖ := div_eq_inv_mul _ _
        _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * ‖w‖)) := by
          gcongr; exact hf_bound w (hcb_sub (sphere_subset_closedBall (by simp [hw]))).le
        _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * (‖z‖ + 1))) := by gcongr
        _ = (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by
          rw [mul_add, mul_one, Real.exp_add]; ring
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_ball hfr_bound
      (by rwa [closure_ball (n : ℂ) (by norm_num : (3 / 8 : ℝ) ≠ 0)])

private theorem convex_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp [hy]
  · have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * c ≤ b * y.re := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · exact (mul_lt_mul_of_pos_left hy hb_pos).le
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * x.re + b * y.re := add_lt_add_of_lt_of_le h1 h2

/-- **Carlson's Uniqueness Theorem (Strong Positive-Integer Form):**
If `f : ℂ → ℂ` satisfies `IsCarlsonGrowth` and vanishes at every integer `n ≥ 1`, then `f = 0` on
`{z : ℂ | 0 ≤ z.re}`. -/
theorem carlson_eq_zero_on_right_half_plane_of_pos_nat {f : ℂ → ℂ} (hf : IsCarlsonGrowth f)
    (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0) :
    EqOn f 0 {z : ℂ | 0 ≤ z.re} := by
  obtain ⟨A, hA_lt, B, M, hA_nn, hB_nn, hM_pos, haniso⟩ := hf.anisotropic_bound
  have hf_global : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp ((B + A) * ‖z‖) := fun z hz =>
    (haniso z hz).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        have hre := Complex.re_le_norm z
        have him := Complex.abs_im_le_norm z
        nlinarith)) hM_pos.le
  have hB' : 0 ≤ B + A := add_nonneg hB_nn hA_nn
  have hq_diff : DifferentiableOn ℂ (carlsonQuotient f) {z : ℂ | 0 < z.re} :=
    differentiableOn_carlsonQuotient hf.diffCont.differentiableOn hnat
  have hq_bound := norm_carlsonQuotient_le_on_half_plane hf.diffCont.differentiableOn hnat
    hB' hM_pos hf_global
  let g : ℂ → ℂ := fun w => carlsonQuotient f (w + 1 / 2)
  let Cg : ℝ := (sinLowerConst⁻¹ * M * Real.exp (B + A)) * Real.exp ((B + A) * (1 / 2))
  have hc₀_pos : 0 < sinLowerConst := sinLowerConst_pos
  have hCg_pos : 0 < Cg := by positivity
  have hg_diff_ext : DifferentiableOn ℂ g {w : ℂ | (-1 / 4 : ℝ) < w.re} := by
    have hmaps : MapsTo (fun w : ℂ => w + 1 / 2) {w : ℂ | (-1 / 4 : ℝ) < w.re}
        {z : ℂ | 0 < z.re} := fun w hw => by
      simp only [mem_ofPred_eq, add_re] at hw ⊢
      have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [hhalf_re]; linarith
    exact hq_diff.comp (differentiable_id.add_const (1 / 2 : ℂ)).differentiableOn hmaps
  have hg_diffCont : DiffContOnCl ℂ g {w : ℂ | 0 < w.re} :=
    ⟨hg_diff_ext.mono fun w hw => by simp only [mem_ofPred_eq] at hw ⊢; linarith,
      hg_diff_ext.continuousOn.mono <| by
        rw [closure_setOfPred_lt_re]; intro w hw; simp only [mem_ofPred_eq] at hw ⊢; linarith⟩
  have hg_bound : ∀ w : ℂ, 0 ≤ w.re → ‖g w‖ ≤ Cg * Real.exp ((B + A) * ‖w‖) := fun w hw => by
    have hw_half : (1 / 2 : ℝ) ≤ (w + (1 / 2 : ℂ)).re := by
      have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [add_re, hhalf_re]; linarith
    have hnorm : ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + 1 / 2 :=
      (norm_add_le w (1 / 2 : ℂ)).trans (by norm_num)
    calc
      ‖g w‖ ≤ (sinLowerConst⁻¹ * M * Real.exp (B + A)) *
          Real.exp ((B + A) * ‖w + (1 / 2 : ℂ)‖) := hq_bound (w + 1 / 2) hw_half
      _ ≤ (sinLowerConst⁻¹ * M * Real.exp (B + A)) * Real.exp ((B + A) * (‖w‖ + 1 / 2)) := by
        gcongr
      _ = Cg * Real.exp ((B + A) * ‖w‖) := by
        have hexp : Real.exp ((B + A) * (‖w‖ + 1 / 2)) =
            Real.exp ((B + A) * (1 / 2)) * Real.exp ((B + A) * ‖w‖) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; dsimp only [Cg]; ring
  have hg_exp : ∃ c < (2 : ℝ), ∃ K,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}] fun w => Real.exp (K * ‖w‖ ^ c) := by
    refine ⟨1, one_lt_two, B + A, .of_bound Cg ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hg_bound w hw.le
  have hg_imag : ∃ C₀, ∀ y : ℝ, ‖g ((y : ℂ) * I)‖ ≤ C₀ := by
    refine ⟨2 * M * Real.exp (B / 2), fun y => ?_⟩
    have harg : (y : ℂ) * I + 1 / 2 = 1 / 2 + (y : ℂ) * I := add_comm _ _
    have hsin_eq := norm_sin_pi_half_add_mul_I y
    have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * (1 / 2 + (y : ℂ) * I)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsin_eq; linarith
    have hcosh_ge : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
      have habs_cosh : Real.cosh (Real.pi * |y|) = Real.cosh (Real.pi * y) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_nonpos hy, mul_neg, Real.cosh_neg]
      rw [← habs_cosh, Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * |y|))]
    have hf_im : ‖f (1 / 2 + (y : ℂ) * I)‖ ≤ M * Real.exp (B * (1 / 2) + A * |y|) := by
      have hre1 : (1 / 2 + (y : ℂ) * I).re = 1 / 2 := by norm_num
      have him1 : (1 / 2 + (y : ℂ) * I).im = y := by simp
      have h0 := haniso (1 / 2 + (y : ℂ) * I) (by rw [hre1]; norm_num)
      rwa [hre1, him1] at h0
    dsimp only [g]; rw [harg]
    calc
      ‖carlsonQuotient f (1 / 2 + (y : ℂ) * I)‖
        = ‖f (1 / 2 + (y : ℂ) * I)‖ / Real.cosh (Real.pi * y) := by
          unfold carlsonQuotient; simp only [hsin_ne, ↓reduceIte, norm_div, hsin_eq]
      _ ≤ (M * Real.exp (B * (1 / 2) + A * |y|)) / (Real.exp (Real.pi * |y|) / 2) :=
        div_le_div₀ (by positivity) hf_im (by positivity) hcosh_ge
      _ = 2 * M * Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by
        have : Real.exp (B * (1 / 2) + A * |y|) / Real.exp (Real.pi * |y|) =
            Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by
          rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
        calc
          M * Real.exp (B * (1 / 2) + A * |y|) / (Real.exp (Real.pi * |y|) / 2)
            = 2 * M * (Real.exp (B * (1 / 2) + A * |y|) / Real.exp (Real.pi * |y|)) := by ring
          _ = 2 * M * Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by rw [this]; ring
      _ ≤ 2 * M * Real.exp (B / 2) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
      _ = 2 * M * Real.exp (B / 2) := mul_one _
  have hg_super : SuperpolynomialDecay atTop Real.exp fun x : ℝ => ‖g x‖ :=
    PhragmenLindelof.superpolynomialDecay_of_sin_quotient hA_lt hA_nn hB_nn hM_pos hCg_pos
      hg_diff_ext hg_bound haniso
      (fun w hne => by dsimp only [g]; unfold carlsonQuotient; simp only [hne, ↓reduceIte])
  have hg_zero : EqOn g 0 {w : ℂ | 0 ≤ w.re} :=
    PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
      hg_diffCont hg_exp hg_super hg_imag
  have hf_analytic : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
    hf.diffCont.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 / 2 : ℂ), f z = 0 := by
    refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre_diff : |(z - (3 / 2 : ℂ)).re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt hz
    simp only [sub_re] at hre_diff
    have hz_re : (1 / 2 : ℝ) ≤ z.re := by
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this, abs_lt] at hre_diff; linarith
    have hw_zero : g (z - 1 / 2) = 0 := hg_zero <| by
      simp only [mem_ofPred_eq, sub_re]
      have : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [this]; linarith
    have hq_zero : carlsonQuotient f z = 0 := by simpa [g] using hw_zero
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro h0
      obtain ⟨k, _, rfl⟩ := sin_pi_mul_eq_zero_pos_re (by linarith) h0
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this, abs_lt] at hre_diff; simp only [natCast_re] at hre_diff
      have hk_lt2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
      have hk_gt1 : 1 < k := by exact_mod_cast (by linarith : (1 : ℝ) < (k : ℝ))
      omega
    unfold carlsonQuotient at hq_zero
    simp only [hsin_ne, ↓reduceIte, div_eq_zero_iff, or_false] at hq_zero
    exact hq_zero
  have h32_mem : (3 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp only [mem_ofPred_eq]; norm_num
  have hopen_zero : EqOn f 0 {z : ℂ | 0 < z.re} :=
    hf_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_re_gt 0).isPreconnected h32_mem hfreq
  simpa only [closure_setOfPred_lt_re, Pi.zero_def] using
    EqOn.of_subset_closure hopen_zero hf.diffCont.continuousOn continuousOn_const
      subset_closure Subset.rfl

/-- **Carlson's Uniqueness Theorem:**
An analytic function in `IsCarlsonGrowth` vanishing on `ℕ` vanishes identically on `0 ≤ Re z`. -/
theorem carlson_eq_zero_on_right_half_plane {f : ℂ → ℂ} (hf : IsCarlsonGrowth f)
    (hnat : ∀ n : ℕ, f n = 0) :
    EqOn f 0 {z : ℂ | 0 ≤ z.re} :=
  carlson_eq_zero_on_right_half_plane_of_pos_nat hf fun n _ => hnat n

/-- **Carlson's Half-Plane Extensionality Theorem:**
Two functions in `IsCarlsonGrowth` that agree on `ℕ` are equal across `{z : ℂ | 0 ≤ z.re}`. -/
theorem carlson_eqOn_right_half_plane {f g : ℂ → ℂ} (hf : IsCarlsonGrowth f)
    (hg : IsCarlsonGrowth g) (hnat : ∀ n : ℕ, f n = g n) :
    EqOn f g {z : ℂ | 0 ≤ z.re} := fun _z hz =>
  sub_eq_zero.mp <|
    carlson_eq_zero_on_right_half_plane (hf.sub hg) (fun n => sub_eq_zero.mpr (hnat n)) hz

/-- **Entire Carlson Uniqueness Theorem:**
Two entire functions in `IsCarlsonGrowth` that agree on `ℕ` are identically equal on `ℂ`. -/
theorem carlson_entire_eq_of_nat_eq {f g : ℂ → ℂ} (hdf : Differentiable ℂ f)
    (hdg : Differentiable ℂ g) (hf : IsCarlsonGrowth f) (hg : IsCarlsonGrowth g)
    (hnat : ∀ n : ℕ, f n = g n) :
    f = g := by
  have heq_right : EqOn f g {z : ℂ | 0 ≤ z.re} := carlson_eqOn_right_half_plane hf hg hnat
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    exact heq_right (le_of_lt hz)
  funext z
  exact (hdf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hdg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) hfreq
    (mem_univ z)

/-- **Uniqueness of the Ramanujan Coefficient Symbol on Half-Planes:**
If `φ₁, φ₂` are holomorphic on `{z : ℂ | -δ < z.re}` (`0 < δ`), satisfy `IsCarlsonGrowth`, and match
on `ℕ`, then `φ₁(-s) = φ₂(-s)` and `Γ(s) * φ₁(-s) = Γ(s) * φ₂(-s)` for all `s.re < δ`. -/
theorem ramanujan_symbol_unique_on_half_plane {δ : ℝ} (hδ : 0 < δ) {φ₁ φ₂ : ℂ → ℂ}
    (hd₁ : DifferentiableOn ℂ φ₁ {z : ℂ | -δ < z.re})
    (hd₂ : DifferentiableOn ℂ φ₂ {z : ℂ | -δ < z.re})
    (hc₁ : IsCarlsonGrowth φ₁) (hc₂ : IsCarlsonGrowth φ₂)
    (hnat : ∀ k : ℕ, φ₁ k = φ₂ k) {s : ℂ} (hs : s.re < δ) :
    φ₁ (-s) = φ₂ (-s) ∧ Complex.Gamma s * φ₁ (-s) = Complex.Gamma s * φ₂ (-s) := by
  have heq_right : EqOn φ₁ φ₂ {z : ℂ | 0 ≤ z.re} := carlson_eqOn_right_half_plane hc₁ hc₂ hnat
  have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), φ₁ z = φ₂ z := by
    refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    exact heq_right (le_of_lt hz)
  have h1_mem : (1 : ℂ) ∈ {z : ℂ | -δ < z.re} := by simp only [mem_ofPred_eq, one_re]; linarith
  have hneg_mem : -s ∈ {z : ℂ | -δ < z.re} := by simp only [mem_ofPred_eq, neg_re]; linarith
  have heq : φ₁ (-s) = φ₂ (-s) :=
    (hd₁.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      (hd₂.analyticOnNhd hopen) (convex_re_gt (-δ)).isPreconnected h1_mem hfreq hneg_mem
  exact ⟨heq, congrArg (Complex.Gamma s * ·) heq⟩

/-- **Uniqueness of Entire Ramanujan Coefficient Symbols:**
Two entire functions `φ₁, φ₂` in `IsCarlsonGrowth` agreeing on `ℕ` yield identical Mellin–Gamma
products `Γ(s) * φ₁(-s) = Γ(s) * φ₂(-s)` everywhere on `ℂ`. -/
theorem ramanujan_symbol_unique_entire {φ₁ φ₂ : ℂ → ℂ}
    (hd₁ : Differentiable ℂ φ₁) (hd₂ : Differentiable ℂ φ₂)
    (hc₁ : IsCarlsonGrowth φ₁) (hc₂ : IsCarlsonGrowth φ₂)
    (hnat : ∀ k : ℕ, φ₁ k = φ₂ k) (s : ℂ) :
    Complex.Gamma s * φ₁ (-s) = Complex.Gamma s * φ₂ (-s) := by
  rw [carlson_entire_eq_of_nat_eq hd₁ hd₂ hc₁ hc₂ hnat]

end Complex
