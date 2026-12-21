/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Complex.SineAndPhragmenLindelof
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Dual Mellin Inversion and Hardy's Analytic Mellin–Barnes Strip Master Theorem

This file establishes the dual Mellin inversion formula `mellin_mellinInv_eq` and **Hardy's
Mellin–Barnes analytic strip Ramanujan Master Theorem** `hasMellin_hardyRamanujan_strip`:

* `mellin_mellinInv_eq`: `mellin (mellinInv σ G) s = G s` along `Re s = σ`.
* `IsHardyRamanujanSymbol`, `hardyNormalizedSymbol`, `hardyMellinKernel`, and `hardyRamanujanFn`.
* `hardyMellinBarnes_contour_shift` and `hasMellin_hardyRamanujan_strip`:
  `HasMellin (hardyRamanujanFn δ ψ) s (Complex.Gamma s * hardyNormalizedSymbol ψ (-s))` on
  `0 < s.re < δ`.
-/

@[expose] public section

noncomputable section

open Set Filter Asymptotics Metric MeasureTheory Complex
open scoped Topology Real Nat FourierTransform

private theorem rexp_neg_deriv_on_univ :
    ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x := fun x _ =>
  mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image_univ : (Real.exp ∘ Neg.neg) '' (univ : Set ℝ) = Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn_univ : (univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

/-- **Dual Mellin Inversion Formula:**
If `G : ℂ → ℂ` is vertically integrable on `Re s = σ`, `mellinInv σ G` is Mellin-convergent at `σ`,
and `y ↦ G (σ + i y)` is continuous at `s.im` (`s.re = σ`), then `mellin (mellinInv σ G) s = G s`.
-/
theorem mellin_mellinInv_eq (σ : ℝ) (G : ℂ → ℂ) {s : ℂ} (hs : s.re = σ)
    (hG : Complex.VerticalIntegrable G σ)
    (hInv : MellinConvergent (mellinInv σ G) (σ : ℂ))
    (hGs : ContinuousAt (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) s.im) :
    mellin (mellinInv σ G) s = G s := by
  let g : ℝ → ℂ := fun y => G ((σ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * I)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hg_int : Integrable g := by
    refine (hG.comp_mul_left' h2pi_ne).congr (Eventually.of_forall fun y => ?_)
    dsimp only [g, Function.comp_apply]; congr 1; push_cast; ring
  have hbridge : ∀ u : ℝ,
      Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u)) = 𝓕⁻ g u := fun u => by
    have hx : 0 < Real.exp (-u) := Real.exp_pos (-u)
    rw [mellinInv_eq_fourierInv σ G hx]
    have hlog : -Real.log (Real.exp (-u)) = u := by rw [Real.log_exp, neg_neg]
    have hcpow : ((Real.exp (-u) : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (σ * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le, ← Real.exp_mul]; congr 2; ring
    rw [hlog, hcpow, ← Complex.coe_smul (Real.exp (-σ * u)), ← mul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have hzero : -σ * u + σ * u = 0 := by ring
    rw [hzero, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hFinv_int : Integrable (𝓕⁻ g) := by
    have hmc := hInv
    rw [MellinConvergent, ← rexp_neg_image_univ,
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        rexp_neg_deriv_on_univ rexp_neg_injOn_univ, integrableOn_univ] at hmc
    have hmc' : Integrable (fun u : ℝ =>
        Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u))) := by
      refine hmc.congr (Eventually.of_forall fun u => ?_)
      dsimp only [Function.comp_apply]
      rw [abs_neg, abs_of_pos (Real.exp_pos (-u)), ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (Real.exp_pos (-u)).le, ← Real.exp_mul,
        ← Complex.coe_smul (Real.exp (-u)), ← mul_smul, ← Complex.ofReal_mul,
        ← Real.exp_add, Complex.coe_smul]
      congr 2; ring
    exact hmc'.congr (Eventually.of_forall hbridge)
  have hFg_int : Integrable (𝓕 g) := by
    have hrel : (fun v : ℝ => 𝓕 g v) = fun v : ℝ => 𝓕⁻ g (-v) := by
      funext v; rw [Real.fourier_eq', Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only; rw [inner_neg_right]; congr 1; congr 1; push_cast; ring
    change Integrable (fun v : ℝ => 𝓕 g v); rw [hrel]; exact hFinv_int.comp_neg
  have hg_cont : ContinuousAt g (s.im / (2 * Real.pi)) := by
    have hmul_cont : ContinuousAt (fun v : ℝ => (2 * Real.pi) * v) (s.im / (2 * Real.pi)) :=
      (continuous_const.mul continuous_id).continuousAt
    have hval : (2 * Real.pi) * (s.im / (2 * Real.pi)) = s.im := mul_div_cancel₀ s.im h2pi_ne
    have hGs' : ContinuousAt (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I))
        ((2 * Real.pi) * (s.im / (2 * Real.pi))) := by rwa [hval]
    refine (ContinuousAt.comp (g := fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I))
      hGs' hmul_cont).congr (Eventually.of_forall fun v => ?_)
    dsimp only [g, Function.comp_apply]; congr 1; push_cast; ring
  calc
    mellin (mellinInv σ G) s
      = 𝓕 (fun u : ℝ => Real.exp (-s.re * u) • mellinInv σ G (Real.exp (-u)))
          (s.im / (2 * Real.pi)) := mellin_eq_fourier (mellinInv σ G)
    _ = 𝓕 (𝓕⁻ g) (s.im / (2 * Real.pi)) := by
      have hfun_eq : (fun u : ℝ => Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u))) =
          𝓕⁻ g := funext hbridge
      rw [hs, hfun_eq]
    _ = g (s.im / (2 * Real.pi)) := hg_int.fourier_fourierInv_eq hFg_int hg_cont
    _ = G s := by
      dsimp only [g]; congr 1
      have hdiv : (((2 * Real.pi) * (s.im / (2 * Real.pi)) : ℝ) : ℂ) = (s.im : ℂ) :=
        congrArg Complex.ofReal (mul_div_cancel₀ s.im h2pi_ne)
      push_cast at hdiv ⊢
      rw [hdiv, ← hs, Complex.re_add_im]

/-- **Hardy's Half-Plane Analytic Coefficient Class `H(δ, P, A)`:**
An unnormalized Ramanujan series symbol `ψ : ℂ → ℂ` holomorphic on `{z : ℂ | -δ < z.re}`
(`0 < δ ≤ 1`), continuous on `{z : ℂ | -δ ≤ z.re}`, and satisfying
`‖ψ(σ + i t)‖ ≤ C * exp(P σ + A |t|)` with `0 ≤ A < π`. -/
structure IsHardyRamanujanSymbol (δ P A : ℝ) (ψ : ℂ → ℂ) : Prop where
  δ_pos : 0 < δ
  δ_le_one : δ ≤ 1
  A_nonneg : 0 ≤ A
  A_lt_pi : A < Real.pi
  diffCont : DiffContOnCl ℂ ψ {z : ℂ | -δ < z.re}
  bound : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, -δ ≤ z.re → ‖ψ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)

/-- Factorial-normalized Ramanujan symbol `φ(z) = Γ(z + 1) * ψ(z)` associated to `ψ`. -/
def hardyNormalizedSymbol (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) * ψ z

/-- At natural numbers `k : ℕ`, `hardyNormalizedSymbol ψ k / k! = ψ k`. -/
theorem hardyNormalizedSymbol_div_factorial (ψ : ℂ → ℂ) (k : ℕ) :
    hardyNormalizedSymbol ψ k / (k ! : ℂ) = ψ k := by
  rw [hardyNormalizedSymbol, Complex.Gamma_nat_eq_factorial, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

/-- Euler reflection bridge `Γ(s) * φ(-s) = (π / sin(π s)) * ψ(-s)` for `φ(z) = Γ(z + 1) * ψ(z)`. -/
theorem gamma_mul_hardyNormalizedSymbol_neg (ψ : ℂ → ℂ) (s : ℂ) :
    Complex.Gamma s * hardyNormalizedSymbol ψ (-s) =
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) * ψ (-s) := by
  rw [hardyNormalizedSymbol, show -s + 1 = 1 - s by ring, ← mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub]

/-- Hardy's Mellin–Barnes kernel `G(s) = (π / sin(π s)) * ψ(-s)`. -/
def hardyMellinKernel (ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) * ψ (-s)

/-- Hardy's Mellin–Barnes function `F_ψ(x)` on `(0, ∞)`, defined along `Re s = δ / 2`. -/
def hardyRamanujanFn (δ : ℝ) (ψ : ℂ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then mellinInv (δ / 2) (hardyMellinKernel ψ) x else 0

private theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-c * y)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hc
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Ioi 0) :=
    hpos.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have h2 : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Iic 0) := by
    have hneg : IntegrableOn (fun y : ℝ => Real.exp (-c * (-y))) (Iio 0) := by
      have himg : Neg.neg '' Ioi (0 : ℝ) = Iio 0 := by ext y; simp
      rw [← himg]
      have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt Neg.neg (-1) (Ioi 0) y :=
        fun y _ => (hasDerivAt_neg y).hasDerivWithinAt
      rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv neg_injective.injOn]
      simpa using hpos
    rw [← Iio_union_right, integrableOn_union]
    exact ⟨hneg.congr_fun (fun y hy => by rw [abs_of_neg hy]) measurableSet_Iio, by simp⟩
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  exact ⟨h2, h1⟩

private theorem sin_pi_strip_lower_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ < 1) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ σ ∈ Icc c₁ c₂, m₀ ≤ Real.sin (Real.pi * σ) := by
  let m₀ : ℝ := min (Real.sin (Real.pi * c₁)) (Real.sin (Real.pi * c₂))
  have hm₁ : 0 < Real.sin (Real.pi * c₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hc₁) (by nlinarith [Real.pi_pos])
  have hm₂ : 0 < Real.sin (Real.pi * c₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hc₁.trans_le hc₁₂))
      (by nlinarith [Real.pi_pos])
  refine ⟨m₀, lt_min hm₁ hm₂, fun σ hσ => ?_⟩
  rcases le_or_gt (Real.pi * σ) (Real.pi / 2) with hle | hgt
  · exact (min_le_left _ _).trans <| Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) hle (by nlinarith [Real.pi_pos, hσ.1])
  · rw [← Real.sin_pi_sub (Real.pi * σ)]
    refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub (Real.pi * c₂)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos, hc₂]) (by linarith) (by nlinarith [Real.pi_pos, hσ.2])

private theorem hardyMellinKernel_strip_bound {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ ∈ Icc c₁ c₂, ∀ y : ℝ,
      ‖hardyMellinKernel ψ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        K * Real.exp (-(Real.pi - A) * |y|) := by
  rcases hψ.bound with ⟨C, hC_pos, hC_bound⟩
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := sin_pi_strip_lower_bound hc₁ hc₁₂ (hc₂.trans_le hψ.δ_le_one)
  let R_y : ℝ := 2 / Real.pi
  let K₁ : ℝ := (Real.pi / m₀) * C * Real.exp (|P| * δ + Real.pi * R_y)
  let K₂ : ℝ := (4 * Real.pi) * C * Real.exp (|P| * δ)
  let K : ℝ := max K₁ K₂
  refine ⟨K, lt_of_lt_of_le (by positivity : 0 < K₁) (le_max_left _ _), fun σ hσ y => ?_⟩
  let s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hneg_re : -δ ≤ (-s).re := by simp [s]; linarith [hσ.2]
  have hψ_ub : ‖ψ (-s)‖ ≤ C * Real.exp (|P| * δ + A * |y|) := by
    have h0 := hC_bound (-s) hneg_re
    have hre_neg : (-s).re = -σ := by simp [s]
    have him_neg : |(-s).im| = |y| := by simp [s]
    rw [hre_neg, him_neg] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le)
    have hP : P * (-σ) ≤ |P| * σ :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, abs_of_pos (hc₁.trans_le hσ.1)])
    have hσ_le : |P| * σ ≤ |P| * δ := mul_le_mul_of_nonneg_left (hσ.2.trans hc₂.le) (abs_nonneg P)
    linarith
  rcases le_or_gt |y| R_y with hy_le | hy_gt
  · have hsin_lb : m₀ ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
      have h1 : |Real.sin (Real.pi * σ)| ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
        simpa [s] using Complex.abs_sin_re_le_norm_sin ((Real.pi : ℂ) * s)
      rw [abs_of_nonneg (hm₀_pos.trans_le (hm₀ σ hσ)).le] at h1
      exact (hm₀ σ hσ).trans h1
    have hpi_y : Real.pi * |y| ≤ Real.pi * R_y := mul_le_mul_of_nonneg_left hy_le Real.pi_pos.le
    calc ‖hardyMellinKernel ψ s‖
        = (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖) * ‖ψ (-s)‖ := by
          rw [hardyMellinKernel, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ (Real.pi / m₀) * (C * Real.exp (|P| * δ + A * |y|)) :=
          mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le hm₀_pos hsin_lb)
            hψ_ub (norm_nonneg _) (by positivity)
      _ ≤ (Real.pi / m₀) * (C * Real.exp (|P| * δ + Real.pi * R_y - (Real.pi - A) * |y|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_pos.le)
            (by positivity)
      _ = K₁ * Real.exp (-(Real.pi - A) * |y|) := by
          dsimp only [K₁]
          have : |P| * δ + Real.pi * R_y - (Real.pi - A) * |y| =
              (|P| * δ + Real.pi * R_y) + (-(Real.pi - A) * |y|) := by ring
          rw [this, Real.exp_add]; ring
      _ ≤ K * Real.exp (-(Real.pi - A) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hu_gt : 2 < Real.pi * |y| := by
      have h0 := (div_lt_iff₀ Real.pi_pos).mp hy_gt; linarith
    have hsin_lb : Real.exp (Real.pi * |y|) / 4 ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
      have h1 : |Real.sinh (Real.pi * y)| ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
        simpa [s] using Complex.abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * s)
      rw [Complex.abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos] at h1
      have hexp_u : (3 : ℝ) ≤ Real.exp (Real.pi * |y|) := by
        linarith [Real.add_one_le_exp (Real.pi * |y|)]
      have hexp_neg_u : Real.exp (-(Real.pi * |y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (Real.pi * |y|) / 4 ≤ Real.sinh (Real.pi * |y|) := by
        rw [Real.sinh_eq]; linarith
      exact h2.trans h1
    calc ‖hardyMellinKernel ψ s‖
        = (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖) * ‖ψ (-s)‖ := by
          rw [hardyMellinKernel, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ (Real.pi / (Real.exp (Real.pi * |y|) / 4)) * (C * Real.exp (|P| * δ + A * |y|)) :=
          mul_le_mul
            (div_le_div_of_nonneg_left Real.pi_pos.le (div_pos (Real.exp_pos _) (by norm_num))
              hsin_lb) hψ_ub (norm_nonneg _) (by positivity)
      _ = K₂ * Real.exp (-(Real.pi - A) * |y|) := by
          dsimp only [K₂]
          have hexp_alg : Real.exp (|P| * δ + A * |y|) / Real.exp (Real.pi * |y|) =
              Real.exp (|P| * δ) * Real.exp (-(Real.pi - A) * |y|) := by
            rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
          calc (Real.pi / (Real.exp (Real.pi * |y|) / 4)) * (C * Real.exp (|P| * δ + A * |y|))
              = (4 * Real.pi) * C * (Real.exp (|P| * δ + A * |y|) / Real.exp (Real.pi * |y|)) := by
                ring
            _ = (4 * Real.pi) * C * Real.exp (|P| * δ) * Real.exp (-(Real.pi - A) * |y|) := by
                rw [hexp_alg]; ring
      _ ≤ K * Real.exp (-(Real.pi - A) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem differentiableOn_hardyMellinKernel {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) :
    DifferentiableOn ℂ (hardyMellinKernel ψ) {s : ℂ | 0 < s.re ∧ s.re < δ} := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h0
    obtain ⟨n, hn1, rfl⟩ := Complex.sin_pi_mul_eq_zero_pos_re hs.1 h0
    have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by rw [Complex.natCast_re]; exact_mod_cast hn1
    linarith [hs.2, hψ.δ_le_one]
  have hneg_open : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hneg_mem : -s ∈ {z : ℂ | -δ < z.re} := by simp only [mem_ofPred_eq, neg_re]; linarith [hs.2]
  have hψ_at : DifferentiableAt ℂ (fun w => ψ (-w)) s :=
    (hψ.diffCont.differentiableOn.differentiableAt
      (hneg_open.mem_nhds hneg_mem)).comp s differentiableAt_id.neg
  exact ((differentiableAt_const (Real.pi : ℂ)).div
    ((differentiableAt_id.const_mul (Real.pi : ℂ)).csin) hsin_ne).mul hψ_at

/-- **Contour-Shift Invariance of Hardy's Mellin–Barnes Integral:**
For `ψ` in `IsHardyRamanujanSymbol δ P A ψ`, `x > 0`, and `c₁, c₂ ∈ (0, δ)`,
`mellinInv c₁ (hardyMellinKernel ψ) x = mellinInv c₂ (hardyMellinKernel ψ) x`. -/
theorem hardyMellinBarnes_contour_shift {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo 0 δ) (hc₂ : c₂ ∈ Ioo 0 δ) {x : ℝ} (hx : 0 < x) :
    mellinInv c₁ (hardyMellinKernel ψ) x = mellinInv c₂ (hardyMellinKernel ψ) x := by
  wlog hle : c₁ ≤ c₂ generalizing c₁ c₂
  · exact (this hc₂ hc₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  let H : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) * hardyMellinKernel ψ s
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 0 < s.re ∧ s.re < δ} := by
    have hpow_diff : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (-s)) := fun _ =>
      differentiableAt_id.neg.const_cpow (Or.inl hx_ne)
    exact hpow_diff.differentiableOn.mul (differentiableOn_hardyMellinKernel hψ)
  obtain ⟨K, _, hK_bound⟩ := hardyMellinKernel_strip_bound hψ hc₁.1 hle hc₂.2
  let M_x : ℝ := max (x ^ (-c₁)) (x ^ (-c₂))
  have hMx_bound : ∀ σ ∈ Icc c₁ c₂, ∀ y : ℝ,
      ‖H ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M_x * K * Real.exp (-(Real.pi - A) * |y|) := by
    intro σ hσ y
    have hpow_norm : ‖(x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I))‖ ≤ M_x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_neg : (-((σ : ℂ) + (y : ℂ) * I)).re = -σ := by simp
      rw [hre_neg]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1])).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hσ.2])).trans
          (le_max_right _ _)
    calc ‖H ((σ : ℂ) + (y : ℂ) * I)‖
        = ‖(x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I))‖ *
            ‖hardyMellinKernel ψ ((σ : ℂ) + (y : ℂ) * I)‖ := norm_mul _ _
      _ ≤ M_x * (K * Real.exp (-(Real.pi - A) * |y|)) :=
          mul_le_mul hpow_norm (hK_bound σ hσ y) (norm_nonneg _)
            (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _))
      _ = M_x * K * Real.exp (-(Real.pi - A) * |y|) := by ring
  have hint_vert : ∀ σ ∈ Icc c₁ c₂, Integrable (fun y : ℝ => H ((σ : ℂ) + (y : ℂ) * I)) := by
    intro σ hσ
    have hcont : Continuous (fun y : ℝ => H ((σ : ℂ) + (y : ℂ) * I)) := by
      refine hH_diff.continuousOn.comp_continuous (by fun_prop) fun y => ?_
      simp only [mem_ofPred_eq, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact ⟨hc₁.1.trans_le hσ.1, hσ.2.trans_lt hc₂.2⟩
    exact ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul (M_x * K)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => hMx_bound σ hσ y)
  have htend_c₁ := intervalIntegral_tendsto_integral (hint_vert c₁ (left_mem_Icc.mpr hle))
    tendsto_neg_atTop_atBot tendsto_id
  have htend_c₂ := intervalIntegral_tendsto_integral (hint_vert c₂ (right_mem_Icc.mpr hle))
    tendsto_neg_atTop_atBot tendsto_id
  have hhoriz_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdecay : Tendsto (fun T : ℝ =>
        (M_x * K * Real.exp (-(Real.pi - A) * T)) * |c₂ - c₁|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => -(Real.pi - A) * T) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (sub_pos.mpr hψ.A_lt_pi))).congr fun T => by
            dsimp only [Function.comp_apply, id_eq]; ring
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (M_x * K)).mul_const |c₂ - c₁|
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    rw [uIoc_of_le hle] at hσ
    have habs_y : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hT]
    simpa [habs_y] using hMx_bound σ ⟨hσ.1.le, hσ.2⟩ (sgn * T)
  have hdiff_zero : (∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) -
      (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I)) = 0 := by
    have hrect : ∀ᶠ T : ℝ in atTop,
        I • ((∫ y : ℝ in (-T)..T, H ((c₂ : ℂ) + (y : ℂ) * I)) -
          (∫ y : ℝ in (-T)..T, H ((c₁ : ℂ) + (y : ℂ) * I))) =
        (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
      let z₀ : ℂ := (c₁ : ℂ) + ((-T : ℝ) : ℂ) * I
      let w₀ : ℂ := (c₂ : ℂ) + (T : ℂ) * I
      have hz₀_re : z₀.re = c₁ := by simp [z₀]
      have hz₀_im : z₀.im = -T := by simp [z₀]
      have hw₀_re : w₀.re = c₂ := by simp [w₀]
      have hw₀_im : w₀.im = T := by simp [w₀]
      have hsub_rect : (uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im) ⊆
          {s : ℂ | 0 < s.re ∧ s.re < δ} := by
        intro s hs; rw [mem_reProdIm, hz₀_re, hw₀_re, uIcc_of_le hle] at hs
        exact ⟨hc₁.1.trans_le hs.1.1, hs.1.2.trans_lt hc₂.2⟩
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₀ w₀
        (hH_diff.mono hsub_rect)
      rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
      simp only [smul_eq_mul] at hcauchy ⊢; linear_combination hcauchy
    have ht1 := (htend_c₂.sub htend_c₁).const_smul I
    have ht2 : Tendsto (fun T : ℝ =>
        (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
      simpa using (hhoriz_zero 1 (by norm_num)).sub (hhoriz_zero (-1) (by norm_num))
    have hI_zero : I * ((∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I))) = 0 := by
      simpa only [smul_eq_mul] using tendsto_nhds_unique (ht1.congr' hrect) ht2
    exact (mul_eq_zero.mp hI_zero).resolve_left Complex.I_ne_zero
  have hint_eq : (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) := (sub_eq_zero.mp hdiff_zero).symm
  simp only [mellinInv, smul_eq_mul, H] at hint_eq ⊢; rw [hint_eq]

/-- **Hardy's Analytic Strip Ramanujan Master Theorem (`0 < Re s < δ`):**
For `ψ` in `IsHardyRamanujanSymbol δ P A ψ` and `φ = hardyNormalizedSymbol ψ`,
`HasMellin (hardyRamanujanFn δ ψ) s (Complex.Gamma s * φ (-s))` across `0 < s.re < δ`. -/
theorem hasMellin_hardyRamanujan_strip {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) {s : ℂ} (hs_lo : 0 < s.re) (hs_hi : s.re < δ) :
    HasMellin (hardyRamanujanFn δ ψ) s
      (Complex.Gamma s * hardyNormalizedSymbol ψ (-s)) := by
  let F : ℝ → ℂ := hardyRamanujanFn δ ψ
  let G : ℂ → ℂ := hardyMellinKernel ψ
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith [hψ.δ_pos], by linarith [hψ.δ_pos]⟩
  have hF_eq : ∀ c ∈ Ioo 0 δ, ∀ x : ℝ, 0 < x → F x = mellinInv c G x := fun c hc x hx => by
    dsimp only [F, hardyRamanujanFn]; simp only [hx, ↓reduceIte]
    exact hardyMellinBarnes_contour_shift hψ hδ2 hc hx
  have hF_rpow_bound : ∀ c ∈ Ioo 0 δ, ∃ M_c : ℝ,
      ∀ x : ℝ, 0 < x → ‖F x‖ ≤ M_c * x ^ (-c) := by
    intro c hc
    obtain ⟨K, _, hK⟩ := hardyMellinKernel_strip_bound hψ hc.1 le_rfl hc.2
    let I_K : ℝ := ∫ y : ℝ, K * Real.exp (-(Real.pi - A) * |y|)
    refine ⟨(1 / (2 * Real.pi)) * I_K, fun x hx => ?_⟩
    rw [hF_eq c hc x hx, mellinInv, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) • G ((c : ℂ) + (y : ℂ) * I)‖ ≤
        (x ^ (-c)) * I_K := by
      have hmono : ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) • G ((c : ℂ) + (y : ℂ) * I)‖ ≤
          ∫ y : ℝ, x ^ (-c) * (K * Real.exp (-(Real.pi - A) * |y|)) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _)
          (((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul K).const_mul (x ^ (-c)))
          (Eventually.of_forall fun y => ?_))
        dsimp only; rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
        have hre_neg : (-((c : ℂ) + (y : ℂ) * I)).re = -c := by simp
        rw [hre_neg]
        exact mul_le_mul_of_nonneg_left (hK c (left_mem_Icc.mpr le_rfl) y)
          (Real.rpow_nonneg hx.le _)
      rwa [integral_const_mul] at hmono
    calc 1 / (2 * Real.pi) *
          ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) • G ((c : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * Real.pi) * (x ^ (-c) * I_K) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (2 * Real.pi) * I_K * x ^ (-c) := by ring
  have hF_cont : ContinuousOn F (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x₀ hx₀
    obtain ⟨K, _, hK⟩ := hardyMellinKernel_strip_bound hψ hδ2.1 le_rfl hδ2.2
    let M₀ : ℝ := max ((x₀ / 2) ^ (-(δ / 2))) ((2 * x₀) ^ (-(δ / 2)))
    let bound : ℝ → ℝ := fun y => M₀ * (K * Real.exp (-(Real.pi - A) * |y|))
    have hbound_int : Integrable bound :=
      ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul K).const_mul M₀
    have hball_pos : ball x₀ (x₀ / 2) ⊆ Ioi 0 := fun x hx => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hx; simp only [mem_Ioi]; linarith [mem_Ioi.mp hx₀]
    have hG_meas : AEStronglyMeasurable
        (fun y : ℝ => G (((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.aestronglyMeasurable <|
        (differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
          fun y => ?_
      simp only [mem_ofPred_eq, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact ⟨hδ2.1, hδ2.2⟩
    have hint_cont : ContinuousAt
        (fun x : ℝ => ∫ y : ℝ, (x : ℂ) ^ (-(((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) •
          G (((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) x₀ := by
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
        have hx_pos : 0 < x := hball_pos hx
        exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).aestronglyMeasurable.smul hG_meas
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
        refine Eventually.of_forall fun y => ?_
        have hx_pos : 0 < x := hball_pos hx
        rw [mem_ball, Real.dist_eq, abs_lt] at hx
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre_neg : (-(((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re = -(δ / 2) := by simp
        rw [hre_neg]
        have hx_pow : x ^ (-(δ / 2)) ≤ M₀ := by
          refine (?_ : x ^ (-(δ / 2)) ≤ (x₀ / 2) ^ (-(δ / 2))).trans (le_max_left _ _)
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (half_pos hx₀).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx₀) _)
            (Real.rpow_le_rpow (half_pos hx₀).le (by linarith) hδ2.1.le)
        exact mul_le_mul hx_pow (hK (δ / 2) (left_mem_Icc.mpr le_rfl) y) (norm_nonneg _)
          (le_trans (Real.rpow_nonneg (half_pos hx₀).le _) (le_max_left _ _))
      · exact Eventually.of_forall fun _ =>
          (continuous_ofReal.continuousAt.cpow continuousAt_const
            (Complex.ofReal_mem_slitPlane.mpr hx₀)).smul continuousAt_const
    have hsmul_cont : ContinuousAt (fun x : ℝ => mellinInv (δ / 2) G x) x₀ :=
      hint_cont.const_smul (1 / (2 * Real.pi) : ℝ)
    refine hsmul_cont.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
    have hx_pos : 0 < x := hball_pos hx
    dsimp only [F, G, hardyRamanujanFn]; simp [hx_pos]
  have hF_loc : LocallyIntegrableOn F (Ioi 0) := hF_cont.locallyIntegrableOn measurableSet_Ioi
  let c₁ : ℝ := s.re / 2
  let c₂ : ℝ := (s.re + δ) / 2
  obtain ⟨M₁, hM₁⟩ := hF_rpow_bound c₁ ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  obtain ⟨M₂, hM₂⟩ := hF_rpow_bound c₂ ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  have hF_top : F =O[atTop] (· ^ (-c₂)) := by
    refine .of_bound (max 0 M₂) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact (hM₂ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _))
  have hF_bot : F =O[𝓝[>] 0] (· ^ (-c₁)) := by
    refine .of_bound (max 0 M₁) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact (hM₁ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _))
  have hconv_s : MellinConvergent F s :=
    mellinConvergent_of_isBigO_rpow hF_loc hF_top (by dsimp [c₂]; linarith)
      hF_bot (by dsimp [c₁]; linarith)
  have hconv_re : MellinConvergent F (s.re : ℂ) :=
    mellinConvergent_of_isBigO_rpow hF_loc hF_top (by simp; dsimp [c₂]; linarith)
      hF_bot (by simp; dsimp [c₁]; linarith)
  have hF_ae_eq : MellinConvergent (mellinInv s.re G) (s.re : ℂ) := by
    refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi).mp hconv_re
    change (x : ℂ) ^ ((s.re : ℂ) - 1) • F x = (x : ℂ) ^ ((s.re : ℂ) - 1) • mellinInv s.re G x
    rw [hF_eq s.re ⟨hs_lo, hs_hi⟩ x hx]
  have hmellin_eq : mellin F s = mellin (mellinInv s.re G) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    change (x : ℂ) ^ (s - 1) • F x = (x : ℂ) ^ (s - 1) • mellinInv s.re G x
    rw [hF_eq s.re ⟨hs_lo, hs_hi⟩ x hx]
  have hG_vert : Complex.VerticalIntegrable G s.re := by
    obtain ⟨K, _, hK⟩ := hardyMellinKernel_strip_bound hψ hs_lo le_rfl hs_hi
    have hcont : Continuous (fun y : ℝ => G ((s.re : ℂ) + (y : ℂ) * I)) :=
      (differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
        fun y => by simp [hs_lo, hs_hi]
    exact ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul K).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => hK s.re (left_mem_Icc.mpr le_rfl) y)
  have hG_cont : ContinuousAt (fun y : ℝ => G ((s.re : ℂ) + (y : ℂ) * I)) s.im :=
    ((differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
      fun y => by simp [hs_lo, hs_hi]).continuousAt
  refine ⟨hconv_s, ?_⟩
  rw [hmellin_eq, mellin_mellinInv_eq s.re G rfl hG_vert hF_ae_eq hG_cont]
  dsimp only [G, hardyMellinKernel]
  rw [← gamma_mul_hardyNormalizedSymbol_neg]
