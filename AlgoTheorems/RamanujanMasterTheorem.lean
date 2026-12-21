/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Carlson's Uniqueness Theorem and Hardy's Ramanujan Master Theorem

This file formalizes **Carlson's uniqueness theorem** on the right half-plane (together with its
critical exponential-type `π` sharpness falsifier `z ↦ sin (π z)`) and **Hardy's rigorous form of
Ramanujan's Master Theorem** connecting the Mellin transform `mellin f s` to Euler's `Γ` function
and analytic Taylor-coefficient interpolations `φ(-s)`:
`∫ x in Ioi 0, x ^ (s - 1) * f x = Γ(s) * φ(-s)`.

## Main statements

* `RamanujanMaster.carlson_boundary_falsifier_sin_pi` and
  `RamanujanMaster.ramanujan_symbol_nonunique_at_type_pi`: `z ↦ Complex.sin (π * z)` is entire,
  vanishes at every `n : ℕ`, and has exponential type `≤ π` (`‖sin (π z)‖ ≤ exp (π |Im z|)`), yet
  evaluates to `1` at `z = 1 / 2`, proving that the strict `< π` imaginary-axis growth condition in
  Carlson's theorem and Ramanujan's Master Theorem cannot be relaxed to `≤ π`.
* `RamanujanMaster.carlson_eq_zero_on_right_half_plane_of_pos_nat`,
  `RamanujanMaster.carlson_eq_zero_on_right_half_plane`, and
  `RamanujanMaster.carlson_eqOn_right_half_plane`: Carlson's theorem proved via
  `PhragmenLindelof.quadrant_I`, `PhragmenLindelof.quadrant_IV`, `dslope` singularity removal,
  `PhragmenLindelof.horizontal_strip`, and
  `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay`.
* `RamanujanMaster.ramanujan_symbol_unique_on_half_plane` and
  `RamanujanMaster.ramanujan_symbol_unique_entire`: uniqueness of the Ramanujan coefficient symbol
  `φ(-s)` and `Γ(s) * φ(-s)` from agreement at natural numbers `φ₁(k) = φ₂(k)` (`k : ℕ`).
* `RamanujanMaster.mellin_mellinInv_eq` and `RamanujanMaster.hasMellin_hardyRamanujan_strip`:
  dual Mellin inversion and Hardy's Mellin–Barnes analytic strip Master Theorem.
* `RamanujanMaster.hasSum_borelRamanujan_series`,
  `RamanujanMaster.hasMellin_borelRamanujan_master`, and concrete non-vacuous witnesses for
  `exp (-x)` (`φ(z) = 1`), `exp (-a * x)` (`φ(z) = a ^ z`), and `(1 + x) ^ (-a)`
  (`φ(z) = Γ(a + z) / Γ(a)` on `0 < Re s < a`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Asymptotics Metric MeasureTheory Complex
open scoped Topology Real Nat

namespace RamanujanMaster

/-! ### Section 1: Complex Sine Modulus Identities and Lower Bounds -/

/-- Exact Pythagorean decomposition of `‖Complex.sin z‖ ^ 2` into `sin²(Re z) + sinh²(Im z)`. -/
theorem norm_sin_sq_eq_sin_sq_add_sinh_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hdecomp : Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hdecomp]
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add]
  have hcosh : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := Real.cosh_sq' z.im
  have hsc : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
  calc
    Real.sin z.re * Real.cosh z.im * (Real.sin z.re * Real.cosh z.im) +
        Real.cos z.re * Real.sinh z.im * (Real.cos z.re * Real.sinh z.im)
      = Real.sin z.re ^ 2 * Real.cosh z.im ^ 2 + Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by ring
    _ = Real.sin z.re ^ 2 * (1 + Real.sinh z.im ^ 2) +
        Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by rw [hcosh]
    _ = Real.sin z.re ^ 2 + (Real.sin z.re ^ 2 + Real.cos z.re ^ 2) * Real.sinh z.im ^ 2 := by ring
    _ = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by rw [hsc, one_mul]

/-- Lower bound `|sinh (Im z)| ≤ ‖sin z‖` holding everywhere in `ℂ`. -/
theorem abs_sinh_im_le_norm_sin (z : ℂ) : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sinh z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq_sin_sq_add_sinh_sq]
    linarith [sq_nonneg (Real.sin z.re)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Lower bound `|sin (Re z)| ≤ ‖sin z‖` holding everywhere in `ℂ`. -/
theorem abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
  have hsq : |Real.sin z.re| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [sq_abs, norm_sin_sq_eq_sin_sq_add_sinh_sq]
    linarith [sq_nonneg (Real.sinh z.im)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Global upper bound `‖sin z‖ ≤ exp |Im z|` holding everywhere in `ℂ`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    simp only [neg_mul, neg_re, mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    simp only [mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc
    ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ * ‖I‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) * 1 / 2 := by
          rw [Complex.norm_I]
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp |z.im| := by ring

/-- Exact modulus of `sin (π (1 / 2 + i y))` along the shifted vertical line `Re z = 1 / 2`. -/
theorem norm_sin_pi_half_add_mul_I (y : ℝ) :
    ‖Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I))‖ = Real.cosh (Real.pi * y) := by
  have hre : (Real.pi * (1 / 2 + (y : ℂ) * I)).re = Real.pi / 2 := by
    simp [mul_add, div_eq_mul_inv]
  have him : (Real.pi * (1 / 2 + (y : ℂ) * I)).im = Real.pi * y := by
    simp [mul_add]
  have hsq : ‖Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I))‖ ^ 2 =
      Real.cosh (Real.pi * y) ^ 2 := by
    rw [norm_sin_sq_eq_sin_sq_add_sinh_sq, hre, him, Real.sin_pi_div_two, one_pow,
      ← Real.cosh_sq']
  have hpos : 0 ≤ Real.cosh (Real.pi * y) := (Real.cosh_pos _).le
  nlinarith [norm_nonneg (Complex.sin (Real.pi * (1 / 2 + (y : ℂ) * I)))]

/-! ### Section 2: Critical Boundary Falsifier (`type = π` Sharpness Witness) -/

/-- **Critical Boundary Falsifier (`type = π` Sharpness Witness):**
The entire function `f(z) = Complex.sin (π * z)` vanishes at every natural number `n : ℕ` and
satisfies exponential type `≤ π` both along vertical lines (`‖f z‖ ≤ exp (π |Im z|)`) and globally
(`‖f z‖ ≤ exp (π ‖z‖)`), yet `f(1 / 2) = 1 ≠ 0`. Thus Carlson's `< π` bound is strictly sharp. -/
theorem carlson_boundary_falsifier_sin_pi :
    let f : ℂ → ℂ := fun z => Complex.sin (Real.pi * z)
    Differentiable ℂ f ∧
      (∀ n : ℕ, f n = 0) ∧
      (∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)) ∧
      (∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * ‖z‖)) ∧
      f (1 / 2) = 1 ∧ f (1 / 2) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_id.const_mul (Real.pi : ℂ)).csin
  · intro n
    have hcast : (Real.pi : ℂ) * (n : ℂ) = ((n * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  · intro z
    have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    calc
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp |((Real.pi : ℂ) * z).im| :=
        norm_sin_le_exp_abs_im _
      _ = Real.exp (Real.pi * |z.im|) := by
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
  · intro z
    have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    calc
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp |((Real.pi : ℂ) * z).im| :=
        norm_sin_le_exp_abs_im _
      _ = Real.exp (Real.pi * |z.im|) := by
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.exp (Real.pi * ‖z‖) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) Real.pi_pos.le
  · have hhalf : (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hhalf, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  · have hhalf : (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hhalf, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    exact one_ne_zero

/-- **Sharpness for Ramanujan's Master Theorem Coefficient Interpolation:**
At exponential type `π`, two entire coefficient symbols `φ₁(z) = 1` and `φ₂(z) = 1 + sin(π z)` have
identical Taylor coefficients `φ₁(k) = φ₂(k) = 1` for every `k : ℕ` and satisfy
`‖φᵢ z‖ ≤ 2 * exp (π |Im z|)`, yet yield distinct Mellin–Gamma values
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
    differentiable_const 1, (differentiable_const 1).add hdiff, ?_, ?_, ?_, ?_⟩
  · intro z
    have h1 : (1 : ℝ) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    rw [norm_one]
    linarith
  · intro z
    have h1 : (1 : ℝ) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    calc
      ‖(1 : ℂ) + Complex.sin (Real.pi * z)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.sin (Real.pi * z)‖ := norm_add_le _ _
      _ ≤ 1 + Real.exp (Real.pi * |z.im|) := by rw [norm_one]; linarith [him z]
      _ ≤ 2 * Real.exp (Real.pi * |z.im|) := by linarith
  · intro k
    simp [hnat k]
  · dsimp only
    have hsin_neg : Complex.sin ((Real.pi : ℂ) * (-(1 / 2 : ℂ))) = -1 := by
      rw [mul_neg, Complex.sin_neg, hhalf]
    have hgamma_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    rw [hsin_neg, add_neg_cancel, mul_zero, mul_one]
    exact hgamma_ne

/-! ### Section 3: Carlson's Uniqueness Theorem via Phragmén–Lindelöf -/

/-- The **Carlson half-plane growth class**: functions holomorphic on `{z : ℂ | 0 < z.re}`,
continuous on `{z : ℂ | 0 ≤ z.re}`, of global exponential type `O(exp (B ‖z‖))` on the closed right
half-plane, and of exponential type strictly `< π` along the imaginary axis. -/
structure IsCarlsonClass (f : ℂ → ℂ) : Prop where
  diffCont : DiffContOnCl ℂ f {z : ℂ | 0 < z.re}
  bound_right : ∃ B C : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ C * Real.exp (B * ‖z‖)
  bound_imag : ∃ A < Real.pi, ∃ C₀ : ℝ, ∀ y : ℝ, ‖f ((y : ℂ) * I)‖ ≤ C₀ * Real.exp (A * |y|)

theorem IsCarlsonClass.sub {f g : ℂ → ℂ} (hf : IsCarlsonClass f) (hg : IsCarlsonClass g) :
    IsCarlsonClass (fun z => f z - g z) where
  diffCont := hf.diffCont.sub hg.diffCont
  bound_right := by
    rcases hf.bound_right with ⟨Bf, Cf, hBf⟩
    rcases hg.bound_right with ⟨Bg, Cg, hBg⟩
    refine ⟨max Bf Bg, max 0 Cf + max 0 Cg, fun z hz => ?_⟩
    have h1 : ‖f z‖ ≤ max 0 Cf * Real.exp (max Bf Bg * ‖z‖) := by
      calc
        ‖f z‖ ≤ Cf * Real.exp (Bf * ‖z‖) := hBf z hz
        _ ≤ max 0 Cf * Real.exp (Bf * ‖z‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max 0 Cf * Real.exp (max Bf Bg * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
            (le_max_left _ _)
    have h2 : ‖g z‖ ≤ max 0 Cg * Real.exp (max Bf Bg * ‖z‖) := by
      calc
        ‖g z‖ ≤ Cg * Real.exp (Bg * ‖z‖) := hBg z hz
        _ ≤ max 0 Cg * Real.exp (Bg * ‖z‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max 0 Cg * Real.exp (max Bf Bg * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
            (le_max_left _ _)
    calc
      ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ (max 0 Cf + max 0 Cg) * Real.exp (max Bf Bg * ‖z‖) := by linarith
  bound_imag := by
    rcases hf.bound_imag with ⟨Af, hAf, Cf, hBf⟩
    rcases hg.bound_imag with ⟨Ag, hAg, Cg, hBg⟩
    refine ⟨max Af Ag, max_lt hAf hAg, max 0 Cf + max 0 Cg, fun y => ?_⟩
    have h1 : ‖f ((y : ℂ) * I)‖ ≤ max 0 Cf * Real.exp (max Af Ag * |y|) := by
      calc
        ‖f ((y : ℂ) * I)‖ ≤ Cf * Real.exp (Af * |y|) := hBf y
        _ ≤ max 0 Cf * Real.exp (Af * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max 0 Cf * Real.exp (max Af Ag * |y|) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
            (le_max_left _ _)
    have h2 : ‖g ((y : ℂ) * I)‖ ≤ max 0 Cg * Real.exp (max Af Ag * |y|) := by
      calc
        ‖g ((y : ℂ) * I)‖ ≤ Cg * Real.exp (Ag * |y|) := hBg y
        _ ≤ max 0 Cg * Real.exp (Ag * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max 0 Cg * Real.exp (max Af Ag * |y|) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
            (le_max_left _ _)
    calc
      ‖f ((y : ℂ) * I) - g ((y : ℂ) * I)‖ ≤ ‖f ((y : ℂ) * I)‖ + ‖g ((y : ℂ) * I)‖ :=
        norm_sub_le _ _
      _ ≤ (max 0 Cf + max 0 Cg) * Real.exp (max Af Ag * |y|) := by linarith

/-- **Anisotropic Phragmén–Lindelöf Upgrade on the Right Half-Plane:**
Applying `PhragmenLindelof.quadrant_I` and `PhragmenLindelof.quadrant_IV` to
`exp ((-B ± i A) z) • f z` upgrades `‖f z‖ ≤ C exp (B ‖z‖)` and `‖f (i y)‖ ≤ C₀ exp (A |y|)`
into the directional estimate `‖f z‖ ≤ M exp (B Re z + A |Im z|)`. -/
theorem anisotropic_bound_of_isCarlsonClass {f : ℂ → ℂ} (hf : IsCarlsonClass f) :
    ∃ A < Real.pi, ∃ B M : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 < M ∧
        ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * z.re + A * |z.im|) := by
  rcases hf.bound_right with ⟨B₀, C₁, hB₀⟩
  rcases hf.bound_imag with ⟨A₀, hA₀_lt, C₀, hA₀⟩
  let A : ℝ := max A₀ 0
  let B : ℝ := max B₀ 0
  let M : ℝ := max 1 (max C₁ C₀)
  have hA_lt : A < Real.pi := max_lt hA₀_lt Real.pi_pos
  have hA_nn : 0 ≤ A := le_max_right _ _
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCf : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * ‖z‖) := fun z hz => by
    calc
      ‖f z‖ ≤ C₁ * Real.exp (B₀ * ‖z‖) := hB₀ z hz
      _ ≤ M * Real.exp (B₀ * ‖z‖) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
      _ ≤ M * Real.exp (B * ‖z‖) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          hM_pos.le
  have hIf : ∀ y : ℝ, ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (A * |y|) := fun y => by
    calc
      ‖f ((y : ℂ) * I)‖ ≤ C₀ * Real.exp (A₀ * |y|) := hA₀ y
      _ ≤ M * Real.exp (A₀ * |y|) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (Real.exp_pos _).le
      _ ≤ M * Real.exp (A * |y|) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
          hM_pos.le
  refine ⟨A, hA_lt, B, M, hA_nn, hB_nn, hM_pos, fun z hz_re => ?_⟩
  rcases le_total 0 z.im with hz_im | hz_im
  · let c₁ : ℂ := (-(B : ℂ)) + (A : ℂ) * I
    let F₁ : ℂ → ℂ := fun w => Complex.exp (c₁ * w) • f w
    have hre_c₁ : ∀ w : ℂ, (c₁ * w).re = -(B * w.re + A * w.im) := fun w => by
      simp only [c₁, add_mul, neg_mul, add_re, neg_re, mul_re, mul_I_im, I_re, ofReal_re,
        ofReal_im, zero_mul, mul_zero, sub_zero]
      ring
    have hd₁ : DiffContOnCl ℂ F₁ (Ioi 0 ×ℂ Ioi 0) :=
      ((differentiable_id.const_mul c₁).cexp.diffContOnCl).smul
        (hf.diffCont.mono fun _ hw => hw.1)
    have hO₁ : ∃ c < (2 : ℝ), ∃ K,
        F₁ =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)]
          fun w => Real.exp (K * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, ‖c₁‖ + B, .of_bound M ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖F₁ w‖ = Real.exp (c₁ * w).re * ‖f w‖ := by rw [norm_smul, Complex.norm_exp]
        _ ≤ Real.exp (‖c₁‖ * ‖w‖) * (M * Real.exp (B * ‖w‖)) := by
          gcongr
          · exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
          · exact hCf w hw.1.le
        _ = M * Real.exp ((‖c₁‖ + B) * ‖w‖) := by
          rw [add_mul, Real.exp_add]; ring
    have hbound : ‖F₁ z‖ ≤ M := by
      refine PhragmenLindelof.quadrant_I hd₁ hO₁ (fun x hx => ?_) (fun y hy => ?_) hz_re hz_im
      · have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
        have hfx : ‖f x‖ ≤ M * Real.exp (B * x) := by
          have h0 := hCf x (by simpa using hx)
          rwa [hnorm] at h0
        have hre_x : (c₁ * (x : ℂ)).re = -(B * x) := by
          rw [hre_c₁]; simp
        calc
          ‖F₁ x‖ = Real.exp (-(B * x)) * ‖f x‖ := by
            rw [norm_smul, Complex.norm_exp, hre_x]
          _ ≤ Real.exp (-(B * x)) * (M * Real.exp (B * x)) :=
            mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le
          _ = M := by
            calc
              Real.exp (-(B * x)) * (M * Real.exp (B * x))
                = M * (Real.exp (-(B * x)) * Real.exp (B * x)) := by ring
              _ = M := by rw [← Real.exp_add]; simp
      · have habs : |y| = y := abs_of_nonneg hy
        have hfy : ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (A * y) := by
          have h0 := hIf y
          rwa [habs] at h0
        have hre_y : (c₁ * ((y : ℂ) * I)).re = -(A * y) := by
          rw [hre_c₁]; simp
        calc
          ‖F₁ ((y : ℂ) * I)‖ = Real.exp (-(A * y)) * ‖f ((y : ℂ) * I)‖ := by
            rw [norm_smul, Complex.norm_exp, hre_y]
          _ ≤ Real.exp (-(A * y)) * (M * Real.exp (A * y)) :=
            mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le
          _ = M := by
            calc
              Real.exp (-(A * y)) * (M * Real.exp (A * y))
                = M * (Real.exp (-(A * y)) * Real.exp (A * y)) := by ring
              _ = M := by rw [← Real.exp_add]; simp
    have hFz : ‖F₁ z‖ = Real.exp (-(B * z.re + A * z.im)) * ‖f z‖ := by
      rw [norm_smul, Complex.norm_exp, hre_c₁]
    rw [abs_of_nonneg hz_im]
    calc
      ‖f z‖ = Real.exp (B * z.re + A * z.im) * ‖F₁ z‖ := by
        rw [hFz, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (B * z.re + A * z.im) * M := by gcongr
      _ = M * Real.exp (B * z.re + A * z.im) := mul_comm _ _
  · let c₄ : ℂ := (-(B : ℂ)) - (A : ℂ) * I
    let F₄ : ℂ → ℂ := fun w => Complex.exp (c₄ * w) • f w
    have hre_c₄ : ∀ w : ℂ, (c₄ * w).re = -(B * w.re - A * w.im) := fun w => by
      simp only [c₄, sub_mul, neg_mul, sub_re, neg_re, mul_re, mul_I_im, I_re, ofReal_re,
        ofReal_im, zero_mul, mul_zero, sub_zero]
      ring
    have hd₄ : DiffContOnCl ℂ F₄ (Ioi 0 ×ℂ Iio 0) :=
      ((differentiable_id.const_mul c₄).cexp.diffContOnCl).smul
        (hf.diffCont.mono fun _ hw => hw.1)
    have hO₄ : ∃ c < (2 : ℝ), ∃ K,
        F₄ =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Iio 0)]
          fun w => Real.exp (K * ‖w‖ ^ c) := by
      refine ⟨1, one_lt_two, ‖c₄‖ + B, .of_bound M ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖F₄ w‖ = Real.exp (c₄ * w).re * ‖f w‖ := by rw [norm_smul, Complex.norm_exp]
        _ ≤ Real.exp (‖c₄‖ * ‖w‖) * (M * Real.exp (B * ‖w‖)) := by
          gcongr
          · exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
          · exact hCf w hw.1.le
        _ = M * Real.exp ((‖c₄‖ + B) * ‖w‖) := by
          rw [add_mul, Real.exp_add]; ring
    have hbound : ‖F₄ z‖ ≤ M := by
      refine PhragmenLindelof.quadrant_IV hd₄ hO₄ (fun x hx => ?_) (fun y hy => ?_) hz_re hz_im
      · have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
        have hfx : ‖f x‖ ≤ M * Real.exp (B * x) := by
          have h0 := hCf x (by simpa using hx)
          rwa [hnorm] at h0
        have hre_x : (c₄ * (x : ℂ)).re = -(B * x) := by
          rw [hre_c₄]; simp
        calc
          ‖F₄ x‖ = Real.exp (-(B * x)) * ‖f x‖ := by
            rw [norm_smul, Complex.norm_exp, hre_x]
          _ ≤ Real.exp (-(B * x)) * (M * Real.exp (B * x)) :=
            mul_le_mul_of_nonneg_left hfx (Real.exp_pos _).le
          _ = M := by
            calc
              Real.exp (-(B * x)) * (M * Real.exp (B * x))
                = M * (Real.exp (-(B * x)) * Real.exp (B * x)) := by ring
              _ = M := by rw [← Real.exp_add]; simp
      · have habs : |y| = -y := abs_of_nonpos hy
        have hfy : ‖f ((y : ℂ) * I)‖ ≤ M * Real.exp (-(A * y)) := by
          have h0 := hIf y
          rw [habs, mul_neg] at h0
          exact h0
        have hre_y : (c₄ * ((y : ℂ) * I)).re = A * y := by
          rw [hre_c₄]; simp
        calc
          ‖F₄ ((y : ℂ) * I)‖ = Real.exp (A * y) * ‖f ((y : ℂ) * I)‖ := by
            rw [norm_smul, Complex.norm_exp, hre_y]
          _ ≤ Real.exp (A * y) * (M * Real.exp (-(A * y))) :=
            mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le
          _ = M * (Real.exp (A * y) * Real.exp (-(A * y))) := by ring
          _ = M := by rw [← Real.exp_add]; simp
    have hFz : ‖F₄ z‖ = Real.exp (-(B * z.re - A * z.im)) * ‖f z‖ := by
      rw [norm_smul, Complex.norm_exp, hre_c₄]
    rw [abs_of_nonpos hz_im]
    calc
      ‖f z‖ = Real.exp (B * z.re - A * z.im) * ‖F₄ z‖ := by
        rw [hFz, ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (B * z.re - A * z.im) * M := by gcongr
      _ = M * Real.exp (B * z.re + A * -z.im) := by
        rw [mul_comm]
        congr 2
        ring

private theorem sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

private theorem sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sinh_nonneg_of_nonneg hx)]
  · have hneg : Real.sinh x = -Real.sinh (-x) := by rw [Real.sinh_neg, neg_neg]
    rw [abs_of_nonpos hx, hneg, abs_neg,
      abs_of_nonneg (sinh_nonneg_of_nonneg (neg_nonneg.mpr hx))]

private theorem sinh_mono_nonneg {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Removable-singularity quotient `f(z) / sin(π z)` extended across integer zeros via `deriv`. -/
private def carlsonQuotient (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if Complex.sin ((Real.pi : ℂ) * z) = 0 then
    deriv f z / ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z))
  else
    f z / Complex.sin ((Real.pi : ℂ) * z)

private theorem sin_pi_mul_eq_zero_pos_re {z : ℂ} (hz : 0 < z.re)
    (hsin : Complex.sin ((Real.pi : ℂ) * z) = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hz_eq : z = (k : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    rw [hk, mul_comm]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    simpa [hz_eq] using hz
  have hk1 : (1 : ℤ) ≤ k := by
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk_pos
    omega
  lift k to ℕ using (by omega)
  refine ⟨k, by omega, ?_⟩
  simpa using hz_eq

private theorem differentiableOn_carlsonQuotient {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0) :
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
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have hre_diff : |(w - (n : ℂ)).re| < 1 / 2 :=
        (Complex.abs_re_le_norm (w - (n : ℂ))).trans_lt hw
      have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by
        rw [Complex.natCast_re]
        exact_mod_cast hn1
      simp only [sub_re] at hre_diff
      rw [abs_lt] at hre_diff
      simp only [mem_ofPred_eq]
      linarith
    have hd_dslope_f : DifferentiableAt ℂ (dslope f (n : ℂ)) (n : ℂ) := by
      have h1 : DifferentiableOn ℂ (dslope f (n : ℂ)) (ball (n : ℂ) (1 / 2)) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).mpr
          (hd.mono hball_sub)
      exact h1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    have hd_dslope_s : DifferentiableAt ℂ (dslope sfn (n : ℂ)) (n : ℂ) := by
      have h1 : DifferentiableOn ℂ (dslope sfn (n : ℂ)) univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hsfn_diff.differentiableOn
      exact h1.differentiableAt Filter.univ_mem
    have hderiv_s : deriv sfn (n : ℂ) = (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (n : ℂ)) := by
      have hhas : HasDerivAt sfn
          (Complex.cos ((Real.pi : ℂ) * (n : ℂ)) * ((Real.pi : ℂ) * 1)) (n : ℂ) :=
        ((hasDerivAt_id (n : ℂ)).const_mul (Real.pi : ℂ)).csin
      rw [hhas.deriv]
      ring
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
            · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hlt
              rw [abs_of_neg (by linarith)]
              linarith
            · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hgt
              rw [abs_of_pos (by linarith)]
              linarith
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

private def sinLowerConst : ℝ := min (Real.sinh (Real.pi / 4)) (1 / 2)

private theorem sinLowerConst_pos : 0 < sinLowerConst :=
  lt_min (sinh_pos_of_pos (by positivity)) (by norm_num)

/-- Uniform positive lower bound `sinLowerConst ≤ ‖sin (π w)‖` away from integer disks
(`|Im w| ≥ 1 / 4` or `1 / 4 ≤ |Re w - k| ≤ 1 / 2` for some integer `k`). -/
private theorem sinLowerConst_le_norm_sin_pi {w : ℂ}
    (h : (1 / 4 : ℝ) ≤ |w.im| ∨ ∃ k : ℤ, (1 / 4 : ℝ) ≤ |w.re - k| ∧ |w.re - k| ≤ 1 / 2) :
    sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  rcases h with him | ⟨k, hre_lo, hre_hi⟩
  · have h1 : |Real.sinh (Real.pi * w.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
      simpa using abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * w)
    rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos] at h1
    have h2 : Real.sinh (Real.pi / 4) ≤ Real.sinh (Real.pi * |w.im|) :=
      sinh_mono_nonneg (by nlinarith [Real.pi_pos])
    exact (min_le_left _ _).trans (h2.trans h1)
  · have h1 : |Real.sin (Real.pi * w.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
      simpa using abs_sin_re_le_norm_sin ((Real.pi : ℂ) * w)
    have hper : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re - k|) := by
      have hsub : Real.pi * w.re = Real.pi * (w.re - k) + k * Real.pi := by ring
      rw [hsub, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases le_total 0 (w.re - k) with hd | hd
      · have hle : w.re - k ≤ 1 / 2 := by rwa [abs_of_nonneg hd] at hre_hi
        rw [abs_of_nonneg hd, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
      · have hle : -(w.re - k) ≤ 1 / 2 := by rwa [abs_of_nonpos hd] at hre_hi
        have hneg_sin : Real.sin (Real.pi * (w.re - k)) =
            -Real.sin (Real.pi * -(w.re - k)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [abs_of_nonpos hd, hneg_sin, abs_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hd)) (by nlinarith [Real.pi_pos]))]
    have hmono : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * |w.re - k|) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    have hsin4 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      linarith
    exact (min_le_right _ _).trans (hsin4.trans (hmono.trans (hper ▸ h1)))

/-- Global exponential bound on `carlsonQuotient f` across `{z : ℂ | 1 / 2 ≤ z.re}` via Maximum
Modulus on radius-`3 / 8` disks around positive integers. -/
private theorem norm_carlsonQuotient_le_on_half_plane {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 < M)
    (hf_bound : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp (B * ‖z‖)) :
    ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re →
      ‖carlsonQuotient f z‖ ≤ (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by
  have hc₀_pos : 0 < sinLowerConst := sinLowerConst_pos
  have hq_diff : DifferentiableOn ℂ (carlsonQuotient f) {z : ℂ | 0 < z.re} :=
    differentiableOn_carlsonQuotient hd hnat
  intro z hz
  let n : ℕ := ⌊z.re + 1 / 2⌋₊
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ z.re + 1 / 2 := by linarith
    exact (Nat.one_le_floor_iff (z.re + 1 / 2)).mpr this
  have hdist_re : |z.re - (n : ℝ)| ≤ 1 / 2 := by
    have hfl_le : (n : ℝ) ≤ z.re + 1 / 2 := Nat.floor_le (by linarith)
    have hlt_fl : z.re + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (z.re + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  by_cases hfar : (1 / 4 : ℝ) ≤ |z.im| ∨ (1 / 4 : ℝ) ≤ |z.re - (n : ℝ)|
  · have hsin_ge : sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
      rcases hfar with him | hre_lo
      · exact sinLowerConst_le_norm_sin_pi (Or.inl him)
      · exact sinLowerConst_le_norm_sin_pi (Or.inr ⟨(n : ℤ), by simpa using hre_lo,
          by simpa using hdist_re⟩)
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsin_ge; linarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
    calc
      ‖carlsonQuotient f z‖ = ‖f z‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
        simp [carlsonQuotient, hsin_ne]
      _ ≤ ‖f z‖ / sinLowerConst := div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos hsin_ge
      _ = sinLowerConst⁻¹ * ‖f z‖ := div_eq_inv_mul _ _
      _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * ‖z‖)) := by
        gcongr; exact hf_bound z (by linarith)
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
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hre_w : |(w - (n : ℂ)).re| ≤ 3 / 8 := (Complex.abs_re_le_norm _).trans hw
      have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by
        rw [Complex.natCast_re]
        exact_mod_cast hn1
      simp only [sub_re] at hre_w
      rw [abs_le] at hre_w
      simp only [mem_ofPred_eq]
      linarith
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
            have hre_sq : (1 / 4 : ℝ) ^ 2 ≤ |(w - (n : ℂ)).re| ^ 2 := by
              rw [sq_abs]; nlinarith
            have hre_ge : (1 / 4 : ℝ) ≤ |(w - (n : ℂ)).re| :=
              nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _) (by simp [sq] at hre_sq ⊢; linarith)
            simpa using hre_ge
          · have hre_le : |(w - (n : ℂ)).re| ≤ 3 / 8 := by
              rw [← hw]; exact Complex.abs_re_le_norm _
            have hre_le' : |w.re - ((n : ℤ) : ℝ)| ≤ 3 / 8 := by simpa using hre_le
            linarith
      have hsin_w : sinLowerConst ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ :=
        sinLowerConst_le_norm_sin_pi hw_cases
      have hsin_wne : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hsin_w; linarith
      have hnorm_w : ‖w‖ ≤ ‖z‖ + 1 := by
        have hzn : ‖(n : ℂ) - z‖ ≤ 3 / 8 := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact mem_closedBall.mp hz_mem
        have h1 : ‖(w - (n : ℂ)) + ((n : ℂ) - z)‖ ≤ ‖w - (n : ℂ)‖ + ‖(n : ℂ) - z‖ :=
          norm_add_le _ _
        have h2 : ‖((w - (n : ℂ)) + ((n : ℂ) - z)) + z‖ ≤
            ‖(w - (n : ℂ)) + ((n : ℂ) - z)‖ + ‖z‖ := norm_add_le _ _
        have h3 : ((w - (n : ℂ)) + ((n : ℂ) - z)) + z = w := by ring
        rw [h3] at h2
        linarith [hw]
      calc
        ‖carlsonQuotient f w‖ = ‖f w‖ / ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
          simp [carlsonQuotient, hsin_wne]
        _ ≤ ‖f w‖ / sinLowerConst := div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos hsin_w
        _ = sinLowerConst⁻¹ * ‖f w‖ := div_eq_inv_mul _ _
        _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * ‖w‖)) := by
          gcongr
          exact hf_bound w (hcb_sub (sphere_subset_closedBall (by simp [hw]))).le
        _ ≤ sinLowerConst⁻¹ * (M * Real.exp (B * (‖z‖ + 1))) := by gcongr
        _ = (sinLowerConst⁻¹ * M * Real.exp B) * Real.exp (B * ‖z‖) := by
          rw [mul_add, mul_one, Real.exp_add]; ring
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_ball hfr_bound
      (by rwa [closure_ball (n : ℂ) (by norm_num : (3 / 8 : ℝ) ≠ 0)])

/-- **Carlson's Uniqueness Theorem (Strong Positive-Integer Form):**
If `f : ℂ → ℂ` belongs to `IsCarlsonClass` (holomorphic on `0 < Re z`, continuous on `0 ≤ Re z`,
`O(exp (B ‖z‖))` on `0 ≤ Re z`, and `O(exp (A |y|))` with `A < π` on the imaginary axis) and
vanishes at every positive integer `n ≥ 1`, then `f` vanishes identically on
`{z : ℂ | 0 ≤ z.re}`. -/
theorem carlson_eq_zero_on_right_half_plane_of_pos_nat {f : ℂ → ℂ} (hf : IsCarlsonClass f)
    (hnat : ∀ n : ℕ, 1 ≤ n → f n = 0) :
    EqOn f 0 {z : ℂ | 0 ≤ z.re} := by
  obtain ⟨A, hA_lt, B, M, hA_nn, hB_nn, hM_pos, haniso⟩ := anisotropic_bound_of_isCarlsonClass hf
  have hc₀_pos : 0 < sinLowerConst := sinLowerConst_pos
  have hf_global : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * Real.exp ((B + A) * ‖z‖) := fun z hz => by
    calc
      ‖f z‖ ≤ M * Real.exp (B * z.re + A * |z.im|) := haniso z hz
      _ ≤ M * Real.exp ((B + A) * ‖z‖) := by
        gcongr
        have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
        have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
        nlinarith
  have hB' : 0 ≤ B + A := add_nonneg hB_nn hA_nn
  have hq_diff : DifferentiableOn ℂ (carlsonQuotient f) {z : ℂ | 0 < z.re} :=
    differentiableOn_carlsonQuotient hf.diffCont.differentiableOn hnat
  have hq_bound := norm_carlsonQuotient_le_on_half_plane hf.diffCont.differentiableOn hnat
    hB' hM_pos hf_global
  let g : ℂ → ℂ := fun w => carlsonQuotient f (w + 1 / 2)
  let Cg : ℝ := (sinLowerConst⁻¹ * M * Real.exp (B + A)) * Real.exp ((B + A) * (1 / 2))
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
        rw [closure_setOfPred_lt_re]
        intro w hw; simp only [mem_ofPred_eq] at hw ⊢; linarith⟩
  have hg_bound : ∀ w : ℂ, 0 ≤ w.re → ‖g w‖ ≤ Cg * Real.exp ((B + A) * ‖w‖) := fun w hw => by
    have hw_half : (1 / 2 : ℝ) ≤ (w + (1 / 2 : ℂ)).re := by
      have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [add_re, hhalf_re]; linarith
    have hnorm : ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + 1 / 2 := by
      calc
        ‖w + (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 1 / 2 := by norm_num
    have hexp_split : Real.exp ((B + A) * (‖w‖ + 1 / 2)) =
        Real.exp ((B + A) * (1 / 2)) * Real.exp ((B + A) * ‖w‖) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ‖g w‖ ≤ (sinLowerConst⁻¹ * M * Real.exp (B + A)) *
          Real.exp ((B + A) * ‖w + (1 / 2 : ℂ)‖) := hq_bound (w + 1 / 2) hw_half
      _ ≤ (sinLowerConst⁻¹ * M * Real.exp (B + A)) *
          Real.exp ((B + A) * (‖w‖ + 1 / 2)) := by gcongr
      _ = Cg * Real.exp ((B + A) * ‖w‖) := by
        rw [hexp_split]
        dsimp only [Cg]
        ring
  have hg_exp : ∃ c < (2 : ℝ), ∃ K,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}]
        fun w => Real.exp (K * ‖w‖ ^ c) := by
    refine ⟨1, one_lt_two, B + A, .of_bound Cg ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hg_bound w hw.le
  have hg_imag : ∃ C₀, ∀ y : ℝ, ‖g ((y : ℂ) * I)‖ ≤ C₀ := by
    refine ⟨2 * M * Real.exp (B / 2), fun y => ?_⟩
    have harg : (y : ℂ) * I + 1 / 2 = 1 / 2 + (y : ℂ) * I := add_comm _ _
    have hsin_eq : ‖Complex.sin ((Real.pi : ℂ) * (1 / 2 + (y : ℂ) * I))‖ =
        Real.cosh (Real.pi * y) := norm_sin_pi_half_add_mul_I y
    have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * (1 / 2 + (y : ℂ) * I)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsin_eq; linarith
    have hcosh_ge : Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
      have habs_cosh : Real.cosh (Real.pi * |y|) = Real.cosh (Real.pi * y) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_nonpos hy, mul_neg, Real.cosh_neg]
      rw [← habs_cosh, Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi * |y|))]
    have hf_im : ‖f (1 / 2 + (y : ℂ) * I)‖ ≤ M * Real.exp (B * (1 / 2) + A * |y|) := by
      have hre1 : (1 / 2 + (y : ℂ) * I).re = 1 / 2 := by norm_num
      have him1 : (1 / 2 + (y : ℂ) * I).im = y := by simp
      have hpos1 : (0 : ℝ) ≤ (1 / 2 + (y : ℂ) * I).re := by rw [hre1]; norm_num
      have h0 := haniso (1 / 2 + (y : ℂ) * I) hpos1
      rwa [hre1, him1] at h0
    dsimp only [g]
    rw [harg]
    have hq_val : ‖carlsonQuotient f (1 / 2 + (y : ℂ) * I)‖ =
        ‖f (1 / 2 + (y : ℂ) * I)‖ / Real.cosh (Real.pi * y) := by
      unfold carlsonQuotient
      simp only [hsin_ne, ↓reduceIte, norm_div, hsin_eq]
    calc
      ‖carlsonQuotient f (1 / 2 + (y : ℂ) * I)‖
        = ‖f (1 / 2 + (y : ℂ) * I)‖ / Real.cosh (Real.pi * y) := hq_val
      _ ≤ (M * Real.exp (B * (1 / 2) + A * |y|)) / (Real.exp (Real.pi * |y|) / 2) :=
        div_le_div₀ (by positivity) hf_im (by positivity) hcosh_ge
      _ = 2 * M * Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by
        have : Real.exp (B * (1 / 2) + A * |y|) / Real.exp (Real.pi * |y|) =
            Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          congr 1; ring
        calc
          M * Real.exp (B * (1 / 2) + A * |y|) / (Real.exp (Real.pi * |y|) / 2)
            = 2 * M * (Real.exp (B * (1 / 2) + A * |y|) / Real.exp (Real.pi * |y|)) := by ring
          _ = 2 * M * Real.exp (B / 2) * Real.exp ((A - Real.pi) * |y|) := by rw [this]; ring
      _ ≤ 2 * M * Real.exp (B / 2) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
      _ = 2 * M * Real.exp (B / 2) := mul_one _
  have hg_super : SuperpolynomialDecay atTop Real.exp fun x : ℝ => ‖g x‖ := by
    intro m
    let K : ℝ := (m : ℝ) + 1
    have hK_pos : 0 < K := by positivity
    have hpsi_cont : Continuous fun θ : ℝ =>
        (Real.pi - A) * Real.sin θ - (K + B) * Real.cos θ := by fun_prop
    have hpsi_pos : 0 < (Real.pi - A) * Real.sin (Real.pi / 2) -
        (K + B) * Real.cos (Real.pi / 2) := by
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
      linarith
    have hev : ∀ᶠ θ : ℝ in 𝓝 (Real.pi / 2),
        0 < (Real.pi - A) * Real.sin θ - (K + B) * Real.cos θ :=
      hpsi_cont.continuousAt.eventually (lt_mem_nhds hpsi_pos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    let θ : ℝ := Real.pi / 2 - min (ε / 2) (Real.pi / 4)
    have hθ_pos : 0 < θ := by
      have hmin : min (ε / 2) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
      dsimp only [θ]
      linarith [Real.pi_pos]
    have hθ_lt : θ < Real.pi / 2 := by
      have hmin : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
      dsimp only [θ]; linarith
    have hθ_ineq : (K + B) * Real.cos θ < (Real.pi - A) * Real.sin θ := by
      have hdist : dist θ (Real.pi / 2) < ε := by
        rw [Real.dist_eq]
        have hle1 : min (ε / 2) (Real.pi / 4) ≤ ε / 2 := min_le_left _ _
        have hpos1 : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
        have : θ - Real.pi / 2 = -min (ε / 2) (Real.pi / 4) := by dsimp only [θ]; ring
        rw [this, abs_neg, abs_of_pos hpos1]
        linarith
      linarith [hε hdist]
    have hsinθ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcosθ_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    let G : ℂ → ℂ := fun ζ => Complex.exp ((K : ℂ) * Complex.exp ζ) • g (Complex.exp ζ)
    have hG_diffCont : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo (-θ) θ) := by
      have hcl : closure (Complex.im ⁻¹' Ioo (-θ) θ) ⊆ Complex.im ⁻¹' Icc (-θ) θ :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_im)
      have hmaps : MapsTo Complex.exp (Complex.im ⁻¹' Icc (-θ) θ)
          {w : ℂ | (-1 / 4 : ℝ) < w.re} := fun ζ hζ => by
        simp only [mem_preimage, mem_Icc, mem_ofPred_eq, exp_re] at hζ ⊢
        have hcos_pos : 0 < Real.cos ζ.im :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have : 0 < Real.exp ζ.re * Real.cos ζ.im := mul_pos (Real.exp_pos _) hcos_pos
        linarith
      have hG_diff_on : DifferentiableOn ℂ G (Complex.im ⁻¹' Icc (-θ) θ) :=
        (((differentiable_exp.const_mul (K : ℂ)).cexp).differentiableOn).smul
          (hg_diff_ext.comp differentiable_exp.differentiableOn hmaps)
      exact ⟨hG_diff_on.mono (preimage_mono Ioo_subset_Icc_self),
        hG_diff_on.continuousOn.mono hcl⟩
    have hG_strip_O : ∃ c < Real.pi / (θ - -θ), ∃ B₁,
        G =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo (-θ) θ)]
          fun ζ => Real.exp (B₁ * Real.exp (c * |ζ.re|)) := by
      have hc_lt : (1 : ℝ) < Real.pi / (θ - -θ) := by
        rw [sub_neg_eq_add, ← two_mul, one_lt_div (by positivity)]
        linarith
      refine ⟨1, hc_lt, K + (B + A), .of_bound Cg ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun ζ hζ => ?_)
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_re_nn : 0 ≤ (Complex.exp ζ).re := by
        rw [Complex.exp_re]
        have hcos_nn : 0 ≤ Real.cos ζ.im :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hζ.1], by linarith [hζ.2]⟩).le
        positivity
      have hexp_re_le : (Complex.exp ζ).re ≤ Real.exp |ζ.re| := by
        calc
          (Complex.exp ζ).re ≤ ‖Complex.exp ζ‖ := Complex.re_le_norm _
          _ = Real.exp ζ.re := Complex.norm_exp ζ
          _ ≤ Real.exp |ζ.re| := Real.exp_le_exp.mpr (le_abs_self _)
      have hG_norm : ‖G ζ‖ = Real.exp (K * (Complex.exp ζ).re) * ‖g (Complex.exp ζ)‖ := by
        dsimp only [G]
        rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
      have hexp_comb : Real.exp (K * Real.exp |ζ.re|) *
          (Cg * Real.exp ((B + A) * Real.exp |ζ.re|)) =
          Cg * Real.exp ((K + (B + A)) * Real.exp |ζ.re|) := by
        have h1 : Real.exp (K * Real.exp |ζ.re|) * Real.exp ((B + A) * Real.exp |ζ.re|) =
            Real.exp ((K + (B + A)) * Real.exp |ζ.re|) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (K * Real.exp |ζ.re|) * (Cg * Real.exp ((B + A) * Real.exp |ζ.re|))
            = Cg * (Real.exp (K * Real.exp |ζ.re|) * Real.exp ((B + A) * Real.exp |ζ.re|)) := by
              ring
          _ = Cg * Real.exp ((K + (B + A)) * Real.exp |ζ.re|) := by rw [h1]
      calc
        ‖G ζ‖ = Real.exp (K * (Complex.exp ζ).re) * ‖g (Complex.exp ζ)‖ := hG_norm
        _ ≤ Real.exp (K * Real.exp |ζ.re|) *
            (Cg * Real.exp ((B + A) * ‖Complex.exp ζ‖)) := by
          gcongr
          exact hg_bound _ hexp_re_nn
        _ ≤ Real.exp (K * Real.exp |ζ.re|) *
            (Cg * Real.exp ((B + A) * Real.exp |ζ.re|)) := by
          gcongr
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr (le_abs_self _)
        _ = Cg * Real.exp ((K + (B + A)) * Real.exp |ζ.re|) := hexp_comb
    let R₀ : ℝ := 2 / (Real.pi * Real.sin θ)
    let C_ray : ℝ := max (Cg * Real.exp ((K + (B + A)) * R₀)) (4 * M * Real.exp (B / 2))
    have hG_ray : ∀ ζ : ℂ, ζ.im = -θ ∨ ζ.im = θ → ‖G ζ‖ ≤ C_ray := by
      intro ζ hζ_im
      let r : ℝ := Real.exp ζ.re
      have hr_pos : 0 < r := Real.exp_pos ζ.re
      have hcos_eq : Real.cos ζ.im = Real.cos θ := by
        rcases hζ_im with h | h <;> rw [h]
        · exact Real.cos_neg θ
      have habs_sin : |Real.sin ζ.im| = Real.sin θ := by
        rcases hζ_im with h | h <;> rw [h]
        · rw [Real.sin_neg, abs_neg, abs_of_pos hsinθ_pos]
        · exact abs_of_pos hsinθ_pos
      have hexp_re : (Complex.exp ζ).re = r * Real.cos θ := by
        rw [Complex.exp_re, hcos_eq]
      have hexp_abs_im : |(Complex.exp ζ).im| = r * Real.sin θ := by
        rw [Complex.exp_im, abs_mul, abs_of_pos hr_pos, habs_sin]
      rcases le_or_gt r R₀ with hr_le | hr_gt
      · have hG_norm : ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) * ‖g (Complex.exp ζ)‖ := by
          dsimp only [G]
          rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hexp_re]
        have hexp_comb : Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * R₀)) =
            Cg * Real.exp ((K + (B + A)) * R₀) := by
          have h1 : Real.exp (K * R₀) * Real.exp ((B + A) * R₀) =
              Real.exp ((K + (B + A)) * R₀) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * R₀))
              = Cg * (Real.exp (K * R₀) * Real.exp ((B + A) * R₀)) := by ring
            _ = Cg * Real.exp ((K + (B + A)) * R₀) := by rw [h1]
        have h1 : ‖G ζ‖ ≤ Cg * Real.exp ((K + (B + A)) * R₀) := by
          calc
            ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) * ‖g (Complex.exp ζ)‖ := hG_norm
            _ ≤ Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * r)) := by
              gcongr
              · calc
                  r * Real.cos θ ≤ r * 1 :=
                    mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr_pos.le
                  _ ≤ R₀ := by linarith
              · simpa [Complex.norm_exp] using
                  hg_bound (Complex.exp ζ) (by rw [hexp_re]; positivity)
            _ ≤ Real.exp (K * R₀) * (Cg * Real.exp ((B + A) * R₀)) := by gcongr
            _ = Cg * Real.exp ((K + (B + A)) * R₀) := hexp_comb
        exact h1.trans (le_max_left _ _)
      · have hu_gt : 2 < Real.pi * (r * Real.sin θ) := by
          have h0 : 2 < r * (Real.pi * Real.sin θ) :=
            (div_lt_iff₀ (mul_pos Real.pi_pos hsinθ_pos)).mp hr_gt
          linarith
        have hsinh_lb : Real.exp (Real.pi * (r * Real.sin θ)) / 4 ≤
            ‖Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))‖ := by
          have him_shift : ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2)).im =
              Real.pi * (Complex.exp ζ).im := by simp [mul_add]
          have h1 := abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))
          rw [him_shift, abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos, hexp_abs_im] at h1
          have hexp_u : (3 : ℝ) ≤ Real.exp (Real.pi * (r * Real.sin θ)) := by
            linarith [Real.add_one_le_exp (Real.pi * (r * Real.sin θ))]
          have hexp_neg_u : Real.exp (-(Real.pi * (r * Real.sin θ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          have h2 : Real.exp (Real.pi * (r * Real.sin θ)) / 4 ≤
              Real.sinh (Real.pi * (r * Real.sin θ)) := by
            rw [Real.sinh_eq]
            linarith
          exact h2.trans h1
        have hsin_ne : Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2)) ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hsinh_lb
          linarith [Real.exp_pos (Real.pi * (r * Real.sin θ))]
        have hf_ub : ‖f (Complex.exp ζ + 1 / 2)‖ ≤
            M * Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) := by
          have hre_s : (Complex.exp ζ + (1 / 2 : ℂ)).re = r * Real.cos θ + 1 / 2 := by
            have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
            rw [add_re, hexp_re, hhalf_re]
          have him_s : |(Complex.exp ζ + (1 / 2 : ℂ)).im| = r * Real.sin θ := by
            have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
            rw [add_im, hhalf_im, add_zero, hexp_abs_im]
          have h := haniso (Complex.exp ζ + 1 / 2) (by rw [hre_s]; positivity)
          rw [hre_s, him_s] at h
          have hexp_eq : Real.exp (B * (r * Real.cos θ + 1 / 2) + A * (r * Real.sin θ)) =
              Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) := by
            congr 1; ring
          rwa [hexp_eq] at h
        have hG_eq : ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) *
            (‖f (Complex.exp ζ + 1 / 2)‖ /
              ‖Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))‖) := by
          dsimp only [G, g]
          rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, hexp_re]
          congr 1
          unfold carlsonQuotient
          simp only [hsin_ne, ↓reduceIte, norm_div]
        have h2 : ‖G ζ‖ ≤ 4 * M * Real.exp (B / 2) := by
          calc
            ‖G ζ‖ = Real.exp (K * (r * Real.cos θ)) *
                (‖f (Complex.exp ζ + 1 / 2)‖ /
                  ‖Complex.sin ((Real.pi : ℂ) * (Complex.exp ζ + 1 / 2))‖) := hG_eq
            _ ≤ Real.exp (K * (r * Real.cos θ)) *
                ((M * Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ))) /
                  (Real.exp (Real.pi * (r * Real.sin θ)) / 4)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact div_le_div₀ (by positivity) hf_ub
                (div_pos (Real.exp_pos _) (by norm_num)) hsinh_lb
            _ = 4 * M * Real.exp (B / 2) *
                Real.exp (((K + B) * Real.cos θ - (Real.pi - A) * Real.sin θ) * r) := by
              have hexp_alg :
                  Real.exp (K * (r * Real.cos θ)) *
                    (Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) /
                      Real.exp (Real.pi * (r * Real.sin θ))) =
                  Real.exp (B / 2) *
                    Real.exp (((K + B) * Real.cos θ - (Real.pi - A) * Real.sin θ) * r) := by
                rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
                congr 1
                ring
              calc
                Real.exp (K * (r * Real.cos θ)) *
                    ((M * Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ))) /
                      (Real.exp (Real.pi * (r * Real.sin θ)) / 4))
                  = 4 * M * (Real.exp (K * (r * Real.cos θ)) *
                      (Real.exp (B / 2 + B * (r * Real.cos θ) + A * (r * Real.sin θ)) /
                        Real.exp (Real.pi * (r * Real.sin θ)))) := by ring
                _ = 4 * M * Real.exp (B / 2) *
                    Real.exp (((K + B) * Real.cos θ - (Real.pi - A) * Real.sin θ) * r) := by
                  rw [hexp_alg]; ring
            _ ≤ 4 * M * Real.exp (B / 2) * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le)
            _ = 4 * M * Real.exp (B / 2) := mul_one _
        exact h2.trans (le_max_right _ _)
    have hG_real : ∀ x : ℝ, 0 < x → Real.exp (K * x) * ‖g x‖ ≤ C_ray := by
      intro x hx
      let ζ : ℂ := (Real.log x : ℂ)
      have hζ_im : ζ.im = 0 := Complex.ofReal_im _
      have hbound := PhragmenLindelof.horizontal_strip hG_diffCont hG_strip_O
        (fun w hw => hG_ray w (Or.inl hw)) (fun w hw => hG_ray w (Or.inr hw))
        (by rw [hζ_im]; linarith) (by rw [hζ_im]; linarith)
      have hexp_ζ : Complex.exp ζ = (x : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hx]
      have hnorm_Gx : ‖G ζ‖ = Real.exp (K * x) * ‖g x‖ := by
        dsimp only [G]
        rw [hexp_ζ, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.ofReal_re]
      rwa [← hnorm_Gx]
    have htend : Tendsto (fun x : ℝ => C_ray * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C_ray
    refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ htend
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpow : Real.exp x ^ m * ‖g x‖ =
        Real.exp (-x) * (Real.exp (K * x) * ‖g x‖) := by
      rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [K]; ring
    rw [hpow, mul_comm C_ray]
    exact mul_le_mul_of_nonneg_left (hG_real x hx) (Real.exp_pos _).le
  have hg_zero : EqOn g 0 {w : ℂ | 0 ≤ w.re} :=
    PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
      hg_diffCont hg_exp hg_super hg_imag
  have hf_analytic : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} :=
    hf.diffCont.differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 / 2 : ℂ), f z = 0 := by
    refine Filter.Eventually.frequently ?_
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre_diff : |(z - (3 / 2 : ℂ)).re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt hz
    simp only [sub_re] at hre_diff
    have hz_re : (1 / 2 : ℝ) ≤ z.re := by
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this, abs_lt] at hre_diff; linarith
    have hw_zero : g (z - 1 / 2) = 0 := by
      apply hg_zero
      simp only [mem_ofPred_eq, sub_re]
      have : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [this]; linarith
    have hq_zero : carlsonQuotient f z = 0 := by
      simpa [g] using hw_zero
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro h0
      obtain ⟨k, _, rfl⟩ := sin_pi_mul_eq_zero_pos_re (by linarith) h0
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this, abs_lt] at hre_diff
      simp only [natCast_re] at hre_diff
      have hk1 : (k : ℝ) < 2 := by linarith
      have hk2 : (1 : ℝ) < (k : ℝ) := by linarith
      have hk_lt2 : k < 2 := by exact_mod_cast hk1
      have hk_gt1 : 1 < k := by exact_mod_cast hk2
      omega
    unfold carlsonQuotient at hq_zero
    simp only [hsin_ne, ↓reduceIte, div_eq_zero_iff, or_false] at hq_zero
    exact hq_zero
  have hopen_zero : EqOn f 0 {z : ℂ | 0 < z.re} := by
    have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; simp [hy]
      · have : 0 < a * x.re := mul_pos ha_pos hx
        have : 0 ≤ b * y.re := mul_nonneg hb hy.le
        linarith
    have h32_mem : (3 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
      simp only [mem_ofPred_eq]; norm_num
    exact hf_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hconv.isPreconnected h32_mem hfreq
  simpa only [closure_setOfPred_lt_re, Pi.zero_def] using
    EqOn.of_subset_closure hopen_zero hf.diffCont.continuousOn continuousOn_const
      subset_closure Subset.rfl

/-- **Carlson's Uniqueness Theorem:**
An analytic function in `IsCarlsonClass` vanishing on `ℕ` vanishes identically on
`{z : ℂ | 0 ≤ z.re}`. -/
theorem carlson_eq_zero_on_right_half_plane {f : ℂ → ℂ} (hf : IsCarlsonClass f)
    (hnat : ∀ n : ℕ, f n = 0) :
    EqOn f 0 {z : ℂ | 0 ≤ z.re} :=
  carlson_eq_zero_on_right_half_plane_of_pos_nat hf fun n _ => hnat n

/-- **Carlson's Half-Plane Extensionality Theorem:**
Two functions in `IsCarlsonClass` that agree on `ℕ` are equal across `{z : ℂ | 0 ≤ z.re}`. -/
theorem carlson_eqOn_right_half_plane {f g : ℂ → ℂ} (hf : IsCarlsonClass f)
    (hg : IsCarlsonClass g) (hnat : ∀ n : ℕ, f n = g n) :
    EqOn f g {z : ℂ | 0 ≤ z.re} := fun _z hz =>
  sub_eq_zero.mp <|
    carlson_eq_zero_on_right_half_plane (hf.sub hg) (fun n => sub_eq_zero.mpr (hnat n)) hz

/-- **Entire Carlson Uniqueness Theorem:**
Two entire functions in `IsCarlsonClass` that agree on `ℕ` are identically equal on `ℂ`. -/
theorem carlson_entire_eq_of_nat_eq {f g : ℂ → ℂ} (hdf : Differentiable ℂ f)
    (hdg : Differentiable ℂ g) (hf : IsCarlsonClass f) (hg : IsCarlsonClass g)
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
If two Ramanujan coefficient interpolations `φ₁, φ₂ : ℂ → ℂ` are holomorphic on
`{z : ℂ | -δ < z.re}` (`0 < δ`), belong to `IsCarlsonClass` (exponential type `< π` along the
imaginary axis), and match at all Taylor indices `φ₁(k) = φ₂(k)` (`k : ℕ`), then for every `s : ℂ`
with `s.re < δ` (covering the Mellin convergence strip `0 < s.re < δ`), `φ₁(-s) = φ₂(-s)` and
`Γ(s) * φ₁(-s) = Γ(s) * φ₂(-s)`. -/
theorem ramanujan_symbol_unique_on_half_plane {δ : ℝ} (hδ : 0 < δ) {φ₁ φ₂ : ℂ → ℂ}
    (hd₁ : DifferentiableOn ℂ φ₁ {z : ℂ | -δ < z.re})
    (hd₂ : DifferentiableOn ℂ φ₂ {z : ℂ | -δ < z.re})
    (hc₁ : IsCarlsonClass φ₁) (hc₂ : IsCarlsonClass φ₂)
    (hnat : ∀ k : ℕ, φ₁ k = φ₂ k) {s : ℂ} (hs : s.re < δ) :
    φ₁ (-s) = φ₂ (-s) ∧ Complex.Gamma s * φ₁ (-s) = Complex.Gamma s * φ₂ (-s) := by
  have heq_right : EqOn φ₁ φ₂ {z : ℂ | 0 ≤ z.re} := carlson_eqOn_right_half_plane hc₁ hc₂ hnat
  have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | -δ < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, add_re, smul_re, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp [hy]
    · have h1 : a * (-δ) < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (-δ) ≤ b * y.re := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp
        · exact (mul_lt_mul_of_pos_left hy hb_pos).le
      calc
        -δ = (a + b) * (-δ) := by rw [hab, one_mul]
        _ = a * (-δ) + b * (-δ) := add_mul a b (-δ)
        _ < a * x.re + b * y.re := add_lt_add_of_lt_of_le h1 h2
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), φ₁ z = φ₂ z := by
    refine Filter.Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    exact heq_right (le_of_lt hz)
  have h1_mem : (1 : ℂ) ∈ {z : ℂ | -δ < z.re} := by
    simp only [mem_ofPred_eq, one_re]; linarith
  have hneg_mem : -s ∈ {z : ℂ | -δ < z.re} := by
    simp only [mem_ofPred_eq, neg_re]; linarith
  have heq : φ₁ (-s) = φ₂ (-s) :=
    (hd₁.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      (hd₂.analyticOnNhd hopen) hconv.isPreconnected h1_mem hfreq hneg_mem
  exact ⟨heq, congrArg (Complex.Gamma s * ·) heq⟩

/-- **Uniqueness of Entire Ramanujan Coefficient Symbols:**
Two entire functions `φ₁, φ₂` in `IsCarlsonClass` with `φ₁(k) = φ₂(k)` for all `k : ℕ` yield
`Γ(s) * φ₁(-s) = Γ(s) * φ₂(-s)` for every `s : ℂ`. -/
theorem ramanujan_symbol_unique_entire {φ₁ φ₂ : ℂ → ℂ}
    (hd₁ : Differentiable ℂ φ₁) (hd₂ : Differentiable ℂ φ₂)
    (hc₁ : IsCarlsonClass φ₁) (hc₂ : IsCarlsonClass φ₂)
    (hnat : ∀ k : ℕ, φ₁ k = φ₂ k) (s : ℂ) :
    Complex.Gamma s * φ₁ (-s) = Complex.Gamma s * φ₂ (-s) := by
  rw [carlson_entire_eq_of_nat_eq hd₁ hd₂ hc₁ hc₂ hnat]

/-! ### Section 4: Dual Mellin Inversion and Hardy's Analytic Mellin–Barnes Master Theorem -/

section DualMellinAndHardy

open scoped FourierTransform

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
If `G : ℂ → ℂ` is vertically integrable on `Re s = σ`, its inverse Mellin transform
`mellinInv σ G` has a convergent Mellin integral at `σ`, and `y ↦ G (σ + i y)` is continuous at
`s.im` (where `s.re = σ`), then `mellin (mellinInv σ G) s = G s`. -/
theorem mellin_mellinInv_eq (σ : ℝ) (G : ℂ → ℂ) {s : ℂ} (hs : s.re = σ)
    (hG : Complex.VerticalIntegrable G σ)
    (hInv : MellinConvergent (mellinInv σ G) (σ : ℂ))
    (hGs : ContinuousAt (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) s.im) :
    mellin (mellinInv σ G) s = G s := by
  let g : ℝ → ℂ := fun y => G ((σ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * I)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hg_int : Integrable g := by
    have hcomp := hG.comp_mul_left' h2pi_ne
    refine hcomp.congr (Eventually.of_forall fun y => ?_)
    dsimp only [g, Function.comp_apply]
    congr 1
    push_cast
    ring
  have hbridge : ∀ u : ℝ,
      Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u)) = 𝓕⁻ g u := fun u => by
    have hx : 0 < Real.exp (-u) := Real.exp_pos (-u)
    rw [mellinInv_eq_fourierInv σ G hx]
    have hlog : -Real.log (Real.exp (-u)) = u := by rw [Real.log_exp, neg_neg]
    have hcpow : ((Real.exp (-u) : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (σ * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le, ← Real.exp_mul]
      congr 2
      ring
    rw [hlog, hcpow, ← Complex.coe_smul (Real.exp (-σ * u)), ← mul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have hzero : -σ * u + σ * u = 0 := by ring
    rw [hzero, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hFinv_int : Integrable (𝓕⁻ g) := by
    have hmc := hInv
    rw [MellinConvergent, ← rexp_neg_image_univ,
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        rexp_neg_deriv_on_univ rexp_neg_injOn_univ] at hmc
    rw [integrableOn_univ] at hmc
    have hmc' : Integrable (fun u : ℝ =>
        Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u))) := by
      refine hmc.congr (Eventually.of_forall fun u => ?_)
      dsimp only [Function.comp_apply]
      rw [abs_neg, abs_of_pos (Real.exp_pos (-u))]
      have hexp_pow : (Real.exp (-u) : ℝ) •
          (((Real.exp (-u) : ℝ) : ℂ) ^ ((σ : ℂ) - 1) • mellinInv σ G (Real.exp (-u))) =
          Real.exp (-σ * u) • mellinInv σ G (Real.exp (-u)) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow (Real.exp_pos (-u)).le, ← Real.exp_mul,
          ← Complex.coe_smul (Real.exp (-u)), ← mul_smul, ← Complex.ofReal_mul,
          ← Real.exp_add, Complex.coe_smul]
        congr 2
        ring
      exact hexp_pow
    exact hmc'.congr (Eventually.of_forall hbridge)
  have hFg_int : Integrable (𝓕 g) := by
    have hrel : (fun v : ℝ => 𝓕 g v) = fun v : ℝ => 𝓕⁻ g (-v) := by
      funext v
      rw [Real.fourier_eq', Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [inner_neg_right]
      congr 1
      congr 1
      push_cast
      ring
    change Integrable (fun v : ℝ => 𝓕 g v)
    rw [hrel]
    exact hFinv_int.comp_neg
  have hg_cont : ContinuousAt g (s.im / (2 * Real.pi)) := by
    have hmul_cont : ContinuousAt (fun v : ℝ => (2 * Real.pi) * v) (s.im / (2 * Real.pi)) :=
      (continuous_const.mul continuous_id).continuousAt
    have hval : (2 * Real.pi) * (s.im / (2 * Real.pi)) = s.im :=
      mul_div_cancel₀ s.im h2pi_ne
    have hGs' : ContinuousAt (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I))
        ((2 * Real.pi) * (s.im / (2 * Real.pi))) := by rwa [hval]
    have h1 : ContinuousAt (fun v : ℝ => G ((σ : ℂ) + (((2 * Real.pi) * v : ℝ) : ℂ) * I))
        (s.im / (2 * Real.pi)) :=
      ContinuousAt.comp (g := fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) hGs' hmul_cont
    refine h1.congr (Eventually.of_forall fun v => ?_)
    dsimp only [g]
    congr 1
    push_cast
    ring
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
      dsimp only [g]
      congr 1
      have hdiv : (((2 * Real.pi) * (s.im / (2 * Real.pi)) : ℝ) : ℂ) = (s.im : ℂ) :=
        congrArg Complex.ofReal (mul_div_cancel₀ s.im h2pi_ne)
      push_cast at hdiv ⊢
      calc
        (σ : ℂ) + 2 * (Real.pi : ℂ) * ((s.im : ℂ) / (2 * (Real.pi : ℂ))) * I
          = (σ : ℂ) + (s.im : ℂ) * I := by rw [hdiv]
        _ = s := by rw [← hs, Complex.re_add_im]

/-- **Hardy's Half-Plane Analytic Coefficient Class `H(δ, P, A)`:**
An unnormalized Ramanujan series symbol `ψ : ℂ → ℂ` (corresponding to `f(x) = ∑ ψ(k) (-x)^k` and
factorial-normalized symbol `φ(z) = Γ(z + 1) ψ(z)`) holomorphic on `{z : ℂ | -δ < z.re}`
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
      have himg : Neg.neg '' Ioi (0 : ℝ) = Iio 0 := by
        ext y; simp
      rw [← himg]
      have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt Neg.neg (-1) (Ioi 0) y :=
        fun y _ => (hasDerivAt_neg y).hasDerivWithinAt
      rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv neg_injective.injOn]
      simpa using hpos
    rw [← Iio_union_right, integrableOn_union]
    refine ⟨hneg.congr_fun (fun y hy => by rw [abs_of_neg hy]) measurableSet_Iio, ?_⟩
    simp
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  exact ⟨h2, h1⟩

private theorem sin_pi_strip_lower_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ < 1) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ σ ∈ Icc c₁ c₂, m₀ ≤ Real.sin (Real.pi * σ) := by
  let m₀ : ℝ := min (Real.sin (Real.pi * c₁)) (Real.sin (Real.pi * c₂))
  have hm₁ : 0 < Real.sin (Real.pi * c₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hc₁)
      (by nlinarith [Real.pi_pos])
  have hm₂ : 0 < Real.sin (Real.pi * c₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hc₁.trans_le hc₁₂))
      (by nlinarith [Real.pi_pos])
  refine ⟨m₀, lt_min hm₁ hm₂, fun σ hσ => ?_⟩
  rcases le_or_gt (Real.pi * σ) (Real.pi / 2) with hle | hgt
  · have hmono : Real.sin (Real.pi * c₁) ≤ Real.sin (Real.pi * σ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) hle (by nlinarith [Real.pi_pos, hσ.1])
    exact (min_le_left _ _).trans hmono
  · have hsym_σ : Real.sin (Real.pi * σ) = Real.sin (Real.pi - Real.pi * σ) :=
      (Real.sin_pi_sub _).symm
    have hsym_c₂ : Real.sin (Real.pi * c₂) = Real.sin (Real.pi - Real.pi * c₂) :=
      (Real.sin_pi_sub _).symm
    rw [hsym_σ]
    refine (min_le_right _ _).trans ?_
    rw [hsym_c₂]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos, hc₂]
    · linarith
    · nlinarith [Real.pi_pos, hσ.2]

private theorem hardyMellinKernel_strip_bound {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ ∈ Icc c₁ c₂, ∀ y : ℝ,
      ‖hardyMellinKernel ψ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        K * Real.exp (-(Real.pi - A) * |y|) := by
  rcases hψ.bound with ⟨C, hC_pos, hC_bound⟩
  obtain ⟨m₀, hm₀_pos, hm₀⟩ :=
    sin_pi_strip_lower_bound hc₁ hc₁₂ (hc₂.trans_le hψ.δ_le_one)
  let R_y : ℝ := 2 / Real.pi
  let K₁ : ℝ := (Real.pi / m₀) * C * Real.exp (|P| * δ + Real.pi * R_y)
  let K₂ : ℝ := (4 * Real.pi) * C * Real.exp (|P| * δ)
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < K₁) (le_max_left _ _)
  refine ⟨K, hK_pos, fun σ hσ y => ?_⟩
  let s : ℂ := (σ : ℂ) + (y : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hneg_re : -δ ≤ (-s).re := by simp [s]; linarith [hσ.2]
  have hψ_ub : ‖ψ (-s)‖ ≤ C * Real.exp (|P| * δ + A * |y|) := by
    have h0 := hC_bound (-s) hneg_re
    have hre_neg : (-s).re = -σ := by simp [s]
    have him_neg : |(-s).im| = |y| := by simp [s]
    rw [hre_neg, him_neg] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le)
    have hP : P * (-σ) ≤ |P| * σ := by
      calc
        P * (-σ) ≤ |P * (-σ)| := le_abs_self _
        _ = |P| * σ := by rw [abs_mul, abs_neg, abs_of_pos (hc₁.trans_le hσ.1)]
    have hσ_le : |P| * σ ≤ |P| * δ :=
      mul_le_mul_of_nonneg_left (hσ.2.trans hc₂.le) (abs_nonneg P)
    linarith
  rcases le_or_gt |y| R_y with hy_le | hy_gt
  · have hsin_lb : m₀ ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
      have h1 : |Real.sin (Real.pi * σ)| ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
        simpa [s] using abs_sin_re_le_norm_sin ((Real.pi : ℂ) * s)
      have hpos_sin : 0 ≤ Real.sin (Real.pi * σ) := (hm₀_pos.trans_le (hm₀ σ hσ)).le
      rw [abs_of_nonneg hpos_sin] at h1
      exact (hm₀ σ hσ).trans h1
    have hpi_y : Real.pi * |y| ≤ Real.pi * R_y :=
      mul_le_mul_of_nonneg_left hy_le Real.pi_pos.le
    have hpi_split : Real.pi * |y| = (Real.pi - A) * |y| + A * |y| := by ring
    calc
      ‖hardyMellinKernel ψ s‖
        = (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖) * ‖ψ (-s)‖ := by
          rw [hardyMellinKernel, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ (Real.pi / m₀) * (C * Real.exp (|P| * δ + A * |y|)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le hm₀_pos hsin_lb)
            hψ_ub (norm_nonneg _) (by positivity)
      _ ≤ (Real.pi / m₀) * (C * Real.exp (|P| * δ + Real.pi * R_y - (Real.pi - A) * |y|)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le) (by positivity)
          linarith
      _ = K₁ * Real.exp (-(Real.pi - A) * |y|) := by
          dsimp only [K₁]
          have : |P| * δ + Real.pi * R_y - (Real.pi - A) * |y| =
              (|P| * δ + Real.pi * R_y) + (-(Real.pi - A) * |y|) := by ring
          rw [this, Real.exp_add]
          ring
      _ ≤ K * Real.exp (-(Real.pi - A) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hu_gt : 2 < Real.pi * |y| := by
      have h0 : 2 < |y| * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hy_gt
      linarith
    have hsin_lb : Real.exp (Real.pi * |y|) / 4 ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
      have h1 : |Real.sinh (Real.pi * y)| ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
        simpa [s] using abs_sinh_im_le_norm_sin ((Real.pi : ℂ) * s)
      rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos] at h1
      have hexp_u : (3 : ℝ) ≤ Real.exp (Real.pi * |y|) := by
        linarith [Real.add_one_le_exp (Real.pi * |y|)]
      have hexp_neg_u : Real.exp (-(Real.pi * |y|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have h2 : Real.exp (Real.pi * |y|) / 4 ≤ Real.sinh (Real.pi * |y|) := by
        rw [Real.sinh_eq]; linarith
      exact h2.trans h1
    calc
      ‖hardyMellinKernel ψ s‖
        = (Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖) * ‖ψ (-s)‖ := by
          rw [hardyMellinKernel, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ (Real.pi / (Real.exp (Real.pi * |y|) / 4)) *
            (C * Real.exp (|P| * δ + A * |y|)) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_left Real.pi_pos.le
              (div_pos (Real.exp_pos _) (by norm_num)) hsin_lb)
            hψ_ub (norm_nonneg _) (by positivity)
      _ = K₂ * Real.exp (-(Real.pi - A) * |y|) := by
          dsimp only [K₂]
          have hexp_alg : Real.exp (|P| * δ + A * |y|) / Real.exp (Real.pi * |y|) =
              Real.exp (|P| * δ) * Real.exp (-(Real.pi - A) * |y|) := by
            rw [← Real.exp_sub, ← Real.exp_add]
            congr 1; ring
          calc
            (Real.pi / (Real.exp (Real.pi * |y|) / 4)) *
                (C * Real.exp (|P| * δ + A * |y|))
              = (4 * Real.pi) * C *
                  (Real.exp (|P| * δ + A * |y|) / Real.exp (Real.pi * |y|)) := by ring
            _ = (4 * Real.pi) * C * Real.exp (|P| * δ) *
                  Real.exp (-(Real.pi - A) * |y|) := by rw [hexp_alg]; ring
      _ ≤ K * Real.exp (-(Real.pi - A) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem differentiableOn_hardyMellinKernel {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) :
    DifferentiableOn ℂ (hardyMellinKernel ψ) {s : ℂ | 0 < s.re ∧ s.re < δ} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < δ} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h0
    obtain ⟨n, hn1, rfl⟩ := sin_pi_mul_eq_zero_pos_re hs.1 h0
    have hn_re : (1 : ℝ) ≤ ((n : ℂ)).re := by
      rw [Complex.natCast_re]; exact_mod_cast hn1
    linarith [hs.2, hψ.δ_le_one]
  have hψ_at : DifferentiableAt ℂ (fun w => ψ (-w)) s := by
    have hneg_open : IsOpen {z : ℂ | -δ < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hneg_mem : -s ∈ {z : ℂ | -δ < z.re} := by
      simp only [mem_ofPred_eq, neg_re]; linarith [hs.2]
    exact (hψ.diffCont.differentiableOn.differentiableAt
      (hneg_open.mem_nhds hneg_mem)).comp s differentiableAt_id.neg
  have hker_at : DifferentiableAt ℂ
      (fun w => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) s :=
    (differentiableAt_const (Real.pi : ℂ)).div
      ((differentiableAt_id.const_mul (Real.pi : ℂ)).csin) hsin_ne
  exact hker_at.mul hψ_at

/-- **Contour-Shift Invariance of Hardy's Mellin–Barnes Integral:**
For any `ψ` in `IsHardyRamanujanSymbol δ P A ψ`, `x > 0`, and vertical lines `c₁, c₂ ∈ (0, δ)`,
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
    have hpow_diff : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (-s)) := fun s =>
      differentiableAt_id.neg.const_cpow (Or.inl hx_ne)
    exact hpow_diff.differentiableOn.mul (differentiableOn_hardyMellinKernel hψ)
  obtain ⟨K, hK_pos, hK_bound⟩ := hardyMellinKernel_strip_bound hψ hc₁.1 hle hc₂.2
  let M_x : ℝ := max (x ^ (-c₁)) (x ^ (-c₂))
  have hMx_bound : ∀ σ ∈ Icc c₁ c₂, ∀ y : ℝ,
      ‖H ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M_x * K * Real.exp (-(Real.pi - A) * |y|) := by
    intro σ hσ y
    have hpow_norm : ‖(x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I))‖ ≤ M_x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_neg : (-((σ : ℂ) + (y : ℂ) * I)).re = -σ := by simp
      rw [hre_neg]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1])).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hσ.2])).trans
          (le_max_right _ _)
    calc
      ‖H ((σ : ℂ) + (y : ℂ) * I)‖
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
    refine ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul
      (M_x * K)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => hMx_bound σ hσ y)
  have htend_c₁ : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, H ((c₁ : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hint_vert c₁ (left_mem_Icc.mpr hle))
      tendsto_neg_atTop_atBot tendsto_id
  have htend_c₂ : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, H ((c₂ : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hint_vert c₂ (right_mem_Icc.mpr hle))
      tendsto_neg_atTop_atBot tendsto_id
  have hhoriz_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ => ∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdecay : Tendsto (fun T : ℝ =>
        (M_x * K * Real.exp (-(Real.pi - A) * T)) * |c₂ - c₁|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => -(Real.pi - A) * T) atTop atBot := by
        have hpos_mul : Tendsto (fun T : ℝ => (Real.pi - A) * T) atTop atTop :=
          tendsto_id.const_mul_atTop (sub_pos.mpr hψ.A_lt_pi)
        refine (tendsto_neg_atTop_atBot.comp hpos_mul).congr fun T => ?_
        dsimp only [Function.comp_apply]; ring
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
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      let z₀ : ℂ := (c₁ : ℂ) + ((-T : ℝ) : ℂ) * I
      let w₀ : ℂ := (c₂ : ℂ) + (T : ℂ) * I
      have hz₀_re : z₀.re = c₁ := by simp [z₀]
      have hz₀_im : z₀.im = -T := by simp [z₀]
      have hw₀_re : w₀.re = c₂ := by simp [w₀]
      have hw₀_im : w₀.im = T := by simp [w₀]
      have hsub_rect : (uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im) ⊆
          {s : ℂ | 0 < s.re ∧ s.re < δ} := by
        intro s hs
        rw [mem_reProdIm, hz₀_re, hw₀_re, uIcc_of_le hle] at hs
        simp only [mem_ofPred_eq]
        exact ⟨hc₁.1.trans_le hs.1.1, hs.1.2.trans_lt hc₂.2⟩
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₀ w₀
        (hH_diff.mono hsub_rect)
      rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hcauchy
      simp only [smul_eq_mul] at hcauchy ⊢
      linear_combination hcauchy
    have ht1 : Tendsto (fun T : ℝ =>
        I • ((∫ y : ℝ in (-T)..T, H ((c₂ : ℂ) + (y : ℂ) * I)) -
          (∫ y : ℝ in (-T)..T, H ((c₁ : ℂ) + (y : ℂ) * I)))) atTop
        (𝓝 (I • ((∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) -
          (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I))))) :=
      (htend_c₂.sub htend_c₁).const_smul I
    have ht2 : Tendsto (fun T : ℝ =>
        (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ : ℝ in c₁..c₂, H ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))) atTop (𝓝 0) := by
      have htop := hhoriz_zero 1 (by norm_num)
      have hbot := hhoriz_zero (-1) (by norm_num)
      simpa using htop.sub hbot
    have hI_zero : I * ((∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I))) = 0 := by
      simpa only [smul_eq_mul] using tendsto_nhds_unique (ht1.congr' hrect) ht2
    exact (mul_eq_zero.mp hI_zero).resolve_left Complex.I_ne_zero
  have hint_eq : (∫ y : ℝ, H ((c₁ : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ, H ((c₂ : ℂ) + (y : ℂ) * I)) := (sub_eq_zero.mp hdiff_zero).symm
  simp only [mellinInv, smul_eq_mul, H] at hint_eq ⊢
  rw [hint_eq]

/-- **Hardy's Analytic Strip Ramanujan Master Theorem (`0 < Re s < δ`):**
For any `ψ : ℂ → ℂ` in `IsHardyRamanujanSymbol δ P A ψ`, with factorial-normalized symbol
`φ(z) = hardyNormalizedSymbol ψ z = Γ(z + 1) * ψ(z)` (`φ(k) / k! = ψ(k)`), Hardy's Mellin–Barnes
function `hardyRamanujanFn δ ψ` has convergent Mellin transform across the entire strip
`0 < s.re ∧ s.re < δ` satisfying:
`HasMellin (hardyRamanujanFn δ ψ) s (Complex.Gamma s * φ (-s))`. -/
theorem hasMellin_hardyRamanujan_strip {δ P A : ℝ} {ψ : ℂ → ℂ}
    (hψ : IsHardyRamanujanSymbol δ P A ψ) {s : ℂ} (hs_lo : 0 < s.re) (hs_hi : s.re < δ) :
    HasMellin (hardyRamanujanFn δ ψ) s
      (Complex.Gamma s * hardyNormalizedSymbol ψ (-s)) := by
  let F : ℝ → ℂ := hardyRamanujanFn δ ψ
  let G : ℂ → ℂ := hardyMellinKernel ψ
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith [hψ.δ_pos], by linarith [hψ.δ_pos]⟩
  have hF_eq : ∀ c ∈ Ioo 0 δ, ∀ x : ℝ, 0 < x → F x = mellinInv c G x := fun c hc x hx => by
    dsimp only [F, hardyRamanujanFn]
    simp only [hx, ↓reduceIte]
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
        dsimp only
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
        have hre_neg : (-((c : ℂ) + (y : ℂ) * I)).re = -c := by simp
        rw [hre_neg]
        exact mul_le_mul_of_nonneg_left (hK c (left_mem_Icc.mpr le_rfl) y)
          (Real.rpow_nonneg hx.le _)
      rwa [integral_const_mul] at hmono
    calc
      1 / (2 * Real.pi) *
          ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)) • G ((c : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * Real.pi) * (x ^ (-c) * I_K) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (2 * Real.pi) * I_K * x ^ (-c) := by ring
  -- Continuity of `F` on `Ioi 0` via dominated convergence on `[x₀ / 2, 2 * x₀]`
  have hF_cont : ContinuousOn F (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x₀ hx₀
    obtain ⟨K, _, hK⟩ := hardyMellinKernel_strip_bound hψ hδ2.1 le_rfl hδ2.2
    let M₀ : ℝ := max ((x₀ / 2) ^ (-(δ / 2))) ((2 * x₀) ^ (-(δ / 2)))
    let bound : ℝ → ℝ := fun y => M₀ * (K * Real.exp (-(Real.pi - A) * |y|))
    have hbound_int : Integrable bound :=
      ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul K).const_mul M₀
    have hball_pos : ball x₀ (x₀ / 2) ⊆ Ioi 0 := fun x hx => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      simp only [mem_Ioi]; linarith [mem_Ioi.mp hx₀]
    have hG_meas : AEStronglyMeasurable
        (fun y : ℝ => G (((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.aestronglyMeasurable ?_
      refine (differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
        fun y => ?_
      simp only [mem_ofPred_eq, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact ⟨hδ2.1, hδ2.2⟩
    have hint_cont : ContinuousAt
        (fun x : ℝ => ∫ y : ℝ, (x : ℂ) ^ (-(((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) •
          G (((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)) x₀ := by
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
        have hx_pos : 0 < x := hball_pos hx
        have hpow_cont : Continuous
            (fun y : ℝ => (x : ℂ) ^ (-(((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
        exact hpow_cont.aestronglyMeasurable.smul hG_meas
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
        refine Eventually.of_forall fun y => ?_
        have hx_pos : 0 < x := hball_pos hx
        rw [mem_ball, Real.dist_eq, abs_lt] at hx
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre_neg : (-(((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re = -(δ / 2) := by simp
        rw [hre_neg]
        have hx_lo : x₀ / 2 ≤ x := by linarith
        have hx_pow : x ^ (-(δ / 2)) ≤ M₀ := by
          have : x ^ (-(δ / 2)) ≤ (x₀ / 2) ^ (-(δ / 2)) := by
            rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (half_pos hx₀).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx₀) _)
              (Real.rpow_le_rpow (half_pos hx₀).le hx_lo hδ2.1.le)
          exact this.trans (le_max_left _ _)
        have hG_y : ‖G (((δ / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
            K * Real.exp (-(Real.pi - A) * |y|) :=
          hK (δ / 2) (left_mem_Icc.mpr le_rfl) y
        exact mul_le_mul hx_pow hG_y (norm_nonneg _)
          (le_trans (Real.rpow_nonneg (half_pos hx₀).le _) (le_max_left _ _))
      · refine Eventually.of_forall fun y => ?_
        exact (continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.ofReal_mem_slitPlane.mpr hx₀)).smul continuousAt_const
    have hsmul_cont : ContinuousAt (fun x : ℝ => mellinInv (δ / 2) G x) x₀ :=
      hint_cont.const_smul (1 / (2 * Real.pi) : ℝ)
    refine hsmul_cont.congr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hx₀))] with x hx
    have hx_pos : 0 < x := hball_pos hx
    dsimp only [F, G, hardyRamanujanFn]
    simp [hx_pos]
  have hF_loc : LocallyIntegrableOn F (Ioi 0) :=
    hF_cont.locallyIntegrableOn measurableSet_Ioi
  let c₁ : ℝ := s.re / 2
  let c₂ : ℝ := (s.re + δ) / 2
  have hc₁ : c₁ ∈ Ioo 0 δ := ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  have hc₂ : c₂ ∈ Ioo 0 δ := ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  obtain ⟨M₁, hM₁⟩ := hF_rpow_bound c₁ hc₁
  obtain ⟨M₂, hM₂⟩ := hF_rpow_bound c₂ hc₂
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
    have hcont : Continuous (fun y : ℝ => G ((s.re : ℂ) + (y : ℂ) * I)) := by
      refine (differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
        fun y => ?_
      simp [hs_lo, hs_hi]
    exact ((integrable_exp_neg_mul_abs (sub_pos.mpr hψ.A_lt_pi)).const_mul K).mono'
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => hK s.re (left_mem_Icc.mpr le_rfl) y)
  have hG_cont : ContinuousAt (fun y : ℝ => G ((s.re : ℂ) + (y : ℂ) * I)) s.im := by
    refine ((differentiableOn_hardyMellinKernel hψ).continuousOn.comp_continuous (by fun_prop)
      fun y => ?_).continuousAt
    simp [hs_lo, hs_hi]
  refine ⟨hconv_s, ?_⟩
  rw [hmellin_eq, mellin_mellinInv_eq s.re G rfl hG_vert hF_ae_eq hG_cont]
  dsimp only [G, hardyMellinKernel]
  rw [← gamma_mul_hardyNormalizedSymbol_neg]

end DualMellinAndHardy

/-! ### Section 5: Borel–Laplace Analytic Ramanujan Master Theorem -/

/-- The Borel–Laplace Ramanujan coefficient symbol `φ_{μ, w}(z) = ∫ u in Ioi 0, u^z * w(u) ∂μ`. -/
def borelSymbol (μ : Measure ℝ) (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ z * w u ∂μ

/-- The Borel–Laplace generated function `f_{μ, w}(x) = ∫ u in Ioi 0, exp(-u * x) * w(u) ∂μ`. -/
def borelFunction (μ : Measure ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (x : ℂ)) * w u ∂μ

/-- **Ramanujan Alternating Power Series Expansion for Borel–Laplace Functions:**
Whenever `u ↦ exp(u |x|) * ‖w u‖` is `μ`-integrable on `(0, ∞)`, `borelFunction μ w x` expands into
Ramanujan's alternating Taylor series with coefficients `borelSymbol μ w k`:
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
      dsimp only [a, borelSymbol, borelFunction]
      simp
    rw [← h0_val]
    refine hasSum_single 0 fun k hk => ?_
    simp [zero_pow hk]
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
      have hmeas_k : AEStronglyMeasurable
          (fun u : ℝ => (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
          (μ.restrict (Ioi 0)) := by
        have hpow_m : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (k : ℂ))
            (μ.restrict (Ioi 0)) :=
          (ContinuousOn.aestronglyMeasurable
            (fun u hu => (continuousAt_ofReal_cpow_const u (k : ℂ)
              (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
            measurableSet_Ioi)
        have h1 := ((hpow_m.mul hw_meas).mul_const ((k ! : ℂ)⁻¹)).mul_const ((-(x : ℂ)) ^ k)
        refine h1.congr (Eventually.of_forall fun u => ?_)
        simp [div_eq_mul_inv]
      refine hw_dom.mono' hmeas_k ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      rw [hterm_norm k u hu]
      have h1 : (u * |x|) ^ k / (k ! : ℝ) ≤ Real.exp (u * |x|) := by
        have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) (k + 1)
        have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have hle := Finset.single_le_sum
          (f := fun j : ℕ => (u * |x|) ^ j / (j ! : ℝ))
          (fun j _ => div_nonneg (pow_nonneg (mul_nonneg hu.le (abs_nonneg x)) j)
            (Nat.cast_nonneg _)) hmem
        exact hle.trans hsum
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have ha_eq : ∀ k : ℕ, a k =
        ∫ u in Ioi (0 : ℝ),
          (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k ∂μ := by
      intro k
      dsimp only [a, borelSymbol]
      rw [← integral_div, ← integral_mul_const]
    have hnorm_int : ∀ k : ℕ,
        IntegrableOn (fun u : ℝ => ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖) (Ioi 0) μ := by
      intro k
      exact (integrableOn_congr_fun (fun u hu => hterm_norm k u hu) measurableSet_Ioi).mp
        (hterm_int k).norm
    have hsum_norm : Summable (fun k : ℕ => ‖a k‖) := by
      refine summable_of_sum_range_le (fun _ => norm_nonneg _)
        (c := ∫ u in Ioi (0 : ℝ), Real.exp (u * |x|) * ‖w u‖ ∂μ) fun N => ?_
      calc
        ∑ k ∈ Finset.range N, ‖a k‖
          ≤ ∑ k ∈ Finset.range N,
              ∫ u in Ioi (0 : ℝ), ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖ ∂μ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [ha_eq k]
            refine (norm_integral_le_integral_norm _).trans ?_
            refine le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
            exact hterm_norm k u hu
        _ = ∫ u in Ioi (0 : ℝ),
              (∑ k ∈ Finset.range N, ((u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖) ∂μ := by
            rw [← integral_finsetSum _ fun k _ => hnorm_int k]
        _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (u * |x|) * ‖w u‖ ∂μ := by
            refine setIntegral_mono_on
              (integrable_finsetSum _ fun k _ => hnorm_int k) hw_dom measurableSet_Ioi
              fun u hu => ?_
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) N)
              (norm_nonneg _)
    let S : ℕ → ℝ → ℂ := fun N u =>
      ∑ k ∈ Finset.range N, (((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k
    have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) (μ.restrict (Ioi 0)) := fun N =>
      Finset.aestronglyMeasurable_fun_sum (Finset.range N)
        fun k _ => (hterm_int k).aestronglyMeasurable
    have hS_bound : ∀ N : ℕ, ∀ᵐ u ∂μ.restrict (Ioi 0),
        ‖S N u‖ ≤ Real.exp (u * |x|) * ‖w u‖ := by
      intro N
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      calc
        ‖S N u‖ ≤ ∑ k ∈ Finset.range N,
            ‖(((u : ℂ) ^ (k : ℂ) * w u) / (k ! : ℂ)) * (-(x : ℂ)) ^ k‖ := norm_sum_le _ _
        _ = (∑ k ∈ Finset.range N, (u * |x|) ^ k / (k ! : ℝ)) * ‖w u‖ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => hterm_norm k u hu
        _ ≤ Real.exp (u * |x|) * ‖w u‖ :=
            mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (mul_nonneg hu.le (abs_nonneg x)) N)
              (norm_nonneg _)
    have hS_lim : ∀ᵐ u ∂μ.restrict (Ioi 0),
        Tendsto (fun N : ℕ => S N u) atTop
          (𝓝 (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
      have hexp_has : HasSum (fun k : ℕ => (-(u : ℂ) * (x : ℂ)) ^ k / (k ! : ℂ))
          (Complex.exp (-(u : ℂ) * (x : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (-(u : ℂ) * (x : ℂ))
      have hmul_has := hexp_has.mul_right (w u)
      have hlim := hmul_has.tendsto_sum_nat
      refine hlim.congr fun N => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cpow_natCast]
      ring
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
    rw [← huniq]
    exact hsa.hasSum

/-- Constant coefficient symbols `φ(z) = c` belong to `IsCarlsonClass` (imaginary type `0 < π`). -/
theorem isCarlsonClass_const (c : ℂ) : IsCarlsonClass (fun _ : ℂ => c) where
  diffCont := (differentiable_const c).diffContOnCl
  bound_right := ⟨0, ‖c‖, fun _ _ => by simp⟩
  bound_imag := ⟨0, Real.pi_pos, ‖c‖, fun _ => by simp⟩

/-- Pure exponential power symbols `φ(z) = a^z` (`0 < a`) are entire and belong to `IsCarlsonClass`
with imaginary-axis exponential type `0 < π`. -/
theorem isCarlsonClass_cpow {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) ∧
      IsCarlsonClass (fun z : ℂ => (a : ℂ) ^ z) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdiff : Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) := fun z =>
    differentiableAt_id.const_cpow (Or.inl ha_ne)
  refine ⟨hdiff, ⟨hdiff.diffContOnCl, ?_, ?_⟩⟩
  · refine ⟨|Real.log a|, 1, fun z _ => ?_⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, one_mul, Real.rpow_def_of_pos ha]
    apply Real.exp_le_exp.mpr
    calc
      Real.log a * z.re ≤ |Real.log a * z.re| := le_abs_self _
      _ = |Real.log a| * |z.re| := abs_mul _ _
      _ ≤ |Real.log a| * ‖z‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg _)
  · refine ⟨0, Real.pi_pos, 1, fun y => ?_⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
    simp

/-- Compactly supported Borel–Laplace symbols supported in `[r, R] ⊂ (0, ∞)` satisfy
`IsCarlsonClass` with imaginary-axis exponential type `A = 0 < π`. -/
theorem isCarlsonClass_borelSymbol_of_compactSupport (μ : Measure ℝ) (w : ℝ → ℂ)
    {r R : ℝ} (hr : 0 < r) (_hrR : r ≤ R)
    (hsupp : ∀ u : ℝ, 0 < u → u ∉ Icc r R → w u = 0)
    (hw_int : IntegrableOn w (Ioi 0) μ) :
    Differentiable ℂ (borelSymbol μ w) ∧ IsCarlsonClass (borelSymbol μ w) := by
  let B₀ : ℝ := max (|Real.log r|) (|Real.log R|)
  have hpow_bound : ∀ (z : ℂ) (u : ℝ), u ∈ Icc r R →
      ‖(u : ℂ) ^ z‖ ≤ Real.exp ((B₀ * ‖z‖)) := by
    intro z u hu
    have hu_pos : 0 < u := hr.trans_le hu.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Real.rpow_def_of_pos hu_pos]
    apply Real.exp_le_exp.mpr
    have hlog_abs : |Real.log u| ≤ B₀ := by
      rw [abs_le]
      have h1 : Real.log r ≤ Real.log u := Real.log_le_log hr hu.1
      have h2 : Real.log u ≤ Real.log R := Real.log_le_log hu_pos hu.2
      have hr_le : -B₀ ≤ Real.log r :=
        neg_le_of_abs_le (le_max_left (|Real.log r|) (|Real.log R|))
      have hR_le : Real.log R ≤ B₀ :=
        le_of_abs_le (le_max_right (|Real.log r|) (|Real.log R|))
      exact ⟨hr_le.trans h1, h2.trans hR_le⟩
    calc
      Real.log u * z.re ≤ |Real.log u * z.re| := le_abs_self _
      _ = |Real.log u| * |z.re| := abs_mul _ _
      _ ≤ B₀ * ‖z‖ := mul_le_mul hlog_abs (Complex.abs_re_le_norm z)
          (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
  have hdiff : Differentiable ℂ (borelSymbol μ w) := by
    intro z₀
    let L : ℝ := max (|Real.log r|) (|Real.log R|)
    let bound : ℝ → ℝ := fun u => (L * Real.exp (B₀ * (‖z₀‖ + 1))) * ‖w u‖
    have hbound_int : IntegrableOn bound (Ioi 0) μ := hw_int.norm.const_mul _
    have h1 : ∀ᶠ z : ℂ in 𝓝 z₀, AEStronglyMeasurable
        (fun u : ℝ => (u : ℂ) ^ z * w u) (μ.restrict (Ioi 0)) := by
      refine Eventually.of_forall fun z => ?_
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).mul
        hw_int.aestronglyMeasurable
      intro u hu
      exact (continuousAt_ofReal_cpow_const u z
        (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt
    have h2 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ z₀ * w u) (Ioi 0) μ := by
      have hmeas₀ : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z₀ * w u)
          (μ.restrict (Ioi 0)) := by
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).mul
          hw_int.aestronglyMeasurable
        intro u hu
        exact (continuousAt_ofReal_cpow_const u z₀
          (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt
      refine (hw_int.norm.const_mul (Real.exp (B₀ * ‖z₀‖))).mono' hmeas₀ ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      by_cases hmem : u ∈ Icc r R
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hpow_bound z₀ u hmem) (norm_nonneg _)
      · simp [hsupp u hu hmem]
    let F' : ℂ → ℝ → ℂ := fun z u => ((u : ℂ) ^ z * (Real.log u : ℂ)) * w u
    have h3 : AEStronglyMeasurable (F' z₀) (μ.restrict (Ioi 0)) := by
      have hlog_m : AEStronglyMeasurable (fun u : ℝ => (Real.log u : ℂ))
          (μ.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun u hu => ne_of_gt (mem_Ioi.mp hu))
      have hpow_m : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z₀)
          (μ.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (fun u hu => (continuousAt_ofReal_cpow_const u z₀
            (Or.inr (ne_of_gt (mem_Ioi.mp hu)))).continuousWithinAt)
          measurableSet_Ioi
      exact (hpow_m.mul hlog_m).mul hw_int.aestronglyMeasurable
    have h4 : ∀ᵐ u ∂μ.restrict (Ioi 0), ∀ z ∈ ball z₀ 1, ‖F' z u‖ ≤ bound u := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
      by_cases hmem : u ∈ Icc r R
      · have hu_pos : 0 < u := hr.trans_le hmem.1
        have hlog_le : |Real.log u| ≤ L := by
          rw [abs_le]
          have h1 : Real.log r ≤ Real.log u := Real.log_le_log hr hmem.1
          have h2 : Real.log u ≤ Real.log R := Real.log_le_log hu_pos hmem.2
          exact ⟨(neg_le_of_abs_le (le_max_left _ _)).trans h1,
            h2.trans (le_of_abs_le (le_max_right _ _))⟩
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          rw [mem_ball, dist_eq_norm] at hz
          calc
            ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖z₀‖ := by linarith
            _ = ‖z₀‖ + 1 := add_comm _ _
        have hpow_z : ‖(u : ℂ) ^ z‖ ≤ Real.exp (B₀ * (‖z₀‖ + 1)) :=
          (hpow_bound z u hmem).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_norm
              (le_trans (abs_nonneg _) (le_max_left _ _))))
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖(u : ℂ) ^ z‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul hlog_le hpow_z (norm_nonneg _)
          (le_trans (abs_nonneg _) (le_max_left _ _))
      · dsimp only [F', bound]
        simp [hsupp u hu hmem]
    have h6 : ∀ᵐ u : ℝ ∂μ.restrict (Ioi 0), ∀ z ∈ ball z₀ 1,
        HasDerivAt (fun ζ : ℂ => (u : ℂ) ^ ζ * w u) (F' z u) z := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu z _
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hd1 : HasDerivAt (fun ζ : ℂ => (u : ℂ) ^ ζ)
          ((u : ℂ) ^ z * (Real.log u : ℂ)) z := by
        convert (hasDerivAt_id' z).const_cpow (Or.inl hu_ne) using 1
        rw [Complex.ofReal_log hu_pos.le]
        ring
      exact hd1.mul_const (w u)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds z₀ zero_lt_one) h1 h2 h3 h4 hbound_int h6).2.differentiableAt
  refine ⟨hdiff, ⟨hdiff.diffContOnCl, ?_, ?_⟩⟩
  · refine ⟨B₀, ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ, fun z _ => ?_⟩
    calc
      ‖borelSymbol μ w z‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(u : ℂ) ^ z * w u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (B₀ * ‖z‖) * ‖w u‖ ∂μ := by
          refine setIntegral_mono_on ?_ (hw_int.norm.const_mul _) measurableSet_Ioi fun u hu => ?_
          · -- Integrability of `‖u^z * w u‖`
            have hmeas_z : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z * w u)
                (μ.restrict (Ioi 0)) := by
              refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).mul
                hw_int.aestronglyMeasurable
              intro v hv
              exact (continuousAt_ofReal_cpow_const v z
                (Or.inr (ne_of_gt (mem_Ioi.mp hv)))).continuousWithinAt
            refine ((hw_int.norm.const_mul (Real.exp (B₀ * ‖z‖))).mono' hmeas_z ?_).norm
            filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
            by_cases hmem : v ∈ Icc r R
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hpow_bound z v hmem) (norm_nonneg _)
            · simp [hsupp v hv hmem]
          · by_cases hmem : u ∈ Icc r R
            · rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hpow_bound z u hmem) (norm_nonneg _)
            · simp [hsupp u hu hmem]
      _ = (∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ) * Real.exp (B₀ * ‖z‖) := by
          rw [integral_const_mul, mul_comm]
  · refine ⟨0, Real.pi_pos, ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ, fun y => ?_⟩
    simp only [zero_mul, Real.exp_zero, mul_one]
    calc
      ‖borelSymbol μ w ((y : ℂ) * I)‖
        ≤ ∫ u in Ioi (0 : ℝ), ‖(u : ℂ) ^ ((y : ℂ) * I) * w u‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Ioi (0 : ℝ), ‖w u‖ ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
          simp

/-- **Ramanujan's Master Theorem (Borel–Laplace Mellin–Gamma Identity):**
For any sigma-finite Borel measure `μ` on `ℝ`, complex kernel `w : ℝ → ℂ`, and `s : ℂ` with
`0 < s.re` such that `u ↦ u ^ (-s.re) * ‖w u‖` is `μ`-integrable on `(0, ∞)`,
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
        (Ioi 0 ×ˢ Ioi 0) := by
      intro p hp
      refine ContinuousWithinAt.mul ?_ ?_
      · exact (ContinuousAt.cpow (continuous_ofReal.comp continuous_snd).continuousAt
          continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hp.2)).continuousWithinAt
      · exact (((continuous_ofReal.comp continuous_fst).neg.mul
          (continuous_ofReal.comp continuous_snd)).cexp).continuousAt.continuousWithinAt
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (s - 1) * Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ)))
        (μ₀.prod ν₀) := by
      dsimp only [μ₀, ν₀]
      rw [Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => ((p.2 : ℂ) ^ (s - 1) * Complex.exp (-(p.1 : ℂ) * (p.2 : ℂ))) * w p.1)
        (μ₀.prod ν₀) := h1.mul hw_meas.comp_fst
    refine h2.congr (Eventually.of_forall fun p => ?_)
    dsimp only [K]; ring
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
      rw [Real.mul_rpow hu.le (mem_Ioi.mp hx).le]
      ring
    have hint_u : IntegrableOn (fun x : ℝ =>
        x ^ (s.re - 1) * Real.exp (-(u * x))) (Ioi 0) := by
      have hmul_inv := hcomp'.const_mul ((u ^ (s.re - 1))⁻¹)
      refine (integrableOn_congr_fun (fun x _ => ?_) measurableSet_Ioi).mp hmul_inv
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
      refine (((hslice_real u hu).1.mul_const ‖w u‖).mono' ?_ ?_)
      · have hc : ContinuousOn (fun x : ℝ =>
            (x : ℂ) ^ (s - 1) * (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) (Ioi 0) := by
          intro x hx
          refine ContinuousWithinAt.mul ?_ ?_
          · exact (continuousAt_ofReal_cpow_const x (s - 1)
              (Or.inr (ne_of_gt (mem_Ioi.mp hx)))).continuousWithinAt
          · exact ((((continuous_const.mul continuous_ofReal).cexp).mul
              continuous_const).continuousAt).continuousWithinAt
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        rw [hK_norm u hu x hx]
    · have hint_val : (fun u : ℝ => Real.Gamma s.re * (u ^ (-s.re) * ‖w u‖)) =ᵐ[μ₀]
          fun u : ℝ => ∫ x, ‖K (u, x)‖ ∂ν₀ := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        have hcongr : (∫ x, ‖K (u, x)‖ ∂ν₀) =
            ∫ x in Ioi (0 : ℝ), (x ^ (s.re - 1) * Real.exp (-(u * x))) * ‖w u‖ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          exact hK_norm u hu x hx
        rw [hcongr, integral_mul_const, (hslice_real u hu).2]
        ring
      exact (hw_int.const_mul (Real.Gamma s.re)).congr hint_val
  -- 1. Deduce `MellinConvergent (borelFunction μ w) s`
  have hmellin_conv : MellinConvergent (borelFunction μ w) s := by
    have hnorm_right : Integrable (fun x : ℝ => ∫ u, ‖K (u, x)‖ ∂μ₀) ν₀ :=
      hK_prod_int.integral_norm_prod_right
    have hf_eq : ∀ x : ℝ, 0 < x →
        (x : ℂ) ^ (s - 1) • borelFunction μ w x = ∫ u, K (u, x) ∂μ₀ := by
      intro x _
      dsimp only [borelFunction, K, smul_eq_mul, μ₀]
      rw [← integral_const_mul]
    have hmeas_int : AEStronglyMeasurable
        (fun x : ℝ => ∫ u, K (u, x) ∂μ₀) ν₀ :=
      hK_prod_int.aestronglyMeasurable.prod_swap.integral_prod_right'
    have hint_int : Integrable (fun x : ℝ => ∫ u, K (u, x) ∂μ₀) ν₀ :=
      hnorm_right.mono' hmeas_int
        (Eventually.of_forall fun x => norm_integral_le_integral_norm _)
    refine hint_int.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact (hf_eq x hx).symm
  -- 2. Compute `mellin (borelFunction μ w) s = Γ(s) * borelSymbol μ w (-s)` by Fubini
  refine ⟨hmellin_conv, ?_⟩
  have hmellin_swap : mellin (borelFunction μ w) s =
      ∫ u, ∫ x, K (u, x) ∂ν₀ ∂μ₀ := by
    have h1 : mellin (borelFunction μ w) s = ∫ x, ∫ u, K (u, x) ∂μ₀ ∂ν₀ := by
      dsimp only [mellin, borelFunction, K, smul_eq_mul, μ₀, ν₀]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [← integral_const_mul]
    rw [h1]
    exact (integral_integral_swap hK_prod_int).symm
  rw [hmellin_swap]
  have hinner : ∀ u : ℝ, 0 < u →
      (∫ x, K (u, x) ∂ν₀) = Complex.Gamma s * ((u : ℂ) ^ (-s) * w u) := by
    intro u hu
    have h1 : (∫ x, K (u, x) ∂ν₀) =
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) * (x : ℂ)))) * w u := by
      dsimp only [K, ν₀]
      have hfun : (fun x : ℝ => (x : ℂ) ^ (s - 1) * (Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)) =
          fun x : ℝ => ((x : ℂ) ^ (s - 1) * Complex.exp (-((u : ℂ) * (x : ℂ)))) * w u := by
        funext x
        rw [neg_mul, mul_assoc]
      rw [hfun, integral_mul_const]
    have h2 := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hu
    have hpow_inv : (1 / (u : ℂ)) ^ s = (u : ℂ) ^ (-s) := by
      have hmul : (1 / (u : ℂ)) ^ s * (u : ℂ) ^ s = 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div,
          ← Complex.mul_cpow_ofReal_nonneg (by positivity) hu.le, ← Complex.ofReal_mul,
          one_div_mul_cancel hu.ne', Complex.ofReal_one, Complex.one_cpow]
      rw [Complex.cpow_neg]
      exact eq_inv_of_mul_eq_one_left hmul
    rw [h1, h2, hpow_inv]
    ring
  have hcongr_u : (∫ u, ∫ x, K (u, x) ∂ν₀ ∂μ₀) =
      ∫ u in Ioi (0 : ℝ), Complex.Gamma s * ((u : ℂ) ^ (-s) * w u) ∂μ := by
    dsimp only [μ₀]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => hinner u hu
  rw [hcongr_u, integral_const_mul, ← borelSymbol]

/-! ### Section 6: Concrete Non-Vacuous Witnesses (Charter Rule #1 Transfer Instantiations) -/

/-- **Witness 2 (Scaled Exponential `φ(z) = a^z` for `a > 0`, `f(x) = exp (-a * x)`):**
Derived directly by instantiating `hasSum_borelRamanujan_series`, `isCarlsonClass_cpow`, and
`hasMellin_borelRamanujan_master` at the Dirac point mass `μ = Measure.dirac a` (`w = 1`). -/
theorem ramanujan_witness_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun z : ℂ => (a : ℂ) ^ z) ∧
      IsCarlsonClass (fun z : ℂ => (a : ℂ) ^ z) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ => (((a : ℂ) ^ (k : ℂ)) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
        (Real.exp (-a * x) : ℂ)) ∧
      (∀ s : ℂ, 0 < s.re →
        HasMellin (fun x : ℝ => (Real.exp (-a * x) : ℂ)) s
          (Complex.Gamma s * (a : ℂ) ^ (-s))) := by
  let μ : Measure ℝ := Measure.dirac a
  let w : ℝ → ℂ := fun _ => 1
  have ha_mem : a ∈ Ioi (0 : ℝ) := ha
  have hsym : ∀ z : ℂ, borelSymbol μ w z = (a : ℂ) ^ z := fun z => by
    dsimp only [borelSymbol, μ, w]
    rw [setIntegral_dirac]
    simp [ha_mem]
  have hfn : ∀ x : ℝ, borelFunction μ w x = (Real.exp (-a * x) : ℂ) := fun x => by
    dsimp only [borelFunction, μ, w]
    rw [setIntegral_dirac, Complex.ofReal_exp]
    simp only [ha_mem, ↓reduceIte, mul_one]
    congr 1; push_cast; ring
  obtain ⟨hdiff, hcarl⟩ := isCarlsonClass_cpow ha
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

/-- **Witness 1 (Unit Exponential / Constant Symbol `φ(z) = 1`, `f(x) = exp (-x)`):**
Specializes `ramanujan_witness_exp_neg_mul` to `a = 1`, recovering Euler's Gamma Mellin transform
`M[exp(-x)](s) = Γ(s) * 1` together with its Ramanujan Taylor series and `IsCarlsonClass`. -/
theorem ramanujan_witness_exp_neg :
    IsCarlsonClass (fun _ : ℂ => (1 : ℂ)) ∧
      (∀ x : ℝ, HasSum (fun k : ℕ => ((1 : ℂ) / (k ! : ℂ)) * (-(x : ℂ)) ^ k)
        (Real.exp (-x) : ℂ)) ∧
      (∀ s : ℂ, 0 < s.re →
        HasMellin (fun x : ℝ => (Real.exp (-x) : ℂ)) s (Complex.Gamma s * 1)) := by
  obtain ⟨_, _, hser, hm⟩ := ramanujan_witness_exp_neg_mul zero_lt_one
  refine ⟨isCarlsonClass_const 1, ?_, ?_⟩
  · intro x
    simpa using hser x
  · intro s hs
    simpa using hm s hs

/-- **Witness 3 (Binomial / Rising-Factorial Power Law `(1 + x) ^ (-a)` on `0 < Re s < a`):**
Instantiates `hasSum_borelRamanujan_series` and `hasMellin_borelRamanujan_master` with Lebesgue
measure `μ = volume` and Gamma kernel `w(u) = u ^ (a - 1) * exp(-u) / Γ(a)` (`a > 0`), yielding:
1. Alternating binomial/rising-factorial Taylor series on `|x| < 1` with Ramanujan symbol
   `φ(z) = Γ(a + z) / Γ(a)`, and
2. Exact Euler Beta–Gamma Mellin transform
   `M[(1 + x) ^ (-a)](s) = Γ(s) * (Γ(a - s) / Γ(a))` across the convergence strip
   `0 < s.re ∧ s.re < a`. -/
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
  let w : ℝ → ℂ := fun u =>
    (((u ^ (a - 1) * Real.exp (-u) / Real.Gamma a : ℝ) : ℂ))
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)) := by
    refine (continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable measurableSet_Ioi
    refine ((ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (ne_of_gt hu)).mul
      continuous_neg.rexp.continuousOn).div_const _
  have hw_norm : ∀ u : ℝ, 0 < u →
      ‖w u‖ = u ^ (a - 1) * Real.exp (-u) / Real.Gamma a := by
    intro u hu
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le) hga_pos.le
  -- Evaluate `borelSymbol volume w z = Γ(a + z) / Γ(a)` for `0 < a + z.re`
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
        rw [← Complex.cpow_add _ _ hu_ne]
        congr 1; push_cast; ring
      calc
        (u : ℂ) ^ z * ((u : ℂ) ^ ((a - 1 : ℝ) : ℂ) * (Real.exp (-u) : ℂ) / (Real.Gamma a : ℂ))
          = ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ z * (u : ℂ) ^ ((a - 1 : ℝ) : ℂ))) /
              (Real.Gamma a : ℂ) := by ring
        _ = ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (((a : ℂ) + z) - 1)) /
              (Real.Gamma a : ℂ) := by rw [hpow_comb]
    rw [borelSymbol, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_div,
      ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral hre_az]
  -- Evaluate `borelFunction volume w x = (1 + x) ^ (-a)` for `-1 < x`
  have hfn_eval : ∀ x : ℝ, -1 < x →
      borelFunction volume w x = (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ) := by
    intro x hx
    have h1x_pos : 0 < 1 + x := by linarith
    have hcongr : EqOn (fun u : ℝ => Complex.exp (-(u : ℂ) * (x : ℂ)) * w u)
        (fun u : ℝ => (((u ^ (a - 1) * Real.exp (-((1 + x) * u)) : ℝ) : ℂ)) /
          (Real.Gamma a : ℂ)) (Ioi 0) := by
      intro u _
      dsimp only [w]
      have hexp_mul : Complex.exp (-(u : ℂ) * (x : ℂ)) * (Real.exp (-u) : ℂ) =
          (Real.exp (-((1 + x) * u)) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [Complex.ofReal_div, Complex.ofReal_mul]
      calc
        Complex.exp (-(u : ℂ) * (x : ℂ)) *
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
    have hdiv_r : ((1 / (1 + x)) ^ a * Real.Gamma a : ℝ) / Real.Gamma a =
        (1 + x) ^ (-a) := by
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
        calc
          ((1 - |x|) ^ (a - 1))⁻¹ *
              (Real.exp (u * |x|) * Real.exp (-u) * ((1 - |x|) ^ (a - 1) * u ^ (a - 1)))
            = (((1 - |x|) ^ (a - 1))⁻¹ * (1 - |x|) ^ (a - 1)) *
                (Real.exp (u * |x|) * (u ^ (a - 1) * Real.exp (-u))) := by ring
          _ = Real.exp (u * |x|) * (u ^ (a - 1) * Real.exp (-u)) := by
              rw [inv_mul_cancel₀ hpow_ne, one_mul]
      rw [hcancel, mul_div_assoc]
    have hser := hasSum_borelRamanujan_series volume w hw_meas hdom
    rw [hfn_eval x hx_gt] at hser
    refine hser.congr_fun fun k => ?_
    have hk_pos : 0 < a + (k : ℂ).re := by
      rw [Complex.natCast_re]; positivity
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
          u ^ (-s.re + (a - 1)) * Real.exp (-u) := by
        rw [mul_comm]
        congr 2; ring
      rw [hexp_alg]
    have hm := hasMellin_borelRamanujan_master volume w hs_lo hw_meas hint
    have hneg_pos : 0 < a + (-s).re := by
      simp only [neg_re]; linarith
    rw [hsym_eval (-s) hneg_pos, ← sub_eq_add_neg] at hm
    refine ⟨?_, ?_⟩
    · refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi).mp hm.1
      change (x : ℂ) ^ (s - 1) • borelFunction volume w x =
        (x : ℂ) ^ (s - 1) • (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ)
      rw [hfn_eval x (by linarith [mem_Ioi.mp hx])]
    · rw [← hm.2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change (x : ℂ) ^ (s - 1) • (((1 + x : ℝ) ^ (-a) : ℝ) : ℂ) =
        (x : ℂ) ^ (s - 1) • borelFunction volume w x
      rw [hfn_eval x (by linarith [mem_Ioi.mp hx])]

/-- **Witness 3b (Non-Vacuity of `IsHardyRamanujanSymbol` via the Beta-Ratio Symbol):**
For `0 < δ < a < 1`, the unnormalized binomial symbol
`ψ(z) = Γ(a + z) / (Γ(a) * Γ(z + 1))` directly inhabits Hardy's Mellin–Barnes class
`IsHardyRamanujanSymbol δ 0 0 ψ` (bounded across `{z : ℂ | -δ ≤ z.re}` with `P = 0` and
`A = 0 < π` via Euler's Beta integral representation). -/
theorem isHardyRamanujanSymbol_beta_ratio {δ a : ℝ} (hδ : 0 < δ) (hδa : δ < a) (ha1 : a < 1) :
    IsHardyRamanujanSymbol δ 0 0
      (fun z : ℂ => Complex.Gamma ((a : ℂ) + z) /
        (Complex.Gamma (a : ℂ) * Complex.Gamma (z + 1))) := by
  let ψ : ℂ → ℂ := fun z =>
    Complex.Gamma ((a : ℂ) + z) / (Complex.Gamma (a : ℂ) * Complex.Gamma (z + 1))
  have ha_pos : 0 < a := hδ.trans hδa
  have h1ma_pos : 0 < 1 - a := by linarith
  have hga_ne : Complex.Gamma (a : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [ha_pos])
  have hg1ma_ne : Complex.Gamma ((1 - a : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [h1ma_pos])
  have hψ_diff_ext : DifferentiableOn ℂ ψ {z : ℂ | -a < z.re} := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have haz_re : 0 < ((a : ℂ) + z).re := by
      simp only [mem_ofPred_eq] at hz; simp; linarith
    have haz_nom : ∀ m : ℕ, (a : ℂ) + z ≠ -(m : ℂ) := by
      intro m h0
      have : ((a : ℂ) + z).re ≤ 0 := by rw [h0]; simp
      linarith
    have hnum_at : DifferentiableAt ℂ (fun w => Complex.Gamma ((a : ℂ) + w)) z :=
      (Complex.differentiableAt_Gamma _ haz_nom).comp z (differentiableAt_id.const_add (a : ℂ))
    have hinv_at : DifferentiableAt ℂ (fun w => (Complex.Gamma (w + 1))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) z
    have hprod_at : DifferentiableAt ℂ
        (fun w => Complex.Gamma ((a : ℂ) + w) * ((Complex.Gamma (a : ℂ))⁻¹ *
          (Complex.Gamma (w + 1))⁻¹)) z :=
      hnum_at.mul ((differentiableAt_const _).mul hinv_at)
    refine hprod_at.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    dsimp only [ψ]
    rw [div_eq_mul_inv, mul_inv]
  refine
    { δ_pos := hδ
      δ_le_one := by linarith
      A_nonneg := le_rfl
      A_lt_pi := Real.pi_pos
      diffCont := ⟨hψ_diff_ext.mono fun z hz => by
          simp only [mem_ofPred_eq] at hz ⊢; linarith,
        hψ_diff_ext.continuousOn.mono <| by
          rw [closure_setOfPred_lt_re]
          intro z hz; simp only [mem_ofPred_eq] at hz ⊢; linarith⟩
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
    rw [hbeta]
    dsimp only [ψ]
    field_simp [hga_ne, hg1ma_ne]
  have hbeta_norm : ‖Complex.betaIntegral ((a : ℂ) + z) ((1 - a : ℝ) : ℂ)‖ ≤ B_real := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    have hbc := Complex.betaIntegral_convergent
      (u := ((a - δ : ℝ) : ℂ)) (v := ((1 - a : ℝ) : ℂ))
      (by simp; linarith) (by simp [h1ma_pos])
    have hbc_ioc : IntegrableOn
        (fun x : ℝ => (x : ℂ) ^ (((a - δ : ℝ) : ℂ) - 1) *
          ((1 : ℂ) - (x : ℂ)) ^ (((1 - a : ℝ) : ℂ) - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbc
    have hbc_ioo : IntegrableOn
        (fun x : ℝ => (x : ℂ) ^ (((a - δ : ℝ) : ℂ) - 1) *
          ((1 : ℂ) - (x : ℂ)) ^ (((1 - a : ℝ) : ℂ) - 1)) (Ioo 0 1) :=
      hbc_ioc.mono_set Ioo_subset_Ioc_self
    have hreal_ioo : IntegrableOn
        (fun x : ℝ => x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1)) (Ioo 0 1) := by
      refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioo).mp hbc_ioo.norm
      change ‖(x : ℂ) ^ (((a - δ : ℝ) : ℂ) - 1) *
          ((1 : ℂ) - (x : ℂ)) ^ (((1 - a : ℝ) : ℂ) - 1)‖ =
        x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      have h1mx : ((1 : ℂ) - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [h1mx, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
      simp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hB_eq : B_real = ∫ x in Ioo (0 : ℝ) 1,
        x ^ (a - δ - 1) * (1 - x) ^ ((1 - a) - 1) := by
      dsimp only [B_real]
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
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
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
  change ‖ψ z‖ ≤ C₀
  rw [hψ_beta, norm_div]
  have hden_pos : 0 < ‖Complex.Gamma (a : ℂ) * Complex.Gamma ((1 - a : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hga_ne hg1ma_ne)
  exact (div_le_div_of_nonneg_right hbeta_norm hden_pos.le).trans (le_max_right _ _)

end RamanujanMaster


