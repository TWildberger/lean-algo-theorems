# PR_R1 Upstream `leanprover-community/mathlib4` Submission Dossier

## 1. Exact `mathlib4` PR Title

- **Opening GitHub PR Title:**
  `feat(Analysis/Complex): complex sine lower bounds and anisotropic right-half-plane Phragmén–Lindelöf`
- **Bors Merge Commit Title Convention:**
  `[Merged by Bors] - feat(Analysis/Complex): complex sine lower bounds and anisotropic right-half-plane Phragmén–Lindelöf`
- **Suggested Branch Name:** `feat/complex-sine-phragmen-lindelof`
- **Target File in `mathlib4`:** `Mathlib/Analysis/Complex/SineAndPhragmenLindelof.lean` (+ `public import Mathlib.Analysis.Complex.SineAndPhragmenLindelof` in `Mathlib.lean`)

---

## 2. Ready-to-Paste GitHub PR Body (`--body-file` Payload)

```markdown
Adds global Pythagorean modulus identities and uniform lattice-complement lower bounds for
`Complex.sin` alongside anisotropic right-half-plane and sector-to-strip Phragmén–Lindelöf
upgrades in `Mathlib.Analysis.Complex.SineAndPhragmenLindelof`:

- **Complex sine modulus bounds (`namespace Complex`):**
  - `norm_sin_sq_eq_sin_sq_add_sinh_sq`: `‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2`
  - `abs_sinh_im_le_norm_sin`, `abs_sin_re_le_norm_sin`, `norm_sin_le_exp_abs_im`, and
    `norm_sin_pi_half_add_mul_I` (`‖sin (π (1 / 2 + y * I))‖ = cosh (π * y)`)
  - `sinLowerConst_le_norm_sin_pi`: uniform positive lower bound
    `min (sinh (π / 4)) (1 / 2) ≤ ‖sin (π * w)‖` whenever `|Im w| ≥ 1 / 4` or
    `1 / 4 ≤ |Re w - k| ≤ 1 / 2` for some `k : ℤ`.
- **Carlson growth class & anisotropic Phragmén–Lindelöf (`namespace Complex` / `PhragmenLindelof`):**
  - `Complex.IsCarlsonGrowth` (alias `IsCarlsonClass`), `IsCarlsonGrowth.sub`, and
    `IsCarlsonGrowth.anisotropic_bound`
  - `PhragmenLindelof.anisotropic_right_half_plane`: upgrades isotropic `O(exp (B₀ ‖z‖))`
    on `0 ≤ Re z` plus `O(exp (A₀ |y|))` (`A₀ < π`) on `i ℝ` to
    `‖f z‖ ≤ M * exp (B * z.re + A * |z.im|)` via `quadrant_I` and `quadrant_IV`
  - `PhragmenLindelof.superpolynomialDecay_of_sin_quotient`: sector-to-strip
    `SuperpolynomialDecay atTop Real.exp (fun x : ℝ => ‖g x‖)` for shifted
    `f (w + 1 / 2) / sin (π * (w + 1 / 2))` quotients when `A < π`.

### Motivation & Follow-up DAG
This is PR 1/4 for Carlson's half-plane uniqueness theorem and Hardy's rigorous forms of
Ramanujan's Master Theorem:
- [x] **PR R1 (this PR):** `Mathlib.Analysis.Complex.SineAndPhragmenLindelof` (standalone;
  3 lightweight complex/trigonometric imports)
- [ ] **PR R2:** `Mathlib.Analysis.Complex.Carlson` (Carlson's uniqueness theorem and
  type-`π` boundary sharpness falsifier `sin (π * z)`)
- [ ] **PR R3:** `Mathlib.Analysis.MellinTransform.RamanujanMaster` (Hardy's Mellin–Barnes
  strip Ramanujan Master Theorem)
- [ ] **PR R4:** `Mathlib.Analysis.MellinTransform.BorelRamanujan` +
  `MathlibTest.RamanujanMasterTest` (Borel–Laplace series Ramanujan Master Theorem)
```

---

## 3. `#PR reviews` Zulip Summary Snippet

```markdown
#PRYYYY `feat(Analysis/Complex): complex sine lower bounds and anisotropic right-half-plane Phragmén–Lindelöf` (`569` LOC, standalone root 1/4 for Carlson's uniqueness theorem & Ramanujan's Master Theorem).

Establishes `‖Complex.sin z‖ ^ 2 = sin²(Re z) + sinh²(Im z)`, uniform lattice-avoiding lower bounds `sinLowerConst_le_norm_sin_pi`, `PhragmenLindelof.anisotropic_right_half_plane` (upgrading `O(exp (B ‖z‖))` on `Re z ≥ 0` + `O(exp (A |y|))` on `i ℝ` into `M exp (B Re z + A |Im z|)` via `quadrant_I`/`quadrant_IV`), and `superpolynomialDecay_of_sin_quotient` for `A < π` sine quotients. Imports only `PhragmenLindelof` and complex trig derivatives.
```

---

## 4. Declaration & Theorem Checklist

### `namespace Complex`
- [x] `Complex.norm_sin_sq_eq_sin_sq_add_sinh_sq`
- [x] `Complex.abs_sinh_im_le_norm_sin`
- [x] `Complex.abs_sin_re_le_norm_sin`
- [x] `Complex.norm_sin_le_exp_abs_im`
- [x] `Complex.norm_sin_pi_half_add_mul_I`
- [x] `Complex.sinh_nonneg_of_nonneg`, `Complex.sinh_pos_of_pos`, `Complex.abs_sinh_eq`, `Complex.sinh_mono_nonneg`
- [x] `Complex.sin_pi_mul_eq_zero_pos_re`
- [x] `Complex.sinLowerConst`, `Complex.sinLowerConst_pos`, `Complex.sinLowerConst_le_norm_sin_pi`
- [x] `Complex.IsCarlsonGrowth` (with alias `Complex.IsCarlsonClass`), `Complex.IsCarlsonGrowth.sub`, `Complex.IsCarlsonGrowth.anisotropic_bound`

### `namespace PhragmenLindelof`
- [x] `PhragmenLindelof.anisotropic_right_half_plane`
- [x] `PhragmenLindelof.superpolynomialDecay_of_sin_quotient`

---

## 5. Minimal Import Footprint & Verification Receipt

### Complete Import Block (`SineAndPhragmenLindelof.lean`, lines 6–10)
```lean
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
```
- `MeasureTheory` imports: **`0`** (`measure_theory_free = true`)

### Compiler & Style Audit Receipt (`results/mathlib4_7pr_sub620_audit.json`)
| Metric | Verified Value | `mathlib4` Gate |
| :--- | :--- | :--- |
| Staged Source Path | `upstream_staging/mathlib4_7pr_sub620/pr_r1_sine_and_phragmen_lindelof/Mathlib/Analysis/Complex/SineAndPhragmenLindelof.lean` | Drop-in `Mathlib/` layout |
| Total Lines (`LOC`) | **`569` LOC** | `<= 620` LOC (**PASS**) |
| Max Line Length | **`100` Unicode codepoints** (`0` lines `> 100`, `0` trailing whitespace) | `<= 100` cols (**PASS**) |
| Toolchain & Flags | `Lean v4.36.0` (`-DautoImplicit=false -E warning`) | `EXIT 0` in `3.51 s` |
| Forbidden Tokens | **`0`** (`sorry`, `admit`, `sorryAx`, `native_decide`, `ofReduceBool`) | **PASS** |
| `.olean` Artifact Size | `53,128` bytes | Lightweight (**PASS**) |
| Source SHA-256 | `e27cccf3f2c4458ca72a12886e4d4d35c0b2c0177fb41cc83d5bf2cc6ce6addf` | Verified |
