# PR_M1 Upstream `leanprover-community/mathlib4` Submission Dossier

## 1. Exact `mathlib4` PR Title

- **Opening GitHub PR Title:**
  `feat(Analysis/Asymptotics): discrete log-power sum asymptotics`
- **Bors Merge Commit Title Convention:**
  `[Merged by Bors] - feat(Analysis/Asymptotics): discrete log-power sum asymptotics`
- **Suggested Branch Name:** `feat/asymptotics-log-power-sum`
- **Target File in `mathlib4`:** `Mathlib/Analysis/Asymptotics/LogPowerSum.lean` (+ `public import Mathlib.Analysis.Asymptotics.LogPowerSum` in `Mathlib.lean`)

---

## 2. Ready-to-Paste GitHub PR Body (`--body-file` Payload)

```markdown
Establishes `MeasureTheory`-free discrete logarithmic-power sum asymptotics in
`Mathlib.Analysis.Asymptotics.LogPowerSum` using elementary 1D Mean-Value Theorem
telescoping on `(log x)^(k + 1) / (k + 1)`, `log (log x)`, and `x^δ (log x)^k`:

- `Asymptotics.summable_log_rpow_div_of_lt_neg_one`: for `k < -1`,
  `Summable (fun u : ℕ => (Real.log u) ^ k / u)`.
- `Asymptotics.isTheta_sum_log_rpow_div`: for `-1 < k`,
  `(fun n : ℕ => ∑ u ∈ Finset.range n, (Real.log u) ^ k / u) =Θ[atTop]
   (fun n : ℕ => (Real.log n) ^ (k + 1))`.
- `Asymptotics.isTheta_sum_inv_mul_log`: at the critical harmonic exponent `k = -1`,
  `(fun n : ℕ => ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log u)) =Θ[atTop]
   (fun n : ℕ => Real.log (Real.log n))`.
- `Asymptotics.isBigO_sum_rpow_mul_log_rpow`: for `0 < δ` and arbitrary `k : ℝ`,
  `(fun n : ℕ => ∑ u ∈ Finset.range n, (u : ℝ) ^ (δ - 1) * (Real.log u) ^ k) =O[atTop]
   (fun n : ℕ => (n : ℝ) ^ δ * (Real.log n) ^ k)`.

### Motivation & Follow-up DAG
This is PR 1/3 toward closing the Master Theorem `TODO` in
`Mathlib/Computability/AkraBazzi/AkraBazzi.lean` without pulling `MeasureTheory` /
interval integration into `Mathlib/Computability/`:
- [x] **PR M1 (this PR):** `Mathlib.Analysis.Asymptotics.LogPowerSum` (standalone; zero
  `MeasureTheory` and zero `AkraBazzi` imports)
- [ ] **PR M2:** `Mathlib.Computability.AkraBazzi.AkraBazziPerturbations` (`p` closed
  forms/comparisons and floor/division `o(n / (log n)^2)` lemmas)
- [ ] **PR M3:** `Mathlib.Computability.AkraBazzi.MasterTheorem` (Cases 1, 1b `k < -1`,
  2 `k > -1`, 2b `k = -1`, and 3)
```

---

## 3. `#PR reviews` Zulip Summary Snippet

```markdown
#PRXXXX `feat(Analysis/Asymptotics): discrete log-power sum asymptotics` (`583` LOC, standalone root 1/3 for the Akra–Bazzi Master Theorem `TODO`).

Proves `MeasureTheory`-free discrete sum asymptotics via 1D Mean-Value telescoping (`summable_log_rpow_div_of_lt_neg_one` for `k < -1`, `isTheta_sum_log_rpow_div` for `k > -1`, critical harmonic `isTheta_sum_inv_mul_log` giving `Θ(log (log n))` at `k = -1`, and `isBigO_sum_rpow_mul_log_rpow` for `δ > 0, k : ℝ`) so downstream `Computability.AkraBazzi.MasterTheorem` stays completely free of Bochner/interval integration imports.
```

---

## 4. Declaration & Theorem Checklist (`namespace Asymptotics`)

- [x] `Asymptotics.sum_Ico_sub_succ` — Exact discrete telescoping `∑ u ∈ Finset.Ico m n, (F (u + 1) - F u) = F n - F m` for `m ≤ n`.
- [x] `Asymptotics.mvt_log_rpow_step` — Two-sided 1D Mean-Value step bounds on `(log (u + 1))^(k + 1) / (k + 1) - (log u)^(k + 1) / (k + 1)` with explicit `min 1 (2^k) / 2` and `max 1 (2^k)` constants (`u ≥ 2`, `k ≠ -1`).
- [x] `Asymptotics.summable_log_rpow_div_of_lt_neg_one` — Convergence of `∑ u : ℕ, (Real.log u)^k / u` for `k < -1`.
- [x] `Asymptotics.isTheta_sum_log_rpow_div` — Tight `=Θ[atTop]` bound `(Real.log n)^(k + 1)` for `∑ u ∈ Finset.range n, (Real.log u)^k / u` when `-1 < k`.
- [x] `Asymptotics.isTheta_sum_inv_mul_log` — Critical `k = -1` iterated-logarithm asymptotic `∑ u ∈ Finset.range n, 1 / (u * Real.log u) =Θ[atTop] Real.log (Real.log n)`.
- [x] `Asymptotics.isBigO_sum_rpow_mul_log_rpow` — Supercritical polynomial-logarithmic sum bound `∑ u ∈ Finset.range n, u^(δ - 1) * (Real.log u)^k =O[atTop] n^δ * (Real.log n)^k` for `0 < δ` and all `k : ℝ`.

---

## 5. Zero-`MeasureTheory` / Zero-`AkraBazzi` Import Proof & Verification Receipt

### Complete Import Block (`LogPowerSum.lean`, lines 6–13)
```lean
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
```
- `MeasureTheory` imports: **`0`** (`measure_theory_free = true`, `unexpected_measure_theory_import = false`)
- `AkraBazzi` imports: **`0`** (`unexpected_akrabazzi_import = false`)

### Compiler & Style Audit Receipt (`results/mathlib4_7pr_sub620_audit.json`)
| Metric | Verified Value | `mathlib4` Gate |
| :--- | :--- | :--- |
| Staged Source Path | `upstream_staging/mathlib4_7pr_sub620/pr_m1_log_power_sum/Mathlib/Analysis/Asymptotics/LogPowerSum.lean` | Drop-in `Mathlib/` layout |
| Total Lines (`LOC`) | **`583` LOC** | `<= 620` LOC (**PASS**) |
| Max Line Length | **`99` Unicode codepoints** (`0` lines `> 100`, `0` trailing whitespace) | `<= 100` cols (**PASS**) |
| Toolchain & Flags | `Lean v4.36.0` (`-DautoImplicit=false -E warning`) | `EXIT 0` in `2.91 s` |
| Forbidden Tokens | **`0`** (`sorry`, `admit`, `sorryAx`, `native_decide`, `ofReduceBool`) | **PASS** |
| `.olean` Artifact Size | `22,392` bytes | Lightweight (**PASS**) |
| Source SHA-256 | `16a04f40f749babadf6b9c635a8addc07e8981feba05ab8c5ffa3d5f7141816d` | Verified |
