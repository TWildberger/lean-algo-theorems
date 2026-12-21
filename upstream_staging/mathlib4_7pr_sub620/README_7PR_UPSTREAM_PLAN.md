# Sub-`620`-LOC 7-PR `mathlib4` Upstream Decomposition (`mathlib4_7pr_sub620`)

## 1. Architectural Rationale

Monolithic `1,427`-LOC (`MasterTheorem.lean`) and `2,671`-LOC (`RamanujanMasterTheorem.lean`) files face long review latency in `leanprover-community/mathlib4`. This directory decomposes both formalizations into **7 focused, dependency-ordered PRs** where:
- Every `Mathlib/` library module is **`<= 620` LOC** and **`<= 100` codepoints per line** (`0` `sorry`, `0` `native_decide`, `0` compiler warnings, `autoImplicit = false`, Lean `v4.36.0` `module` + `public import` headers).
- Bespoke project namespaces (`namespace RamanujanMaster`) are replaced by canonical `mathlib4` namespaces (`namespace Asymptotics`, `namespace AkraBazziRecurrence`, `namespace Complex`, `namespace PhragmenLindelof`, and root Mellin transform scope `hasMellin_*` / `mellin_*`).
- Concrete Gamma, exponential, and Beta-ratio instantiation checks (`exp (-x)`, `exp (-a * x)`, `(1 + x)^(-a)`) are separated into `MathlibTest/RamanujanMasterTest.lean` so `Mathlib/Analysis/` `.olean` import weight stays minimal.

---

## 2. Dependency DAGs

### Track A — Master Theorem 3-PR DAG (Zero `MeasureTheory` Imports)

```mermaid
flowchart LR
  M1["PR M1: pr_m1_log_power_sum<br/>Mathlib.Analysis.Asymptotics.LogPowerSum<br/>(0 AkraBazzi / 0 MeasureTheory imports)"] --> M3["PR M3: pr_m3_master_theorem<br/>Mathlib.Computability.AkraBazzi.MasterTheorem<br/>(Cases 1, 1b, 2, 2b k=-1, 3)"]
  M2["PR M2: pr_m2_akra_bazzi_perturbations<br/>Mathlib.Computability.AkraBazzi.AkraBazziPerturbations<br/>(p_lt_iff, p_const, p_unique, floor/div o(n/log^2 n))"] --> M3
```

1. **`PR_M1` (`pr_m1_log_power_sum/Mathlib/Analysis/Asymptotics/LogPowerSum.lean`):**
   - `Asymptotics.summable_log_rpow_div_of_lt_neg_one` ($k < -1$)
   - `Asymptotics.isTheta_sum_log_rpow_div` ($k > -1$)
   - `Asymptotics.isTheta_sum_inv_mul_log` ($\Theta(\log \log n)$ at critical $k = -1$)
   - `Asymptotics.isBigO_sum_rpow_mul_log_rpow` ($\delta > 0$, arbitrary $k \in \mathbb{R}$)
2. **`PR_M2` (`pr_m2_akra_bazzi_perturbations/Mathlib/Computability/AkraBazzi/AkraBazziPerturbations.lean`):**
   - `AkraBazziRecurrence.{p_lt_iff, lt_p_iff, p_eq_iff, p_const, p_unique}`
   - `AkraBazziRecurrence.{isLittleO_of_isBigO_one, dist_nat_div_isLittleO, dist_nat_add_div_isLittleO, dist_nat_floor_mul_isLittleO}`
3. **`PR_M3` (`pr_m3_master_theorem/Mathlib/Computability/AkraBazzi/MasterTheorem.lean`, depends on `PR_M1` + `PR_M2`):**
   - Discharges `AkraBazzi.lean` `TODO #2` across `master_case1_of_summable`, `master_case1_rpow`, `master_case1_log_gap` ($k < -1$), `master_case2_polylog` ($k > -1$), `master_case2_balanced` ($k = 0$), `master_case2_critical_inv_log` ($k = -1$), `drivingFn_isBigO_T`, `master_case3_rpow_log`, and `master_case3_rpow`.

### Track B — Carlson & Ramanujan Master Theorem 4-PR DAG

```mermaid
flowchart LR
  R1["PR R1: pr_r1_sine_and_phragmen_lindelof<br/>Mathlib.Analysis.Complex.SineAndPhragmenLindelof"] --> R2["PR R2: pr_r2_carlson_uniqueness<br/>Mathlib.Analysis.Complex.Carlson"]
  R1 --> R3["PR R3: pr_r3_hardy_strip_master<br/>Mathlib.Analysis.MellinTransform.RamanujanMaster"]
  R2 --> R4["PR R4: pr_r4_borel_ramanujan_master<br/>Mathlib.Analysis.MellinTransform.BorelRamanujan<br/>+ MathlibTest.RamanujanMasterTest"]
  R3 --> R4
```

1. **`PR_R1` (`pr_r1_sine_and_phragmen_lindelof/Mathlib/Analysis/Complex/SineAndPhragmenLindelof.lean`):**
   - `Complex.{norm_sin_sq_eq_sin_sq_add_sinh_sq, abs_sinh_im_le_norm_sin, abs_sin_re_le_norm_sin, norm_sin_le_exp_abs_im, norm_sin_pi_half_add_mul_I, sinLowerConst_le_norm_sin_pi}`
   - `PhragmenLindelof.{anisotropic_right_half_plane, superpolynomialDecay_of_sin_quotient}` and `Complex.IsCarlsonGrowth`
2. **`PR_R2` (`pr_r2_carlson_uniqueness/Mathlib/Analysis/Complex/Carlson.lean`, depends on `PR_R1`):**
   - `Complex.{carlson_boundary_falsifier_sin_pi, ramanujan_symbol_nonunique_at_type_pi}` (`type = π` sharpness)
   - `Complex.{carlsonQuotient, differentiableOn_carlsonQuotient, carlson_eq_zero_on_right_half_plane_of_pos_nat, carlson_eq_zero_on_right_half_plane, carlson_eqOn_right_half_plane, carlson_entire_eq_of_nat_eq, ramanujan_symbol_unique_on_half_plane, ramanujan_symbol_unique_entire}`
3. **`PR_R3` (`pr_r3_hardy_strip_master/Mathlib/Analysis/MellinTransform/RamanujanMaster.lean`, depends on `PR_R1`):**
   - `mellin_mellinInv_eq`, `IsHardyRamanujanSymbol`, `hardyMellinBarnes_contour_shift`, and `hasMellin_hardyRamanujan_strip`
4. **`PR_R4` (`pr_r4_borel_ramanujan_master/`, depends on `PR_R2` + `PR_R3`):**
   - Library module: `Mathlib/Analysis/MellinTransform/BorelRamanujan.lean` (`borelSymbol`, `borelFunction`, `hasSum_borelRamanujan_series`, `Complex.isCarlsonGrowth_const`, `Complex.isCarlsonGrowth_cpow`, `isCarlsonGrowth_borelSymbol_of_compactSupport`, `hasMellin_borelRamanujan_master`)
   - Test module: `MathlibTest/RamanujanMasterTest.lean` (`ramanujan_witness_exp_neg_mul`, `ramanujan_witness_exp_neg`, `ramanujan_witness_one_add_rpow_neg`, `isHardyRamanujanSymbol_beta_ratio`)

---

## 3. Reproducible End-to-End DAG Verification

From the project root (`lean-algorithms-master-theorems`):

```bash
python3 upstream_staging/mathlib4_7pr_sub620/verify_7pr_dag.py
```

This compiles all 8 `.lean` modules in topological DAG order under `lean -DautoImplicit=false -E warning`, checks `<= 620` LOC on every `Mathlib/` module and `<= 100` codepoints on every line, and writes `results/mathlib4_7pr_sub620_audit.json`.
