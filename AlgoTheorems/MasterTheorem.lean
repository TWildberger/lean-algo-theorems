/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import AlgoTheorems.Mathlib.Computability.AkraBazzi.MasterTheorem
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.Integral
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.Leighton

/-!
# Umbrella Re-Export for the Master Theorem, Integral Akra–Bazzi, and Leighton Akra–Bazzi

Re-exports the upstream-ready `Mathlib/Computability/AkraBazzi/{MasterTheorem,Integral,Leighton}`
modules under `AlgoTheorems.MasterTheorem` so downstream callers in `AlgoTheorems` can import a
single module.
-/

@[expose] public section

namespace AlgoTheorems.MasterTheorem

export AkraBazziRecurrence (
  const_isLittleO_of_tendsto_atTop
  p_lt_iff
  lt_p_iff
  p_eq_iff
  p_const
  p_unique
  isLittleO_of_isBigO_one
  dist_nat_div_isLittleO
  dist_nat_add_div_isLittleO
  dist_nat_floor_mul_isLittleO
  summable_log_rpow_div_of_lt_neg_one
  isTheta_sum_log_rpow_div
  isTheta_sum_inv_mul_log
  isBigO_sum_rpow_mul_log_rpow
  master_case1_of_summable
  master_case1_rpow
  master_case1_log_gap
  master_case2_polylog
  master_case2_balanced
  master_case2_critical_inv_log
  drivingFn_isBigO_T
  master_case3_rpow_log
  master_case3_rpow
  isTheta_integral_asympBound
  isTheta_integral_asympBound_of_continuousOn
)

end AlgoTheorems.MasterTheorem
