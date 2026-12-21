/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import AlgoTheorems.Mathlib.Computability.AkraBazzi.Integral
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.MasterTheorem
public import AlgoTheorems.Mathlib.Computability.AkraBazzi.Leighton
public import AlgoTheorems.MasterTheorem
public import AlgoTheorems.CanonicalRecurrences
public import AlgoTheorems.SortingAndComparisonBounds
public import AlgoTheorems.AmortizedAndGraphAlgorithms
public import AlgoTheorems.Cslib.TimeM
public import AlgoTheorems.RamanujanMasterTheorem
import all AlgoTheorems.Mathlib.Computability.AkraBazzi.Integral
import all AlgoTheorems.Mathlib.Computability.AkraBazzi.MasterTheorem
import all AlgoTheorems.Mathlib.Computability.AkraBazzi.Leighton
import all AlgoTheorems.CanonicalRecurrences
import all AlgoTheorems.SortingAndComparisonBounds
import all AlgoTheorems.AmortizedAndGraphAlgorithms
import all AlgoTheorems.Cslib.TimeM
import all AlgoTheorems.RamanujanMasterTheorem
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
# Compile-Time Axiom Purity Audit (`AlgoTheorems.Audit`)

Verifies at compile time via `import all` + `ConstantInfo.thmInfo` + `Lean.collectAxioms` that all
`130` headline theorems across:
* `AlgoTheorems.Mathlib.Computability.AkraBazzi.Integral` (`2` theorems),
* `AlgoTheorems.Mathlib.Computability.AkraBazzi.MasterTheorem` (`22` theorems),
* `AlgoTheorems.Mathlib.Computability.AkraBazzi.Leighton` (`16` theorems),
* `AlgoTheorems.CanonicalRecurrences` (`12` theorems),
* `AlgoTheorems.SortingAndComparisonBounds` (`22` theorems),
* `AlgoTheorems.AmortizedAndGraphAlgorithms` (`19` theorems),
* `AlgoTheorems.Cslib.TimeM` (`8` theorems), and
* `AlgoTheorems.RamanujanMasterTheorem` (`29` theorems)

are genuine kernel theorem declarations depending exclusively on Lean's three standard axioms
`{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom
axioms).
-/

@[expose] public section

namespace AlgoTheorems.Audit

open Lean Elab Command

/-- Canonical roster of all 130 headline theorems verified across the `AlgoTheorems` library. -/
meta def headlineTheorems : List Name :=
  [ -- 1. Mathlib/Computability/AkraBazzi/MasterTheorem.lean (22 theorems)
    ``AkraBazziRecurrence.p_lt_iff,
    ``AkraBazziRecurrence.lt_p_iff,
    ``AkraBazziRecurrence.p_eq_iff,
    ``AkraBazziRecurrence.p_const,
    ``AkraBazziRecurrence.p_unique,
    ``AkraBazziRecurrence.isLittleO_of_isBigO_one,
    ``AkraBazziRecurrence.dist_nat_div_isLittleO,
    ``AkraBazziRecurrence.dist_nat_add_div_isLittleO,
    ``AkraBazziRecurrence.dist_nat_floor_mul_isLittleO,
    ``AkraBazziRecurrence.summable_log_rpow_div_of_lt_neg_one,
    ``AkraBazziRecurrence.isTheta_sum_log_rpow_div,
    ``AkraBazziRecurrence.isTheta_sum_inv_mul_log,
    ``AkraBazziRecurrence.isBigO_sum_rpow_mul_log_rpow,
    ``AkraBazziRecurrence.master_case1_of_summable,
    ``AkraBazziRecurrence.master_case1_rpow,
    ``AkraBazziRecurrence.master_case1_log_gap,
    ``AkraBazziRecurrence.master_case2_polylog,
    ``AkraBazziRecurrence.master_case2_balanced,
    ``AkraBazziRecurrence.master_case2_critical_inv_log,
    ``AkraBazziRecurrence.drivingFn_isBigO_T,
    ``AkraBazziRecurrence.master_case3_rpow_log,
    ``AkraBazziRecurrence.master_case3_rpow,
    -- 2. Mathlib/Computability/AkraBazzi/Integral.lean (2 theorems)
    ``AkraBazziRecurrence.isTheta_integral_asympBound,
    ``AkraBazziRecurrence.isTheta_integral_asympBound_of_continuousOn,
    -- 3. Mathlib/Computability/AkraBazzi/Leighton.lean (16 theorems)
    ``not_isLittleO_div_log_rpow_three_halves,
    ``LeightonAkraBazziRecurrence.isBigO_asympBound,
    ``LeightonAkraBazziRecurrence.isBigO_symm_asympBound,
    ``LeightonAkraBazziRecurrence.isTheta_asympBound,
    ``LeightonAkraBazziRecurrence.isTheta_canonicalRecFn,
    ``LeightonAkraBazziRecurrence.isTheta_integral_asympBound,
    ``LeightonAkraBazziRecurrence.isTheta_integral_asympBound_of_continuousOn,
    ``LeightonAkraBazziRecurrence.master_case1_of_summable,
    ``LeightonAkraBazziRecurrence.master_case1_rpow,
    ``LeightonAkraBazziRecurrence.master_case1_log_gap,
    ``LeightonAkraBazziRecurrence.master_case2_polylog,
    ``LeightonAkraBazziRecurrence.master_case2_balanced,
    ``LeightonAkraBazziRecurrence.master_case2_critical_inv_log,
    ``LeightonAkraBazziRecurrence.drivingFn_isBigO_T,
    ``LeightonAkraBazziRecurrence.master_case3_rpow_log,
    ``LeightonAkraBazziRecurrence.master_case3_rpow,
    -- 4. CanonicalRecurrences.lean (12 theorems)
    ``AlgoTheorems.CanonicalRecurrences.p_mkSingleDivRecurrence,
    ``AlgoTheorems.CanonicalRecurrences.binary_search_recurrence_isTheta_log,
    ``AlgoTheorems.CanonicalRecurrences.mergesort_floor_ceil_isTheta_n_log_n,
    ``AlgoTheorems.CanonicalRecurrences.mergesortWorstCase_isTheta_n_log_n,
    ``AlgoTheorems.CanonicalRecurrences.karatsuba_recurrence_isTheta,
    ``AlgoTheorems.CanonicalRecurrences.strassen_recurrence_isTheta,
    ``AlgoTheorems.CanonicalRecurrences.bfprt_recurrence_isTheta_linear,
    ``AlgoTheorems.CanonicalRecurrences.bfprt_selection_inequality_linear,
    ``AlgoTheorems.CanonicalRecurrences.isTheta_nat_log_log,
    ``AlgoTheorems.CanonicalRecurrences.isTheta_nat_clog_log,
    ``AlgoTheorems.CanonicalRecurrences.wordRam_honest_width_bitCost_isTheta,
    ``AlgoTheorems.CanonicalRecurrences.polylog_halving_depth_isTheta_log_sq,
    -- 5. SortingAndComparisonBounds.lean (22 theorems)
    ``AlgoTheorems.mergeCounted_length,
    ``AlgoTheorems.mergeCounted_perm,
    ``AlgoTheorems.mergeCounted_pairwise,
    ``AlgoTheorems.mergeCounted_comparisons_le_sub_one,
    ``AlgoTheorems.mergesortCounted_length,
    ``AlgoTheorems.mergesortCounted_perm,
    ``AlgoTheorems.mergesortCounted_pairwise,
    ``AlgoTheorems.mergesortCounted_comparisons_le_worstCase,
    ``AlgoTheorems.mergesortWorstCase_mono,
    ``AlgoTheorems.mergesortWorstCase_two_pow_eq,
    ``AlgoTheorems.mergesortWorstCase_le_mul_clog,
    ``AlgoTheorems.mergesortCounted_full_spec,
    ``AlgoTheorems.binarySearchLoop_sound,
    ``AlgoTheorems.binarySearchLoop_complete,
    ``AlgoTheorems.binarySearchLoop_probes_le_of_lt_two_pow,
    ``AlgoTheorems.binarySearchCounted_full_spec,
    ``AlgoTheorems.DecisionTree.card_leafOutcomes_le_two_pow,
    ``AlgoTheorems.DecisionTree.card_le_two_pow_height_of_injOn,
    ``AlgoTheorems.DecisionTree.fintype_card_le_two_pow_height_of_surjective,
    ``AlgoTheorems.search_decision_tree_lower_bound,
    ``AlgoTheorems.half_pow_le_factorial,
    ``AlgoTheorems.comparison_sorting_decision_tree_lower_bound,
    -- 6. AmortizedAndGraphAlgorithms.lean (19 theorems)
    ``AlgoTheorems.potential_method_exact_telescope,
    ``AlgoTheorems.potential_method_amortized_bound,
    ``AlgoTheorems.DynArray.push_amortized_cost_eq_three,
    ``AlgoTheorems.DynArray.runPushes_exact_and_amortized_bound,
    ``AlgoTheorems.BitCounter.val_incCounted,
    ``AlgoTheorems.BitCounter.incCounted_flips_add_popcount,
    ``AlgoTheorems.BitCounter.runIncrements_full_spec,
    ``AlgoTheorems.TwoStackQueue.toList_enqueue,
    ``AlgoTheorems.TwoStackQueue.dequeue_spec,
    ``AlgoTheorems.TwoStackQueue.enqueue_amortized_cost,
    ``AlgoTheorems.TwoStackQueue.dequeue_amortized_cost_le_one,
    ``AlgoTheorems.TwoStackQueue.execOps_amortized_telescope,
    ``AlgoTheorems.TwoStackQueue.execOps_from_empty_cost_le_two_mul,
    ``AlgoTheorems.BellmanFord.walk_shorten_step,
    ``AlgoTheorems.BellmanFord.walk_compress_of_noNegativeCycles,
    ``AlgoTheorems.BellmanFord.bfIter_sound,
    ``AlgoTheorems.BellmanFord.bfIter_le_walk_of_length_le,
    ``AlgoTheorems.BellmanFord.bellmanFord_optimal_and_fixedPoint,
    ``AlgoTheorems.BellmanFord.bellmanFord_negative_cycle_certificate,
    -- 7. Cslib/TimeM.lean (8 theorems)
    ``AlgoTheorems.Cslib.TimeM.mergesortTimed_spec,
    ``AlgoTheorems.Cslib.TimeM.binarySearchTimed_spec,
    ``AlgoTheorems.Cslib.TimeM.dynArrayPushTimed_amortized_eq_three,
    ``AlgoTheorems.Cslib.TimeM.bitCounterIncTimed_spec,
    ``AlgoTheorems.Cslib.TimeM.twoStackDequeueTimed_spec,
    ``AlgoTheorems.Cslib.OracleProg.toDecisionTree_sound_and_height_le,
    ``AlgoTheorems.Cslib.OracleProg.search_timeM_lower_bound,
    ``AlgoTheorems.Cslib.OracleProg.sorting_timeM_lower_bound,
    -- 8. RamanujanMasterTheorem.lean (Carlson's Uniqueness & Hardy's Ramanujan Master Theorem: 29 theorems)
    ``RamanujanMaster.norm_sin_sq_eq_sin_sq_add_sinh_sq,
    ``RamanujanMaster.abs_sinh_im_le_norm_sin,
    ``RamanujanMaster.abs_sin_re_le_norm_sin,
    ``RamanujanMaster.norm_sin_le_exp_abs_im,
    ``RamanujanMaster.norm_sin_pi_half_add_mul_I,
    ``RamanujanMaster.carlson_boundary_falsifier_sin_pi,
    ``RamanujanMaster.ramanujan_symbol_nonunique_at_type_pi,
    ``RamanujanMaster.IsCarlsonClass.sub,
    ``RamanujanMaster.anisotropic_bound_of_isCarlsonClass,
    ``RamanujanMaster.carlson_eq_zero_on_right_half_plane_of_pos_nat,
    ``RamanujanMaster.carlson_eq_zero_on_right_half_plane,
    ``RamanujanMaster.carlson_eqOn_right_half_plane,
    ``RamanujanMaster.carlson_entire_eq_of_nat_eq,
    ``RamanujanMaster.ramanujan_symbol_unique_on_half_plane,
    ``RamanujanMaster.ramanujan_symbol_unique_entire,
    ``RamanujanMaster.mellin_mellinInv_eq,
    ``RamanujanMaster.hardyNormalizedSymbol_div_factorial,
    ``RamanujanMaster.gamma_mul_hardyNormalizedSymbol_neg,
    ``RamanujanMaster.hardyMellinBarnes_contour_shift,
    ``RamanujanMaster.hasMellin_hardyRamanujan_strip,
    ``RamanujanMaster.hasSum_borelRamanujan_series,
    ``RamanujanMaster.isCarlsonClass_const,
    ``RamanujanMaster.isCarlsonClass_cpow,
    ``RamanujanMaster.isCarlsonClass_borelSymbol_of_compactSupport,
    ``RamanujanMaster.hasMellin_borelRamanujan_master,
    ``RamanujanMaster.ramanujan_witness_exp_neg_mul,
    ``RamanujanMaster.ramanujan_witness_exp_neg,
    ``RamanujanMaster.ramanujan_witness_one_add_rpow_neg,
    ``RamanujanMaster.isHardyRamanujanSymbol_beta_ratio
  ]

meta def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  if headlineTheorems.length != 130 then
    throwError m!"[AUDIT FAIL] Expected 130 headline theorems, got {headlineTheorems.length}"
  let pConstAxs ← collectAxioms ``AkraBazziRecurrence.p_const
  unless pConstAxs.contains ``propext do
    throwError "[AUDIT FAIL] collectAxioms did not traverse cross-module theorem proof terms!"
  for declName in headlineTheorems do
    let some info := (← getEnv).setExporting false |>.find? declName
      | throwError m!"[AUDIT FAIL] Missing declaration: {declName}"
    unless info matches ConstantInfo.thmInfo _ do
      throwError m!"[AUDIT FAIL] Expected ConstantInfo.thmInfo for {declName}"
    let axs ← collectAxioms declName
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError m!"[AUDIT FAIL] Disallowed axiom `{ax}` in transitive cone of `{declName}`"

end AlgoTheorems.Audit
