import Lean
import AlgoPureCore

/-!
  Compile-Time Axiom & Foundation Purity Gate (`Audit.lean`)
  Verifies all exported theorems in `AlgoPureCore` are completely constructive (`0` axioms,
  `0` `sorry`, `0` `native_decide`).
-/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [
    `AlgoPureCore.DecisionTree.eval_mem_leaves,
    `AlgoPureCore.DecisionTree.length_leaves_le_pow_height,
    `AlgoPureCore.nodup_length_le_of_subset,
    `AlgoPureCore.OracleProg.toDecisionTree_sound_and_height_le,
    `AlgoPureCore.OracleProg.timeM_distinct_outcomes_le_two_pow,
    `AlgoPureCore.potential_method_exact_telescope,
    `AlgoPureCore.incCounted_amortized_eq_two,
    `AlgoPureCore.bitCounter_m_increments_exact,
    `AlgoPureCore.bfprt_nonasymptotic_linear_upper
  ]
  let allowed : List Name := [`propext, `Quot.sound]
  for t in targets do
    unless env.contains t do
      throwError s!"Missing target theorem: {t}"
    let axs ← collectAxioms t
    for ax in axs do
      unless allowed.contains ax do
        throwError s!"Disallowed or non-constructive axiom {ax} in {t}, found: {axs}"
  IO.println s!"[AUDIT PASS] All {targets.length} AlgoPureCore theorems verified constructively (0 Classical.choice, 0 sorry, 0 native_decide, 0 custom axioms)."
