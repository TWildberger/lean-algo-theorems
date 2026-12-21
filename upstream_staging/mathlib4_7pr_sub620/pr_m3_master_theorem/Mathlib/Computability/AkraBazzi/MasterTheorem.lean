/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Asymptotics.LogPowerSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Computability.AkraBazzi.AkraBazziPerturbations

/-!
# The Master Theorem (CLRS, Polylogarithmic, and Critical Harmonic Extensions)

Specializes `AkraBazziRecurrence.isTheta_asympBound` across Cases 1, 1b (`k < -1`), 2 (`k > -1`
and `k = 0`), 2b (`k = -1`, `Θ(n^p log (log n))`), and 3 (`t > p`, any `k : ℝ`) without
`MeasureTheory` imports, discharging the Master Theorem `TODO` in
`Mathlib.Computability.AkraBazzi.AkraBazzi`.
-/

@[expose] public section

open Finset Real Filter Asymptotics
open scoped Topology

namespace AkraBazziRecurrence

section MasterCases

variable {α : Type*} [Fintype α] [Nonempty α]
variable {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}

/-- Bridges `IsBigO` on non-negative terms to `1 + ∑_{u < n} φ u`. -/
lemma sum_range_isBigO_of_term_isBigO {f φ : ℕ → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hφ_nonneg : ∀ u, 0 ≤ φ u) (hO : f =O[atTop] φ) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, f u) =O[atTop]
      fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, φ u := by
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let S0 : ℝ := ∑ u ∈ Finset.range N, f u
  refine IsBigO.of_bound (S0 + C) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsum_f_nonneg : 0 ≤ ∑ u ∈ Finset.range n, f u := Finset.sum_nonneg fun u _ => hf_nonneg u
  have hsum_φ_nonneg : 0 ≤ ∑ u ∈ Finset.range n, φ u := Finset.sum_nonneg fun u _ => hφ_nonneg u
  simp only [Real.norm_eq_abs, abs_of_nonneg hsum_f_nonneg,
    abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + ∑ u ∈ Finset.range n, φ u)]
  rw [← Finset.sum_range_add_sum_Ico f hn]
  have hIco_le_range : ∑ u ∈ Finset.Ico N n, φ u ≤ ∑ u ∈ Finset.range n, φ u :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2) (fun u _ _ => hφ_nonneg u)
  have hIco : ∑ u ∈ Finset.Ico N n, f u ≤ C * ∑ u ∈ Finset.range n, φ u := by
    calc ∑ u ∈ Finset.Ico N n, f u
        ≤ ∑ u ∈ Finset.Ico N n, C * φ u := by
          gcongr with u hu; rw [Finset.mem_Ico] at hu
          have h := hN u hu.1
          simp only [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg u),
            abs_of_nonneg (hφ_nonneg u)] at h
          exact h
      _ = C * ∑ u ∈ Finset.Ico N n, φ u := (Finset.mul_sum _ _ _).symm
      _ ≤ C * ∑ u ∈ Finset.range n, φ u := mul_le_mul_of_nonneg_left hIco_le_range (le_of_lt hC_pos)
  have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun u _ => hf_nonneg u
  nlinarith

/-- **Master Theorem — Case 1 (General Summable-Tail Form):**
Whenever `∑ u, g(u) / u^(p + 1)` converges, `T(n) ∈ Θ(n^p)`. -/
theorem master_case1_of_summable (R : AkraBazziRecurrence T g a b r)
    (hsum : Summable (fun u : ℕ => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1))) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  refine R.isTheta_asympBound.trans ?_
  have hterm_nonneg : ∀ u : ℕ, 0 ≤ g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
    fun u => div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  let M : ℝ := 1 + ∑' u : ℕ, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  constructor
  · refine IsBigO.of_bound M ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    have hpart_le : ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        ∑' u : ℕ, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      hsum.sum_le_tsum (Finset.range n) (fun u _ => hterm_nonneg u)
    have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos hasymp_pos, abs_of_pos hp_pos, AkraBazziRecurrence.asympBound_def']
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b *
          (1 + ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1))
        ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b * M := by dsimp [M]; gcongr
      _ = M * (n : ℝ) ^ AkraBazziRecurrence.p a b := mul_comm _ _
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n,
        g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      Finset.sum_nonneg fun u _ => hterm_nonneg u
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_pos hasymp_pos, abs_of_pos hp_pos, AkraBazziRecurrence.asympBound_def']
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b
        = (n : ℝ) ^ AkraBazziRecurrence.p a b * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b *
            (1 + ∑ u ∈ Finset.range n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)) := by
          gcongr; linarith

/-- **Master Theorem — Case 1 (CLRS Polynomial-Gap Form):**
If `g(n) = O(n^t)` with `t < p a b`, then `T(n) ∈ Θ(n^(p a b))`. -/
theorem master_case1_rpow (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : t < AkraBazziRecurrence.p a b)
    (hg : (fun n : ℕ => g n) =O[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  apply master_case1_of_summable R
  have hexp : 1 < AkraBazziRecurrence.p a b + 1 - t := by linarith
  have hpseries : Summable (fun u : ℕ => ((u : ℝ) ^ (AkraBazziRecurrence.p a b + 1 - t))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hexp
  obtain ⟨C, hC_pos, hC⟩ := hg.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  rw [← summable_nat_add_iff (max N 1)]
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((hpseries.comp_injective (add_left_injective (max N 1))).mul_left C)
  · exact div_nonneg (R.g_nonneg _ (by positivity)) (by positivity)
  · dsimp only [Function.comp_def]
    set u := m + max N 1
    have hu_ge_N : N ≤ u := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hu_ge_1 : 1 ≤ u := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgu := hN u hu_ge_N
    simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
      abs_of_pos (Real.rpow_pos_of_pos hu_pos t)] at hgu
    calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
        ≤ (C * (u : ℝ) ^ t) / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := by gcongr
      _ = C * ((u : ℝ) ^ t * ((u : ℝ) ^ (-(AkraBazziRecurrence.p a b + 1)))) := by
          rw [Real.rpow_neg (le_of_lt hu_pos)]; ring
      _ = C * (u : ℝ) ^ (t - (AkraBazziRecurrence.p a b + 1)) := by
          rw [← Real.rpow_add hu_pos, sub_eq_add_neg]
      _ = C * ((u : ℝ) ^ (AkraBazziRecurrence.p a b + 1 - t))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hu_pos)]; congr 2; ring

/-- **Master Theorem — Case 1b (Beyond-CLRS Log-Power Gap `k < -1`):**
If `g(n) = O(n^(p a b) * (log n)^k)` for `k < -1`, then `T(n) ∈ Θ(n^(p a b))`. -/
theorem master_case1_log_gap (R : AkraBazziRecurrence T g a b r) {k : ℝ} (hk : k < -1)
    (hg : (fun n : ℕ => g n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b := by
  apply master_case1_of_summable R
  have hlog_sum := Asymptotics.summable_log_rpow_div_of_lt_neg_one hk
  obtain ⟨C, hC_pos, hC⟩ := hg.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  rw [← summable_nat_add_iff (max N 2)]
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    ((hlog_sum.comp_injective (add_left_injective (max N 2))).mul_left C)
  · exact div_nonneg (R.g_nonneg _ (by positivity)) (by positivity)
  · dsimp only [Function.comp_def]
    set u := m + max N 2
    have hu_ge_N : N ≤ u := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hu_ge_2 : 2 ≤ u := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hgu := hN u hu_ge_N
    simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hlog_pos k))] at hgu
    calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
        ≤ (C * ((u : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log u) ^ k)) /
            ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
          rw [Real.rpow_add_one (ne_of_gt hu_pos)]; gcongr
      _ = C * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
          have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos hu_pos _)
          field_simp [hp_ne, ne_of_gt hu_pos]

/-- **Master Theorem — Case 2 (General Polylogarithmic Form for All Real `k > -1`):**
If `g(n) ∈ Θ(n^(p a b) * (log n)^k)` for `k > -1`,
then `T(n) ∈ Θ(n^(p a b) * (log n)^(k + 1))`. -/
theorem master_case2_polylog (R : AkraBazziRecurrence T g a b r) {k : ℝ} (hk : -1 < k)
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ (k + 1) := by
  refine R.isTheta_asympBound.trans ?_
  have hk1_pos : 0 < k + 1 := by linarith
  have hsum_theta := Asymptotics.isTheta_sum_log_rpow_div hk
  let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  let model : ℕ → ℝ := fun u => if u < 2 then 0 else (Real.log (u : ℝ)) ^ k / (u : ℝ)
  have hterm_nonneg : ∀ u, 0 ≤ term u :=
    fun u => div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  have hmodel_nonneg : ∀ u, 0 ≤ model u := by
    intro u; dsimp [model]; split_ifs with h
    · exact le_rfl
    · have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hterm_theta : term =Θ[atTop] model := by
    have heq1 : term =ᶠ[atTop] fun u : ℕ =>
        g u / ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with u hu
      dsimp [term]; rw [Real.rpow_add_one (ne_of_gt (Nat.cast_pos.mpr hu))]
    have heq2 : model =ᶠ[atTop] fun u : ℕ =>
        ((u : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log u) ^ k) /
          ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with u hu
      have hnot : ¬ (u < 2) := by omega
      dsimp [model]; rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      field_simp [hp_ne]
    exact (isTheta_congr_eventuallyEq heq1 heq2).mpr (hg.div isTheta_rfl)
  have hmodel_sum_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =Θ[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
    let C2 : ℝ := ∑ u ∈ Finset.range 2, (Real.log (u : ℝ)) ^ k / (u : ℝ)
    have hdiff_eq : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =ᶠ[atTop]
        fun n : ℕ => (1 - C2) + ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [← Finset.sum_range_add_sum_Ico model hn,
        ← Finset.sum_range_add_sum_Ico (fun u : ℕ => (Real.log (u : ℝ)) ^ k / (u : ℝ)) hn]
      have h0 : ∑ u ∈ Finset.range 2, model u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hlt : u < 2 := Finset.mem_range.mp hu
        dsimp [model]; exact ite_eq_left_iff.mpr (fun h => (h hlt).elim)
      have hIco : ∑ u ∈ Finset.Ico 2 n, model u =
          ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : ¬ (u < 2) := by have := (Finset.mem_Ico.mp hu).1; omega
        dsimp [model]; exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
      rw [h0, hIco]; dsimp [C2]; ring
    refine (isTheta_congr_eventuallyEq hdiff_eq EventuallyEq.rfl).mpr ?_
    have ht : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1)) atTop atTop :=
      (tendsto_rpow_atTop hk1_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hconst_o : (fun _ : ℕ => (1 - C2 : ℝ)) =o[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) :=
      const_isLittleO_of_tendsto_atTop (1 - C2) ht
    have hconst_o_sum : (fun _ : ℕ => (1 - C2 : ℝ)) =o[atTop]
        fun n : ℕ => ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      hconst_o.trans_isTheta hsum_theta.symm
    exact (hconst_o_sum.add_isTheta isTheta_rfl).trans hsum_theta
  have h1_plus_term_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =Θ[atTop]
        fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
    have hub : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, model u := Finset.sum_nonneg fun u _ => hmodel_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, model u)]
        linarith
      exact h1.add (sum_range_isBigO_of_term_isBigO hterm_nonneg hmodel_nonneg hterm_theta.isBigO)
    have hlb : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, term u)]
        linarith
      exact h1.add
        (sum_range_isBigO_of_term_isBigO hmodel_nonneg hterm_nonneg hterm_theta.isBigO_symm)
    exact IsTheta.trans ⟨hub, hlb⟩ hmodel_sum_theta
  have hasymp_eq : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ((1 : ℝ) + ∑ u ∈ Finset.range n, term u) := by
    ext n; exact AkraBazziRecurrence.asympBound_def' a b
  rw [hasymp_eq]
  exact isTheta_rfl.mul h1_plus_term_theta

/-- **Master Theorem — Case 2 (Standard Balanced CLRS Form, `k = 0`):**
If `g(n) ∈ Θ(n^(p a b))`, then `T(n) ∈ Θ(n^(p a b) * log n)`. -/
theorem master_case2_balanced (R : AkraBazziRecurrence T g a b r)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log n := by
  have hg0 : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log n) ^ (0 : ℝ) := by
    simpa using hg
  simpa using master_case2_polylog R (k := 0) (by norm_num) hg0

/-- **Master Theorem — Case 2b (Critical Harmonic Boundary `k = -1`):**
If `g(n) ∈ Θ(n^(p a b) / log n)`, then `T(n) ∈ Θ(n^(p a b) * log (log n))`. -/
theorem master_case2_critical_inv_log (R : AkraBazziRecurrence T g a b r)
    (hg : (fun n : ℕ => g n) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b / Real.log n) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b * Real.log (Real.log n) := by
  refine R.isTheta_asympBound.trans ?_
  let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
  let model : ℕ → ℝ := fun u => if u < 2 then 0 else 1 / ((u : ℝ) * Real.log (u : ℝ))
  have hterm_nonneg : ∀ u, 0 ≤ term u :=
    fun u => div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity)
  have hmodel_nonneg : ∀ u, 0 ≤ model u := by
    intro u; dsimp [model]; split_ifs with h
    · exact le_rfl
    · have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hterm_theta : term =Θ[atTop] model := by
    have heq1 : term =ᶠ[atTop] fun u : ℕ =>
        g u / ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with u hu
      dsimp [term]; rw [Real.rpow_add_one (ne_of_gt (Nat.cast_pos.mpr hu))]
    have heq2 : model =ᶠ[atTop] fun u : ℕ =>
        ((u : ℝ) ^ AkraBazziRecurrence.p a b / Real.log u) /
          ((u : ℝ) ^ AkraBazziRecurrence.p a b * (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with u hu
      have hnot : ¬ (u < 2) := by omega
      dsimp [model]; rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
      have hp_ne : (u : ℝ) ^ AkraBazziRecurrence.p a b ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      have hlog_ne : Real.log (u : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < u)))
      field_simp [hp_ne, hlog_ne]
    exact (isTheta_congr_eventuallyEq heq1 heq2).mpr (hg.div isTheta_rfl)
  have hmodel_sum_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =Θ[atTop]
        fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
    have hdiff_eq : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =ᶠ[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [← Finset.sum_range_add_sum_Ico model hn,
        ← Finset.sum_range_add_sum_Ico (fun u : ℕ => 1 / ((u : ℝ) * Real.log (u : ℝ))) hn]
      have h0 : ∑ u ∈ Finset.range 2, model u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hlt : u < 2 := Finset.mem_range.mp hu
        dsimp [model]; exact ite_eq_left_iff.mpr (fun h => (h hlt).elim)
      have h0' : ∑ u ∈ Finset.range 2, 1 / ((u : ℝ) * Real.log (u : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
      have hIco : ∑ u ∈ Finset.Ico 2 n, model u =
          ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hnot : ¬ (u < 2) := by have := (Finset.mem_Ico.mp hu).1; omega
        dsimp [model]; exact ite_eq_right_iff.mpr (fun h => (hnot h).elim)
      rw [h0, h0', hIco]
    refine (isTheta_congr_eventuallyEq hdiff_eq EventuallyEq.rfl).mpr ?_
    have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hconst_o : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => Real.log (Real.log (n : ℝ)) :=
      const_isLittleO_of_tendsto_atTop 1 ht
    exact ((hconst_o.trans_isTheta Asymptotics.isTheta_sum_inv_mul_log.symm).add_isTheta
      isTheta_rfl).trans Asymptotics.isTheta_sum_inv_mul_log
  have h1_plus_term_theta :
      (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =Θ[atTop]
        fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
    have hub : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, model u := Finset.sum_nonneg fun u _ => hmodel_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, model u)]
        linarith
      exact h1.add (sum_range_isBigO_of_term_isBigO hterm_nonneg hmodel_nonneg hterm_theta.isBigO)
    have hlb : (fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, model u) =O[atTop]
        fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
      have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.range n, term u := by
        refine IsBigO.of_bound 1 ?_; filter_upwards with n
        have hs : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
        simp only [Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, term u)]
        linarith
      exact h1.add
        (sum_range_isBigO_of_term_isBigO hmodel_nonneg hterm_nonneg hterm_theta.isBigO_symm)
    exact IsTheta.trans ⟨hub, hlb⟩ hmodel_sum_theta
  have hasymp_eq : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ((1 : ℝ) + ∑ u ∈ Finset.range n, term u) := by
    ext n; exact AkraBazziRecurrence.asympBound_def' a b
  rw [hasymp_eq]
  exact isTheta_rfl.mul h1_plus_term_theta

/-- **Universal Akra–Bazzi Driving-Function Lower Bound:**
For *every* Akra–Bazzi recurrence, `g(n) = O(T(n))`. -/
theorem drivingFn_isBigO_T (R : AkraBazziRecurrence T g a b r) :
    (fun n : ℕ => g n) =O[atTop] T := by
  refine IsBigO.trans ?_ R.isTheta_asympBound.isBigO_symm
  obtain ⟨c, hc_pos, hc⟩ := R.eventually_atTop_sumTransform_ge
  obtain ⟨i₀⟩ := ‹Nonempty α›
  refine IsBigO.of_bound (c⁻¹) ?_
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn_pos
  have hgn_nonneg : 0 ≤ g n := R.g_nonneg n (Nat.cast_nonneg n)
  have hasymp_pos : 0 < AkraBazziRecurrence.asympBound g a b n := R.asympBound_pos n hn_pos
  have h1 : c * g n ≤ AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i₀ n) n :=
    hn i₀
  have h2 : AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g (r i₀ n) n ≤
      AkraBazziRecurrence.asympBound g a b n := by
    rw [AkraBazziRecurrence.asympBound_def, AkraBazziRecurrence.sumTransform_def,
      AkraBazziRecurrence.sumTransform_def]
    have hp_nonneg : 0 ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b := by positivity
    have hsub : ∑ u ∈ Finset.Ico (r i₀ n) n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        ∑ u ∈ Finset.Ico 0 n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ =>
        div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (by positivity))
      intro u hu; rw [Finset.mem_Ico] at hu ⊢; exact ⟨Nat.zero_le u, hu.2⟩
    have hmul : (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ∑ u ∈ Finset.Ico (r i₀ n) n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) ≤
        (n : ℝ) ^ AkraBazziRecurrence.p a b *
        ∑ u ∈ Finset.Ico 0 n, g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
      mul_le_mul_of_nonneg_left hsub hp_nonneg
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hgn_nonneg, abs_of_pos hasymp_pos]
  exact (le_inv_mul_iff₀ hc_pos).mpr (le_trans h1 h2)

/-- **Master Theorem — Case 3 (Root-Dominated Form with Arbitrary Polylog Factor `k : ℝ`):**
If `g(n) ∈ Θ(n^t * (log n)^k)` with `p a b < t` and *any* `k : ℝ`, then `T(n) ∈ Θ(g(n))`. -/
theorem master_case3_rpow_log (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : AkraBazziRecurrence.p a b < t) (k : ℝ)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k) :
    T =Θ[atTop] fun n : ℕ => g n := by
  refine ⟨?_, drivingFn_isBigO_T R⟩
  refine R.isTheta_asympBound.isBigO.trans (IsBigO.trans ?_ hg.isBigO_symm)
  set δ := t - AkraBazziRecurrence.p a b
  have hδ : 0 < δ := sub_pos.mpr ht
  have hlead : (fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k := by
    have hlo := ((isLittleO_log_rpow_rpow_atTop (-k) hδ).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
    obtain ⟨C, _, hC⟩ := hlo.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Function.comp_def, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
      abs_of_pos (Real.rpow_pos_of_pos hn_pos δ),
      abs_of_pos (Real.rpow_pos_of_pos hn_pos (AkraBazziRecurrence.p a b)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
      at hn ⊢
    have hmul := mul_le_mul_of_nonneg_right hn
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) (AkraBazziRecurrence.p a b))
        (Real.rpow_nonneg (le_of_lt hlog_pos) k))
    have h1 : (Real.log (n : ℝ)) ^ (-k) *
        ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k) =
        (n : ℝ) ^ AkraBazziRecurrence.p a b := by
      calc (Real.log (n : ℝ)) ^ (-k) *
            ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k)
          = (n : ℝ) ^ AkraBazziRecurrence.p a b *
              ((Real.log (n : ℝ)) ^ (-k) * (Real.log (n : ℝ)) ^ k) := by ring
        _ = (n : ℝ) ^ AkraBazziRecurrence.p a b := by
            rw [← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have h2 : C * (n : ℝ) ^ δ *
        ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k) =
        C * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
      calc C * (n : ℝ) ^ δ *
            ((n : ℝ) ^ AkraBazziRecurrence.p a b * (Real.log (n : ℝ)) ^ k)
          = C * (((n : ℝ) ^ δ * (n : ℝ) ^ AkraBazziRecurrence.p a b) *
              (Real.log (n : ℝ)) ^ k) := by ring
        _ = C * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
            rw [← Real.rpow_add hn_pos]; dsimp [δ]; ring_nf
    linarith
  have hsum_part : (fun n : ℕ => AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ k := by
    let term : ℕ → ℝ := fun u => g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
    let model : ℕ → ℝ := fun u => (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
    have hterm_nonneg : ∀ u : ℕ, 0 ≤ term u := fun u =>
      div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have hterm_O : term =O[atTop] model := by
      obtain ⟨C, _, hC⟩ := hg.isBigO.exists_pos
      rw [Asymptotics.isBigOWith_iff] at hC
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, eventually_ge_atTop 2] with u hu hu2
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      have hm_pos : 0 < model u :=
        mul_pos (Real.rpow_pos_of_pos hu_pos (δ - 1)) (Real.rpow_pos_of_pos hlog_pos k)
      simp only [Real.norm_eq_abs, abs_of_nonneg (R.g_nonneg u (le_of_lt hu_pos)),
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
        at hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg u), abs_of_pos hm_pos]
      dsimp [term, model]
      have hp1_pos : 0 < (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) := Real.rpow_pos_of_pos hu_pos _
      calc g u / (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1)
          ≤ (C * ((u : ℝ) ^ t * (Real.log (u : ℝ)) ^ k)) /
              (u : ℝ) ^ (AkraBazziRecurrence.p a b + 1) :=
            div_le_div_of_nonneg_right hu (le_of_lt hp1_pos)
        _ = C * (((u : ℝ) ^ t * (u : ℝ) ^ (-(AkraBazziRecurrence.p a b + 1))) *
              (Real.log (u : ℝ)) ^ k) := by rw [Real.rpow_neg (le_of_lt hu_pos)]; ring
        _ = C * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) := by
            rw [← Real.rpow_add hu_pos]
            have hexp : t + -(AkraBazziRecurrence.p a b + 1) = δ - 1 := by dsimp [δ]; ring
            rw [hexp]
    have hsum_O : (fun n : ℕ => ∑ u ∈ Finset.range n, term u) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
      obtain ⟨C, _, hC⟩ := hterm_O.exists_pos
      rw [Asymptotics.isBigOWith_iff] at hC
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
      let N2 := max N 2
      let S0 := ∑ u ∈ Finset.range N2, term u
      have h1 : (fun n : ℕ => ∑ u ∈ Finset.range n, term u) =O[atTop]
          fun n : ℕ => (1 : ℝ) + ∑ u ∈ Finset.Ico N2 n, model u := by
        refine IsBigO.of_bound (S0 + C) ?_
        filter_upwards [eventually_ge_atTop N2] with n hn
        have htn : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
        have hmn : 0 ≤ ∑ u ∈ Finset.Ico N2 n, model u := by
          refine Finset.sum_nonneg fun u hu => ?_
          rw [Finset.mem_Ico] at hu
          have : 2 ≤ u := le_trans (le_max_right _ _) hu.1
          have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
          have : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          dsimp [model]; positivity
        simp only [Real.norm_eq_abs, abs_of_nonneg htn,
          abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.Ico N2 n, model u)]
        rw [← Finset.sum_range_add_sum_Ico term hn]
        have hIco : ∑ u ∈ Finset.Ico N2 n, term u ≤ C * ∑ u ∈ Finset.Ico N2 n, model u := by
          rw [Finset.mul_sum]; gcongr with u hu; rw [Finset.mem_Ico] at hu
          have h := hN u (le_trans (le_max_left _ _) hu.1)
          have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu.1
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_pos : 0 < Real.log (u : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < u))
          have hm_pos : 0 < model u :=
            mul_pos (Real.rpow_pos_of_pos hu_pos (δ - 1)) (Real.rpow_pos_of_pos hlog_pos k)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg u),
            abs_of_pos hm_pos] at h
          exact h
        have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun u _ => hterm_nonneg u
        nlinarith
      refine h1.trans ?_
      have hconst : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
          fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
        have hlo := ((isLittleO_log_rpow_rpow_atTop (-k) hδ).comp_tendsto
          tendsto_natCast_atTop_atTop).isBigO
        obtain ⟨K, _, hK⟩ := hlo.exists_pos
        rw [Asymptotics.isBigOWith_iff] at hK
        refine IsBigO.of_bound K ?_
        filter_upwards [hK, eventually_ge_atTop 2] with n hn hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        simp only [Function.comp_def, Real.norm_eq_abs, abs_one,
          abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
          abs_of_pos (Real.rpow_pos_of_pos hn_pos δ),
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos δ) (Real.rpow_pos_of_pos hlog_pos k))]
          at hn ⊢
        have hm := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (le_of_lt hlog_pos) k)
        rw [← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero] at hm
        linarith
      have hIco_O : (fun n : ℕ => ∑ u ∈ Finset.Ico N2 n, model u) =O[atTop]
          fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
        have heq : (fun n : ℕ => ∑ u ∈ Finset.Ico N2 n, model u) =ᶠ[atTop]
            fun n : ℕ => (∑ u ∈ Finset.range n, model u) - ∑ u ∈ Finset.range N2, model u := by
          filter_upwards [eventually_ge_atTop N2] with n hn
          rw [← Finset.sum_range_add_sum_Ico model hn]; ring
        refine (Asymptotics.isBigO_congr heq EventuallyEq.rfl).mpr ?_
        have hconst_sum : (fun _ : ℕ => ∑ u ∈ Finset.range N2, model u) =O[atTop]
            fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
          simpa using hconst.const_mul_left (∑ u ∈ Finset.range N2, model u)
        exact (Asymptotics.isBigO_sum_rpow_mul_log_rpow hδ k).sub hconst_sum
      exact hconst.add hIco_O
    obtain ⟨B, _, hB⟩ := hsum_O.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hB
    refine IsBigO.of_bound B ?_
    filter_upwards [hB, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hst_eq : AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n =
        (n : ℝ) ^ AkraBazziRecurrence.p a b * ∑ u ∈ Finset.range n, term u := by
      rw [AkraBazziRecurrence.sumTransform_def, Nat.Ico_zero_eq_range]
    have htn : 0 ≤ ∑ u ∈ Finset.range n, term u := Finset.sum_nonneg fun u _ => hterm_nonneg u
    have hp_pos : 0 < (n : ℝ) ^ AkraBazziRecurrence.p a b := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg htn,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos δ) (Real.rpow_pos_of_pos hlog_pos k))] at hn
    rw [hst_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_of_lt hp_pos) htn),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hn_pos t) (Real.rpow_pos_of_pos hlog_pos k))]
    calc (n : ℝ) ^ AkraBazziRecurrence.p a b * ∑ u ∈ Finset.range n, term u
        ≤ (n : ℝ) ^ AkraBazziRecurrence.p a b *
            (B * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k)) :=
          mul_le_mul_of_nonneg_left hn (le_of_lt hp_pos)
      _ = B * (((n : ℝ) ^ AkraBazziRecurrence.p a b * (n : ℝ) ^ δ) * (Real.log (n : ℝ)) ^ k) := by
          ring
      _ = B * ((n : ℝ) ^ t * (Real.log (n : ℝ)) ^ k) := by
          rw [← Real.rpow_add hn_pos]
          have hexp : AkraBazziRecurrence.p a b + δ = t := by dsimp [δ]; ring
          rw [hexp]
  have hasymp : AkraBazziRecurrence.asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ AkraBazziRecurrence.p a b +
        AkraBazziRecurrence.sumTransform (AkraBazziRecurrence.p a b) g 0 n := by
    ext n; rfl
  rw [hasymp]
  exact hlead.add hsum_part

/-- **Master Theorem — Case 3 (Standard CLRS Polynomial Form, `k = 0`):**
If `g(n) ∈ Θ(n^t)` with `p a b < t`, then `T(n) ∈ Θ(n^t)`. -/
theorem master_case3_rpow (R : AkraBazziRecurrence T g a b r) {t : ℝ}
    (ht : AkraBazziRecurrence.p a b < t)
    (hg : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t) :
    T =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t := by
  have hg0 : (fun n : ℕ => g n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ t * (Real.log n) ^ (0 : ℝ) := by
    simpa using hg
  exact (master_case3_rpow_log R ht 0 hg0).trans hg

end MasterCases

end AkraBazziRecurrence
