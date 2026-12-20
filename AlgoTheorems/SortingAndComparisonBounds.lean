/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# Executable Sorting & Searching Algorithms and Information-Theoretic Decision-Tree Lower Bounds

This module pairs executable functional implementations and exact worst-case comparison bounds for
fundamental sorting and searching algorithms with matching information-theoretic decision-tree lower
bounds:

1. **Instrumented Top-Down Mergesort (`mergeCounted`, `mergesortCounted`):**
   * Total functional implementation returning `(sortedList, comparisonsUsed)`.
   * Full functional correctness: `(mergesortCounted r l).1 ~ l` (`List.Perm`) and
     `List.Pairwise r (mergesortCounted r l).1` for any total transitive relation `r`.
   * Tight per-merge comparison bound: `(mergeCounted r xs ys).2 ≤ xs.length + ys.length - 1`.
   * Exact worst-case recurrence domination: `(mergesortCounted r l).2 ≤ mergesortWorstCase l.length`,
     where `mergesortWorstCase n = mergesortWorstCase (n / 2) + mergesortWorstCase ((n + 1) / 2) + (n - 1)`.
   * Non-asymptotic closed-form upper bound: `mergesortWorstCase (2 ^ k) + 2 ^ k = k * 2 ^ k + 1`
     and `mergesortWorstCase n ≤ n * Nat.clog 2 n` for all `n : ℕ`.
2. **Instrumented Binary Search (`binarySearchCounted`):**
   * Searches any monotone table `f : Fin n → α` `[LinearOrder α]`, returning
     `(Option (Fin n), comparisonsUsed)`.
   * Soundness (`res = some i → f i = target`), completeness (`res = none → ∀ i, f i ≠ target`),
     and exact non-asymptotic worst-case probe bound `probes ≤ Nat.log 2 n + 1` (`0` for `n = 0`).
3. **Information-Theoretic Binary Decision-Tree Lower Bounds (`DecisionTree`):**
   * Any binary decision tree of height `h` distinguishing a finite set `S` of inputs (`Set.InjOn`)
     satisfies `S.card ≤ 2 ^ h` (`Nat.clog 2 S.card ≤ h`).
   * **Exact Search Optimality:** Any decision tree distinguishing all `n + 1` outcomes of
     `Option (Fin n)` has height `≥ Nat.log 2 n + 1` (`n ≥ 1`), matching `binarySearchCounted`
     to the exact single comparison.
   * **Comparison-Sorting `Ω(n log n)` Lower Bound:** Any binary decision tree distinguishing all
     `n!` permutations (`Equiv.Perm (Fin n)`) satisfies `n.factorial ≤ 2 ^ t.height`
     (`Nat.clog 2 n.factorial ≤ t.height`), and `(n - n / 2) * Nat.log 2 (n / 2) ≤ t.height`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgoTheorems

/-! ### 1. Instrumented Top-Down Mergesort: Correctness & Worst-Case Comparison Bounds -/

section Mergesort

variable {α : Type*} (r : α → α → Prop) [DecidableRel r]

/-- Merge two sorted lists while counting the exact number of element comparisons performed. -/
def mergeCounted : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
      if r x y then
        let res := mergeCounted xs (y :: ys)
        (x :: res.1, res.2 + 1)
      else
        let res := mergeCounted (x :: xs) ys
        (y :: res.1, res.2 + 1)

@[simp]
theorem mergeCounted_nil_left (ys : List α) : mergeCounted r [] ys = (ys, 0) := by
  rw [mergeCounted]

@[simp]
theorem mergeCounted_nil_right : ∀ (xs : List α), mergeCounted r xs [] = (xs, 0)
  | [] => by rw [mergeCounted]
  | _ :: _ => by rw [mergeCounted]

theorem mergeCounted_length :
    ∀ (xs ys : List α), (mergeCounted r xs ys).1.length = xs.length + ys.length
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
      simp only [mergeCounted]
      split_ifs with h
      · have ih := mergeCounted_length xs (y :: ys)
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := mergeCounted_length (x :: xs) ys
        simp only [List.length_cons] at ih ⊢
        omega

theorem mergeCounted_perm :
    ∀ (xs ys : List α), (mergeCounted r xs ys).1.Perm (xs ++ ys)
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
      simp only [mergeCounted]
      split_ifs with h
      · exact (mergeCounted_perm xs (y :: ys)).cons x
      · have ih := (mergeCounted_perm (x :: xs) ys).cons y
        exact ih.trans List.perm_middle.symm

theorem mergeCounted_pairwise [Std.Total r] [IsTrans α r] :
    ∀ {xs ys : List α}, xs.Pairwise r → ys.Pairwise r → (mergeCounted r xs ys).1.Pairwise r
  | [], ys, _, hys => by simpa using hys
  | x :: xs, [], hxs, _ => by simpa using hxs
  | x :: xs, y :: ys, hxs, hys => by
      rw [List.pairwise_cons] at hxs hys
      simp only [mergeCounted]
      split_ifs with hxy
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, mergeCounted_pairwise hxs.2 (List.pairwise_cons.mpr hys)⟩
        have hmem := (mergeCounted_perm r xs (y :: ys)).mem_iff.mp hz
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with hzx | (rfl | hzy)
        · exact hxs.1 z hzx
        · exact hxy
        · exact _root_.trans hxy (hys.1 z hzy)
      · have hyx : r y x := (Std.Total.total x y).resolve_left hxy
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, mergeCounted_pairwise (List.pairwise_cons.mpr hxs) hys.2⟩
        have hmem := (mergeCounted_perm r (x :: xs) ys).mem_iff.mp hz
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with (rfl | hzx) | hzy
        · exact hyx
        · exact _root_.trans hyx (hxs.1 z hzx)
        · exact hys.1 z hzy

/-- Tight comparison bound for `mergeCounted`: merging nonempty lists of lengths `m` and `n` uses
at most `m + n - 1` comparisons (and `0` when either is empty). -/
theorem mergeCounted_comparisons_le_sub_one :
    ∀ (xs ys : List α), (mergeCounted r xs ys).2 ≤ xs.length + ys.length - 1
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
      simp only [mergeCounted]
      split_ifs with h
      · cases xs with
        | nil => simp
        | cons x' xs' =>
            have ih := mergeCounted_comparisons_le_sub_one (x' :: xs') (y :: ys)
            simp only [List.length_cons] at ih ⊢
            omega
      · cases ys with
        | nil => simp
        | cons y' ys' =>
            have ih := mergeCounted_comparisons_le_sub_one (x :: xs) (y' :: ys')
            simp only [List.length_cons] at ih ⊢
            omega

/-- Worst-case comparison recurrence for top-down mergesort:
`W(0) = W(1) = 0` and `W(n) = W(⌊n / 2⌋) + W(⌈n / 2⌉) + (n - 1)` for `n ≥ 2`. -/
def mergesortWorstCase (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else mergesortWorstCase (n / 2) + mergesortWorstCase ((n + 1) / 2) + (n - 1)
termination_by n
decreasing_by
  all_goals omega

theorem mergesortWorstCase_zero : mergesortWorstCase 0 = 0 := by
  rw [mergesortWorstCase]; simp

theorem mergesortWorstCase_one : mergesortWorstCase 1 = 0 := by
  rw [mergesortWorstCase]; simp

theorem mergesortWorstCase_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    mergesortWorstCase n =
      mergesortWorstCase (n / 2) + mergesortWorstCase ((n + 1) / 2) + (n - 1) := by
  rw [mergesortWorstCase]
  have : ¬ (n ≤ 1) := by omega
  simp [this]

/-- Top-down mergesort splitting at `l.length / 2` and tracking total element comparisons. -/
def mergesortCounted (l : List α) : List α × ℕ :=
  if _h : l.length ≤ 1 then
    (l, 0)
  else
    let mid := l.length / 2
    let left := mergesortCounted (l.take mid)
    let right := mergesortCounted (l.drop mid)
    let merged := mergeCounted r left.1 right.1
    (merged.1, left.2 + right.2 + merged.2)
termination_by l.length
decreasing_by
  · simp only [List.length_take]
    omega
  · simp only [List.length_drop]
    omega

theorem mergesortCounted_length (l : List α) :
    (mergesortCounted r l).1.length = l.length := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [mergesortCounted]
    split_ifs with hle
    · exact hlen
    · dsimp only
      rw [mergeCounted_length]
      have hmid_lt : l.length / 2 < n := by omega
      have hdrop_lt : l.length - l.length / 2 < n := by omega
      have hl1 := ih (l.length / 2) hmid_lt (l.take (l.length / 2)) (by simp; omega)
      have hl2 := ih (l.length - l.length / 2) hdrop_lt (l.drop (l.length / 2)) (by simp)
      rw [hl1, hl2]
      omega

theorem mergesortCounted_perm (l : List α) :
    (mergesortCounted r l).1.Perm l := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [mergesortCounted]
    split_ifs with hle
    · exact List.Perm.refl l
    · dsimp only
      have hmid_lt : l.length / 2 < n := by omega
      have hdrop_lt : l.length - l.length / 2 < n := by omega
      have hp1 := ih (l.length / 2) hmid_lt (l.take (l.length / 2)) (by simp; omega)
      have hp2 := ih (l.length - l.length / 2) hdrop_lt (l.drop (l.length / 2)) (by simp)
      refine (mergeCounted_perm r _ _).trans ?_
      refine (hp1.append hp2).trans ?_
      rw [List.take_append_drop]

theorem mergesortCounted_pairwise [Std.Total r] [IsTrans α r] (l : List α) :
    (mergesortCounted r l).1.Pairwise r := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rw [mergesortCounted]
    split_ifs with hle
    · cases l with
      | nil => exact List.Pairwise.nil
      | cons x xs =>
          cases xs with
          | nil => exact List.pairwise_singleton r x
          | cons y ys => simp only [List.length_cons] at hle; omega
    · dsimp only
      have hmid_lt : l.length / 2 < n := by omega
      have hdrop_lt : l.length - l.length / 2 < n := by omega
      have hs1 := ih (l.length / 2) hmid_lt (l.take (l.length / 2)) (by simp; omega)
      have hs2 := ih (l.length - l.length / 2) hdrop_lt (l.drop (l.length / 2)) (by simp)
      exact mergeCounted_pairwise r hs1 hs2

/-- Exact domination of actual mergesort comparisons by `mergesortWorstCase l.length`. -/
theorem mergesortCounted_comparisons_le_worstCase (l : List α) :
    (mergesortCounted r l).2 ≤ mergesortWorstCase l.length := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst hlen
    rw [mergesortCounted]
    split_ifs with hle
    · simp
    · dsimp only
      have hn2 : 2 ≤ l.length := by omega
      rw [mergesortWorstCase_of_ge_two hn2]
      have htake_len : (l.take (l.length / 2)).length = l.length / 2 := by simp; omega
      have hdrop_len : (l.drop (l.length / 2)).length = (l.length + 1) / 2 := by simp; omega
      have hc1 := ih (l.length / 2) (by omega) (l.take (l.length / 2)) htake_len
      have hc2 := ih ((l.length + 1) / 2) (by omega) (l.drop (l.length / 2)) hdrop_len
      have hm := mergeCounted_comparisons_le_sub_one r
        (mergesortCounted r (l.take (l.length / 2))).1
        (mergesortCounted r (l.drop (l.length / 2))).1
      rw [mergesortCounted_length, mergesortCounted_length, htake_len, hdrop_len] at hm
      have hsum_len : l.length / 2 + (l.length + 1) / 2 = l.length := by omega
      rw [hsum_len] at hm
      omega

/-- Monotonicity of `mergesortWorstCase`. -/
theorem mergesortWorstCase_mono : Monotone mergesortWorstCase := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases le_or_gt b 1 with hb1 | hb2
    · have ha1 : a ≤ 1 := le_trans hab hb1
      have hwa : mergesortWorstCase a = 0 := by rw [mergesortWorstCase]; simp [ha1]
      have hwb : mergesortWorstCase b = 0 := by rw [mergesortWorstCase]; simp [hb1]
      omega
    · rcases le_or_gt a 1 with ha1 | ha2
      · have hwa : mergesortWorstCase a = 0 := by rw [mergesortWorstCase]; simp [ha1]
        omega
      · rw [mergesortWorstCase_of_ge_two (by omega : 2 ≤ a),
            mergesortWorstCase_of_ge_two (by omega : 2 ≤ b)]
        have h1 : mergesortWorstCase (a / 2) ≤ mergesortWorstCase (b / 2) :=
          ih (b / 2) (by omega) (by omega)
        have h2 : mergesortWorstCase ((a + 1) / 2) ≤ mergesortWorstCase ((b + 1) / 2) :=
          ih ((b + 1) / 2) (by omega) (by omega)
        omega

/-- Exact power-of-two closed-form identity: `mergesortWorstCase (2^k) + 2^k = k * 2^k + 1`. -/
theorem mergesortWorstCase_two_pow_eq (k : ℕ) :
    mergesortWorstCase (2 ^ k) + 2 ^ k = k * 2 ^ k + 1 := by
  induction k with
  | zero =>
      simp [mergesortWorstCase_one]
  | succ k ih =>
      have hge2 : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [mergesortWorstCase_of_ge_two hge2]
      have hdiv1 : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [pow_succ]; omega
      have hdiv2 : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by
        rw [pow_succ]; omega
      rw [hdiv1, hdiv2]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hmul : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by
        rw [hpow]; ring
      omega

/-- Non-asymptotic `n ⌈log₂ n⌉` upper bound on top-down mergesort comparisons for all `n : ℕ`. -/
theorem mergesortWorstCase_le_mul_clog (n : ℕ) :
    mergesortWorstCase n ≤ n * Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · interval_cases n <;> simp [mergesortWorstCase_zero, mergesortWorstCase_one]
    · set k := Nat.clog 2 n
      have h1lt2 : 1 < 2 := by decide
      have hk_pos : 1 ≤ k := by
        dsimp [k]
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have hle1 : n ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow h1lt2).mp (by omega)
        omega
      have hn_le_pow : n ≤ 2 ^ k := Nat.le_pow_clog h1lt2 n
      have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
        ring
      have hhalf1 : n / 2 ≤ 2 ^ (k - 1) := by omega
      have hhalf2 : (n + 1) / 2 ≤ 2 ^ (k - 1) := by omega
      have hclog1 : Nat.clog 2 (n / 2) ≤ k - 1 :=
        (Nat.clog_le_iff_le_pow h1lt2).mpr hhalf1
      have hclog2 : Nat.clog 2 ((n + 1) / 2) ≤ k - 1 :=
        (Nat.clog_le_iff_le_pow h1lt2).mpr hhalf2
      rw [mergesortWorstCase_of_ge_two (by omega : 2 ≤ n)]
      have ih1 := ih (n / 2) (by omega)
      have ih2 := ih ((n + 1) / 2) (by omega)
      have hm1 : (n / 2) * Nat.clog 2 (n / 2) ≤ (n / 2) * (k - 1) :=
        Nat.mul_le_mul_left _ hclog1
      have hm2 : ((n + 1) / 2) * Nat.clog 2 ((n + 1) / 2) ≤ ((n + 1) / 2) * (k - 1) :=
        Nat.mul_le_mul_left _ hclog2
      have hcombine : (n / 2) * (k - 1) + ((n + 1) / 2) * (k - 1) = n * (k - 1) := by
        rw [← Nat.add_mul]
        have : n / 2 + (n + 1) / 2 = n := by omega
        rw [this]
      have hnk : n * (k - 1) + n = n * k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk_pos]
        rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Master non-asymptotic theorem for executable `mergesortCounted`: for every total transitive
order `r` and every list `l`, `mergesortCounted r l` outputs a `r`-sorted permutation of `l` using
at most `l.length * ⌈log₂ l.length⌉` element comparisons. -/
theorem mergesortCounted_full_spec [Std.Total r] [IsTrans α r] (l : List α) :
    (mergesortCounted r l).1.Perm l ∧
    (mergesortCounted r l).1.Pairwise r ∧
    (mergesortCounted r l).2 ≤ l.length * Nat.clog 2 l.length :=
  ⟨mergesortCounted_perm r l,
   mergesortCounted_pairwise r l,
   le_trans (mergesortCounted_comparisons_le_worstCase r l) (mergesortWorstCase_le_mul_clog l.length)⟩

end Mergesort

/-! ### 2. Instrumented Binary Search on Monotone Tables: Completeness & Exact Probe Bound -/

section BinarySearch

variable {α : Type*} [LinearOrder α]

/-- Auxiliary half-open interval `[lo, hi)` binary search on `f : Fin n → α`, counting 3-way
key probes against `target`. -/
def binarySearchLoop {n : ℕ} (f : Fin n → α) (target : α) (lo hi : ℕ) (hhi : hi ≤ n) :
    Option (Fin n) × ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    have hmid_lt : mid < hi := by omega
    have hmid_n : mid < n := lt_of_lt_of_le hmid_lt hhi
    let x := f ⟨mid, hmid_n⟩
    if x = target then
      (some ⟨mid, hmid_n⟩, 1)
    else if x < target then
      let res := binarySearchLoop f target (mid + 1) hi hhi
      (res.1, res.2 + 1)
    else
      let res := binarySearchLoop f target lo mid (le_of_lt hmid_n)
      (res.1, res.2 + 1)
  else
    (none, 0)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Top-level instrumented binary search over `f : Fin n → α`. -/
def binarySearchCounted {n : ℕ} (f : Fin n → α) (target : α) : Option (Fin n) × ℕ :=
  binarySearchLoop f target 0 n le_rfl

theorem binarySearchLoop_sound {n : ℕ} (f : Fin n → α) (target : α) :
    ∀ (lo hi : ℕ) (hhi : hi ≤ n) (i : Fin n),
      (binarySearchLoop f target lo hi hhi).1 = some i → f i = target := by
  intro lo hi
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    subst hlen
    intro hhi i hres
    rw [binarySearchLoop] at hres
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte] at hres
      by_cases heq : f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ = target
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
        subst hres; exact heq
      · simp only [heq, ↓reduceIte] at hres
        by_cases hlt_key : f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ < target
        · simp only [hlt_key, ↓reduceIte] at hres
          exact ih (hi - ((lo + hi) / 2 + 1)) (by omega) _ _ rfl hhi i hres
        · simp only [hlt_key, ↓reduceIte] at hres
          exact ih ((lo + hi) / 2 - lo) (by omega) _ _ rfl (by omega) i hres
    · simp only [hlt, ↓reduceDIte] at hres
      simp at hres

theorem binarySearchLoop_complete {n : ℕ} {f : Fin n → α} (hf : Monotone f) (target : α) :
    ∀ (lo hi : ℕ) (hhi : hi ≤ n),
      (binarySearchLoop f target lo hi hhi).1 = none →
      ∀ (i : Fin n), lo ≤ i.1 → i.1 < hi → f i ≠ target := by
  intro lo hi
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    subst hlen
    intro hhi hnone i hlo hihi
    rw [binarySearchLoop] at hnone
    have hlt : lo < hi := lt_of_le_of_lt hlo hihi
    simp only [hlt, ↓reduceDIte] at hnone
    by_cases heq : f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ = target
    · simp only [heq, ↓reduceIte] at hnone
      simp at hnone
    · simp only [heq, ↓reduceIte] at hnone
      by_cases hlt_key : f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ < target
      · simp only [hlt_key, ↓reduceIte] at hnone
        have hsub := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl hhi hnone
        rcases lt_or_ge i.1 ((lo + hi) / 2 + 1) with hi_le | hi_ge
        · have hle_mid : i ≤ ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          have hfi_le : f i ≤ f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ := hf hle_mid
          exact ne_of_lt (lt_of_le_of_lt hfi_le hlt_key)
        · exact hsub i hi_ge hihi
      · simp only [hlt_key, ↓reduceIte] at hnone
        have hgt_key : target < f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ :=
          lt_of_le_of_ne (not_lt.mp hlt_key) (Ne.symm heq)
        have hsub := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega) hnone
        rcases lt_or_ge i.1 ((lo + hi) / 2) with hi_lt | hi_ge
        · exact hsub i hlo hi_lt
        · have hge_mid : (⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ : Fin n) ≤ i :=
            Fin.mk_le_mk.mpr hi_ge
          have hfi_ge : f ⟨(lo + hi) / 2, lt_of_lt_of_le (by omega) hhi⟩ ≤ f i := hf hge_mid
          exact ne_of_gt (lt_of_lt_of_le hgt_key hfi_ge)

/-- Exponential range-halving probe bound: if `(hi - lo) < 2^k`, then `binarySearchLoop` performs
at most `k` probes. -/
theorem binarySearchLoop_probes_le_of_lt_two_pow {n : ℕ} (f : Fin n → α) (target : α) :
    ∀ (k lo hi : ℕ) (hhi : hi ≤ n),
      hi - lo < 2 ^ k → (binarySearchLoop f target lo hi hhi).2 ≤ k := by
  intro k
  induction k with
  | zero =>
      intro lo hi hhi hlt
      have hnot : ¬ (lo < hi) := by simp at hlt; omega
      rw [binarySearchLoop]
      simp [hnot]
  | succ k ih =>
      intro lo hi hhi hlt
      rw [binarySearchLoop]
      by_cases hlo : lo < hi
      · simp only [hlo, ↓reduceDIte]
        split_ifs with heq hlt_key
        · omega
        · have hsub : hi - ((lo + hi) / 2 + 1) < 2 ^ k := by
            rw [pow_succ] at hlt; omega
          have := ih ((lo + hi) / 2 + 1) hi hhi hsub
          omega
        · have hsub : (lo + hi) / 2 - lo < 2 ^ k := by
            rw [pow_succ] at hlt; omega
          have := ih lo ((lo + hi) / 2) (by omega) hsub
          omega
      · simp [hlo]

/-- Full correctness and exact worst-case logarithmic probe bound for `binarySearchCounted`:
for `n ≥ 1`, `binarySearchCounted` uses at most `⌊log₂ n⌋ + 1` probes (`= ⌈log₂ (n + 1)⌉`). -/
theorem binarySearchCounted_full_spec {n : ℕ} {f : Fin n → α} (hf : Monotone f)
    (target : α) :
    (∀ i, (binarySearchCounted f target).1 = some i → f i = target) ∧
    ((binarySearchCounted f target).1 = none → ∀ i, f i ≠ target) ∧
    (binarySearchCounted f target).2 ≤ (if n = 0 then 0 else Nat.log 2 n + 1) := by
  refine ⟨fun i h => binarySearchLoop_sound f target 0 n le_rfl i h,
    fun h i => binarySearchLoop_complete hf target 0 n le_rfl h i (Nat.zero_le _) i.2, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [binarySearchCounted, binarySearchLoop]
  · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)]
    apply binarySearchLoop_probes_le_of_lt_two_pow
    have h1lt2 : 1 < 2 := by decide
    simpa using Nat.lt_pow_succ_log_self h1lt2 n

end BinarySearch

/-! ### 3. Information-Theoretic Binary Decision-Tree Lower Bounds -/

section DecisionTreeLowerBounds

/-- Generic binary decision tree making adaptive `Query` tests and returning an `Outcome`. -/
inductive DecisionTree (Query Outcome : Type*)
  | leaf (out : Outcome) : DecisionTree Query Outcome
  | node (q : Query) (ifFalse ifTrue : DecisionTree Query Outcome) : DecisionTree Query Outcome

namespace DecisionTree

variable {Query Outcome : Type*}

/-- Worst-case query depth (height) of a binary decision tree. -/
def height : DecisionTree Query Outcome → ℕ
  | leaf _ => 0
  | node _ l r => max l.height r.height + 1

/-- Adaptive evaluation of a binary decision tree against an input oracle `Query → Bool`. -/
def eval (oracle : Query → Bool) : DecisionTree Query Outcome → Outcome
  | leaf out => out
  | node q l r => if oracle q then r.eval oracle else l.eval oracle

/-- Finset of all syntactic leaf outcomes reachable in `t`. -/
def leafOutcomes [DecidableEq Outcome] : DecisionTree Query Outcome → Finset Outcome
  | leaf out => {out}
  | node _ l r => l.leafOutcomes ∪ r.leafOutcomes

theorem eval_mem_leafOutcomes [DecidableEq Outcome] (oracle : Query → Bool) :
    ∀ (t : DecisionTree Query Outcome), t.eval oracle ∈ t.leafOutcomes
  | leaf out => Finset.mem_singleton_self out
  | node q l r => by
      simp only [eval, leafOutcomes]
      split_ifs
      · exact Finset.mem_union_right _ (eval_mem_leafOutcomes oracle r)
      · exact Finset.mem_union_left _ (eval_mem_leafOutcomes oracle l)

/-- Fundamental leaf-count upper bound: a binary decision tree of height `h` has at most `2^h`
distinct leaf outcomes. -/
theorem card_leafOutcomes_le_two_pow [DecidableEq Outcome] :
    ∀ (t : DecisionTree Query Outcome), t.leafOutcomes.card ≤ 2 ^ t.height
  | leaf out => by simp [leafOutcomes, height]
  | node q l r => by
      simp only [leafOutcomes, height]
      have hl : l.leafOutcomes.card ≤ 2 ^ max l.height r.height :=
        le_trans (card_leafOutcomes_le_two_pow l)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hr : r.leafOutcomes.card ≤ 2 ^ max l.height r.height :=
        le_trans (card_leafOutcomes_le_two_pow r)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have hcard_union : (l.leafOutcomes ∪ r.leafOutcomes).card ≤
          l.leafOutcomes.card + r.leafOutcomes.card := Finset.card_union_le _ _
      have hpow : 2 ^ (max l.height r.height + 1) =
          2 ^ max l.height r.height + 2 ^ max l.height r.height := by
        rw [pow_succ]; ring
      omega

/-- **Information-Theoretic Decision-Tree Master Lower Bound:**
If `t` assigns distinct outcomes to all input oracles in `S` (`Set.InjOn t.eval S`),
then `S.card ≤ 2 ^ t.height` and `Nat.clog 2 S.card ≤ t.height`. -/
theorem card_le_two_pow_height_of_injOn [DecidableEq Outcome]
    (t : DecisionTree Query Outcome) (S : Finset (Query → Bool))
    (hinj : Set.InjOn (fun ω => t.eval ω) (S : Set (Query → Bool))) :
    S.card ≤ 2 ^ t.height ∧ Nat.clog 2 S.card ≤ t.height := by
  have hcard : S.card ≤ 2 ^ t.height := by
    calc S.card = (S.image (fun ω => t.eval ω)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ t.leafOutcomes.card := by
          apply Finset.card_le_card
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨ω, _, rfl⟩
          exact eval_mem_leafOutcomes ω t
      _ ≤ 2 ^ t.height := card_leafOutcomes_le_two_pow t
  have h1lt2 : 1 < 2 := by decide
  exact ⟨hcard, (Nat.clog_le_iff_le_pow h1lt2).mpr hcard⟩

/-- Surjective variant: if every outcome in `[Fintype Outcome]` is realized by some oracle,
then `Fintype.card Outcome ≤ 2 ^ t.height` and `Nat.clog 2 (Fintype.card Outcome) ≤ t.height`. -/
theorem fintype_card_le_two_pow_height_of_surjective [Fintype Outcome] [DecidableEq Outcome]
    (t : DecisionTree Query Outcome)
    (hsurj : Function.Surjective (fun ω : Query → Bool => t.eval ω)) :
    Fintype.card Outcome ≤ 2 ^ t.height ∧ Nat.clog 2 (Fintype.card Outcome) ≤ t.height := by
  have hsub : (Finset.univ : Finset Outcome) ⊆ t.leafOutcomes := by
    intro y _
    obtain ⟨ω, rfl⟩ := hsurj y
    exact eval_mem_leafOutcomes ω t
  have hcard : Fintype.card Outcome ≤ 2 ^ t.height :=
    le_trans (Finset.card_le_card hsub) (card_leafOutcomes_le_two_pow t)
  have h1lt2 : 1 < 2 := by decide
  exact ⟨hcard, (Nat.clog_le_iff_le_pow h1lt2).mpr hcard⟩

end DecisionTree

/-- **Exact Optimality of Binary Search (`⌊log₂ n⌋ + 1` Probes):**
Any binary decision tree capable of producing all `n + 1` search outcomes in `Option (Fin n)`
(`some 0, ..., some (n - 1), none`) requires height at least `Nat.log 2 n + 1` for every `n ≥ 1`
— matching `binarySearchCounted_full_spec`'s upper bound to the exact integer. -/
theorem search_decision_tree_lower_bound {Query : Type*} {n : ℕ} (hn : 1 ≤ n)
    (t : DecisionTree Query (Option (Fin n)))
    (hsurj : Function.Surjective (fun ω : Query → Bool => t.eval ω)) :
    Nat.log 2 n + 1 ≤ t.height := by
  have h := (t.fintype_card_le_two_pow_height_of_surjective hsurj).1
  simp only [Fintype.card_option, Fintype.card_fin] at h
  by_contra hlt
  push Not at hlt
  have hpow_le : 2 ^ t.height ≤ 2 ^ Nat.log 2 n :=
    Nat.pow_le_pow_right (by omega) (by omega : t.height ≤ Nat.log 2 n)
  have hlog_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Elementary half-product factorial lower bound: `(n / 2) ^ (n - n / 2) ≤ n!`. -/
theorem half_pow_le_factorial (n : ℕ) :
    (n / 2) ^ (n - n / 2) ≤ Nat.factorial n := by
  have hstep : ∀ k m : ℕ, k ≤ m → k ^ (m - k) ≤ Nat.factorial m := by
    -- Stronger tail-product induction: `k ^ (m - k) * k! ≤ m!`
    suffices haux : ∀ k m : ℕ, k ≤ m → k ^ (m - k) * Nat.factorial k ≤ Nat.factorial m by
      intro k m hkm
      calc k ^ (m - k) = k ^ (m - k) * 1 := (mul_one _).symm
        _ ≤ k ^ (m - k) * Nat.factorial k :=
            Nat.mul_le_mul_left _ (Nat.one_le_of_lt (Nat.factorial_pos k))
        _ ≤ Nat.factorial m := haux k m hkm
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ j hkj ih =>
        have hsub : j + 1 - k = (j - k) + 1 := Nat.succ_sub hkj
        rw [hsub, pow_succ, Nat.factorial_succ]
        calc k ^ (j - k) * k * Nat.factorial k
            = k * (k ^ (j - k) * Nat.factorial k) := by ring
          _ ≤ (j + 1) * Nat.factorial j :=
              Nat.mul_le_mul (by omega) ih
  exact hstep (n / 2) n (Nat.div_le_self n 2)

/-- **Comparison-Sorting Information-Theoretic `Ω(n log n)` Lower Bound:**
Any binary comparison tree capable of distinguishing all `n!` permutations of `Fin n` has:
1. `n! ≤ 2 ^ t.height` (`Nat.clog 2 n! ≤ t.height`), and
2. `(n - n / 2) * Nat.log 2 (n / 2) ≤ t.height` (`≥ ⌈n / 2⌉ ⌊log₂ ⌊n / 2⌋⌋`), establishing
   asymptotic `Θ(n log n)` optimality of `mergesortCounted`. -/
theorem comparison_sorting_decision_tree_lower_bound {Query : Type*} (n : ℕ)
    (t : DecisionTree Query (Equiv.Perm (Fin n)))
    (hsurj : Function.Surjective (fun ω : Query → Bool => t.eval ω)) :
    Nat.factorial n ≤ 2 ^ t.height ∧
    Nat.clog 2 (Nat.factorial n) ≤ t.height ∧
    (n - n / 2) * Nat.log 2 (n / 2) ≤ t.height := by
  have ⟨hcard, hclog⟩ := t.fintype_card_le_two_pow_height_of_surjective hsurj
  rw [Fintype.card_perm, Fintype.card_fin] at hcard hclog
  refine ⟨hcard, hclog, ?_⟩
  rcases lt_or_ge n 2 with hn2 | hn2
  · have : n / 2 = 0 := by omega
    simp [this]
  · have hpow_log : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    have hpow_mul : 2 ^ ((n - n / 2) * Nat.log 2 (n / 2)) ≤ 2 ^ t.height := by
      calc 2 ^ ((n - n / 2) * Nat.log 2 (n / 2))
          = (2 ^ Nat.log 2 (n / 2)) ^ (n - n / 2) := by rw [mul_comm, pow_mul]
        _ ≤ (n / 2) ^ (n - n / 2) := Nat.pow_le_pow_left hpow_log _
        _ ≤ Nat.factorial n := half_pow_le_factorial n
        _ ≤ 2 ^ t.height := hcard
    have h1lt2 : 1 < 2 := by decide
    exact (Nat.pow_le_pow_iff_right h1lt2).mp hpow_mul

end DecisionTreeLowerBounds

end AlgoTheorems
