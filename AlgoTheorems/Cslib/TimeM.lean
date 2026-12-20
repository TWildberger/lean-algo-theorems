/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import AlgoTheorems.SortingAndComparisonBounds
public import AlgoTheorems.AmortizedAndGraphAlgorithms

/-!
# `CSLib`-Compatible Monadic Time/Cost Interface (`TimeM`)

Provides a drop-in monadic complexity-tracking wrapper matching `leanprover/cslib`'s
`Cslib.Algorithms.Lean.TimeM` (`ret : α`, `time : T`, `tick`, `LawfulMonad` over `[AddMonoid T]`),
together with zero-overhead bridges to the verified algorithms in
`AlgoTheorems.SortingAndComparisonBounds` and `AlgoTheorems.AmortizedAndGraphAlgorithms`.
-/

@[expose] public section

namespace AlgoTheorems.Cslib

universe u v

/-- Computation returning a pure value `ret : α` alongside accumulated resource cost `time : T`
(matching `Cslib.Algorithms.Lean.TimeM`). -/
@[ext]
structure TimeM (T : Type u) (α : Type v) where
  /-- Pure return value of the computation. -/
  ret : α
  /-- Accumulated execution/comparison cost. -/
  time : T
  deriving DecidableEq, Repr

namespace TimeM

section Basic

variable {T : Type u}

/-- Record cost `c : T` with unit return value. -/
def tick (c : T) : TimeM T PUnit :=
  ⟨PUnit.unit, c⟩

@[simp]
theorem ret_tick (c : T) : (tick c).ret = PUnit.unit := rfl

@[simp]
theorem time_tick (c : T) : (tick c).time = c := rfl

/-- Convert an instrumented `(value, cost)` pair into `TimeM T α`. -/
def ofPair {α : Type v} (p : α × T) : TimeM T α :=
  ⟨p.1, p.2⟩

/-- Extract the underlying `(value, cost)` pair from `TimeM T α`. -/
def toPair {α : Type v} (m : TimeM T α) : α × T :=
  (m.ret, m.time)

@[simp]
theorem toPair_ofPair {α : Type v} (p : α × T) : (ofPair p).toPair = p := rfl

@[simp]
theorem ofPair_toPair {α : Type v} (m : TimeM T α) : ofPair m.toPair = m := rfl

end Basic

section AddZeroClass

variable {T : Type u} [AddZeroClass T]

/-- Return a value with zero cost. -/
def pure {α : Type v} (a : α) : TimeM T α :=
  ⟨a, 0⟩

/-- Sequential composition accumulating execution costs via `+`. -/
def bind {α β : Type v} (m : TimeM T α) (f : α → TimeM T β) : TimeM T β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

instance : Monad (TimeM.{u, v} T) where
  pure := TimeM.pure
  bind := TimeM.bind

@[simp]
theorem ret_pure {α : Type v} (a : α) : (Pure.pure a : TimeM T α).ret = a := rfl

@[simp]
theorem time_pure {α : Type v} (a : α) : (Pure.pure a : TimeM T α).time = 0 := rfl

@[simp]
theorem ret_bind {α β : Type v} (m : TimeM T α) (f : α → TimeM T β) :
    (m >>= f).ret = (f m.ret).ret := rfl

@[simp]
theorem time_bind {α β : Type v} (m : TimeM T α) (f : α → TimeM T β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl

end AddZeroClass

instance {T : Type u} [AddMonoid T] : LawfulMonad (TimeM.{u, v} T) :=
  LawfulMonad.mk'
    (id_map := fun x => by ext <;> simp [Functor.map, TimeM.bind, TimeM.pure])
    (pure_bind := fun x f => by ext <;> simp [Bind.bind, Pure.pure, TimeM.bind, TimeM.pure])
    (bind_assoc := fun x f g => by ext <;> simp [Bind.bind, TimeM.bind, add_assoc])

/-! ### `TimeM ℕ` Wrappers & Full Specifications for `AlgoTheorems` Algorithms -/

/-- `TimeM ℕ` top-down mergesort tracking exact element comparisons. -/
def mergesortTimed {α : Type*} (r : α → α → Prop) [DecidableRel r] (l : List α) :
    TimeM ℕ (List α) :=
  ofPair (mergesortCounted r l)

theorem mergesortTimed_spec {α : Type*} (r : α → α → Prop) [DecidableRel r]
    [Std.Total r] [IsTrans α r] (l : List α) :
    (mergesortTimed r l).ret.Perm l ∧
    (mergesortTimed r l).ret.Pairwise r ∧
    (mergesortTimed r l).time ≤ mergesortWorstCase l.length ∧
    (mergesortTimed r l).time ≤ l.length * Nat.clog 2 l.length :=
  ⟨mergesortCounted_perm r l,
   mergesortCounted_pairwise r l,
   mergesortCounted_comparisons_le_worstCase r l,
   (mergesortCounted_full_spec r l).2.2⟩

/-- `TimeM ℕ` binary search tracking exact table probes. -/
def binarySearchTimed {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α) (target : α) :
    TimeM ℕ (Option (Fin n)) :=
  ofPair (binarySearchCounted f target)

theorem binarySearchTimed_spec {α : Type*} [LinearOrder α] {n : ℕ} {f : Fin n → α}
    (hf : Monotone f) (target : α) :
    (∀ i, (binarySearchTimed f target).ret = some i → f i = target) ∧
    ((binarySearchTimed f target).ret = none → ∀ i, f i ≠ target) ∧
    (binarySearchTimed f target).time ≤ (if n = 0 then 0 else Nat.log 2 n + 1) :=
  binarySearchCounted_full_spec hf target

/-- `TimeM ℕ` dynamic array `push` tracking exact element writes/copies. -/
def dynArrayPushTimed (a : DynArray) : TimeM ℕ DynArray :=
  ofPair (DynArray.push a)

theorem dynArrayPushTimed_amortized_eq_three {a : DynArray} (hv : DynArray.Valid a) :
    ((dynArrayPushTimed a).time : ℤ) +
      DynArray.potential (dynArrayPushTimed a).ret - DynArray.potential a = 3 :=
  DynArray.push_amortized_cost_eq_three hv

/-- `TimeM ℕ` binary counter increment tracking exact bit flips. -/
def bitCounterIncTimed (bs : List Bool) : TimeM ℕ (List Bool) :=
  ofPair (BitCounter.incCounted bs)

theorem bitCounterIncTimed_spec (bs : List Bool) :
    BitCounter.val (bitCounterIncTimed bs).ret = BitCounter.val bs + 1 ∧
    (bitCounterIncTimed bs).time + BitCounter.popcount (bitCounterIncTimed bs).ret =
      BitCounter.popcount bs + 2 :=
  ⟨BitCounter.val_incCounted bs, BitCounter.incCounted_flips_add_popcount bs⟩

/-- `TimeM ℕ` Banker's two-stack FIFO queue `dequeue`. -/
def twoStackDequeueTimed {α : Type*} (q : TwoStackQueue α) :
    TimeM ℕ (Option α × TwoStackQueue α) :=
  let d := q.dequeue
  ⟨(d.1, d.2.1), d.2.2⟩

theorem twoStackDequeueTimed_spec {α : Type*} (q : TwoStackQueue α) :
    (twoStackDequeueTimed q).ret.1 = q.toList.head? ∧
    (twoStackDequeueTimed q).ret.2.toList = q.toList.tail ∧
    ((twoStackDequeueTimed q).time : ℤ) +
      (twoStackDequeueTimed q).ret.2.potential - q.potential ≤ 1 :=
  ⟨(q.dequeue_spec).1, (q.dequeue_spec).2, q.dequeue_amortized_cost_le_one⟩

end TimeM

/-! ### Zero-Smuggling `OracleProg` ↔ `DecisionTree` Lower-Bound Bridge (`TimeM` Soundness)

In unrestricted `TimeM ℕ`, a caller could wrap an un-ticked pure helper inside `TimeM.pure` to
evade cost accounting. By typing comparison/probe algorithms in the free ticked query monad
`OracleProg Query Outcome` — where every oracle inspection occurs through `queryTick`, charging
`1` unit in `TimeM ℕ` — we prove constructively inside stock Lean 4 types that **any** `OracleProg`
running in worst-case `TimeM` time `≤ B` reifies into an observationally equivalent consistent
`DecisionTree` of height `≤ B`, transferring all information-theoretic lower bounds directly to
`TimeM ℕ` execution time. -/

/-- Free query program interacting with an input oracle exclusively via 1-tick `queryTick` steps. -/
inductive OracleProg (Query Outcome : Type*)
  | pure (out : Outcome) : OracleProg Query Outcome
  | queryTick (q : Query) (next : Bool → OracleProg Query Outcome) : OracleProg Query Outcome

namespace OracleProg

variable {Query Outcome : Type*}

/-- Execute an `OracleProg` against an oracle `ω : Query → Bool` inside `TimeM ℕ`, charging
`1` tick per `queryTick`. -/
def runTimed (ω : Query → Bool) : OracleProg Query Outcome → TimeM ℕ Outcome
  | pure out => ⟨out, 0⟩
  | queryTick q next =>
      let res := (next (ω q)).runTimed ω
      ⟨res.ret, res.time + 1⟩

/-- Lookup a previously answered query in a path assignment list. -/
def envLookup [DecidableEq Query] (q : Query) : List (Query × Bool) → Option Bool
  | [] => none
  | (q', b) :: rest => if q = q' then some b else envLookup q rest

/-- Consistency of an oracle `ω` with all recorded `(query, answer)` pairs in `env`. -/
def envConsistent [DecidableEq Query] (ω : Query → Bool) (env : List (Query × Bool)) : Prop :=
  ∀ q b, envLookup q env = some b → ω q = b

/-- Canonical concrete oracle realizing `env` (defaulting unseen queries to `false`). -/
def envOracle [DecidableEq Query] (env : List (Query × Bool)) (q : Query) : Bool :=
  (envLookup q env).getD false

lemma envConsistent_nil [DecidableEq Query] (ω : Query → Bool) :
    envConsistent ω ([] : List (Query × Bool)) := by
  intro q b h
  simp [envLookup] at h

lemma envConsistent_envOracle [DecidableEq Query] (env : List (Query × Bool)) :
    envConsistent (envOracle env) env := by
  intro q b h
  simp [envOracle, h]

lemma envConsistent_cons_of_eq [DecidableEq Query] {ω : Query → Bool}
    {env : List (Query × Bool)} {q₀ : Query} {b₀ : Bool}
    (hω : ω q₀ = b₀) (hcons : envConsistent ω env) :
    envConsistent ω ((q₀, b₀) :: env) := by
  intro q b hlook
  dsimp [envLookup] at hlook
  split_ifs at hlook with hq
  · subst hq
    simp only [Option.some.injEq] at hlook
    rw [← hlook, hω]
  · exact hcons q b hlook

lemma envConsistent_uncons_of_none [DecidableEq Query] {ω : Query → Bool}
    {env : List (Query × Bool)} {q₀ : Query} {b₀ : Bool}
    (hnone : envLookup q₀ env = none)
    (hcons : envConsistent ω ((q₀, b₀) :: env)) :
    ω q₀ = b₀ ∧ envConsistent ω env := by
  refine ⟨?_, ?_⟩
  · apply hcons q₀ b₀
    simp [envLookup]
  · intro q b hq
    have hne : q ≠ q₀ := by
      intro heq
      subst heq
      rw [hnone] at hq
      simp at hq
    apply hcons q b
    simp [envLookup, hne, hq]

/-- Reify an `OracleProg` into a consistent `DecisionTree`, pruning redundant repeat queries along
each root-to-leaf path so every syntactic path is realizable by an actual oracle `ω`. -/
def toPrunedTree [DecidableEq Query] (env : List (Query × Bool)) :
    OracleProg Query Outcome → DecisionTree Query Outcome
  | pure out => DecisionTree.leaf out
  | queryTick q next =>
      match envLookup q env with
      | some b => (next b).toPrunedTree env
      | none =>
          DecisionTree.node q
            ((next false).toPrunedTree ((q, false) :: env))
            ((next true).toPrunedTree ((q, true) :: env))

lemma eval_toPrunedTree_of_consistent [DecidableEq Query] :
    ∀ (p : OracleProg Query Outcome) (env : List (Query × Bool)) (ω : Query → Bool),
      envConsistent ω env →
      (p.toPrunedTree env).eval ω = (p.runTimed ω).ret
  | pure out, _, _, _ => rfl
  | queryTick q next, env, ω, hcons => by
      rw [toPrunedTree, runTimed]
      cases hlook : envLookup q env with
      | some b =>
          dsimp only
          have hω : ω q = b := hcons q b hlook
          rw [hω]
          exact eval_toPrunedTree_of_consistent (next b) env ω hcons
      | none =>
          dsimp [DecisionTree.eval]
          cases hω : ω q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact eval_toPrunedTree_of_consistent (next false) ((q, false) :: env) ω
              (envConsistent_cons_of_eq hω hcons)
          · simp only [↓reduceIte]
            exact eval_toPrunedTree_of_consistent (next true) ((q, true) :: env) ω
              (envConsistent_cons_of_eq hω hcons)

lemma height_toPrunedTree_le [DecidableEq Query] :
    ∀ (p : OracleProg Query Outcome) (env : List (Query × Bool)) (B : ℕ),
      (∀ ω : Query → Bool, envConsistent ω env → (p.runTimed ω).time ≤ B) →
      (p.toPrunedTree env).height ≤ B
  | pure out, _, _, _ => by simp [toPrunedTree, DecisionTree.height]
  | queryTick q next, env, B, hbound => by
      rw [toPrunedTree]
      cases hlook : envLookup q env with
      | some b =>
          dsimp only
          apply height_toPrunedTree_le (next b) env B
          intro ω hcons
          have hω : ω q = b := hcons q b hlook
          have hstep := hbound ω hcons
          rw [runTimed] at hstep
          dsimp only at hstep
          rw [hω] at hstep
          omega
      | none =>
          dsimp only
          have hB_pos : 1 ≤ B := by
            let ω₀ := envOracle ((q, false) :: env)
            have ⟨_, hω₀_env⟩ :=
              envConsistent_uncons_of_none hlook (envConsistent_envOracle ((q, false) :: env))
            have hstep := hbound ω₀ hω₀_env
            rw [runTimed] at hstep
            dsimp only at hstep
            omega
          have hleft : ((next false).toPrunedTree ((q, false) :: env)).height ≤ B - 1 := by
            apply height_toPrunedTree_le (next false) ((q, false) :: env) (B - 1)
            intro ω hcons_f
            have ⟨hω_q, hω_env⟩ := envConsistent_uncons_of_none hlook hcons_f
            have hstep := hbound ω hω_env
            rw [runTimed] at hstep
            dsimp only at hstep
            rw [hω_q] at hstep
            omega
          have hright : ((next true).toPrunedTree ((q, true) :: env)).height ≤ B - 1 := by
            apply height_toPrunedTree_le (next true) ((q, true) :: env) (B - 1)
            intro ω hcons_t
            have ⟨hω_q, hω_env⟩ := envConsistent_uncons_of_none hlook hcons_t
            have hstep := hbound ω hω_env
            rw [runTimed] at hstep
            dsimp only at hstep
            rw [hω_q] at hstep
            omega
          dsimp [DecisionTree.height]
          have : max ((next false).toPrunedTree ((q, false) :: env)).height
              ((next true).toPrunedTree ((q, true) :: env)).height ≤ B - 1 :=
            max_le hleft hright
          omega

/-- **Zero-Smuggling `TimeM` → `DecisionTree` Reification Theorem:**
Every `p : OracleProg Query Outcome` running in worst-case `TimeM ℕ` cost `≤ B` across all oracles
induces an observationally identical `DecisionTree` (`p.toPrunedTree []`) of height `≤ B`. -/
theorem toDecisionTree_sound_and_height_le [DecidableEq Query]
    (p : OracleProg Query Outcome) {B : ℕ}
    (hB : ∀ ω : Query → Bool, (p.runTimed ω).time ≤ B) :
    (∀ ω : Query → Bool, (p.toPrunedTree []).eval ω = (p.runTimed ω).ret) ∧
    (p.toPrunedTree []).height ≤ B :=
  ⟨fun ω => eval_toPrunedTree_of_consistent p [] ω (envConsistent_nil ω),
   height_toPrunedTree_le p [] B (fun ω _ => hB ω)⟩

/-- **`TimeM` Search Optimality Lower Bound (Zero Unticked-Helper Escape):**
Any `OracleProg` capable of returning all `n + 1` outcomes of `Option (Fin n)` (`n ≥ 1`) must incur
at least `Nat.log 2 n + 1` ticks on some adversarial input oracle `ω` — matching
`binarySearchTimed_spec` to the exact single probe. -/
theorem search_timeM_lower_bound [DecidableEq Query] {n : ℕ} (hn : 1 ≤ n)
    (p : OracleProg Query (Option (Fin n)))
    (hsurj : Function.Surjective (fun ω : Query → Bool => (p.runTimed ω).ret)) :
    ∃ ω : Query → Bool, Nat.log 2 n + 1 ≤ (p.runTimed ω).time := by
  by_contra hlt
  push Not at hlt
  have hB : ∀ ω : Query → Bool, (p.runTimed ω).time ≤ Nat.log 2 n :=
    fun ω => Nat.le_of_lt_succ (hlt ω)
  obtain ⟨heval, hheight⟩ := p.toDecisionTree_sound_and_height_le hB
  have hsurj_tree : Function.Surjective (fun ω : Query → Bool => (p.toPrunedTree []).eval ω) := by
    intro y
    obtain ⟨ω, rfl⟩ := hsurj y
    exact ⟨ω, heval ω⟩
  have hlb := search_decision_tree_lower_bound hn (p.toPrunedTree []) hsurj_tree
  omega

/-- **`TimeM` Comparison-Sorting `Ω(n log n)` Lower Bound (Zero Unticked-Helper Escape):**
Any `OracleProg` capable of distinguishing all `n!` permutations in `Equiv.Perm (Fin n)` must incur
at least `max (Nat.clog 2 n!) ((n - n / 2) * Nat.log 2 (n / 2))` ticks on some adversarial input
oracle `ω`. -/
theorem sorting_timeM_lower_bound [DecidableEq Query] (n : ℕ)
    (p : OracleProg Query (Equiv.Perm (Fin n)))
    (hsurj : Function.Surjective (fun ω : Query → Bool => (p.runTimed ω).ret)) :
    ∃ ω : Query → Bool,
      Nat.clog 2 (Nat.factorial n) ≤ (p.runTimed ω).time ∧
      (n - n / 2) * Nat.log 2 (n / 2) ≤ (p.runTimed ω).time := by
  let L := max (Nat.clog 2 (Nat.factorial n)) ((n - n / 2) * Nat.log 2 (n / 2))
  rcases eq_or_ne L 0 with hL0 | hLpos
  · refine ⟨fun _ => false, ?_, ?_⟩
    · have : Nat.clog 2 (Nat.factorial n) ≤ L := le_max_left _ _
      omega
    · have : (n - n / 2) * Nat.log 2 (n / 2) ≤ L := le_max_right _ _
      omega
  · have hge1 : 1 ≤ L := Nat.pos_of_ne_zero hLpos
    suffices hex : ∃ ω : Query → Bool, L ≤ (p.runTimed ω).time by
      obtain ⟨ω, hω⟩ := hex
      exact ⟨ω, le_trans (le_max_left _ _) hω, le_trans (le_max_right _ _) hω⟩
    by_contra hlt
    push Not at hlt
    have hB : ∀ ω : Query → Bool, (p.runTimed ω).time ≤ L - 1 :=
      fun ω => by have := hlt ω; omega
    obtain ⟨heval, hheight⟩ := p.toDecisionTree_sound_and_height_le hB
    have hsurj_tree :
        Function.Surjective (fun ω : Query → Bool => (p.toPrunedTree []).eval ω) := by
      intro y
      obtain ⟨ω, rfl⟩ := hsurj y
      exact ⟨ω, heval ω⟩
    obtain ⟨_, h1, h2⟩ :=
      comparison_sorting_decision_tree_lower_bound n (p.toPrunedTree []) hsurj_tree
    have hL_le : L ≤ (p.toPrunedTree []).height := max_le h1 h2
    omega

end OracleProg

end AlgoTheorems.Cslib
