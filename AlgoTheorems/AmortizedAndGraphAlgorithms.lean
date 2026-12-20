/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.WithBot
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Amortized Data-Structure Complexity (Tarjan's Potential Method) & Bellman–Ford DP Shortest Paths

This module formalizes two foundational pillars of algorithm analysis:

1. **Tarjan's Potential Method & Canonical Amortized Data Structures:**
   * `potential_method_exact_telescope` & `potential_method_amortized_bound`: General telescoping
     identities `∑_{t < m} c_t + Φ(s_m) - Φ(s_0) = ∑_{t < m} ĉ_t` and `O(1)` amortized sequence
     bounds.
   * **Dynamic Array Table Doubling (`DynArray.push`):** Exact potential invariant
     `Φ(a) = 2 * size - cap + 1 ≥ 0` proving that *every* `push` (both `O(1)` fast-path and `O(n)`
     capacity-doubling reallocation) has **exact amortized cost `= 3`**, so `m` pushes from `(0, 1)`
     incur total actual cost `≤ 3 * m` (`totalCost + Φ(s_m) = 3 * m`).
   * **Binary Counter Increment (`BitCounter.incCounted`):** Proves exact numerical semantics
     `val (inc bs).1 = val bs + 1` and exact step conservation
     `flips + popcount(next) = popcount(curr) + 2`, yielding the exact `m`-step closed-form identity
     `totalFlips m + popcount (counterState m) = 2 * m` (`totalFlips m ≤ 2 * m`).
   * **Banker's Two-Stack FIFO Queue (`TwoStackQueue`):** Proves exact observational equivalence with
     `List α` (`enqueue` appends, `dequeue` pops head/tail via lazy reversal) and proves via
     `Φ(q) = q.back.length` that any sequence of `m` queue operations takes total work `≤ 2 * m`.

2. **Bellman–Ford Dynamic Programming Shortest Paths & Negative-Cycle Detection (`BellmanFord`):**
   * Formalizes directed weighted graphs (`WeightedEdge V`, `IsWalk edges u v es`) with `WithTop ℤ`
     distances and synchronous edge-relaxation pass `bfStep`.
   * **Realizability Soundness (`bfIter_sound`):** Every finite estimate `bfIter edges s k v = ↑d`
     is witnessed by an actual directed walk `es` from `s` to `v` with `es.length ≤ k` and
     `walkWeight es ≤ d`.
   * **`k`-Hop DP Optimality (`bfIter_le_walk_of_length_le`):** `bfIter edges s k v ≤ ↑(walkWeight es)`
     for every valid walk `es` from `s` to `v` of length `≤ k`.
   * **Pigeonhole Cycle-Pruning Theorem (`walk_compress_of_noNegativeCycles`):** Under
     `NoNegativeCycles edges`, every walk compresses to a simple-length bound
     `es'.length + 1 ≤ Fintype.card V` (`es'.length ≤ |V| - 1`) without increasing weight.
   * **`|V| - 1` Exact Shortest-Path Convergence & `|V|`-th Pass Negative-Cycle Certificate:**
     Under `NoNegativeCycles edges`, `bfIter edges s (|V| - 1)` achieves global shortest-walk
     optimality across walks of *arbitrary* length and reaches an exact fixed point
     (`bfIter edges s |V| = bfIter edges s (|V| - 1)`); contrapositively, any strict improvement on
     pass `|V|` certifies the existence of a negative-weight directed cycle.
-/

@[expose] public section

open scoped BigOperators

namespace AlgoTheorems

/-! ### 1. Tarjan's Potential-Method Master Theorem -/

section PotentialMethod

/-- Exact telescoping identity for Tarjan's potential method over `m` state transitions:
`∑_{t < m} c_t + Φ(s_m) - Φ(s_0) = ∑_{t < m} (c_t + Φ(s_{t + 1}) - Φ(s_t))`. -/
theorem potential_method_exact_telescope {State : Type*}
    (s : ℕ → State) (c : ℕ → ℤ) (Φ : State → ℤ) (m : ℕ) :
    (∑ t ∈ Finset.range m, c t) + Φ (s m) - Φ (s 0) =
      ∑ t ∈ Finset.range m, (c t + Φ (s (t + 1)) - Φ (s t)) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- Tarjan's Potential-Method Amortized Upper Bound: if `Φ(s_0) ≤ Φ(s_m)` and each step's
amortized cost `c_t + Φ(s_{t+1}) - Φ(s_t)` is at most `A`, then `∑_{t < m} c_t ≤ m * A`. -/
theorem potential_method_amortized_bound {State : Type*}
    (s : ℕ → State) (c : ℕ → ℤ) (Φ : State → ℤ) (A : ℤ) (m : ℕ)
    (hΦ : Φ (s 0) ≤ Φ (s m))
    (hstep : ∀ t < m, c t + Φ (s (t + 1)) - Φ (s t) ≤ A) :
    ∑ t ∈ Finset.range m, c t ≤ (m : ℤ) * A := by
  have htel := potential_method_exact_telescope s c Φ m
  have hsum : ∀ n, (∀ t < n, c t + Φ (s (t + 1)) - Φ (s t) ≤ A) →
      ∑ t ∈ Finset.range n, (c t + Φ (s (t + 1)) - Φ (s t)) ≤ (n : ℤ) * A := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
        intro hs
        rw [Finset.sum_range_succ]
        have hk := hs k (Nat.lt_succ_self k)
        have ih' := ih (fun t ht => hs t (Nat.lt_succ_of_lt ht))
        push_cast
        linarith
  have hsum_m := hsum m hstep
  linarith

end PotentialMethod

/-! ### 2. Dynamic Array Table Doubling (`O(1)` Amortized Push) -/

section DynamicArray

/-- State of a dynamically resizing array (`size` elements stored in capacity `cap`). -/
structure DynArray where
  size : ℕ
  cap : ℕ
  deriving DecidableEq, Repr

namespace DynArray

/-- Initial empty dynamic array with capacity `1`. -/
def init : DynArray := ⟨0, 1⟩

/-- Structural invariant of a dynamic array under doubling reallocation. -/
def Valid (a : DynArray) : Prop :=
  1 ≤ a.cap ∧ a.size ≤ a.cap ∧ a.cap ≤ 2 * a.size + 1

/-- Push one element: fast path costs `1` write; full array doubles capacity, copies `a.size`
elements, and writes the new element (actual cost `a.size + 1`). -/
def push (a : DynArray) : DynArray × ℕ :=
  if a.size < a.cap then
    (⟨a.size + 1, a.cap⟩, 1)
  else
    (⟨a.size + 1, 2 * a.cap⟩, a.size + 1)

/-- Potential function `Φ(a) = 2 * size - cap + 1` (`Φ(init) = 0`, `Φ(a) ≥ 0` on all `Valid` states). -/
def potential (a : DynArray) : ℤ :=
  2 * (a.size : ℤ) - (a.cap : ℤ) + 1

theorem valid_init : Valid init := by
  simp [Valid, init]

theorem potential_init : potential init = 0 := by
  simp [potential, init]

theorem potential_nonneg_of_valid {a : DynArray} (hv : Valid a) : 0 ≤ potential a := by
  rcases hv with ⟨_, _, h3⟩
  dsimp [potential]
  omega

theorem valid_push {a : DynArray} (hv : Valid a) : Valid (push a).1 := by
  rcases hv with ⟨hc1, hle, hcap⟩
  dsimp [push, Valid]
  split_ifs with hlt <;> dsimp only
  · refine ⟨hc1, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega⟩

/-- Every `push` on a `Valid` dynamic array — whether fast-path or `O(n)` resize — has
**exact amortized cost equal to `3`**. -/
theorem push_amortized_cost_eq_three {a : DynArray} (hv : Valid a) :
    ((push a).2 : ℤ) + potential (push a).1 - potential a = 3 := by
  rcases hv with ⟨_, hle, _⟩
  dsimp [push, potential]
  split_ifs with hlt
  · push_cast; ring
  · have heq : a.size = a.cap := by omega
    rw [heq]
    push_cast; ring

/-- State and cumulative actual work after `m` consecutive `push` operations from `init`. -/
def runPushes : ℕ → DynArray × ℕ
  | 0 => (init, 0)
  | m + 1 =>
      let prev := runPushes m
      let step := push prev.1
      (step.1, prev.2 + step.2)

theorem runPushes_valid (m : ℕ) : Valid (runPushes m).1 := by
  induction m with
  | zero => exact valid_init
  | succ k ih => exact valid_push ih

/-- Exact `m`-push conservation law and `3m` worst-case total cost bound for dynamic array
table doubling. -/
theorem runPushes_exact_and_amortized_bound (m : ℕ) :
    ((runPushes m).2 : ℤ) + potential (runPushes m).1 = 3 * (m : ℤ) ∧
    (runPushes m).2 ≤ 3 * m := by
  have hexact : ((runPushes m).2 : ℤ) + potential (runPushes m).1 = 3 * (m : ℤ) := by
    induction m with
    | zero => simp [runPushes, potential_init]
    | succ k ih =>
        have hstep := push_amortized_cost_eq_three (runPushes_valid k)
        dsimp [runPushes]
        linarith
  refine ⟨hexact, ?_⟩
  have hΦ_nonneg : 0 ≤ potential (runPushes m).1 :=
    potential_nonneg_of_valid (runPushes_valid m)
  have hle_int : ((runPushes m).2 : ℤ) ≤ 3 * (m : ℤ) := by linarith
  exact_mod_cast hle_int

end DynArray

end DynamicArray

/-! ### 3. Binary Counter Increment (`2m - popcount` Exact Bit-Flip Identity) -/

section BinaryCounter

namespace BitCounter

/-- Little-endian binary representation value (`LSB` at head). -/
def val : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * val bs

/-- Number of `true` (`1`) bits in the counter (the potential function `Φ`). -/
def popcount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcount bs

/-- Increment a little-endian binary counter while counting the exact number of bit flips. -/
def incCounted : List Bool → List Bool × ℕ
  | [] => ([true], 1)
  | false :: bs => (true :: bs, 1)
  | true :: bs =>
      let res := incCounted bs
      (false :: res.1, res.2 + 1)

theorem val_incCounted : ∀ (bs : List Bool), val (incCounted bs).1 = val bs + 1
  | [] => rfl
  | false :: bs => by simp [incCounted, val]; omega
  | true :: bs => by
      have ih := val_incCounted bs
      simp only [incCounted, val, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Exact potential conservation identity on every binary increment:
`flips + popcount(next) = popcount(curr) + 2`. -/
theorem incCounted_flips_add_popcount :
    ∀ (bs : List Bool),
      (incCounted bs).2 + popcount (incCounted bs).1 = popcount bs + 2
  | [] => rfl
  | false :: bs => by simp [incCounted, popcount]; omega
  | true :: bs => by
      have ih := incCounted_flips_add_popcount bs
      simp only [incCounted, popcount, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Execute `m` increments starting from `[]` (`0`), accumulating total bit flips. -/
def runIncrements : ℕ → List Bool × ℕ
  | 0 => ([], 0)
  | m + 1 =>
      let prev := runIncrements m
      let step := incCounted prev.1
      (step.1, prev.2 + step.2)

/-- Exact closed-form theorem for `m` binary counter increments:
1. Numerical correctness: `val (runIncrements m).1 = m`;
2. Exact bit-flip conservation: `totalFlips m + popcount(state_m) = 2 * m`;
3. `O(1)` amortized bound: `totalFlips m ≤ 2 * m`. -/
theorem runIncrements_full_spec (m : ℕ) :
    val (runIncrements m).1 = m ∧
    (runIncrements m).2 + popcount (runIncrements m).1 = 2 * m ∧
    (runIncrements m).2 ≤ 2 * m := by
  have hmain : val (runIncrements m).1 = m ∧
      (runIncrements m).2 + popcount (runIncrements m).1 = 2 * m := by
    induction m with
    | zero => simp [runIncrements, val, popcount]
    | succ k ih =>
        dsimp [runIncrements]
        have hv := val_incCounted (runIncrements k).1
        have hp := incCounted_flips_add_popcount (runIncrements k).1
        omega
  exact ⟨hmain.1, hmain.2, by omega⟩

end BitCounter

end BinaryCounter

/-! ### 4. Banker's Two-Stack Amortized `O(1)` FIFO Queue -/

section TwoStackQueue

/-- Functional two-stack FIFO queue representing logical queue `front ++ back.reverse`. -/
structure TwoStackQueue (α : Type*) where
  front : List α
  back : List α

namespace TwoStackQueue

variable {α : Type*}

def empty : TwoStackQueue α := ⟨[], []⟩

/-- Logical FIFO list represented by `q`. -/
def toList (q : TwoStackQueue α) : List α :=
  q.front ++ q.back.reverse

/-- Potential function `Φ(q) = q.back.length` (number of elements awaiting lazy reversal). -/
def potential (q : TwoStackQueue α) : ℤ :=
  (q.back.length : ℤ)

/-- `enqueue x q` pushes `x` onto `back` in `1` actual step. -/
def enqueue (x : α) (q : TwoStackQueue α) : TwoStackQueue α × ℕ :=
  (⟨q.front, x :: q.back⟩, 1)

/-- `dequeue q` pops from `front` in `1` step if nonempty, or lazily reverses `back` into `front`
in `q.back.length + 1` actual steps. -/
def dequeue (q : TwoStackQueue α) : Option α × TwoStackQueue α × ℕ :=
  match q.front with
  | x :: fs => (some x, ⟨fs, q.back⟩, 1)
  | [] =>
      match q.back.reverse with
      | [] => (none, ⟨[], []⟩, 1)
      | x :: fs => (some x, ⟨fs, []⟩, q.back.length + 1)

/-- Observational FIFO correctness of `enqueue`. -/
theorem toList_enqueue (x : α) (q : TwoStackQueue α) :
    toList (enqueue x q).1 = toList q ++ [x] := by
  simp [enqueue, toList, List.append_assoc]

/-- Observational FIFO correctness of `dequeue`. -/
theorem dequeue_spec (q : TwoStackQueue α) :
    (dequeue q).1 = (toList q).head? ∧
    toList (dequeue q).2.1 = (toList q).tail := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons x fs =>
      simp [dequeue, toList]
  | nil =>
      dsimp [dequeue, toList]
      cases hrev : back.reverse with
      | nil => simp
      | cons x fs => simp

/-- Amortized cost of `enqueue` is `= 2`. -/
theorem enqueue_amortized_cost (x : α) (q : TwoStackQueue α) :
    ((enqueue x q).2 : ℤ) + potential (enqueue x q).1 - potential q = 2 := by
  simp [enqueue, potential]
  ring

/-- Amortized cost of `dequeue` is always `≤ 1`. -/
theorem dequeue_amortized_cost_le_one (q : TwoStackQueue α) :
    ((dequeue q).2.2 : ℤ) + potential (dequeue q).2.1 - potential q ≤ 1 := by
  rcases q with ⟨front, back⟩
  cases front with
  | cons x fs =>
      simp [dequeue, potential]
  | nil =>
      dsimp [dequeue, potential]
      cases hrev : back.reverse with
      | nil =>
          have hlen : back.length = 0 := by
            have := congrArg List.length hrev
            simpa using this
          rw [hlen]; norm_num
      | cons x fs =>
          simp

/-- Queue operation trace item (`enqueue x` or `dequeue`). -/
inductive Op (α : Type*)
  | enq (x : α)
  | deq

def stepOp (q : TwoStackQueue α) : Op α → TwoStackQueue α × ℕ
  | Op.enq x => enqueue x q
  | Op.deq => ((dequeue q).2.1, (dequeue q).2.2)

/-- Left-to-right execution of an arbitrary sequence of `enqueue`/`dequeue` operations from `q`. -/
def execOps (q : TwoStackQueue α) : List (Op α) → TwoStackQueue α × ℕ
  | [] => (q, 0)
  | op :: ops =>
      let s1 := stepOp q op
      let s2 := execOps s1.1 ops
      (s2.1, s1.2 + s2.2)

theorem execOps_amortized_telescope (q : TwoStackQueue α) :
    ∀ (ops : List (Op α)),
      ((execOps q ops).2 : ℤ) + potential (execOps q ops).1 - potential q ≤
        2 * (ops.length : ℤ)
  | [] => by simp [execOps]
  | op :: ops => by
      dsimp [execOps]
      have h1 : ((stepOp q op).2 : ℤ) + potential (stepOp q op).1 - potential q ≤ 2 := by
        cases op with
        | enq x =>
            have := enqueue_amortized_cost x q
            dsimp [stepOp]; linarith
        | deq =>
            have := dequeue_amortized_cost_le_one q
            dsimp [stepOp]; linarith
      have ih := execOps_amortized_telescope (stepOp q op).1 ops
      linarith

/-- Any sequence of `m = ops.length` FIFO queue operations starting from `empty` completes in
at most `2 * ops.length` total elementary steps (`O(1)` amortized per operation). -/
theorem execOps_from_empty_cost_le_two_mul (ops : List (Op α)) :
    (execOps (empty : TwoStackQueue α) ops).2 ≤ 2 * ops.length := by
  have htel := execOps_amortized_telescope (empty : TwoStackQueue α) ops
  have h0 : potential (empty : TwoStackQueue α) = 0 := rfl
  have hnonneg : 0 ≤ potential (execOps (empty : TwoStackQueue α) ops).1 :=
    Nat.cast_nonneg _
  have hle_int : ((execOps (empty : TwoStackQueue α) ops).2 : ℤ) ≤ 2 * (ops.length : ℤ) := by
    linarith
  exact_mod_cast hle_int

end TwoStackQueue

end TwoStackQueue

/-! ### 5. Bellman–Ford Shortest-Path Dynamic Programming & Negative-Cycle Detection -/

section BellmanFord

/-- A directed weighted edge `src → dst` with integer weight `weight : ℤ`. -/
structure WeightedEdge (V : Type*) where
  src : V
  dst : V
  weight : ℤ
  deriving DecidableEq, Repr

namespace BellmanFord

variable {V : Type*}

/-- First-order walk validity predicate over an edge list `edges : List (WeightedEdge V)`:
`IsWalk edges u v es` holds iff `es` is a contiguous directed path from `u` to `v` using edges
from `edges`. -/
def IsWalk (edges : List (WeightedEdge V)) : V → V → List (WeightedEdge V) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => e ∈ edges ∧ e.src = u ∧ IsWalk edges e.dst v es

/-- Total integer weight of an edge sequence. -/
def walkWeight : List (WeightedEdge V) → ℤ
  | [] => 0
  | e :: es => e.weight + walkWeight es

@[simp]
theorem walkWeight_nil : walkWeight ([] : List (WeightedEdge V)) = 0 := rfl

@[simp]
theorem walkWeight_cons (e : WeightedEdge V) (es : List (WeightedEdge V)) :
    walkWeight (e :: es) = e.weight + walkWeight es := rfl

@[simp]
theorem walkWeight_append :
    ∀ (es₁ es₂ : List (WeightedEdge V)),
      walkWeight (es₁ ++ es₂) = walkWeight es₁ + walkWeight es₂
  | [], es₂ => by simp
  | e :: es₁, es₂ => by
      simp only [List.cons_append, walkWeight_cons, walkWeight_append es₁ es₂]
      ring

theorem isWalk_append {edges : List (WeightedEdge V)} :
    ∀ {u v w : V} {es₁ es₂ : List (WeightedEdge V)},
      IsWalk edges u v es₁ → IsWalk edges v w es₂ → IsWalk edges u w (es₁ ++ es₂)
  | u, v, w, [], es₂, h1, h2 => by subst h1; exact h2
  | u, v, w, e :: es₁, es₂, ⟨he, hsrc, hrest⟩, h2 =>
      ⟨he, hsrc, isWalk_append hrest h2⟩

theorem isWalk_snoc {edges : List (WeightedEdge V)} {u v : V}
    {es : List (WeightedEdge V)} {e : WeightedEdge V}
    (hes : IsWalk edges u v es) (he : e ∈ edges) (hsrc : e.src = v) :
    IsWalk edges u e.dst (es ++ [e]) :=
  isWalk_append hes ⟨he, hsrc, rfl⟩

/-- Vertex reached after `k` steps starting from `u` along `es`. -/
def vertexAt : V → List (WeightedEdge V) → ℕ → V
  | u, _, 0 => u
  | u, [], _ + 1 => u
  | _, e :: es, k + 1 => vertexAt e.dst es k

theorem isWalk_take_drop {edges : List (WeightedEdge V)} :
    ∀ {u v : V} {es : List (WeightedEdge V)} (k : ℕ),
      k ≤ es.length →
      IsWalk edges u v es →
      IsWalk edges u (vertexAt u es k) (es.take k) ∧
      IsWalk edges (vertexAt u es k) v (es.drop k)
  | u, v, es, 0, _, hw => by
      simp [vertexAt, IsWalk, hw]
  | u, v, [], k + 1, hk, _ => by
      simp at hk
  | u, v, e :: es, k + 1, hk, ⟨he, hsrc, hrest⟩ => by
      have hk' : k ≤ es.length := by simp at hk; omega
      obtain ⟨h1, h2⟩ := isWalk_take_drop k hk' hrest
      simp only [vertexAt, List.take_succ_cons, List.drop_succ_cons, IsWalk]
      exact ⟨⟨he, hsrc, h1⟩, h2⟩

theorem vertexAt_take_eq :
    ∀ (u : V) (es : List (WeightedEdge V)) (a b : ℕ),
      a ≤ b → vertexAt u (es.take b) a = vertexAt u es a
  | u, _, 0, _, _ => by simp [vertexAt]
  | u, [], _ + 1, 0, hab => by omega
  | u, [], _ + 1, _ + 1, _ => rfl
  | u, e :: es, a + 1, 0, hab => by omega
  | _, e :: es, a + 1, b + 1, hab => by
      simp only [List.take_succ_cons, vertexAt]
      exact vertexAt_take_eq e.dst es a b (by omega)

/-- Absence of negative-weight directed cycles in `edges`. -/
def NoNegativeCycles (edges : List (WeightedEdge V)) : Prop :=
  ∀ (v : V) (c : List (WeightedEdge V)), IsWalk edges v v c → 0 ≤ walkWeight c

/-- Pigeonhole one-step cycle excision: under `NoNegativeCycles edges`, any valid walk `es` from
`u` to `v` of length `≥ Fintype.card V` contains a repeated vertex visit and can be strictly
shortened (`es'.length < es.length`) without increasing weight (`walkWeight es' ≤ walkWeight es`). -/
theorem walk_shorten_step [Fintype V] {edges : List (WeightedEdge V)}
    (hnnc : NoNegativeCycles edges) {u v : V} {es : List (WeightedEdge V)}
    (hw : IsWalk edges u v es) (hlen : Fintype.card V ≤ es.length) :
    ∃ es' : List (WeightedEdge V),
      IsWalk edges u v es' ∧ es'.length < es.length ∧ walkWeight es' ≤ walkWeight es := by
  let visit : Fin (es.length + 1) → V := fun i => vertexAt u es i.1
  have hcard_lt : Fintype.card V < Fintype.card (Fin (es.length + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij_ne, hvisit_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt visit hcard_lt
  obtain ⟨a, b, hab_lt, hble, heq_v⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ es.length ∧ vertexAt u es a = vertexAt u es b := by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact ⟨i.1, j.1, hlt, Nat.le_of_lt_succ j.2, hvisit_eq⟩
    · exact False.elim (hij_ne (Fin.ext heq))
    · exact ⟨j.1, i.1, hgt, Nat.le_of_lt_succ i.2, hvisit_eq.symm⟩
  -- Decompose `es` at `b` into `pref_b := es.take b` and `es₂ := es.drop b`,
  -- then decompose `pref_b` at `a` into `es₁ := pref_b.take a` and `cycle := pref_b.drop a`!
  obtain ⟨hw_pref_b, hw_es₂⟩ := isWalk_take_drop b hble hw
  have hab_pref_len : a ≤ (es.take b).length := by simp [List.length_take, hble, le_of_lt hab_lt]
  obtain ⟨hw_es₁, hw_cycle⟩ := isWalk_take_drop a hab_pref_len hw_pref_b
  rw [vertexAt_take_eq u es a b (le_of_lt hab_lt)] at hw_es₁ hw_cycle
  let x := vertexAt u es a
  have hxb : vertexAt u es b = x := heq_v.symm
  rw [hxb] at hw_es₂ hw_cycle
  let es' := (es.take b).take a ++ es.drop b
  have hw' : IsWalk edges u v es' := isWalk_append hw_es₁ hw_es₂
  have hcycle_nonneg : 0 ≤ walkWeight ((es.take b).drop a) :=
    hnnc x ((es.take b).drop a) hw_cycle
  have hdecomp : es = ((es.take b).take a ++ (es.take b).drop a) ++ es.drop b := by
    rw [List.take_append_drop a (es.take b), List.take_append_drop b es]
  have hwt_eq : walkWeight es =
      walkWeight ((es.take b).take a) + walkWeight ((es.take b).drop a) + walkWeight (es.drop b) := by
    have h := congrArg walkWeight hdecomp
    rw [walkWeight_append, walkWeight_append] at h
    exact h
  have hwt_es' : walkWeight es' =
      walkWeight ((es.take b).take a) + walkWeight (es.drop b) := by
    dsimp [es']; rw [walkWeight_append]
  have hlen_es' : es'.length < es.length := by
    dsimp [es']
    rw [List.length_append, List.length_take, List.length_take, List.length_drop]
    omega
  exact ⟨es', hw', hlen_es', by linarith⟩

/-- **Pigeonhole Cycle-Pruning / Simple-Walk Compression Theorem:**
Under `NoNegativeCycles edges`, every valid walk `es` from `u` to `v` compresses to a valid walk
`es'` from `u` to `v` of length `< Fintype.card V` (`es'.length + 1 ≤ Fintype.card V`) with
`walkWeight es' ≤ walkWeight es`. -/
theorem walk_compress_of_noNegativeCycles [Fintype V] {edges : List (WeightedEdge V)}
    (hnnc : NoNegativeCycles edges) {u v : V} {es : List (WeightedEdge V)}
    (hw : IsWalk edges u v es) :
    ∃ es' : List (WeightedEdge V),
      IsWalk edges u v es' ∧ es'.length < Fintype.card V ∧ walkWeight es' ≤ walkWeight es := by
  induction hL : es.length using Nat.strong_induction_on generalizing es with
  | ind L ih =>
    subst hL
    rcases lt_or_ge es.length (Fintype.card V) with hlt | hge
    · exact ⟨es, hw, hlt, le_rfl⟩
    · obtain ⟨es₁, hw₁, hlt₁, hwt₁⟩ := walk_shorten_step hnnc hw hge
      obtain ⟨es₂, hw₂, hlt₂, hwt₂⟩ := ih es₁.length hlt₁ hw₁ rfl
      exact ⟨es₂, hw₂, hlt₂, le_trans hwt₂ hwt₁⟩

/-! #### Synchronous Bellman–Ford Dynamic Programming Relaxation -/

section DP

variable [DecidableEq V]

/-- Initial Bellman–Ford distance table from source `s`: `0` at `s`, `⊤` (`+∞`) elsewhere. -/
def bfInit (s : V) (v : V) : WithTop ℤ :=
  if v = s then (0 : ℤ) else ⊤

/-- Relax candidate distance `acc : WithTop ℤ` at target vertex `v` across edge list `es` using
previous-round distances `d : V → WithTop ℤ`. -/
def relaxList (d : V → WithTop ℤ) (v : V) : List (WeightedEdge V) → WithTop ℤ → WithTop ℤ
  | [], acc => acc
  | e :: es, acc =>
      let cand := if e.dst = v then min acc (d e.src + (e.weight : WithTop ℤ)) else acc
      relaxList d v es cand

/-- One synchronous Bellman–Ford relaxation pass over `edges`. -/
def bfStep (edges : List (WeightedEdge V)) (d : V → WithTop ℤ) (v : V) : WithTop ℤ :=
  relaxList d v edges (d v)

/-- `k`-pass Bellman–Ford distance table from source `s`. -/
def bfIter (edges : List (WeightedEdge V)) (s : V) : ℕ → V → WithTop ℤ
  | 0 => bfInit s
  | k + 1 => bfStep edges (bfIter edges s k)

theorem relaxList_le_acc (d : V → WithTop ℤ) (v : V) :
    ∀ (es : List (WeightedEdge V)) (acc : WithTop ℤ), relaxList d v es acc ≤ acc
  | [], acc => le_rfl
  | e :: es, acc => by
      dsimp [relaxList]
      refine le_trans (relaxList_le_acc d v es _) ?_
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl

theorem relaxList_mono_acc (d : V → WithTop ℤ) (v : V) :
    ∀ (es : List (WeightedEdge V)) {a₁ a₂ : WithTop ℤ},
      a₁ ≤ a₂ → relaxList d v es a₁ ≤ relaxList d v es a₂
  | [], _, _, hle => hle
  | e :: es, a₁, a₂, hle => by
      dsimp [relaxList]
      apply relaxList_mono_acc d v es
      split_ifs
      · exact min_le_min_right _ hle
      · exact hle

theorem relaxList_le_of_mem (d : V → WithTop ℤ) (v : V) :
    ∀ (es : List (WeightedEdge V)) (acc : WithTop ℤ) (e : WeightedEdge V),
      e ∈ es → e.dst = v → relaxList d v es acc ≤ d e.src + (e.weight : WithTop ℤ)
  | [], _, _, hmem, _ => by simp at hmem
  | e₀ :: es, acc, e, hmem, hdst => by
      rw [List.mem_cons] at hmem
      dsimp [relaxList]
      rcases hmem with rfl | htail
      · rw [ite_eq_left_iff.mpr (fun h => (h hdst).elim)]
        exact le_trans (relaxList_le_acc d v es _) (min_le_right _ _)
      · exact relaxList_le_of_mem d v es _ e htail hdst

/-- Monotonicity of Bellman–Ford passes: `bfIter edges s (k + 1) v ≤ bfIter edges s k v`. -/
theorem bfIter_succ_le (edges : List (WeightedEdge V)) (s : V) (k : ℕ) (v : V) :
    bfIter edges s (k + 1) v ≤ bfIter edges s k v :=
  relaxList_le_acc (bfIter edges s k) v edges (bfIter edges s k v)

/-- Edge relaxation inequality: for any `e ∈ edges`,
`bfIter edges s (k + 1) e.dst ≤ bfIter edges s k e.src + ↑e.weight`. -/
theorem bfIter_succ_le_add_edge (edges : List (WeightedEdge V)) (s : V) (k : ℕ)
    {e : WeightedEdge V} (he : e ∈ edges) :
    bfIter edges s (k + 1) e.dst ≤ bfIter edges s k e.src + (e.weight : WithTop ℤ) :=
  relaxList_le_of_mem (bfIter edges s k) e.dst edges _ e he rfl

/-- Helper for walk realizability across `relaxList`: any finite value produced by `relaxList`
either comes from `acc` or from some `e ∈ sub` with `e.dst = v` and `d e.src` finite. -/
lemma relaxList_witness {edges : List (WeightedEdge V)} (d : V → WithTop ℤ) (v : V) :
    ∀ (sub : List (WeightedEdge V)) (acc : WithTop ℤ) (m : ℤ),
      (∀ e ∈ sub, e ∈ edges) →
      relaxList d v sub acc = (m : WithTop ℤ) →
      acc = (m : WithTop ℤ) ∨
        ∃ e ∈ edges, e.dst = v ∧ ∃ du : ℤ, d e.src = (du : WithTop ℤ) ∧ m = du + e.weight
  | [], acc, m, _, hres => Or.inl hres
  | e :: sub, acc, m, hsub, hres => by
      dsimp [relaxList] at hres
      have he_mem : e ∈ edges := hsub e List.mem_cons_self
      have hsub' : ∀ e' ∈ sub, e' ∈ edges := fun e' h => hsub e' (List.mem_cons_of_mem _ h)
      obtain hcand | hex := relaxList_witness d v sub _ m hsub' hres
      · split_ifs at hcand with hdst
        · rcases min_cases acc (d e.src + (e.weight : WithTop ℤ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hcand
            exact Or.inl hcand
          · rw [hmin] at hcand
            cases hdu : d e.src with
            | top =>
                rw [hdu] at hcand
                simp at hcand
            | coe du =>
                rw [hdu, ← WithTop.coe_add, WithTop.coe_eq_coe] at hcand
                exact Or.inr ⟨e, he_mem, hdst, du, hdu, hcand.symm⟩
        · exact Or.inl hcand
      · exact Or.inr hex

/-- **Bellman–Ford Upper-Bound Soundness (Walk Realizability):**
Whenever `bfIter edges s k v = ↑m` (`≠ ⊤`), there exists an actual directed walk `es` in `edges`
from `s` to `v` of length `≤ k` whose weight equals `m` (`walkWeight es = m`). -/
theorem bfIter_sound (edges : List (WeightedEdge V)) (s : V) :
    ∀ (k : ℕ) (v : V) (m : ℤ),
      bfIter edges s k v = (m : WithTop ℤ) →
      ∃ es : List (WeightedEdge V),
        IsWalk edges s v es ∧ es.length ≤ k ∧ walkWeight es = m
  | 0, v, m, h0 => by
      dsimp [bfIter, bfInit] at h0
      split_ifs at h0 with hvs
      · subst hvs
        rw [← WithTop.coe_zero, WithTop.coe_eq_coe] at h0
        exact ⟨[], rfl, Nat.zero_le 0, h0⟩
      · simp at h0
  | k + 1, v, m, hsucc => by
      dsimp [bfIter, bfStep] at hsucc
      obtain hprev | ⟨e, he_mem, hdst, du, hdu, hm_eq⟩ :=
        relaxList_witness (bfIter edges s k) v edges (bfIter edges s k v) m
          (fun _ h => h) hsucc
      · obtain ⟨es, hw, hlen, hwt⟩ := bfIter_sound edges s k v m hprev
        exact ⟨es, hw, by omega, hwt⟩
      · obtain ⟨es, hw, hlen, hwt⟩ := bfIter_sound edges s k e.src du hdu
        subst hdst
        refine ⟨es ++ [e], isWalk_snoc hw he_mem rfl, ?_, ?_⟩
        · rw [List.length_append, List.length_singleton]; omega
        · rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hwt, hm_eq]

/-- **`k`-Hop Dynamic Programming Optimality of Bellman–Ford:**
For every valid directed walk `es` from `s` to `v` of length `≤ k`,
`bfIter edges s k v ≤ ↑(walkWeight es)`. -/
theorem bfIter_le_walk_of_length_le (edges : List (WeightedEdge V)) (s : V) :
    ∀ (k : ℕ) {v : V} {es : List (WeightedEdge V)},
      IsWalk edges s v es → es.length ≤ k →
      bfIter edges s k v ≤ (walkWeight es : WithTop ℤ) := by
  intro k
  induction k with
  | zero =>
      intro v es hw hlen
      cases es with
      | nil =>
          dsimp [IsWalk] at hw
          subst hw
          simp [bfIter, bfInit]
      | cons e rest =>
          simp at hlen
  | succ k ih =>
      intro v es
      induction es using List.reverseRecOn generalizing v with
      | nil =>
          intro hw _
          dsimp [IsWalk] at hw
          subst hw
          refine le_trans (bfIter_succ_le edges s k s) ?_
          exact ih (es := []) rfl (Nat.zero_le k)
      | append_singleton es₀ e _ =>
          intro hw hlen
          have hlen₀ : es₀.length ≤ (es₀ ++ [e]).length := by simp
          obtain ⟨hw1, hw2⟩ := isWalk_take_drop es₀.length hlen₀ hw
          have htake : (es₀ ++ [e]).take es₀.length = es₀ := by simp
          have hdrop : (es₀ ++ [e]).drop es₀.length = [e] := by simp
          rw [htake] at hw1
          rw [hdrop] at hw2
          dsimp [IsWalk] at hw2
          rcases hw2 with ⟨he_mem, hsrc, hdst⟩
          subst hdst
          have hlen_k : es₀.length ≤ k := by
            rw [List.length_append, List.length_singleton] at hlen
            omega
          have hprev : bfIter edges s k e.src ≤ (walkWeight es₀ : WithTop ℤ) := by
            rw [hsrc]; exact ih hw1 hlen_k
          calc bfIter edges s (k + 1) e.dst
              ≤ bfIter edges s k e.src + (e.weight : WithTop ℤ) :=
                bfIter_succ_le_add_edge edges s k he_mem
            _ ≤ (walkWeight es₀ : WithTop ℤ) + (e.weight : WithTop ℤ) :=
                add_le_add hprev le_rfl
            _ = (walkWeight (es₀ ++ [e]) : WithTop ℤ) := by
                rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, WithTop.coe_add]

/-- **Bellman–Ford `|V| - 1` Global Shortest-Path Optimality & Fixed-Point Stabilization:**
Under `[Fintype V] [Nonempty V]` and `NoNegativeCycles edges`:
1. For *every* vertex `v` and *every* directed walk `es` from `s` to `v` (of arbitrary length),
   `bfIter edges s (Fintype.card V - 1) v ≤ ↑(walkWeight es)`; and
2. The relaxation table reaches an exact fixed point at pass `|V| - 1`:
   `bfIter edges s (Fintype.card V) = bfIter edges s (Fintype.card V - 1)`. -/
theorem bellmanFord_optimal_and_fixedPoint [Fintype V] [Nonempty V]
    {edges : List (WeightedEdge V)} (hnnc : NoNegativeCycles edges) (s : V) :
    (∀ (v : V) (es : List (WeightedEdge V)),
      IsWalk edges s v es →
      bfIter edges s (Fintype.card V - 1) v ≤ (walkWeight es : WithTop ℤ)) ∧
    bfIter edges s (Fintype.card V) = bfIter edges s (Fintype.card V - 1) := by
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hopt : ∀ (v : V) (es : List (WeightedEdge V)),
      IsWalk edges s v es →
      bfIter edges s (Fintype.card V - 1) v ≤ (walkWeight es : WithTop ℤ) := by
    intro v es hw
    obtain ⟨es', hw', hlt', hwt'⟩ := walk_compress_of_noNegativeCycles hnnc hw
    have hlen_le : es'.length ≤ Fintype.card V - 1 := by omega
    calc bfIter edges s (Fintype.card V - 1) v
        ≤ (walkWeight es' : WithTop ℤ) :=
          bfIter_le_walk_of_length_le edges s (Fintype.card V - 1) hw' hlen_le
      _ ≤ (walkWeight es : WithTop ℤ) := WithTop.coe_le_coe.mpr hwt'
  refine ⟨hopt, ?_⟩
  funext v
  have hsub_add : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hcard_pos
  have hle : bfIter edges s (Fintype.card V) v ≤ bfIter edges s (Fintype.card V - 1) v := by
    rw [← hsub_add]
    exact bfIter_succ_le edges s (Fintype.card V - 1) v
  have hge : bfIter edges s (Fintype.card V - 1) v ≤ bfIter edges s (Fintype.card V) v := by
    cases hval : bfIter edges s (Fintype.card V) v with
    | top => exact le_top
    | coe m =>
        obtain ⟨es, hw, _, hwt⟩ := bfIter_sound edges s (Fintype.card V) v m hval
        rw [← hwt]
        exact hopt v es hw
  exact le_antisymm hle hge

/-- **Bellman–Ford `|V|`-th Pass Negative-Cycle Detection Soundness:**
If the `|V|`-th relaxation pass strictly decreases the distance estimate of *any* vertex `v`
(`bfIter edges s |V| v < bfIter edges s (|V| - 1) v`), then `edges` contains a negative-weight
directed cycle (`∃ (x : V) (c : List (WeightedEdge V)), IsWalk edges x x c ∧ walkWeight c < 0`). -/
theorem bellmanFord_negative_cycle_certificate [Fintype V]
    {edges : List (WeightedEdge V)} (s : V)
    (himprove : ∃ v : V,
      bfIter edges s (Fintype.card V) v < bfIter edges s (Fintype.card V - 1) v) :
    ∃ (x : V) (c : List (WeightedEdge V)), IsWalk edges x x c ∧ walkWeight c < 0 := by
  obtain ⟨v₀, hv₀⟩ := himprove
  have : Nonempty V := ⟨v₀⟩
  by_contra hno
  have hnnc : NoNegativeCycles edges := by
    intro x c hwc
    by_contra hlt
    push Not at hlt
    exact hno ⟨x, c, hwc, hlt⟩
  have hfp := (bellmanFord_optimal_and_fixedPoint hnnc s).2
  rw [hfp] at hv₀
  exact lt_irrefl _ hv₀

end DP

end BellmanFord

end BellmanFord

end AlgoTheorems
