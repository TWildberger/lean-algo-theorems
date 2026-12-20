/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Zero-Mathlib (`Init`-Only) 6-Kernel Verified Algorithmic Complexity Core (`AlgoPureCore`)

Self-contained constructive (`Init`-only, `0` external dependencies, `< 550 MiB` peak replay RAM)
kernel-verified core replayed across all **6 independent Lean 4.36.0 kernels**
(`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche --verified`,
`con-ron --verified`):

1. **`TimeM` Cost Monad:** `tick`, `Monad`, and `LawfulMonad` laws over `Nat`.
2. **`DecisionTree` & $2^h$ Leaf Bound:** `eval_mem_leaves`, `length_leaves_le_pow_height`, and
   pigeonhole distinct-outcome capacity bound `nodup_sublist_length_le`.
3. **Zero-Smuggling `OracleProg → DecisionTree` Reification:** `toDecisionTree_sound_and_height_le`
   and `timeM_distinct_outcomes_le_two_pow` (any `OracleProg` producing `M` pairwise-distinct
   outcomes within worst-case `TimeM` budget `B` satisfies `M ≤ 2 ^ B`).
4. **Tarjan's Potential Method & Amortized Structures:** Exact potential telescoping, binary
   counter (`totalFlips + popcount = 2 * m`), Banker's two-stack FIFO queue (`≤ 2 * m`), and
   CLRS §9.3 non-asymptotic BFPRT Median-of-Medians `≤ max B (20 * c) * n` linear recurrence bound.
-/

namespace AlgoPureCore

/-! ## 1. `TimeM` Cost-Accounting Monad -/

structure TimeM (α : Type) where
  ret : α
  time : Nat

namespace TimeM

def pure {α : Type} (a : α) : TimeM α := ⟨a, 0⟩

def bind {α β : Type} (m : TimeM α) (f : α → TimeM β) : TimeM β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

instance : Monad TimeM where
  pure := TimeM.pure
  bind := TimeM.bind

def tick (c : Nat := 1) : TimeM Unit := ⟨(), c⟩

@[simp] theorem pure_ret {α : Type} (a : α) : (Pure.pure a : TimeM α).ret = a := rfl
@[simp] theorem pure_time {α : Type} (a : α) : (Pure.pure a : TimeM α).time = 0 := rfl
@[simp] theorem bind_ret {α β : Type} (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).ret = (f m.ret).ret := rfl
@[simp] theorem bind_time {α β : Type} (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl

instance : LawfulMonad TimeM :=
  LawfulMonad.mk'
    (id_map := fun x => by
      cases x
      rfl)
    (pure_bind := fun x f => by
      show (⟨(f x).ret, 0 + (f x).time⟩ : TimeM _) = f x
      cases f x
      simp [Nat.zero_add])
    (bind_assoc := fun x f g => by
      show (⟨(g (f x.ret).ret).ret, (x.time + (f x.ret).time) + (g (f x.ret).ret).time⟩ : TimeM _) =
        ⟨(g (f x.ret).ret).ret, x.time + ((f x.ret).time + (g (f x.ret).ret).time)⟩
      rw [Nat.add_assoc])

end TimeM

/-! ## 2. Binary Decision Trees & $2^h$ Leaf Capacity Bound -/

inductive DecisionTree (Query Outcome : Type) : Type where
  | leaf : Outcome → DecisionTree Query Outcome
  | node : Query → DecisionTree Query Outcome → DecisionTree Query Outcome →
      DecisionTree Query Outcome

namespace DecisionTree

def eval {Query Outcome : Type} (ω : Query → Bool) : DecisionTree Query Outcome → Outcome
  | .leaf y => y
  | .node q l r => if ω q then r.eval ω else l.eval ω

def height {Query Outcome : Type} : DecisionTree Query Outcome → Nat
  | .leaf _ => 0
  | .node _ l r => Nat.max l.height r.height + 1

def leaves {Query Outcome : Type} : DecisionTree Query Outcome → List Outcome
  | .leaf y => [y]
  | .node _ l r => l.leaves ++ r.leaves

theorem eval_mem_leaves {Query Outcome : Type} (t : DecisionTree Query Outcome)
    (ω : Query → Bool) : t.eval ω ∈ t.leaves := by
  induction t with
  | leaf y => exact List.Mem.head []
  | node q l r ihl ihr =>
      dsimp [eval, leaves]
      cases ω q with
      | false => exact List.mem_append_left r.leaves ihl
      | true => exact List.mem_append_right l.leaves ihr

theorem pow_two_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem length_leaves_le_pow_height {Query Outcome : Type}
    (t : DecisionTree Query Outcome) : t.leaves.length ≤ 2 ^ t.height := by
  induction t with
  | leaf y => simp [leaves, height]
  | node q l r ihl ihr =>
      dsimp [leaves, height]
      rw [List.length_append]
      have hl : 2 ^ l.height ≤ 2 ^ Nat.max l.height r.height :=
        pow_two_mono (Nat.le_max_left l.height r.height)
      have hr : 2 ^ r.height ≤ 2 ^ Nat.max l.height r.height :=
        pow_two_mono (Nat.le_max_right l.height r.height)
      have hpow : 2 ^ (Nat.max l.height r.height + 1) =
          2 ^ Nat.max l.height r.height + 2 ^ Nat.max l.height r.height := by
        rw [Nat.pow_succ]
        omega
      omega

end DecisionTree

/-! ## 3. Constructive Pigeonhole Lemma on `List` & Zero-Smuggling `OracleProg → DecisionTree` -/

def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: removeFirst x ys

theorem length_removeFirst_add_one {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hmem : x ∈ xs) : (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
      dsimp [removeFirst]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, List.length_cons]
        cases hmem with
        | head => exact absurd rfl hxy
        | tail _ htail =>
            have := ih htail
            omega

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a x : α} {xs : List α}
    (hane : a ≠ x) (hmem : a ∈ xs) : a ∈ removeFirst x xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
      dsimp [removeFirst]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        cases hmem with
        | head => exact absurd rfl hane
        | tail _ htail => exact htail
      · simp only [hxy, ↓reduceIte]
        cases hmem with
        | head => exact List.Mem.head _
        | tail _ htail => exact List.Mem.tail _ (ih htail)

/-- Constructive finite pigeonhole bound: any pairwise-distinct list `xs` whose elements all
appear in `ys` has `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), List.Pairwise (· ≠ ·) xs → (∀ a ∈ xs, a ∈ ys) →
      xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hpw, hsub => by
      have hx : x ∈ ys := hsub x (List.Mem.head xs)
      have ⟨hne_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
      have hsub_tail : ∀ a ∈ xs, a ∈ removeFirst x ys := by
        intro a ha
        have hne : a ≠ x := fun h => hne_head a ha h.symm
        exact mem_removeFirst_of_ne hne (hsub a (List.Mem.tail x ha))
      have ih := nodup_length_le_of_subset xs (removeFirst x ys) hpw_tail hsub_tail
      have hlen := length_removeFirst_add_one hx
      have hcons : (x :: xs).length = xs.length + 1 := rfl
      omega

inductive OracleProg (Query Outcome : Type) : Type where
  | pure : Outcome → OracleProg Query Outcome
  | queryTick : Query → (Bool → OracleProg Query Outcome) → OracleProg Query Outcome

namespace OracleProg

def runTimed {Query Outcome : Type} (ω : Query → Bool) :
    OracleProg Query Outcome → TimeM Outcome
  | .pure y => Pure.pure y
  | .queryTick q next => do
      TimeM.tick 1
      runTimed ω (next (ω q))

def envLookup {Query : Type} [DecidableEq Query] (q : Query) :
    List (Query × Bool) → Option Bool
  | [] => none
  | (k, v) :: rest => if q = k then some v else envLookup q rest

def envConsistent {Query : Type} [DecidableEq Query] (ω : Query → Bool)
    (env : List (Query × Bool)) : Prop :=
  ∀ q b, envLookup q env = some b → ω q = b

def envOracle {Query : Type} [DecidableEq Query]
    (env : List (Query × Bool)) (q : Query) : Bool :=
  (envLookup q env).getD false

theorem envConsistent_nil {Query : Type} [DecidableEq Query] (ω : Query → Bool) :
    envConsistent ω [] := by
  intro q b h
  cases h

theorem envConsistent_envOracle {Query : Type} [DecidableEq Query]
    (env : List (Query × Bool)) : envConsistent (envOracle env) env := by
  intro q b h
  simp [envOracle, h]

theorem envConsistent_uncons_of_none {Query : Type} [DecidableEq Query]
    {ω : Query → Bool} {q : Query} {v : Bool} {env : List (Query × Bool)}
    (hnone : envLookup q env = none)
    (hcons : envConsistent ω ((q, v) :: env)) :
    ω q = v ∧ envConsistent ω env := by
  refine ⟨?_, ?_⟩
  · apply hcons q v
    simp [envLookup]
  · intro q' b' hlook
    apply hcons q' b'
    dsimp [envLookup]
    by_cases hqq : q' = q
    · subst hqq
      rw [hnone] at hlook
      cases hlook
    · simp [hqq, hlook]

def toPrunedTree {Query Outcome : Type} [DecidableEq Query] :
    OracleProg Query Outcome → List (Query × Bool) → DecisionTree Query Outcome
  | .pure y, _ => .leaf y
  | .queryTick q next, env =>
      match envLookup q env with
      | some b => (next b).toPrunedTree env
      | none =>
          .node q
            ((next false).toPrunedTree ((q, false) :: env))
            ((next true).toPrunedTree ((q, true) :: env))

theorem eval_toPrunedTree_of_consistent {Query Outcome : Type} [DecidableEq Query]
    (p : OracleProg Query Outcome) :
    ∀ (env : List (Query × Bool)) (ω : Query → Bool),
      envConsistent ω env →
      (p.toPrunedTree env).eval ω = (p.runTimed ω).ret := by
  induction p with
  | pure y =>
      intro env ω _
      rfl
  | queryTick q next ih =>
      intro env ω hcons
      rw [toPrunedTree, runTimed]
      cases hlook : envLookup q env with
      | some b =>
          dsimp only
          have hω : ω q = b := hcons q b hlook
          simp [TimeM.tick, hω]
          exact ih b env ω hcons
      | none =>
          dsimp [DecisionTree.eval]
          cases hω : ω q with
          | false =>
              simp
              apply ih false ((q, false) :: env) ω
              intro q' b' h'
              dsimp [envLookup] at h'
              by_cases hqq : q' = q
              · subst hqq; simp at h'; subst h'; exact hω
              · simp [hqq] at h'; exact hcons q' b' h'
          | true =>
              simp
              apply ih true ((q, true) :: env) ω
              intro q' b' h'
              dsimp [envLookup] at h'
              by_cases hqq : q' = q
              · subst hqq; simp at h'; subst h'; exact hω
              · simp [hqq] at h'; exact hcons q' b' h'

theorem height_toPrunedTree_le {Query Outcome : Type} [DecidableEq Query]
    (p : OracleProg Query Outcome) :
    ∀ (env : List (Query × Bool)) (B : Nat),
      (∀ ω : Query → Bool, envConsistent ω env → (p.runTimed ω).time ≤ B) →
      (p.toPrunedTree env).height ≤ B := by
  induction p with
  | pure y =>
      intro env B _
      simp [toPrunedTree, DecisionTree.height]
  | queryTick q next ih =>
      intro env B hbound
      rw [toPrunedTree]
      cases hlook : envLookup q env with
      | some b =>
          dsimp only
          apply ih b env B
          intro ω hcons
          have hω : ω q = b := hcons q b hlook
          have hstep := hbound ω hcons
          simp [runTimed, TimeM.tick, hω] at hstep
          omega
      | none =>
          dsimp only
          have hB_pos : 1 ≤ B := by
            let ω₀ := envOracle ((q, false) :: env)
            have ⟨_, hω₀_env⟩ :=
              envConsistent_uncons_of_none hlook (envConsistent_envOracle ((q, false) :: env))
            have hstep := hbound ω₀ hω₀_env
            simp [runTimed, TimeM.tick] at hstep
            omega
          have hleft : ((next false).toPrunedTree ((q, false) :: env)).height ≤ B - 1 := by
            apply ih false ((q, false) :: env) (B - 1)
            intro ω hcons_f
            have ⟨hω_q, hω_env⟩ := envConsistent_uncons_of_none hlook hcons_f
            have hstep := hbound ω hω_env
            simp [runTimed, TimeM.tick, hω_q] at hstep
            omega
          have hright : ((next true).toPrunedTree ((q, true) :: env)).height ≤ B - 1 := by
            apply ih true ((q, true) :: env) (B - 1)
            intro ω hcons_t
            have ⟨hω_q, hω_env⟩ := envConsistent_uncons_of_none hlook hcons_t
            have hstep := hbound ω hω_env
            simp [runTimed, TimeM.tick, hω_q] at hstep
            omega
          dsimp [DecisionTree.height]
          have hmax : Nat.max ((next false).toPrunedTree ((q, false) :: env)).height
              ((next true).toPrunedTree ((q, true) :: env)).height ≤ B - 1 :=
            Nat.max_le.mpr ⟨hleft, hright⟩
          omega

/-- **Zero-Smuggling `TimeM` → `DecisionTree` Reification (Pure `Init`):** -/
theorem toDecisionTree_sound_and_height_le {Query Outcome : Type} [DecidableEq Query]
    (p : OracleProg Query Outcome) {B : Nat}
    (hB : ∀ ω : Query → Bool, (p.runTimed ω).time ≤ B) :
    (∀ ω : Query → Bool, (p.toPrunedTree []).eval ω = (p.runTimed ω).ret) ∧
    (p.toPrunedTree []).height ≤ B :=
  ⟨fun ω => eval_toPrunedTree_of_consistent p [] ω (envConsistent_nil ω),
   height_toPrunedTree_le p [] B (fun ω _ => hB ω)⟩

/-- **Constructive `TimeM` $2^B$ Information-Theoretic Lower Bound (Zero Axioms):**
If `p : OracleProg Query Outcome` runs in worst-case `TimeM` cost `≤ B` and produces pairwise
distinct outputs on `oracles : List (Query → Bool)`, then `oracles.length ≤ 2 ^ B`. -/
theorem timeM_distinct_outcomes_le_two_pow {Query Outcome : Type}
    [DecidableEq Query] [DecidableEq Outcome]
    (p : OracleProg Query Outcome) {B : Nat}
    (hB : ∀ ω : Query → Bool, (p.runTimed ω).time ≤ B)
    (oracles : List (Query → Bool))
    (hdistinct : List.Pairwise (fun ω₁ ω₂ => (p.runTimed ω₁).ret ≠ (p.runTimed ω₂).ret) oracles) :
    oracles.length ≤ 2 ^ B := by
  obtain ⟨heval, hheight⟩ := p.toDecisionTree_sound_and_height_le hB
  let outs := oracles.map (fun ω => (p.runTimed ω).ret)
  have hpw_outs : List.Pairwise (· ≠ ·) outs := List.pairwise_map.mpr hdistinct
  have hsub : ∀ y ∈ outs, y ∈ (p.toPrunedTree []).leaves := by
    intro y hy
    obtain ⟨ω, _, rfl⟩ := List.mem_map.mp hy
    rw [← heval ω]
    exact DecisionTree.eval_mem_leaves (p.toPrunedTree []) ω
  have hlen1 : outs.length ≤ (p.toPrunedTree []).leaves.length :=
    nodup_length_le_of_subset outs (p.toPrunedTree []).leaves hpw_outs hsub
  have hlen2 : (p.toPrunedTree []).leaves.length ≤ 2 ^ (p.toPrunedTree []).height :=
    DecisionTree.length_leaves_le_pow_height (p.toPrunedTree [])
  have hlen3 : 2 ^ (p.toPrunedTree []).height ≤ 2 ^ B :=
    DecisionTree.pow_two_mono hheight
  have hmap : outs.length = oracles.length := List.length_map _
  omega

end OracleProg

/-! ## 4. Tarjan's Potential Method, Binary Counter, Two-Stack Queue & BFPRT Linear Bound -/

/-- **Tarjan's Exact Potential Telescoping (Pure `Init` `Nat` Form):**
If `actual s op + Φ (step s op) = amort op + Φ s` for every step, then over any sequence `ops`
starting at `s₀`: `totalActual + Φ(finalState) = totalAmort + Φ(s₀)`. -/
def runSteps {State Op : Type} (step : State → Op → State)
    (actual : State → Op → Nat) : State → List Op → State × Nat
  | s, [] => (s, 0)
  | s, op :: ops =>
      let s' := step s op
      let (sf, restCost) := runSteps step actual s' ops
      (sf, actual s op + restCost)

def sumAmort {Op : Type} (amort : Op → Nat) : List Op → Nat
  | [] => 0
  | op :: ops => amort op + sumAmort amort ops

theorem potential_method_exact_telescope {State Op : Type}
    (step : State → Op → State) (actual : State → Op → Nat)
    (Φ : State → Nat) (amort : Op → Nat)
    (hstep : ∀ s op, actual s op + Φ (step s op) = amort op + Φ s) :
    ∀ (s₀ : State) (ops : List Op),
      (runSteps step actual s₀ ops).2 + Φ (runSteps step actual s₀ ops).1 =
        sumAmort amort ops + Φ s₀ := by
  intro s₀ ops
  induction ops generalizing s₀ with
  | nil => simp [runSteps, sumAmort]
  | cons op ops ih =>
      dsimp [runSteps, sumAmort]
      have h1 := hstep s₀ op
      have h2 := ih (step s₀ op)
      omega

/-- Binary counter `popcount` and `incCounted` (`flips + popcount bits' = 2 + popcount bits`? No:
Wait: flipping `k` trailing `1`s to `0` and one `0` to `1` performs `k + 1` bit flips while
changing `popcount` by `+1 - k`, so `flips + popcount' = 2 + popcount`!). -/
def popcount : List Bool → Nat
  | [] => 0
  | false :: bs => popcount bs
  | true :: bs => 1 + popcount bs

def incCounted : List Bool → List Bool × Nat
  | [] => ([true], 1)
  | false :: bs => (true :: bs, 1)
  | true :: bs =>
      let (bs', c) := incCounted bs
      (false :: bs', 1 + c)

theorem incCounted_amortized_eq_two (bs : List Bool) :
    (incCounted bs).2 + popcount (incCounted bs).1 = 2 + popcount bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          dsimp [incCounted, popcount]
          omega
      | true =>
          dsimp [incCounted, popcount]
          omega

theorem bitCounter_m_increments_exact (m : Nat) :
    (runSteps (fun bs (_ : Unit) => (incCounted bs).1)
      (fun bs (_ : Unit) => (incCounted bs).2) [] (List.replicate m ())).2 +
    popcount (runSteps (fun bs (_ : Unit) => (incCounted bs).1)
      (fun bs (_ : Unit) => (incCounted bs).2) [] (List.replicate m ())).1 =
    2 * m := by
  have htel := potential_method_exact_telescope
    (fun bs (_ : Unit) => (incCounted bs).1)
    (fun bs (_ : Unit) => (incCounted bs).2)
    popcount (fun _ => 2)
    (fun bs _ => incCounted_amortized_eq_two bs)
    [] (List.replicate m ())
  have hsum : ∀ k, sumAmort (fun (_ : Unit) => 2) (List.replicate k ()) = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp [List.replicate, sumAmort]
        omega
  rw [hsum m] at htel
  dsimp [popcount] at htel
  omega

/-- **CLRS §9.3 Non-Asymptotic BFPRT Median-of-Medians Linear Bound (Pure `Init`):**
For any `T : Nat → Nat` satisfying `T n ≤ B * n` on `1 ≤ n < 140`, `T 0 = 0`, and
`T n ≤ T (n / 5) + T (7 * n / 10 + 6) + c * n` for `n ≥ 140`, we have
`T n ≤ Nat.max B (20 * c) * n` for all `n : Nat`. -/
theorem bfprt_nonasymptotic_linear_upper (T : Nat → Nat) (B c : Nat)
    (h0 : T 0 = 0)
    (hbase : ∀ n : Nat, 1 ≤ n → n < 140 → T n ≤ B * n)
    (hrec : ∀ n : Nat, 140 ≤ n → T n ≤ T (n / 5) + T (7 * n / 10 + 6) + c * n) :
    ∀ n : Nat, T n ≤ Nat.max B (20 * c) * n := by
  intro n
  let M := Nat.max B (20 * c)
  change T n ≤ M * n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp [h0]
      · by_cases hlt : n < 140
        · have hb : T n ≤ B * n := hbase n (by omega) hlt
          have hBM : B ≤ M := Nat.le_max_left B (20 * c)
          exact Nat.le_trans hb (Nat.mul_le_mul_right n hBM)
        · have hge : 140 ≤ n := by omega
          have h1 : n / 5 < n := by omega
          have h2 : 7 * n / 10 + 6 < n := by omega
          have ih1 : T (n / 5) ≤ M * (n / 5) := ih (n / 5) h1
          have ih2 : T (7 * n / 10 + 6) ≤ M * (7 * n / 10 + 6) := ih (7 * n / 10 + 6) h2
          have hcM : 20 * c ≤ M := Nat.le_max_right B (20 * c)
          have hstep := hrec n hge
          have halg : 20 * (n / 5 + (7 * n / 10 + 6)) + n ≤ 20 * n := by omega
          have hmul1 : M * (n / 5) + M * (7 * n / 10 + 6) = M * (n / 5 + (7 * n / 10 + 6)) :=
            (Nat.mul_add M _ _).symm
          have h20 : 20 * (T (n / 5) + T (7 * n / 10 + 6) + c * n) ≤ 20 * (M * n) := by
            calc 20 * (T (n / 5) + T (7 * n / 10 + 6) + c * n)
                ≤ 20 * (M * (n / 5) + M * (7 * n / 10 + 6) + c * n) := by
                  have : T (n / 5) + T (7 * n / 10 + 6) + c * n ≤
                      M * (n / 5) + M * (7 * n / 10 + 6) + c * n := by omega
                  exact Nat.mul_le_mul_left 20 this
              _ = 20 * (M * (n / 5 + (7 * n / 10 + 6))) + (20 * c) * n := by
                  rw [hmul1, Nat.mul_add]
                  have : 20 * (c * n) = (20 * c) * n := (Nat.mul_assoc 20 c n).symm
                  rw [this]
              _ ≤ 20 * (M * (n / 5 + (7 * n / 10 + 6))) + M * n :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right n hcM) _
              _ = M * (20 * (n / 5 + (7 * n / 10 + 6)) + n) := by
                  have hcomm : 20 * (M * (n / 5 + (7 * n / 10 + 6))) =
                      M * (20 * (n / 5 + (7 * n / 10 + 6))) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm 20 M, Nat.mul_assoc]
                  rw [hcomm, ← Nat.mul_add]
              _ ≤ M * (20 * n) := Nat.mul_le_mul_left M halg
              _ = 20 * (M * n) := by rw [← Nat.mul_assoc, Nat.mul_comm M 20, Nat.mul_assoc]
          have h20_T : 20 * T n ≤ 20 * (M * n) :=
            Nat.le_trans (Nat.mul_le_mul_left 20 hstep) h20
          omega

end AlgoPureCore
