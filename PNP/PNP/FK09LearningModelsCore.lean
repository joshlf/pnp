/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConstructiveKarpLipton

/-!
# Learning Models Core for Fortnow–Klivans (`PNP.FK09LearningModelsCore`)

This module establishes the foundational learning-theoretic models, oracle interfaces,
hypothesis-combining lemmas, and concrete non-vacuity witnesses needed to formalize
Fortnow and Klivans (*JCSS* 2009, *COLT* 2006), *"Efficient learning algorithms yield
circuit lower bounds"*:

1. **Circuit Classes & Slice Semantics (`CircuitClass`, `bitSizeClass`, `polySizeClass`):**
   Parameterized families of well-formed `OracleCircuit.Circuit` objects matching
   `PNP.ConstructiveKarpLipton.ComputesSlice` and `InPPoly`.
2. **Angluin's Exact Learning with Membership and Equivalence Queries (`MQ + EQ`):**
   Deterministic (`DetMQEQLearner`) and randomized (`RandMQEQLearner`) adaptive query
   machines with explicit step/query budgets, trace tracking, adversarial oracle
   consistency (`ExactOracleConsistent`), and query-locality invariance
   (`detMQEQ_trace_invariance`).
3. **Constructive Lexicographically-First Equivalence Query Answering:**
   Explicit `lexFirstCounterexample` returning either `none` (when the hypothesis agrees
   with the target on all `{0,1}^n`) or the lexicographically first counterexample
   `(x, f x)` relative to `ConstructiveKarpLipton.wordsOfLen n`, together with
   truth-table and circuit-backed equivalence oracles.
4. **Uniform-Distribution `PAC + MQ` Learning & Angluin's Reduction:**
   Exact finite-counting error (`disagreeCount`, `ApproxCorrect`), adaptive `PACMQLearner`,
   strong and weak uniform-distribution PAC learning (`PACLearnsUniform`,
   `WeakPACLearnsUniform`), and Angluin's random-sample simulation of equivalence queries
   (`eqSampleFails_bound`, `angluin_eq_simulation_failure_bound`).
5. **Halving & Majority-Vote Hypothesis Combining:**
   The exact Halving algorithm (`halvingExactLearner`, `halving_eliminates_half`,
   `halving_eq_bound`) learning any finite class of size `≤ 2^k` in `≤ k` equivalence
   queries, plus exact double-counting error bounds for pointwise majority voting
   (`majority_of_good_hyps_disagree_le`).
6. **Concrete Non-Vacuity Witnesses:**
   End-to-end exact learners and explicit well-formed polynomial-size `OracleCircuit.Circuit`
   constructions for `𝔽₂`-linear (`PARITY`) functions (`parityMQLearner` in `n` MQs),
   monotone conjunctions (`monoConjEQLearner` in `≤ n` EQs), and finite `k`-junta classes
   via Halving.
-/

namespace PNP.FK09LearningModelsCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton

/-- Binary words `{0,1}^*`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Circuit Classes and Slice Semantics -/

/-- A circuit class `𝒞` specifies, for each input arity `n`, a predicate `mem n` on
well-formed `n`-input pure Boolean circuits along with an explicit encoded bit-size bound
`sizeBound n`. -/
structure CircuitClass where
  -- Upper bound on the encoded bit-length of circuits in `𝒞` at arity `n`.
  sizeBound : Nat → Nat
  -- Membership predicate for `n`-input circuits in `𝒞`.
  mem : (n : Nat) → OracleCircuit.Circuit → Prop
  -- Every member circuit at arity `n` is well-formed and has `varCount = n`.
  wellFormed : ∀ (n : Nat) (C : OracleCircuit.Circuit),
    mem n C → C.WellFormed ∧ C.varCount = n
  -- Every member circuit at arity `n` obeys the encoded bit-size bound `sizeBound n`.
  size_le : ∀ (n : Nat) (C : OracleCircuit.Circuit),
    mem n C → (OracleCircuit.encode C).length ≤ sizeBound n

/-- The canonical class of all well-formed `n`-input circuits of encoded bit-length
at most `S n`. -/
def bitSizeClass (S : Nat → Nat) : CircuitClass where
  sizeBound := S
  mem := fun n C => C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ S n
  wellFormed := fun _ _ h => ⟨h.1, h.2.1⟩
  size_le := fun _ _ h => h.2.2

/-- The fixed-polynomial circuit class `SIZE(c * (n + 1)^k)` measured in encoded bit-length. -/
def polySizeClass (c k : Nat) : CircuitClass :=
  bitSizeClass (fun n => c * (n + 1) ^ k)

/-- Language `L` belongs to circuit class `𝒞` at input slice `n` iff some `C ∈ 𝒞_n`
computes `L` on all `n`-bit inputs. -/
def InCircuitClassAt (𝒞 : CircuitClass) (L : Word → Bool) (n : Nat) : Prop :=
  ∃ C : OracleCircuit.Circuit, 𝒞.mem n C ∧ ConstructiveKarpLipton.ComputesSlice C L n

/-- Language `L` belongs to circuit class `𝒞` iff it belongs to `𝒞` at every input slice `n`. -/
def InCircuitClass (𝒞 : CircuitClass) (L : Word → Bool) : Prop :=
  ∀ n : Nat, InCircuitClassAt 𝒞 L n

/-- A slice `L` belongs to `bitSizeClass S` at `n` iff `HasCircuitOfBitSize L n (S n)`. -/
theorem inBitSizeClassAt_iff (S : Nat → Nat) (L : Word → Bool) (n : Nat) :
    InCircuitClassAt (bitSizeClass S) L n ↔
      ConstructiveKarpLipton.HasCircuitOfBitSize L n (S n) := by
  constructor
  · rintro ⟨C, ⟨_, _, hlen⟩, hcomp⟩
    exact ⟨C, hlen, hcomp⟩
  · rintro ⟨C, hlen, hcomp⟩
    exact ⟨C, ⟨hcomp.1, hcomp.2.1, hlen⟩, hcomp⟩

/-- `InPPoly L` holds iff `L` belongs to `polySizeClass c k` for some constants `c, k`. -/
theorem inPPoly_iff_exists_polySizeClass (L : Word → Bool) :
    ConstructiveKarpLipton.InPPoly L ↔ ∃ c k : Nat, InCircuitClass (polySizeClass c k) L := by
  constructor
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun n => ?_⟩
    exact (inBitSizeClassAt_iff (fun m => c * (m + 1) ^ k) L n).mpr (h n)
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun n => ?_⟩
    exact (inBitSizeClassAt_iff (fun m => c * (m + 1) ^ k) L n).mp (h n)

/-- Pointwise agreement on slice `n` preserves membership in `InCircuitClassAt`. -/
theorem inCircuitClassAt_congr {𝒞 : CircuitClass} {L₁ L₂ : Word → Bool} {n : Nat}
    (heq : ∀ x : Word, x.length = n → L₁ x = L₂ x) :
    InCircuitClassAt 𝒞 L₁ n ↔ InCircuitClassAt 𝒞 L₂ n := by
  constructor <;> rintro ⟨C, hmem, hwf, hvc, hev⟩ <;> refine ⟨C, hmem, hwf, hvc, fun z hz => ?_⟩
  · exact (hev z hz).trans (heq z hz)
  · exact (hev z hz).trans (heq z hz).symm

/-- Monotonicity of `InCircuitClassAt` under pointwise inclusion of circuit classes. -/
theorem inCircuitClassAt_mono {𝒞₁ 𝒞₂ : CircuitClass} {L : Word → Bool} {n : Nat}
    (hsub : ∀ C, 𝒞₁.mem n C → 𝒞₂.mem n C) (h : InCircuitClassAt 𝒞₁ L n) :
    InCircuitClassAt 𝒞₂ L n := by
  rcases h with ⟨C, hmem, hcomp⟩
  exact ⟨C, hsub C hmem, hcomp⟩

/-! ## Section 2: Angluin's Exact Learning with Membership and Equivalence Queries -/

/-- An adaptive action issued by an exact `MQ + EQ` learner at a single interaction step. -/
inductive ExactQuery (H : Type) where
  -- Issue a membership query `MQ(x)` for the target's value on `x`.
  | mq (x : Word) : ExactQuery H
  -- Issue an equivalence query `EQ(h)` asking whether hypothesis `h` computes the target.
  | eq (h : H) : ExactQuery H
  -- Halt and output the final hypothesis `h`.
  | halt (h : H) : ExactQuery H

/-- Oracle response to a single membership or equivalence query. -/
inductive QueryAnswer where
  -- Response `b = f(x)` to a membership query `MQ(x)`.
  | mqAns (b : Bool) : QueryAnswer
  -- Response indicating that the submitted hypothesis is equivalent to the target on `{0,1}^n`.
  | eqCorrect : QueryAnswer
  -- Response returning a counterexample `(x, f x)` where `h(x) ≠ f(x)`.
  | eqCounterexample (x : Word) (val : Bool) : QueryAnswer
  deriving DecidableEq, Repr

/-- Deterministic adaptive exact learner using membership (`MQ`) and equivalence (`EQ`) queries
over hypothesis representation `H`. -/
structure DetMQEQLearner (H : Type) where
  -- Internal learner state type.
  State : Type
  -- Semantic evaluation of a hypothesis `h : H` on an input word.
  evalHyp : H → Word → Bool
  -- Default fallback hypothesis if the step budget expires without halting.
  defaultHyp : Nat → H
  -- Initial state on input arity `n`.
  init : Nat → State
  -- Next action (`mq`, `eq`, or `halt`) chosen from arity `n` and current state.
  query : Nat → State → ExactQuery H
  -- State update upon receiving an oracle answer.
  transition : Nat → State → QueryAnswer → State
  -- Upper bound on the number of `MQ + EQ` interaction steps on input arity `n`.
  maxQueries : Nat → Nat

/-- Execute a deterministic `MQ + EQ` learner for at most `fuel` query steps, returning both
the output hypothesis and the chronological list of `(x, b)` pairs revealed by `MQ` and `EQ`
counterexamples. -/
def runDetMQEQTrace {H : Type} (L : DetMQEQLearner H) (n : Nat)
    (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)) :
    Nat → L.State → List (Word × Bool) → H × List (Word × Bool)
  | 0, s, log =>
      match L.query n s with
      | .halt h => (h, log)
      | _ => (L.defaultHyp n, log)
  | fuel + 1, s, log =>
      match L.query n s with
      | .halt h => (h, log)
      | .mq x =>
          let b := mqAns x
          let s' := L.transition n s (.mqAns b)
          runDetMQEQTrace L n mqAns eqAns fuel s' ((x, b) :: log)
      | .eq h =>
          match eqAns h with
          | none => (h, log)
          | some (x, b) =>
              let s' := L.transition n s (.eqCounterexample x b)
              runDetMQEQTrace L n mqAns eqAns fuel s' ((x, b) :: log)

/-- Output hypothesis produced by `L` on slice `n` within its declared query budget
`L.maxQueries n`. -/
def runDetMQEQ {H : Type} (L : DetMQEQLearner H) (n : Nat)
    (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)) : H :=
  (runDetMQEQTrace L n mqAns eqAns (L.maxQueries n) (L.init n) []).1

/-- The trace logged by `runDetMQEQTrace` grows by at most `fuel` entries. -/
theorem runDetMQEQTrace_log_length_le {H : Type} (L : DetMQEQLearner H) (n : Nat)
    (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)) :
    ∀ (fuel : Nat) (s : L.State) (log : List (Word × Bool)),
      (runDetMQEQTrace L n mqAns eqAns fuel s log).2.length ≤ log.length + fuel
  | 0, s, log => by
      unfold runDetMQEQTrace
      cases L.query n s <;> simp
  | fuel + 1, s, log => by
      unfold runDetMQEQTrace
      cases hq : L.query n s with
      | halt h =>
          simp only [Nat.le_add_right]
      | mq x =>
          dsimp only
          have ih := runDetMQEQTrace_log_length_le L n mqAns eqAns fuel
            (L.transition n s (.mqAns (mqAns x))) ((x, mqAns x) :: log)
          simp only [List.length_cons] at ih
          omega
      | eq h =>
          dsimp only
          cases heq : eqAns h with
          | none =>
              exact Nat.le_add_right _ _
          | some xb =>
              rcases xb with ⟨x, b⟩
              dsimp only
              have ih := runDetMQEQTrace_log_length_le L n mqAns eqAns fuel
                (L.transition n s (.eqCounterexample x b)) ((x, b) :: log)
              simp only [List.length_cons] at ih
              omega

/-- Oracle consistency for `MQ + EQ` relative to target `f` on slice `n`:
every membership query on `{0,1}^n` returns `f x`, and every equivalence query on `h`
either certifies exact agreement on `{0,1}^n` (`none`) or returns a valid counterexample
`(x, f x)` of length `n` where `evalH h x ≠ f x`. -/
def ExactOracleConsistent {H : Type} (f : Word → Bool) (n : Nat)
    (evalH : H → Word → Bool) (mqAns : Word → Bool)
    (eqAns : H → Option (Word × Bool)) : Prop :=
  (∀ x : Word, x.length = n → mqAns x = f x) ∧
  (∀ h : H, match eqAns h with
    | none => ∀ x : Word, x.length = n → evalH h x = f x
    | some (x, b) => x.length = n ∧ b = f x ∧ evalH h x ≠ f x)

/-- Exact learning correctness for a deterministic `MQ + EQ` learner `L` against circuit class
`𝒞`: for every slice `n`, every target `f` in `𝒞_n`, and every adversarial consistent oracle
`(mqAns, eqAns)` for `f`, `L` outputs a hypothesis computing `f` on all `n`-bit words. -/
def ExactLearnsDet {H : Type} (L : DetMQEQLearner H) (𝒞 : CircuitClass) : Prop :=
  ∀ (n : Nat) (f : Word → Bool), InCircuitClassAt 𝒞 f n →
    ∀ (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)),
      ExactOracleConsistent f n L.evalHyp mqAns eqAns →
      ∀ x : Word, x.length = n → L.evalHyp (runDetMQEQ L n mqAns eqAns) x = f x

/-- Slice-restricted deterministic exact learning on a single input arity `n`. -/
def ExactLearnsDetAt {H : Type} (L : DetMQEQLearner H) (𝒞 : CircuitClass) (n : Nat) : Prop :=
  ∀ (f : Word → Bool), InCircuitClassAt 𝒞 f n →
    ∀ (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)),
      ExactOracleConsistent f n L.evalHyp mqAns eqAns →
      ∀ x : Word, x.length = n → L.evalHyp (runDetMQEQ L n mqAns eqAns) x = f x

/-- Global `ExactLearnsDet` implies `ExactLearnsDetAt` on every slice `n`. -/
theorem exactLearnsDet_at {H : Type} {L : DetMQEQLearner H} {𝒞 : CircuitClass}
    (h : ExactLearnsDet L 𝒞) (n : Nat) : ExactLearnsDetAt L 𝒞 n :=
  h n

/-- Randomized adaptive `MQ + EQ` learner parameterized by a uniform random bitstring
`r ∈ {0,1}^{randBits n}`. Fixing `r` yields a deterministic `MQ + EQ` learner. -/
structure RandMQEQLearner (H : Type) where
  -- Number of random bits consumed on input arity `n`.
  randBits : Nat → Nat
  -- Shared hypothesis evaluation semantics across all random seeds.
  evalHyp : H → Word → Bool
  -- Deterministic `MQ + EQ` learner obtained by fixing random seed `r`.
  withSeed : Word → DetMQEQLearner H
  -- Every seeded learner uses the shared hypothesis semantics `evalHyp`.
  evalHyp_eq : ∀ r : Word, (withSeed r).evalHyp = evalHyp
  -- Uniform upper bound on query steps independent of the random seed.
  maxQueries : Nat → Nat
  -- Each seeded learner's query budget is bounded by `maxQueries`.
  maxQueries_le : ∀ (r : Word) (n : Nat), (withSeed r).maxQueries n ≤ maxQueries n

/-- Number of random seeds `r ∈ wordsOfLen (L.randBits n)` on which `L` outputs a hypothesis
agreeing with `f` on every `n`-bit input. -/
def randExactSuccessCount {H : Type} (L : RandMQEQLearner H) (n : Nat)
    (f : Word → Bool) (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)) : Nat :=
  ((wordsOfLen (L.randBits n)).filter fun r =>
    let h := runDetMQEQ (L.withSeed r) n mqAns eqAns
    (wordsOfLen n).all fun x => decide (L.evalHyp h x = f x)).length

/-- Randomized exact learning with `MQ + EQ` (error probability `≤ 1 / invDelta n`, e.g.
`invDelta = fun _ => 3` for standard confidence `≥ 2/3`). -/
def ExactLearnsRand {H : Type} (L : RandMQEQLearner H) (𝒞 : CircuitClass)
    (invDelta : Nat → Nat) : Prop :=
  ∀ (n : Nat) (f : Word → Bool), InCircuitClassAt 𝒞 f n →
    ∀ (mqAns : Word → Bool) (eqAns : H → Option (Word × Bool)),
      ExactOracleConsistent f n L.evalHyp mqAns eqAns →
      (invDelta n - 1) * 2 ^ (L.randBits n) ≤
        invDelta n * randExactSuccessCount L n f mqAns eqAns

/-! ## Section 3: Lexicographically-First Equivalence Oracles and Query Locality -/

/-- Constructive lexicographically-first counterexample oracle against a target function `f`
on slice `n`: scans `wordsOfLen n` in canonical order and returns either `none` (when `h`
agrees with `f` on all `{0,1}^n`) or `some (x, f x)` for the first `x` with `h x ≠ f x`. -/
def lexFirstCounterexample (n : Nat) (f h : Word → Bool) : Option (Word × Bool) :=
  ((wordsOfLen n).find? fun x => decide (h x ≠ f x)).map fun x => (x, f x)

/-- `lexFirstCounterexample` returns `none` iff `h` agrees with `f` on all `n`-bit words. -/
theorem lexFirstCounterexample_none_iff (n : Nat) (f h : Word → Bool) :
    lexFirstCounterexample n f h = none ↔ ∀ x : Word, x.length = n → h x = f x := by
  unfold lexFirstCounterexample
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro hall x hx
    have hmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hx
    have hnd := hall x hmem
    simpa [decide_eq_true_eq] using hnd
  · intro hall x hmem
    have hx : x.length = n := (mem_wordsOfLen_iff n x).mp hmem
    simp [hall x hx]

private theorem find?_some_min_index {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (a : α), xs.find? p = some a →
      ∃ i : Nat, ∃ hi : i < xs.length, xs[i]'hi = a ∧ p a = true ∧
        ∀ j : Nat, (hj : j < i) → p (xs[j]'(Nat.lt_trans hj hi)) = false
  | [], _, h => by simp [List.find?] at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hpx : p x with
      | true =>
          simp only [hpx] at h
          have hxa : x = a := Option.some.inj h
          subst hxa
          exact ⟨0, Nat.zero_lt_succ _, rfl, hpx, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | false =>
          simp only [hpx] at h
          obtain ⟨i, hi, heq, hpa, hmin⟩ := find?_some_min_index p xs a h
          refine ⟨i + 1, Nat.succ_lt_succ hi, heq, hpa, fun j hj => ?_⟩
          cases j with
          | zero => exact hpx
          | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)

/-- Full specification of `lexFirstCounterexample` when it returns `some (x, b)`:
`x` has length `n`, `b = f x`, `h x ≠ f x`, and `h` agrees with `f` on every strictly
earlier word in `wordsOfLen n`. -/
theorem lexFirstCounterexample_some_spec (n : Nat) (f h : Word → Bool)
    {x : Word} {b : Bool} (hsome : lexFirstCounterexample n f h = some (x, b)) :
    x.length = n ∧ b = f x ∧ h x ≠ f x ∧
      ∀ (i j : Nat) (hi : i < (wordsOfLen n).length) (hj : j < i),
        let ws := wordsOfLen n
        ws[i]'hi = x →
        h (ws[j]'(Nat.lt_trans hj hi)) = f (ws[j]'(Nat.lt_trans hj hi)) := by
  unfold lexFirstCounterexample at hsome
  cases hf : (wordsOfLen n).find? (fun y => decide (h y ≠ f y)) with
  | none =>
      rw [hf] at hsome
      cases hsome
  | some y =>
      rw [hf] at hsome
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      obtain ⟨k, hk, hget, hp, hmin⟩ := find?_some_min_index _ (wordsOfLen n) y hf
      have hy_mem : y ∈ wordsOfLen n := hget ▸ List.getElem_mem hk
      have hy_len : y.length = n := (mem_wordsOfLen_iff n y).mp hy_mem
      have hne : h y ≠ f y := by simpa [decide_eq_true_eq] using hp
      refine ⟨hy_len, rfl, hne, fun i j hi hj hgeti => ?_⟩
      have hik : i = k := by
        have hnodup := wordsOfLen_nodup n
        have hfin : (⟨i, hi⟩ : Fin (wordsOfLen n).length) = ⟨k, hk⟩ :=
          List.nodup_iff_injective_getElem.mp hnodup (hgeti.trans hget.symm)
        exact Fin.mk.inj hfin
      subst hik
      have hfalse := hmin j hj
      simpa [decide_eq_false_iff_not] using hfalse

/-- Pairing `f` itself as `MQ` oracle with `lexFirstCounterexample` yields a valid
`ExactOracleConsistent` oracle for `f` on slice `n`. -/
theorem lexFirstCounterexample_consistent {H : Type} (n : Nat) (f : Word → Bool)
    (evalH : H → Word → Bool) :
    ExactOracleConsistent f n evalH f (fun h => lexFirstCounterexample n f (evalH h)) := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  dsimp only
  cases heq : lexFirstCounterexample n f (evalH h) with
  | none =>
      exact (lexFirstCounterexample_none_iff n f (evalH h)).mp heq
  | some xb =>
      obtain ⟨hlen, hb, hne, _⟩ := lexFirstCounterexample_some_spec n f (evalH h) heq
      exact ⟨hlen, hb, hne⟩

/-- Equivalence oracle backed directly by a `2^n`-bit truth table `T`. -/
def tableEQOracle (n : Nat) (T : Word) (h : Word → Bool) : Option (Word × Bool) :=
  lexFirstCounterexample n (ConstructiveKarpLipton.evalTable n T) h

/-- Equivalence oracle backed directly by an `OracleCircuit.Circuit` `C`. -/
def circuitEQOracle (n : Nat) (C : OracleCircuit.Circuit) (h : Word → Bool) :
    Option (Word × Bool) :=
  lexFirstCounterexample n (ConstructiveKarpLipton.evalPure C) h

/-- `tableEQOracle` is consistent for `evalTable n T` on slice `n`. -/
theorem tableEQOracle_consistent {H : Type} (n : Nat) (T : Word) (evalH : H → Word → Bool) :
    ExactOracleConsistent (ConstructiveKarpLipton.evalTable n T) n evalH
      (ConstructiveKarpLipton.evalTable n T) (fun h => tableEQOracle n T (evalH h)) :=
  lexFirstCounterexample_consistent n (ConstructiveKarpLipton.evalTable n T) evalH

/-- `circuitEQOracle` is consistent for `evalPure C` on slice `n`. -/
theorem circuitEQOracle_consistent {H : Type} (n : Nat) (C : OracleCircuit.Circuit)
    (evalH : H → Word → Bool) :
    ExactOracleConsistent (ConstructiveKarpLipton.evalPure C) n evalH
      (ConstructiveKarpLipton.evalPure C) (fun h => circuitEQOracle n C (evalH h)) :=
  lexFirstCounterexample_consistent n (ConstructiveKarpLipton.evalPure C) evalH

/-- Query-locality invariance: if two oracle pairs `(mq₁, eq₁)` and `(mq₂, eq₂)` agree
pointwise, then `L` produces the exact same hypothesis and query trace under both. -/
theorem detMQEQ_trace_invariance {H : Type} (L : DetMQEQLearner H) (n : Nat)
    (mq₁ mq₂ : Word → Bool) (eq₁ eq₂ : H → Option (Word × Bool))
    (hmq : ∀ x, mq₁ x = mq₂ x) (heq : ∀ h, eq₁ h = eq₂ h) :
    ∀ (fuel : Nat) (s : L.State) (log : List (Word × Bool)),
      runDetMQEQTrace L n mq₁ eq₁ fuel s log = runDetMQEQTrace L n mq₂ eq₂ fuel s log
  | 0, s, log => by unfold runDetMQEQTrace; rfl
  | fuel + 1, s, log => by
      unfold runDetMQEQTrace
      cases L.query n s with
      | halt h => rfl
      | mq x =>
          dsimp only
          rw [hmq x]
          exact detMQEQ_trace_invariance L n mq₁ mq₂ eq₁ eq₂ hmq heq fuel _ _
      | eq h =>
          dsimp only
          rw [heq h]
          cases eq₂ h with
          | none => rfl
          | some xb =>
              exact detMQEQ_trace_invariance L n mq₁ mq₂ eq₁ eq₂ hmq heq fuel _ _

/-! ## Section 4: Uniform-Distribution PAC + MQ Learning and Angluin's Simulation -/

/-- Exact number of `n`-bit inputs `x ∈ wordsOfLen n` on which `h` and `f` disagree. -/
def disagreeCount (n : Nat) (h f : Word → Bool) : Nat :=
  ((wordsOfLen n).filter fun x => decide (h x ≠ f x)).length

/-- Exact finite-counting `disagreeCount` is symmetric. -/
theorem disagreeCount_symm (n : Nat) (h f : Word → Bool) :
    disagreeCount n h f = disagreeCount n f h := by
  unfold disagreeCount
  congr 1
  refine List.filter_congr fun x _ => ?_
  by_cases he : h x = f x <;> simp [he, eq_comm]

/-- `disagreeCount n h f ≤ 2^n`. -/
theorem disagreeCount_le (n : Nat) (h f : Word → Bool) :
    disagreeCount n h f ≤ 2 ^ n := by
  unfold disagreeCount
  calc ((wordsOfLen n).filter _).length
      ≤ (wordsOfLen n).length := List.length_filter_le _ _
    _ = 2 ^ n := wordsOfLen_length n

/-- `disagreeCount n h f = 0` iff `h` agrees with `f` on every `n`-bit word. -/
theorem disagreeCount_eq_zero_iff (n : Nat) (h f : Word → Bool) :
    disagreeCount n h f = 0 ↔ ∀ x : Word, x.length = n → h x = f x := by
  unfold disagreeCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hall x hx
    have hnd := hall x ((mem_wordsOfLen_iff n x).mpr hx)
    simpa [decide_eq_true_eq] using hnd
  · intro hall x hx
    simp [hall x ((mem_wordsOfLen_iff n x).mp hx)]

/-- Exact integer cross-multiplied accuracy predicate: `h` approximates `f` on `{0,1}^n` with
uniform error at most `1 / invEps` (`invEps * disagreeCount n h f ≤ 2^n`). -/
def ApproxCorrect (n invEps : Nat) (h f : Word → Bool) : Prop :=
  invEps * disagreeCount n h f ≤ 2 ^ n

/-- `ApproxCorrect` is decidable. -/
instance (n invEps : Nat) (h f : Word → Bool) : Decidable (ApproxCorrect n invEps h f) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Exact agreement implies `ApproxCorrect` for any `invEps`. -/
theorem approxCorrect_of_eq {n invEps : Nat} {h f : Word → Bool}
    (heq : ∀ x : Word, x.length = n → h x = f x) : ApproxCorrect n invEps h f := by
  unfold ApproxCorrect
  rw [(disagreeCount_eq_zero_iff n h f).mpr heq, Nat.mul_zero]
  exact Nat.zero_le _

/-- Weak accuracy predicate: `h` beats random guessing on `f` by at least `1 / invGamma`
(i.e. `disagreeCount / 2^n ≤ 1/2 - 1/invGamma`, cross-multiplied as
`2 * invGamma * disagreeCount n h f ≤ (invGamma - 2) * 2^n`). -/
def WeakApproxCorrect (n invGamma : Nat) (h f : Word → Bool) : Prop :=
  2 * invGamma * disagreeCount n h f ≤ (invGamma - 2) * 2 ^ n

/-- `WeakApproxCorrect` is decidable. -/
instance (n invGamma : Nat) (h f : Word → Bool) : Decidable (WeakApproxCorrect n invGamma h f) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Adaptive action of a `PAC + MQ` learner (membership queries or halting with a hypothesis). -/
inductive MQAction (H : Type) where
  -- Issue an adaptive membership query `MQ(x)`.
  | mq (x : Word) : MQAction H
  -- Halt and output hypothesis `h`.
  | halt (h : H) : MQAction H

/-- Uniform-distribution `PAC + MQ` learner with explicit random-bit budget `randBits n` and
adaptive membership-query budget `maxQueries n`. Random examples from `U_n` are subsumed by
drawing `n`-bit strings from the random tape `r` and issuing membership queries on them. -/
structure PACMQLearner (H : Type) where
  -- Internal learner state type.
  State : Type
  -- Semantic evaluation of hypotheses.
  evalHyp : H → Word → Bool
  -- Default fallback hypothesis if the query budget expires without halting.
  defaultHyp : Nat → H
  -- Number of random bits consumed on input arity `n`.
  randBits : Nat → Nat
  -- Upper bound on adaptive membership queries issued per run on input arity `n`.
  maxQueries : Nat → Nat
  -- Initial state determined by input arity `n` and random seed `r`.
  init : Nat → Word → State
  -- Next action (`mq` or `halt`) determined by arity `n` and current state.
  action : Nat → State → MQAction H
  -- State transition upon receiving the Boolean answer to `MQ(x)`.
  transition : Nat → State → Bool → State

/-- Run a `PAC + MQ` learner for at most `fuel` adaptive membership queries, returning both the
output hypothesis and the list of queried `(x, f x)` pairs. -/
def runPACMQTrace {H : Type} (L : PACMQLearner H) (n : Nat) (f : Word → Bool) :
    Nat → L.State → List (Word × Bool) → H × List (Word × Bool)
  | 0, s, log =>
      match L.action n s with
      | .halt h => (h, log)
      | .mq _ => (L.defaultHyp n, log)
  | fuel + 1, s, log =>
      match L.action n s with
      | .halt h => (h, log)
      | .mq x =>
          let b := f x
          let s' := L.transition n s b
          runPACMQTrace L n f fuel s' ((x, b) :: log)

/-- Output hypothesis produced by `PACMQLearner` `L` on slice `n` with random seed `r` and
membership oracle `f`. -/
def runPACMQ {H : Type} (L : PACMQLearner H) (n : Nat) (r : Word) (f : Word → Bool) : H :=
  (runPACMQTrace L n f (L.maxQueries n) (L.init n r) []).1

/-- The number of membership queries logged by `runPACMQTrace` is at most `log.length + fuel`. -/
theorem runPACMQTrace_log_length_le {H : Type} (L : PACMQLearner H) (n : Nat) (f : Word → Bool) :
    ∀ (fuel : Nat) (s : L.State) (log : List (Word × Bool)),
      (runPACMQTrace L n f fuel s log).2.length ≤ log.length + fuel
  | 0, s, log => by
      unfold runPACMQTrace
      cases L.action n s <;> simp
  | fuel + 1, s, log => by
      unfold runPACMQTrace
      cases L.action n s with
      | halt h => simp only [Nat.le_add_right]
      | mq x =>
          dsimp only
          have ih := runPACMQTrace_log_length_le L n f fuel
            (L.transition n s (f x)) ((x, f x) :: log)
          simp only [List.length_cons] at ih
          omega

/-- Every entry already in `log` remains in the final trace returned by `runPACMQTrace`. -/
theorem runPACMQTrace_log_subset {H : Type} (L : PACMQLearner H) (n : Nat) (f : Word → Bool) :
    ∀ (fuel : Nat) (s : L.State) (log : List (Word × Bool)) (xb : Word × Bool),
      xb ∈ log → xb ∈ (runPACMQTrace L n f fuel s log).2
  | 0, s, log, xb, hmem => by
      unfold runPACMQTrace
      cases L.action n s <;> exact hmem
  | fuel + 1, s, log, xb, hmem => by
      unfold runPACMQTrace
      cases L.action n s with
      | halt h => exact hmem
      | mq x =>
          exact runPACMQTrace_log_subset L n f fuel _ ((x, f x) :: log) xb
            (List.mem_cons_of_mem _ hmem)

/-- Query locality of `runPACMQTrace`: if `f₁` and `f₂` agree on every queried point in the
final trace of `L` on `f₁`, then `L` produces the exact same hypothesis and trace on `f₂`. -/
theorem runPACMQTrace_local {H : Type} (L : PACMQLearner H) (n : Nat) (f₁ f₂ : Word → Bool) :
    ∀ (fuel : Nat) (s : L.State) (log : List (Word × Bool)),
      (∀ xb ∈ (runPACMQTrace L n f₁ fuel s log).2, f₁ xb.1 = f₂ xb.1) →
      runPACMQTrace L n f₁ fuel s log = runPACMQTrace L n f₂ fuel s log
  | 0, s, log, _ => by
      unfold runPACMQTrace
      cases L.action n s <;> rfl
  | fuel + 1, s, log, hagree => by
      unfold runPACMQTrace
      cases ha : L.action n s with
      | halt h => rfl
      | mq x =>
          dsimp only
          unfold runPACMQTrace at hagree
          simp only [ha] at hagree
          have hx_in : (x, f₁ x) ∈
              (runPACMQTrace L n f₁ fuel (L.transition n s (f₁ x)) ((x, f₁ x) :: log)).2 :=
            runPACMQTrace_log_subset L n f₁ fuel _ ((x, f₁ x) :: log) (x, f₁ x) List.mem_cons_self
          have hfx : f₁ x = f₂ x := hagree (x, f₁ x) hx_in
          rw [← hfx]
          exact runPACMQTrace_local L n f₁ f₂ fuel _ ((x, f₁ x) :: log) hagree

/-- Number of random seeds `r ∈ wordsOfLen (L.randBits n)` on which `L` outputs a
`(1 / invEps)`-accurate hypothesis for `f` on slice `n`. -/
def pacGoodSeeds {H : Type} (L : PACMQLearner H) (n invEps : Nat) (f : Word → Bool) : Nat :=
  ((wordsOfLen (L.randBits n)).filter fun r =>
    decide (ApproxCorrect n invEps (L.evalHyp (runPACMQ L n r f)) f)).length

/-- Uniform-distribution `PAC + MQ` learning of circuit class `𝒞` with error `≤ 1 / invEps n`
and confidence `≥ 1 - 1 / invDelta n`. -/
def PACLearnsUniform {H : Type} (L : PACMQLearner H) (𝒞 : CircuitClass)
    (invEps invDelta : Nat → Nat) : Prop :=
  ∀ (n : Nat) (f : Word → Bool), InCircuitClassAt 𝒞 f n →
    (invDelta n - 1) * 2 ^ (L.randBits n) ≤ invDelta n * pacGoodSeeds L n (invEps n) f

/-- Number of random seeds `r ∈ wordsOfLen (L.randBits n)` on which `L` achieves weak
accuracy `≥ 1/2 + 1 / invGamma` on `f` at slice `n`. -/
def weakPacGoodSeeds {H : Type} (L : PACMQLearner H) (n invGamma : Nat) (f : Word → Bool) : Nat :=
  ((wordsOfLen (L.randBits n)).filter fun r =>
    decide (WeakApproxCorrect n invGamma (L.evalHyp (runPACMQ L n r f)) f)).length

/-- Weak uniform-distribution `PAC + MQ` learning of circuit class `𝒞` with advantage
`1 / invGamma n` and confidence `≥ 1 - 1 / invDelta n`. -/
def WeakPACLearnsUniform {H : Type} (L : PACMQLearner H) (𝒞 : CircuitClass)
    (invGamma invDelta : Nat → Nat) : Prop :=
  ∀ (n : Nat) (f : Word → Bool), InCircuitClassAt 𝒞 f n →
    (invDelta n - 1) * 2 ^ (L.randBits n) ≤ invDelta n * weakPacGoodSeeds L n (invGamma n) f

/-- Split a bitstring of length `m * n` into `m` consecutive `n`-bit uniform sample words. -/
def splitSamples (n : Nat) : Nat → Word → List Word
  | 0, _ => []
  | m + 1, r => r.take n :: splitSamples n m (r.drop n)

/-- `splitSamples n m r` always returns `m` words. -/
theorem splitSamples_length (n m : Nat) (r : Word) : (splitSamples n m r).length = m := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih => simp [splitSamples, ih]

/-- Count of `m`-tuples of `n`-bit words (encoded as bitstrings of length `m * n`) on which
`h` agrees with `f` at every sample point. -/
def agreeingTuplesCount (n m : Nat) (h f : Word → Bool) : Nat :=
  ((wordsOfLen (m * n)).filter fun r =>
    (splitSamples n m r).all fun x => decide (h x = f x)).length

private theorem wordsOfLen_add (a b : Nat) :
    wordsOfLen (a + b) = (wordsOfLen a).flatMap (fun u => (wordsOfLen b).map (fun v => u ++ v)) := by
  induction a with
  | zero =>
      simp [wordsOfLen]
  | succ a ih =>
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      rw [hsucc]
      simp only [wordsOfLen, ih, List.flatMap_append, List.flatMap_map, List.map_flatMap,
        List.map_map]
      rfl

private theorem list_filter_flatMap {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).filter p = l.flatMap (fun a => (g a).filter p) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem list_length_filter_map {α β : Type} (l : List α) (g : α → β) (p : β → Bool) :
    ((l.map g).filter p).length = (l.filter (fun a => p (g a))).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (g a) <;> simp [ih]

/-- Exact product formula for Angluin's uniform-sample equivalence test: the number of
`(m * n)`-bit strings whose `m` samples all agree with `f` on `h` is exactly
`(2^n - disagreeCount n h f)^m`. -/
theorem agreeingTuplesCount_eq (n m : Nat) (h f : Word → Bool) :
    agreeingTuplesCount n m h f = (2 ^ n - disagreeCount n h f) ^ m := by
  induction m with
  | zero =>
      simp [agreeingTuplesCount, splitSamples, wordsOfLen]
  | succ m ih =>
      unfold agreeingTuplesCount
      have hmn : (m + 1) * n = n + m * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmn, wordsOfLen_add n (m * n), list_filter_flatMap]
      have hagree_count :
          ((wordsOfLen n).filter fun u => decide (h u = f u)).length =
            2 ^ n - disagreeCount n h f := by
        have hsum :
            ((wordsOfLen n).filter fun u => decide (h u = f u)).length +
              disagreeCount n h f = (wordsOfLen n).length := by
          unfold disagreeCount
          have hcomp : ∀ l : List Word,
              (l.filter fun u => decide (h u = f u)).length +
                (l.filter fun u => decide (h u ≠ f u)).length = l.length := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx =>
                simp only [List.filter_cons, List.length_cons]
                by_cases hx : h x = f x
                · have h1 : decide (h x = f x) = true := decide_eq_true hx
                  have h2 : decide (h x ≠ f x) = false := decide_eq_false (not_not.mpr hx)
                  rw [h1, h2]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
                · have h1 : decide (h x = f x) = false := decide_eq_false hx
                  have h2 : decide (h x ≠ f x) = true := decide_eq_true hx
                  rw [h1, h2]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
          exact hcomp (wordsOfLen n)
        rw [wordsOfLen_length n] at hsum
        omega
      have hterm : ∀ u ∈ wordsOfLen n,
          (((wordsOfLen (m * n)).map fun v => u ++ v).filter fun r =>
            (splitSamples n (m + 1) r).all fun x => decide (h x = f x)).length =
            if decide (h u = f u) then agreeingTuplesCount n m h f else 0 := by
        intro u hu
        have hulen : u.length = n := (mem_wordsOfLen_iff n u).mp hu
        rw [list_length_filter_map]
        have hpred : ∀ v : Word,
            ((splitSamples n (m + 1) (u ++ v)).all fun x => decide (h x = f x)) =
              (decide (h u = f u) &&
                ((splitSamples n m v).all fun x => decide (h x = f x))) := by
          intro v
          simp only [splitSamples, List.all_cons, List.take_left' hulen, List.drop_left' hulen]
        have hfilt : ((wordsOfLen (m * n)).filter fun v =>
            (splitSamples n (m + 1) (u ++ v)).all fun x => decide (h x = f x)) =
            ((wordsOfLen (m * n)).filter fun v =>
              decide (h u = f u) &&
                ((splitSamples n m v).all fun x => decide (h x = f x))) := by
          refine List.filter_congr fun v _ => hpred v
        rw [hfilt]
        cases huf : decide (h u = f u) with
        | false =>
            simp
        | true =>
            simp [agreeingTuplesCount]
      have hflat : ∀ (l : List Word),
          (∀ u ∈ l,
            (((wordsOfLen (m * n)).map fun v => u ++ v).filter fun r =>
              (splitSamples n (m + 1) r).all fun x => decide (h x = f x)).length =
              if decide (h u = f u) then agreeingTuplesCount n m h f else 0) →
          (l.flatMap fun u =>
            ((wordsOfLen (m * n)).map fun v => u ++ v).filter fun r =>
              (splitSamples n (m + 1) r).all fun x => decide (h x = f x)).length =
            (l.filter fun u => decide (h u = f u)).length * agreeingTuplesCount n m h f := by
        intro l hl
        induction l with
        | nil => simp
        | cons u tl ihtl =>
            simp only [List.flatMap_cons, List.length_append, List.filter_cons]
            rw [hl u List.mem_cons_self,
              ihtl (fun w hw => hl w (List.mem_cons_of_mem u hw))]
            cases decide (h u = f u) with
            | false => simp
            | true =>
                simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hflat (wordsOfLen n) hterm, hagree_count, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Angluin's `EQ`-to-Random-Sample Error Bound:** if `h` is NOT `(1 / invEps)`-accurate
for `f` on slice `n` (`2^n < invEps * disagreeCount n h f`), then across all `2^(m * n)`
uniform `m`-sample draws, the probability that `h` falsely passes all `m` samples is at most
`((invEps - 1) / invEps)^m`, expressed in exact integers as:
`invEps ^ m * agreeingTuplesCount n m h f ≤ (invEps - 1) ^ m * (2 ^ n) ^ m`. -/
theorem angluin_eq_simulation_failure_bound {n m invEps : Nat} {h f : Word → Bool}
    (hbad : 2 ^ n < invEps * disagreeCount n h f) :
    invEps ^ m * agreeingTuplesCount n m h f ≤ (invEps - 1) ^ m * (2 ^ n) ^ m := by
  rw [agreeingTuplesCount_eq, ← Nat.mul_pow, ← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have hle : disagreeCount n h f ≤ 2 ^ n := disagreeCount_le n h f
  have hpos : 1 ≤ invEps := by
    cases invEps with
    | zero => simp at hbad
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.one_mul]
  omega

/-! ## Section 5: Halving Algorithm and Majority-Vote Hypothesis Combining -/

/-- Pointwise majority vote over a finite list of hypotheses `V : List H`. Breaks ties in
favor of `true`. -/
def majHyp {H : Type} (evalH : H → Word → Bool) (V : List H) (x : Word) : Bool :=
  decide (V.length ≤ 2 * (V.filter fun h => evalH h x).length)

/-- Filter a version space `V` to hypotheses consistent with counterexample `(x, val)`. -/
def halvingFilter {H : Type} (evalH : H → Word → Bool) (V : List H)
    (x : Word) (val : Bool) : List H :=
  V.filter fun h => decide (evalH h x = val)

/-- Partitioning a finite list by a Boolean predicate preserves total length. -/
theorem list_filter_partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

/-- Filtering a filtered sublist by `q` produces no more elements than filtering the original list. -/
theorem list_filter_subset_length {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a <;> cases hq : q a <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
          List.length_cons] <;> omega

/-- **Core Halving Lemma:** whenever the pointwise majority hypothesis `majHyp evalH V`
disagrees with `val` on `x`, filtering `V` to hypotheses predicting `val` on `x` at least
halves the size of the version space (`2 * |V'| ≤ |V|`). -/
theorem halving_eliminates_half {H : Type} (evalH : H → Word → Bool) (V : List H)
    (x : Word) (val : Bool) (hdis : majHyp evalH V x ≠ val) :
    2 * (halvingFilter evalH V x val).length ≤ V.length := by
  have hpart :
      (V.filter fun h => evalH h x).length +
        (V.filter fun h => !evalH h x).length = V.length :=
    list_filter_partition_length V (fun h => evalH h x)
  unfold halvingFilter majHyp at *
  cases val with
  | false =>
      have htrue : V.length ≤ 2 * (V.filter fun h => evalH h x).length := by
        by_contra hlt
        simp only [decide_eq_false hlt] at hdis
        exact hdis rfl
      have heq : (V.filter fun h => decide (evalH h x = false)) =
          (V.filter fun h => !evalH h x) := by
        refine List.filter_congr fun h _ => ?_
        cases evalH h x <;> rfl
      rw [heq]
      omega
  | true =>
      have hlt : ¬ (V.length ≤ 2 * (V.filter fun h => evalH h x).length) := by
        intro hle
        simp only [decide_eq_true hle] at hdis
        exact hdis rfl
      have heq : (V.filter fun h => decide (evalH h x = true)) =
          (V.filter fun h => evalH h x) := by
        refine List.filter_congr fun h _ => ?_
        cases evalH h x <;> rfl
      rw [heq]
      omega

/-- Exact Halving learner over a slice-indexed finite concept list `concepts n : List H` using
only Equivalence Queries (`0` MQs). Its hypothesis representation is `List H` evaluated via
`majHyp evalH`. -/
def halvingExactLearner {H : Type} (evalH : H → Word → Bool)
    (concepts : Nat → List H) (eqBudget : Nat → Nat) : DetMQEQLearner (List H) where
  State := List H
  evalHyp := majHyp evalH
  defaultHyp := fun n => concepts n
  init := fun n => concepts n
  query := fun _ V => .eq V
  transition := fun _ V ans =>
    match ans with
    | .eqCounterexample x val => halvingFilter evalH V x val
    | _ => V
  maxQueries := eqBudget

/-- Any target concept `c ∈ V` agreeing with `f` on slice `n` survives every consistent
`halvingFilter` step. -/
theorem mem_halvingFilter_of_target {H : Type} (evalH : H → Word → Bool)
    {V : List H} {c : H} {f : Word → Bool} {n : Nat}
    (hc : c ∈ V) (hcf : ∀ x : Word, x.length = n → evalH c x = f x)
    {x : Word} {val : Bool} (hx : x.length = n) (hval : val = f x) :
    c ∈ halvingFilter evalH V x val := by
  unfold halvingFilter
  rw [List.mem_filter]
  exact ⟨hc, by simp [hcf x hx, hval]⟩

private theorem halving_trace_exact {H : Type} (evalH : H → Word → Bool)
    (concepts : Nat → List H) (eqBudget : Nat → Nat) (n : Nat)
    (f : Word → Bool) (mqAns : Word → Bool) (eqAns : List H → Option (Word × Bool))
    (hcons : ExactOracleConsistent f n (majHyp evalH) mqAns eqAns) :
    ∀ (k : Nat) (V : List H) (log : List (Word × Bool)) (c : H),
      c ∈ V → (∀ x : Word, x.length = n → evalH c x = f x) →
      V.length < 2 ^ k →
      ∀ x : Word, x.length = n →
        majHyp evalH (runDetMQEQTrace (halvingExactLearner evalH concepts eqBudget)
          n mqAns eqAns k V log).1 x = f x
  | 0, V, _, c, hc, _, hlt => by
      have hpos : 1 ≤ V.length := List.length_pos_of_mem hc
      simp only [Nat.pow_zero] at hlt
      omega
  | k + 1, V, log, c, hc, hcf, hlt => by
      intro x hx
      simp only [runDetMQEQTrace, halvingExactLearner]
      cases heq : eqAns V with
      | none =>
          have hall := hcons.2 V
          rw [heq] at hall
          exact hall x hx
      | some xb =>
          have hspec := hcons.2 V
          rw [heq] at hspec
          rcases hspec with ⟨hxlen, hxb, hdis⟩
          have hc' : c ∈ halvingFilter evalH V xb.1 xb.2 :=
            mem_halvingFilter_of_target evalH hc hcf hxlen hxb
          have hhalf : 2 * (halvingFilter evalH V xb.1 xb.2).length ≤ V.length :=
            halving_eliminates_half evalH V xb.1 xb.2 (by simpa [hxb] using hdis)
          have hlt' : (halvingFilter evalH V xb.1 xb.2).length < 2 ^ k := by
            rw [Nat.pow_succ] at hlt
            omega
          exact halving_trace_exact evalH concepts eqBudget n f mqAns eqAns hcons
            k (halvingFilter evalH V xb.1 xb.2) (xb :: log) c hc' hcf hlt' x hx

/-- **Exact Halving Theorem (`halving_eq_bound`):** if a target function `f` on slice `n` is
realized by some concept `c ∈ concepts n` and `(concepts n).length < 2 ^ (eqBudget n)`, then
`halvingExactLearner` exact-learns `f` in at most `eqBudget n` equivalence queries (and `0`
membership queries) against any consistent adversarial equivalence oracle. -/
theorem halving_eq_bound {H : Type} (evalH : H → Word → Bool)
    (concepts : Nat → List H) (eqBudget : Nat → Nat) (n : Nat)
    (f : Word → Bool) (c : H) (hc : c ∈ concepts n)
    (hcf : ∀ x : Word, x.length = n → evalH c x = f x)
    (hcard : (concepts n).length < 2 ^ (eqBudget n))
    (mqAns : Word → Bool) (eqAns : List H → Option (Word × Bool))
    (hcons : ExactOracleConsistent f n (majHyp evalH) mqAns eqAns) :
    ∀ x : Word, x.length = n →
      majHyp evalH (runDetMQEQ (halvingExactLearner evalH concepts eqBudget) n mqAns eqAns) x =
        f x := by
  exact halving_trace_exact evalH concepts eqBudget n f mqAns eqAns hcons
    (eqBudget n) (concepts n) [] c hc hcf hcard

/-- Exact Fubini / double-counting identity for a Boolean relation `p` over two finite lists. -/
theorem sum_filter_indicators {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map fun x => (ys.filter fun y => p x y).length).sum =
      (ys.map fun y => (xs.filter fun x => p x y).length).sum := by
  induction xs with
  | nil =>
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil,
          List.length_nil, List.sum_cons, Nat.zero_add]; exact ih
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have hcons : ((x :: xs).filter fun a => p a y).length =
              (if p x y = true then 1 else 0) + (xs.filter fun a => p a y).length := by
            rw [List.filter_cons]
            cases p x y
            · simp
            · simp; omega
          rw [hcons]
          cases p x y
          · simp; omega
          · simp; omega

/-- Pointwise upper bound on a finite list sum: if every `a ∈ l` satisfies `w a ≤ B`,
then `(l.map w).sum ≤ l.length * B`. -/
theorem list_sum_le_mul_length {α : Type} (l : List α) (w : α → Nat) (B : Nat)
    (h : ∀ a ∈ l, w a ≤ B) : (l.map w).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := h a List.mem_cons_self
      have htl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact Markov lower bound on a finite list sum: if every `a ∈ l` with `p a = true` satisfies
`T ≤ w a`, then `(l.filter p).length * T ≤ (l.map w).sum`. -/
theorem list_mul_filter_le_sum {α : Type} (l : List α) (w : α → Nat) (p : α → Bool)
    (T : Nat) (h : ∀ a ∈ l, p a = true → T ≤ w a) :
    (l.filter p).length * T ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      have ihtl := ih (fun b hb hp => h b (List.mem_cons_of_mem a hb) hp)
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      | true =>
          have ha := h a List.mem_cons_self hpa
          simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega

/-- **Hypothesis-Combining Majority Error Bound (`majority_of_good_hyps_disagree_le`):**
Given a committee `hs : List H` of hypotheses in which a sublist `good` of hypotheses each
have `disagreeCount n (evalH h) f ≤ E`, if every element of `good` is drawn from `hs`
(specifically `good = hs.filter isGood`), then whenever `hs.length / 2 < good.length`:
`(good.length - hs.length / 2) * disagreeCount n (majHyp evalH hs) f ≤ good.length * E`. -/
theorem majority_of_good_hyps_disagree_le {H : Type} (evalH : H → Word → Bool)
    (hs : List H) (isGood : H → Bool) (n E : Nat) (f : Word → Bool)
    (hgood : ∀ h ∈ hs.filter isGood, disagreeCount n (evalH h) f ≤ E) :
    ((hs.filter isGood).length - hs.length / 2) * disagreeCount n (majHyp evalH hs) f ≤
      (hs.filter isGood).length * E := by
  let G := hs.filter isGood
  let xs := wordsOfLen n
  let err (x : Word) (h : H) : Bool := decide (evalH h x ≠ f x)
  have hpoint : ∀ x ∈ xs, decide (majHyp evalH hs x ≠ f x) = true →
      G.length - hs.length / 2 ≤ (G.filter fun h => err x h).length := by
    intro x _ hdis
    have hdis' : majHyp evalH hs x ≠ f x := by simpa [decide_eq_true_eq] using hdis
    have hmaj_err : hs.length ≤ 2 * (hs.filter fun h => err x h).length := by
      have hbad_agree : 2 * (halvingFilter evalH hs x (f x)).length ≤ hs.length :=
        halving_eliminates_half evalH hs x (f x) hdis'
      have hsum :
          (halvingFilter evalH hs x (f x)).length +
            (hs.filter fun h => err x h).length = hs.length := by
        have hfl : halvingFilter evalH hs x (f x) = hs.filter (fun h => !err x h) := by
          unfold halvingFilter err
          refine List.filter_congr fun h _ => ?_
          cases evalH h x <;> cases f x <;> rfl
        rw [hfl, Nat.add_comm]
        exact list_filter_partition_length hs (fun h => err x h)
      omega
    have hsub : (hs.filter fun h => !err x h).length ≤ hs.length / 2 := by
      have hsum := list_filter_partition_length hs (fun h => err x h)
      omega
    have hg_not_err : (G.filter fun h => !err x h).length ≤ (hs.filter fun h => !err x h).length :=
      list_filter_subset_length hs isGood (fun h => !err x h)
    have hg_sum : (G.filter fun h => err x h).length +
        (G.filter fun h => !err x h).length = G.length :=
      list_filter_partition_length G (fun h => err x h)
    omega
  have hlb : disagreeCount n (majHyp evalH hs) f * (G.length - hs.length / 2) ≤
      (xs.map fun x => (G.filter fun h => err x h).length).sum := by
    unfold disagreeCount
    exact list_mul_filter_le_sum xs (fun x => (G.filter fun h => err x h).length)
      (fun x => decide (majHyp evalH hs x ≠ f x)) (G.length - hs.length / 2) hpoint
  have hswap := sum_filter_indicators xs G err
  have hub : (G.map fun h => (xs.filter fun x => err x h).length).sum ≤ G.length * E := by
    refine list_sum_le_mul_length G (fun h => (xs.filter fun x => err x h).length) E ?_
    intro h hh
    exact hgood h hh
  rw [Nat.mul_comm]
  exact Nat.le_trans hlb (hswap ▸ hub)

/-! ## Section 6: Concrete Non-Vacuity Witnesses (`PARITY`, Monotone Conjunctions, Juntas) -/

/-! ### Helper Lemmas for Concrete `OracleCircuit.Circuit` Constructions -/

private theorem evalGates_append (A : Word → Bool) (z : Word) (g₁ g₂ : List Gate)
    (acc : List Bool) :
    evalGates A z (g₁ ++ g₂) acc = evalGates A z g₂ (evalGates A z g₁ acc) := by
  induction g₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [evalGates, ih]

private theorem evalGates_length (A : Word → Bool) (z : Word) (gs : List Gate)
    (acc : List Bool) :
    (evalGates A z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalGates]
  | cons g gs ih =>
      simp only [evalGates, List.length_cons]
      rw [ih, List.length_append, List.length_singleton]
      omega

private theorem lookup_evalGates_prefix (A : Word → Bool) (z : Word) (gs : List Gate) :
    ∀ (acc : List Bool) (i : Nat), i < acc.length →
      lookup (evalGates A z gs acc) i = lookup acc i := by
  induction gs with
  | nil => intro acc i _; rfl
  | cons g gs ih =>
      intro acc i hi
      simp only [evalGates]
      have hi' : i < (acc ++ [g.eval A z acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih (acc ++ [g.eval A z acc]) i hi']
      unfold lookup
      simp [List.getElem?_append_left hi]

private theorem lookup_append_left {xs ys : List Bool} {i : Nat} (hi : i < xs.length) :
    lookup (xs ++ ys) i = lookup xs i := by
  unfold lookup
  simp [List.getElem?_append_left hi]

private theorem lookup_append_right {xs ys : List Bool} {i : Nat} (hi : xs.length ≤ i) :
    lookup (xs ++ ys) i = lookup ys (i - xs.length) := by
  unfold lookup
  simp [List.getElem?_append_right hi]

private theorem evalGates_inputs (A : Word → Bool) (z : Word) (k : Nat) :
    ∀ (i : Nat), i < k →
      lookup (evalGates A z ((List.range k).map Gate.input) []) i = lookup z i := by
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro i hi
      rw [List.range_succ, List.map_append, List.map_singleton, evalGates_append]
      have hlen : (evalGates A z ((List.range k).map Gate.input) []).length = k := by
        rw [evalGates_length, List.length_nil, List.length_map, List.length_range, Nat.zero_add]
      by_cases hik : i < k
      · rw [lookup_evalGates_prefix A z [Gate.input k] _ i (by omega)]
        exact ih i hik
      · have hieq : i = k := by omega
        subst hieq
        simp only [evalGates, Gate.eval]
        rw [lookup_append_right (by omega)]
        simp [hlen, lookup]

private theorem encodeGate_length_le_of_valid (n idx : Nat) (g : Gate)
    (hv : g.valid n idx = true) (hnoOracle : ∀ is, g ≠ .oracle is) :
    (encodeGate g).length ≤ 2 * (n + idx) + 10 := by
  cases g with
  | falsum => simp [encodeGate]
  | verum => simp [encodeGate]
  | input j =>
      simp only [Gate.valid, decide_eq_true_eq] at hv
      simp only [encodeGate, List.length_append, List.length_cons, List.length_nil, unary_length]
      omega
  | neg j =>
      simp only [Gate.valid, decide_eq_true_eq] at hv
      simp only [encodeGate, List.length_append, List.length_cons, List.length_nil, unary_length]
      omega
  | conj j k =>
      simp only [Gate.valid, decide_eq_true_eq] at hv
      simp only [encodeGate, List.length_append, List.length_cons, List.length_nil, unary_length]
      omega
  | oracle is =>
      exact absurd rfl (hnoOracle is)

private theorem encodeGates_length_le (n : Nat) (gs : List Gate)
    (hvalid : ∀ i : Fin gs.length, (gs[i.val]).valid n i.val = true)
    (hnoOracle : ∀ g ∈ gs, ∀ is, g ≠ .oracle is) :
    (encodeGates gs).length ≤ gs.length * (2 * (n + gs.length) + 10) := by
  have hgen : ∀ (l : List Gate) (B : Nat),
      (∀ g ∈ l, (encodeGate g).length ≤ B) →
      (encodeGates l).length ≤ l.length * B := by
    intro l B hl
    induction l with
    | nil => simp [encodeGates]
    | cons g tl ih =>
        simp only [encodeGates, List.flatMap_cons, List.length_append, List.length_cons]
        have hg := hl g List.mem_cons_self
        have htl := ih (fun g' hg' => hl g' (List.mem_cons_of_mem g hg'))
        have hmul : (tl.length + 1) * B = B + tl.length * B := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hmul]
        exact Nat.add_le_add hg htl
  refine hgen gs (2 * (n + gs.length) + 10) fun g hg => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hv := hvalid ⟨i, hi⟩
  have hle := encodeGate_length_le_of_valid n i (gs[i]'hi) hv (hnoOracle _ hg)
  omega

/-! ### Witness 1: `𝔽₂`-Linear (`PARITY`) Functions Learned in `n` Membership Queries -/

/-- Exact `𝔽₂`-linear (`PARITY`) function over mask `mask : Word`: computes
`⨁_{i : mask[i] = true} x[i]`. -/
def parityFnPrefix (mask x : Word) : Nat → Bool
  | 0 => false
  | k + 1 => xor (parityFnPrefix mask x k) (lookup mask k && lookup x k)

/-- `n`-variable parity function indexed by `mask : Word` (using bits `0 .. mask.length - 1`). -/
def parityFn (mask x : Word) : Bool :=
  parityFnPrefix mask x mask.length

/-- The `i`-th standard basis vector `e_i ∈ {0,1}^n` (`true` at position `i`, `false` elsewhere). -/
def basisWord (n i : Nat) : Word :=
  (List.range n).map fun j => decide (j = i)

/-- `basisWord n i` has exact length `n`. -/
theorem basisWord_length (n i : Nat) : (basisWord n i).length = n := by
  simp [basisWord]

/-- Looking up index `j` in `basisWord n i` yields `true` iff `j < n ∧ j = i`. -/
theorem lookup_basisWord (n i j : Nat) :
    lookup (basisWord n i) j = decide (j < n ∧ j = i) := by
  unfold lookup basisWord
  by_cases hj : j < n <;> simp [hj]

/-- Evaluating `parityFn mask` on the `i`-th basis vector `basisWord mask.length i` recovers
exactly the `i`-th bit `lookup mask i` (for `i < mask.length`). -/
theorem parityFn_basisWord (mask : Word) {i : Nat} (hi : i < mask.length) :
    parityFn mask (basisWord mask.length i) = lookup mask i := by
  unfold parityFn
  have hgen : ∀ k ≤ mask.length,
      parityFnPrefix mask (basisWord mask.length i) k =
        if i < k then lookup mask i else false := by
    intro k hk
    induction k with
    | zero => simp [parityFnPrefix]
    | succ k ih =>
        simp only [parityFnPrefix, ih (Nat.le_of_succ_le hk), lookup_basisWord]
        by_cases hik : i < k
        · have hne : k ≠ i := by omega
          simp [hik, hne, Nat.lt_succ_of_lt hik]
        · by_cases heq : k = i
          · subst heq
            have hlt : k < mask.length := hk
            simp [hlt]
          · have hnot : ¬ (i < k + 1) := by omega
            simp [hik, heq, hnot]
  simpa [hi] using hgen mask.length (Nat.le_refl _)

/-- Seven `{¬, ∧}` gates implementing `xor (wire a) (wire b)` starting at wire index `base`. -/
def xorGadget (base a b : Nat) : List Gate :=
  [ .conj a b,
    .neg base,
    .neg a,
    .neg b,
    .conj (base + 2) (base + 3),
    .neg (base + 4),
    .conj (base + 1) (base + 5) ]

/-- Build `7 * k` gates accumulating `parityFnPrefix mask x k` onto wire `n + 7 * k`. -/
def parityAccumGates (n : Nat) (mask : Word) : Nat → List Gate
  | 0 => []
  | k + 1 =>
      let acc := n + 7 * k
      let src := if lookup mask k then k else n
      parityAccumGates n mask k ++ xorGadget (acc + 1) acc src

/-- Explicit well-formed `OracleCircuit.Circuit` computing `parityFn mask` on `{0,1}^n`
(where `n = mask.length`) using `8 * n + 1` pure `{falsum, input, neg, conj}` gates. -/
def parityCircuit (mask : Word) : OracleCircuit.Circuit :=
  let n := mask.length
  ⟨n, (List.range n).map Gate.input ++ [.falsum] ++ parityAccumGates n mask n, n + 7 * n⟩

private theorem parityAccumGates_length (n : Nat) (mask : Word) (k : Nat) :
    (parityAccumGates n mask k).length = 7 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [parityAccumGates, List.length_append, xorGadget, List.length_cons,
        List.length_nil, ih]
      omega

private theorem evalGates_xorGadget (A : Word → Bool) (z : Word) (acc : List Bool)
    (a b : Nat) (ha : a < acc.length) (hb : b < acc.length) :
    let res := evalGates A z (xorGadget acc.length a b) acc
    res.length = acc.length + 7 ∧
      lookup res (acc.length + 6) = xor (lookup acc a) (lookup acc b) := by
  intro res
  have hlen : res.length = acc.length + 7 := by
    dsimp only [res, xorGadget]
    rw [evalGates_length]
    simp
  refine ⟨hlen, ?_⟩
  dsimp only [res, xorGadget, evalGates, Gate.eval]
  set B := acc.length
  set va := lookup acc a
  set vb := lookup acc b
  set g0 := va && vb
  set g1 := !g0
  set g2 := !va
  set g3 := !vb
  set g4 := g2 && g3
  set g5 := !g4
  have hl0 : lookup (acc ++ [g0]) B = g0 := by
    rw [lookup_append_right (Nat.le_refl _)]; simp [lookup]
  have hl1 : lookup (acc ++ [g0] ++ [g1]) a = va := by
    rw [List.append_assoc, lookup_append_left ha]
  have hl2 : lookup (acc ++ [g0] ++ [g1] ++ [g2]) b = vb := by
    rw [List.append_assoc, List.append_assoc, lookup_append_left hb]
  have hl3 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3]) (B + 2) = g2 := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 2 - B = 2 := by omega
    rw [hsub]; rfl
  have hl4 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3]) (B + 3) = g3 := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 3 - B = 3 := by omega
    rw [hsub]; rfl
  have hl5 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4]) (B + 4) = g4 := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 4 - B = 4 := by omega
    rw [hsub]; rfl
  have hl6 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] ++ [g5]) (B + 1) = g1 := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 1 - B = 1 := by omega
    rw [hsub]; rfl
  have hl7 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] ++ [g5]) (B + 5) = g5 := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 5 - B = 5 := by omega
    rw [hsub]; rfl
  have hl8 : lookup (acc ++ [g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] ++ [g5] ++ [g1 && g5]) (B + 6) =
      (g1 && g5) := by
    simp only [List.append_assoc]
    rw [lookup_append_right (by omega)]
    have hsub : B + 6 - B = 6 := by omega
    rw [hsub]; rfl
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8]
  dsimp only [g1, g5, g4, g2, g3, g0]
  cases va <;> cases vb <;> rfl

/-- `parityCircuit mask` is well-formed for every `mask`. -/
theorem parityCircuit_wellFormed (mask : Word) : (parityCircuit mask).WellFormed := by
  let n := mask.length
  constructor
  · simp only [parityCircuit, List.length_append, List.length_map, List.length_range,
      List.length_singleton, parityAccumGates_length]
    omega
  · intro ⟨idx, hidx⟩
    let pref : List Gate := (List.range n).map Gate.input
    let pref1 : List Gate := pref ++ [Gate.falsum]
    let tail : List Gate := parityAccumGates n mask n
    let gs : List Gate := pref1 ++ tail
    have hpref_len : pref.length = n := by simp [pref]
    have hpref1_len : pref1.length = n + 1 := by simp [pref1, hpref_len]
    have htail_len : tail.length = 7 * n := parityAccumGates_length n mask n
    change (gs[idx]'hidx).valid n idx = true
    by_cases h1 : idx < n
    · have hget : gs[idx]'hidx = Gate.input idx := by
        have hlt1 : idx < pref1.length := by omega
        have hlt0 : idx < pref.length := by omega
        calc gs[idx]'hidx = pref1[idx]'hlt1 := List.getElem_append_left hlt1
          _ = pref[idx]'hlt0 := List.getElem_append_left hlt0
          _ = Gate.input idx := by simp [pref]
      rw [hget]
      simp [Gate.valid, h1]
    · by_cases h2 : idx = n
      · subst h2
        have hget : gs[n]'hidx = Gate.falsum := by
          have hlt1 : n < pref1.length := by omega
          let sing : List Gate := [Gate.falsum]
          calc gs[n]'hidx = pref1[n]'hlt1 := List.getElem_append_left hlt1
            _ = sing[n - pref.length]'(by simp [sing]; omega) :=
                List.getElem_append_right (by omega)
            _ = Gate.falsum := by
                have hzero : n - pref.length = 0 := by omega
                simp [sing, hzero]
        rw [hget]
        rfl
      · have h3 : n + 1 ≤ idx := by omega
        have hidx_gs : idx < gs.length := hidx
        have hsub_lt : idx - (n + 1) < tail.length := by
          have hgs_len : gs.length = pref1.length + tail.length := List.length_append
          omega
        have hget : gs[idx]'hidx = tail[idx - (n + 1)]'hsub_lt := by
          have heq_sub : idx - pref1.length = idx - (n + 1) := by omega
          calc gs[idx]'hidx = tail[idx - pref1.length]'(by omega) :=
                List.getElem_append_right (by omega)
            _ = tail[idx - (n + 1)]'hsub_lt := by simp [heq_sub]
        rw [hget]
        have hacc_valid : ∀ (k : Nat) (j : Nat) (hj : j < (parityAccumGates n mask k).length),
            k ≤ n →
            let accG := parityAccumGates n mask k
            (accG[j]'hj).valid n (n + 1 + j) = true := by
          intro k
          induction k with
          | zero => intro j hj; simp [parityAccumGates] at hj
          | succ k ih =>
              intro j hj hkn
              let prevG := parityAccumGates n mask k
              let stepG := xorGadget (n + 7 * k + 1) (n + 7 * k) (if lookup mask k then k else n)
              let combG := prevG ++ stepG
              have hlen_k : prevG.length = 7 * k := parityAccumGates_length n mask k
              by_cases hjk : j < 7 * k
              · have hlt_prev : j < prevG.length := by omega
                have hge : combG[j]'hj = prevG[j]'hlt_prev :=
                  List.getElem_append_left hlt_prev
                change (combG[j]'hj).valid n (n + 1 + j) = true
                rw [hge]
                exact ih j hlt_prev (by omega)
              · have hge_prev : prevG.length ≤ j := by omega
                have hoff : j - prevG.length < stepG.length := by
                  have htot : combG.length = prevG.length + stepG.length := List.length_append
                  change j < combG.length at hj
                  omega
                have hge : combG[j]'hj = stepG[j - prevG.length]'hoff :=
                  List.getElem_append_right hge_prev
                change (combG[j]'hj).valid n (n + 1 + j) = true
                rw [hge]
                set r := j - prevG.length
                have hr_lt : r < 7 := by
                  have hsl : stepG.length = 7 := rfl
                  omega
                have hpos : n + 1 + j = n + 7 * k + 1 + r := by omega
                rw [hpos]
                set src := if lookup mask k then k else n
                have hsrc_lt : src < n + 7 * k + 1 := by
                  dsimp only [src]
                  cases lookup mask k
                  · simp
                  · simp; omega
                have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
                have hstep_valid : ∀ r' (hr' : r' < stepG.length),
                    r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 ∨ r' = 5 ∨ r' = 6 →
                    (stepG[r']'hr').valid n (n + 7 * k + 1 + r') = true := by
                  intro r' hr' hrc
                  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp [stepG, xorGadget, Gate.valid] <;> omega
                exact hstep_valid r hoff hr_cases
        have hsub_eq : n + 1 + (idx - (n + 1)) = idx := by omega
        have hres := hacc_valid n (idx - (n + 1)) hsub_lt (Nat.le_refl n)
        dsimp only at hres
        rwa [hsub_eq] at hres

/-- `parityCircuit mask` computes `parityFn mask` on every input of length `mask.length`. -/
theorem parityCircuit_computesSlice (mask : Word) :
    ConstructiveKarpLipton.ComputesSlice (parityCircuit mask) (parityFn mask) mask.length := by
  let n := mask.length
  refine ⟨parityCircuit_wellFormed mask, rfl, fun z _ => ?_⟩
  unfold evalPure evaluate parityCircuit parityFn
  dsimp only
  have hbase_len : (evalGates emptyOracle z
      ((List.range n).map Gate.input ++ [.falsum]) []).length = n + 1 := by
    rw [evalGates_length, List.length_nil, List.length_append, List.length_map,
      List.length_range, List.length_singleton]
    omega
  have hbase_inp : ∀ i < n,
      lookup (evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.falsum]) []) i = lookup z i := by
    intro i hi
    rw [evalGates_append]
    have hlen1 : (evalGates emptyOracle z ((List.range n).map Gate.input) []).length = n := by
      rw [evalGates_length, List.length_nil, List.length_map, List.length_range, Nat.zero_add]
    rw [lookup_evalGates_prefix emptyOracle z [.falsum] _ i (by omega)]
    exact evalGates_inputs emptyOracle z n i hi
  have hbase_false :
      lookup (evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.falsum]) []) n = false := by
    rw [evalGates_append]
    have hlen1 : (evalGates emptyOracle z ((List.range n).map Gate.input) []).length = n := by
      rw [evalGates_length, List.length_nil, List.length_map, List.length_range, Nat.zero_add]
    simp only [evalGates, Gate.eval]
    rw [lookup_append_right (by omega)]
    simp [hlen1, lookup]
  have hind : ∀ k ≤ n,
      let vals := evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.falsum] ++ parityAccumGates n mask k) []
      vals.length = n + 1 + 7 * k ∧
        lookup vals (n + 7 * k) = parityFnPrefix mask z k ∧
        (∀ i < n, lookup vals i = lookup z i) ∧
        lookup vals n = false := by
    intro k hk
    induction k with
    | zero =>
        simp only [parityAccumGates, List.append_nil, Nat.mul_zero, Nat.add_zero, parityFnPrefix]
        exact ⟨hbase_len, hbase_false, hbase_inp, hbase_false⟩
    | succ k ih =>
        obtain ⟨hlen_k, hval_k, hinp_k, hfal_k⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only
        rw [parityAccumGates, ← List.append_assoc, evalGates_append]
        set prev := evalGates emptyOracle z
          ((List.range n).map Gate.input ++ [.falsum] ++ parityAccumGates n mask k) []
        have hprev_len : prev.length = n + 1 + 7 * k := hlen_k
        have hacc_lt : n + 7 * k < prev.length := by omega
        set src := if lookup mask k then k else n
        have hsrc_lt : src < prev.length := by
          dsimp only [src]; cases lookup mask k <;> simp <;> omega
        have hbase_eq : n + 7 * k + 1 = prev.length := by omega
        rw [hbase_eq]
        obtain ⟨hres_len, hres_val⟩ :=
          evalGates_xorGadget emptyOracle z prev (n + 7 * k) src hacc_lt hsrc_lt
        refine ⟨by omega, ?_, ?_, ?_⟩
        · have hidx_eq : n + 7 * (k + 1) = prev.length + 6 := by omega
          rw [hidx_eq, hres_val, hval_k]
          simp only [parityFnPrefix, src]
          cases hmk : lookup mask k with
          | false =>
              simp [hfal_k]
          | true =>
              simp [hinp_k k (by omega)]
        · intro i hi
          rw [lookup_evalGates_prefix emptyOracle z _ prev i (by omega)]
          exact hinp_k i hi
        · rw [lookup_evalGates_prefix emptyOracle z _ prev n (by omega)]
          exact hfal_k
  exact (hind n (Nat.le_refl n)).2.1

/-- `parityCircuit mask` has encoded bit-length at most `200 * (mask.length + 1)^2`. -/
theorem parityCircuit_encode_length_le (mask : Word) :
    (OracleCircuit.encode (parityCircuit mask)).length ≤ 200 * (mask.length + 1) ^ 2 := by
  let n := mask.length
  have hwf := parityCircuit_wellFormed mask
  have hnoOracle : ∀ g ∈ (parityCircuit mask).gates, ∀ is, g ≠ .oracle is := by
    intro g hg is
    simp only [parityCircuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨_, _, rfl⟩ | rfl) | hacc
    · intro h; cases h
    · intro h; cases h
    · have hacc_no : ∀ k, ∀ g ∈ parityAccumGates n mask k, ∀ js, g ≠ .oracle js := by
        intro k
        induction k with
        | zero => intro _ h _; simp [parityAccumGates] at h
        | succ k ih =>
            intro g' hg' js
            simp only [parityAccumGates, List.mem_append, xorGadget, List.mem_cons,
              List.not_mem_nil, or_false] at hg'
            rcases hg' with h1 | h2
            · exact ih g' h1 js
            · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro h; cases h)
      exact hacc_no n g hacc is
  have hglen : (parityCircuit mask).gates.length = 8 * n + 1 := by
    simp only [parityCircuit, List.length_append, List.length_map, List.length_range,
      List.length_singleton, parityAccumGates_length]
    omega
  have hgl := encodeGates_length_le n (parityCircuit mask).gates hwf.2 hnoOracle
  rw [hglen] at hgl
  have hvc : (parityCircuit mask).varCount = n := rfl
  have hout : (parityCircuit mask).output = n + 7 * n := rfl
  unfold OracleCircuit.encode
  simp only [List.length_append, unary_length, hvc, hglen, hout]
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  rw [hsq]
  nlinarith

/-- Circuit class of all `n`-variable `𝔽₂`-linear (`PARITY`) circuits. -/
def parityCircuitClass : CircuitClass where
  sizeBound := fun n => 200 * (n + 1) ^ 2
  mem := fun n C => ∃ mask : Word, mask.length = n ∧ C = parityCircuit mask
  wellFormed := by
    rintro n C ⟨mask, rfl, rfl⟩
    exact ⟨parityCircuit_wellFormed mask, rfl⟩
  size_le := by
    rintro n C ⟨mask, rfl, rfl⟩
    exact parityCircuit_encode_length_le mask

/-- Deterministic exact `MQ`-only learner for `𝔽₂`-linear (`PARITY`) functions: queries the
`n` standard basis vectors `basisWord n 0, ..., basisWord n (n - 1)` in `n` MQs (`0` EQs)
and recovers the exact parity mask. -/
def parityMQLearner : DetMQEQLearner Word where
  State := List Bool
  evalHyp := parityFn
  defaultHyp := fun n => List.replicate n false
  init := fun _ => []
  query := fun n acc =>
    if acc.length < n then .mq (basisWord n acc.length)
    else .halt acc
  transition := fun _ acc ans =>
    match ans with
    | .mqAns b => acc ++ [b]
    | _ => acc
  maxQueries := fun n => n

private theorem parityMQLearner_trace_eq (n : Nat) (mask : Word) (hmask : mask.length = n)
    (mqAns : Word → Bool) (eqAns : Word → Option (Word × Bool))
    (hmq : ∀ x : Word, x.length = n → mqAns x = parityFn mask x) :
    ∀ (rem : Nat) (acc : List Bool) (log : List (Word × Bool)),
      acc.length + rem = n →
      (∀ i < acc.length, lookup acc i = lookup mask i) →
      (runDetMQEQTrace parityMQLearner n mqAns eqAns rem acc log).1 = mask := by
  intro rem
  induction rem with
  | zero =>
      intro acc log hsum hpref
      have hlen : acc.length = n := by omega
      simp only [runDetMQEQTrace, parityMQLearner, hlen, lt_irrefl, ↓reduceIte]
      refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
      have hl := hpref i hi1
      unfold lookup at hl
      simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hl
  | succ rem ih =>
      intro acc log hsum hpref
      have hlt : acc.length < n := by omega
      simp only [runDetMQEQTrace, parityMQLearner, hlt, ↓reduceIte]
      have hmq_i : mqAns (basisWord n acc.length) = lookup mask acc.length := by
        rw [hmq (basisWord n acc.length) (basisWord_length n acc.length)]
        rw [← hmask]
        exact parityFn_basisWord mask (by omega)
      rw [hmq_i]
      refine ih (acc ++ [lookup mask acc.length]) _ (by simp; omega) fun i hi => ?_
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hia : i < acc.length
      · rw [lookup_append_left hia]
        exact hpref i hia
      · have hieq : i = acc.length := by omega
        subst hieq
        rw [lookup_append_right (Nat.le_refl _)]
        simp [lookup]

/-- **Concrete Non-Vacuity Witness 1 (`parityMQLearner_exact`):** `parityMQLearner`
deterministically exact-learns `parityCircuitClass` in `n` membership queries and `0`
equivalence queries. -/
theorem parityMQLearner_exact : ExactLearnsDet parityMQLearner parityCircuitClass := by
  intro n f ⟨C, ⟨mask, hmask, hC⟩, _, _, hcomp⟩ mqAns eqAns hcons x hx
  subst hC
  have hf_eq : ∀ y : Word, y.length = n → f y = parityFn mask y := by
    intro y hy
    have hpc := (parityCircuit_computesSlice mask).2.2 y (by omega)
    exact (hcomp y hy).symm.trans hpc
  have hmq : ∀ y : Word, y.length = n → mqAns y = parityFn mask y := by
    intro y hy
    exact (hcons.1 y hy).trans (hf_eq y hy)
  have hout : runDetMQEQ parityMQLearner n mqAns eqAns = mask :=
    parityMQLearner_trace_eq n mask hmask mqAns eqAns hmq n [] [] (by simp)
      (fun i hi => absurd hi (Nat.not_lt_zero i))
  simp only [parityMQLearner] at hout ⊢
  rw [hout]
  exact (hf_eq x hx).symm

/-! ### Witness 2: Monotone Conjunctions Learned in `≤ n` Equivalence Queries -/

/-- Exact monotone conjunction over mask `mask : Word`: returns `true` iff every bit
`i < mask.length` with `mask[i] = true` also has `x[i] = true`. -/
def monoConjPrefix (mask x : Word) : Nat → Bool
  | 0 => true
  | k + 1 => monoConjPrefix mask x k && (!lookup mask k || lookup x k)

/-- `n`-variable monotone conjunction `⋀_{i : mask[i] = true} x_i`. -/
def monoConjFn (mask x : Word) : Bool :=
  monoConjPrefix mask x mask.length

/-- Pointwise bitwise `and` of two equal-length words (retaining variables present in both). -/
def wordBitAnd : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | a :: xs, b :: ys => (a && b) :: wordBitAnd xs ys

/-- Length of `wordBitAnd u v` equals `min u.length v.length`. -/
theorem wordBitAnd_length (u v : Word) : (wordBitAnd u v).length = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [wordBitAnd]
  | cons a xs ih =>
      cases v with
      | nil => simp [wordBitAnd]
      | cons b ys => simp only [wordBitAnd, List.length_cons, ih]; omega

/-- Looking up index `i` in `wordBitAnd u v` returns `lookup u i && lookup v i`. -/
theorem lookup_wordBitAnd (u v : Word) (i : Nat) :
    lookup (wordBitAnd u v) i = (lookup u i && lookup v i) := by
  induction u generalizing v i with
  | nil => simp [wordBitAnd, lookup]
  | cons a xs ih =>
      cases v with
      | nil => simp [wordBitAnd, lookup]
      | cons b ys =>
          cases i with
          | zero => simp [wordBitAnd, lookup]
          | succ i => exact ih ys i

/-- Hamming weight (number of `true` bits) of a word. -/
def hammingWeight (w : Word) : Nat :=
  (w.filter fun b => b).length

/-- Monotonicity: `monoConjFn mask x = true` iff for every `i < mask.length`,
`lookup mask i = true → lookup x i = true`. -/
theorem monoConjFn_eq_true_iff (mask x : Word) :
    monoConjFn mask x = true ↔ ∀ i < mask.length, lookup mask i = true → lookup x i = true := by
  unfold monoConjFn
  have hgen : ∀ k, monoConjPrefix mask x k = true ↔
      ∀ i < k, lookup mask i = true → lookup x i = true := by
    intro k
    induction k with
    | zero => simp [monoConjPrefix]
    | succ k ih =>
        simp only [monoConjPrefix, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ih]
        constructor
        · rintro ⟨hprev, hcur⟩ i hi hmi
          by_cases hik : i < k
          · exact hprev i hik hmi
          · have heq : i = k := by omega
            subst heq
            rcases hcur with hfalse | htrue
            · rw [hmi] at hfalse; cases hfalse
            · exact htrue
        · intro hall
          refine ⟨fun i hi hmi => hall i (Nat.lt_succ_of_lt hi) hmi, ?_⟩
          cases hmk : lookup mask k with
          | false => exact Or.inl rfl
          | true => exact Or.inr (hall k (Nat.lt_succ_self k) hmk)
  exact hgen mask.length

/-- Build `k` conjunction gates accumulating `monoConjPrefix mask x k` onto wire `n + k`. -/
def monoConjAccumGates (n : Nat) (mask : Word) : Nat → List Gate
  | 0 => []
  | k + 1 =>
      let prev := n + k
      let src := if lookup mask k then k else n
      monoConjAccumGates n mask k ++ [.conj prev src]

/-- Explicit well-formed `OracleCircuit.Circuit` computing `monoConjFn mask` on `{0,1}^n`
using `2 * n + 1` pure `{verum, input, conj}` gates. -/
def monoConjCircuit (mask : Word) : OracleCircuit.Circuit :=
  let n := mask.length
  ⟨n, (List.range n).map Gate.input ++ [.verum] ++ monoConjAccumGates n mask n, n + n⟩

private theorem monoConjAccumGates_length (n : Nat) (mask : Word) (k : Nat) :
    (monoConjAccumGates n mask k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [monoConjAccumGates, ih]

/-- `monoConjCircuit mask` is well-formed for every `mask`. -/
theorem monoConjCircuit_wellFormed (mask : Word) : (monoConjCircuit mask).WellFormed := by
  let n := mask.length
  constructor
  · simp only [monoConjCircuit, List.length_append, List.length_map, List.length_range,
      List.length_singleton, monoConjAccumGates_length]
    omega
  · intro ⟨idx, hidx⟩
    let pref : List Gate := (List.range n).map Gate.input
    let pref1 : List Gate := pref ++ [Gate.verum]
    let tail : List Gate := monoConjAccumGates n mask n
    let gs : List Gate := pref1 ++ tail
    have hpref_len : pref.length = n := by simp [pref]
    have hpref1_len : pref1.length = n + 1 := by simp [pref1, hpref_len]
    have htail_len : tail.length = n := monoConjAccumGates_length n mask n
    change (gs[idx]'hidx).valid n idx = true
    by_cases h1 : idx < n
    · have hget : gs[idx]'hidx = Gate.input idx := by
        have hlt1 : idx < pref1.length := by omega
        have hlt0 : idx < pref.length := by omega
        calc gs[idx]'hidx = pref1[idx]'hlt1 := List.getElem_append_left hlt1
          _ = pref[idx]'hlt0 := List.getElem_append_left hlt0
          _ = Gate.input idx := by simp [pref]
      rw [hget]; simp [Gate.valid, h1]
    · by_cases h2 : idx = n
      · subst h2
        have hget : gs[n]'hidx = Gate.verum := by
          have hlt1 : n < pref1.length := by omega
          let sing : List Gate := [Gate.verum]
          calc gs[n]'hidx = pref1[n]'hlt1 := List.getElem_append_left hlt1
            _ = sing[n - pref.length]'(by simp [sing]; omega) :=
                List.getElem_append_right (by omega)
            _ = Gate.verum := by
                have hzero : n - pref.length = 0 := by omega
                simp [sing, hzero]
        rw [hget]; rfl
      · have hidx_gs : idx < gs.length := hidx
        have hsub_lt : idx - (n + 1) < tail.length := by
          have hgs_len : gs.length = pref1.length + tail.length := List.length_append
          omega
        have hget : gs[idx]'hidx = tail[idx - (n + 1)]'hsub_lt := by
          have heq_sub : idx - pref1.length = idx - (n + 1) := by omega
          calc gs[idx]'hidx = tail[idx - pref1.length]'(by omega) :=
                List.getElem_append_right (by omega)
            _ = tail[idx - (n + 1)]'hsub_lt := by simp [heq_sub]
        rw [hget]
        have hacc_valid : ∀ (k j : Nat) (hj : j < (monoConjAccumGates n mask k).length),
            k ≤ n →
            let accG := monoConjAccumGates n mask k
            (accG[j]'hj).valid n (n + 1 + j) = true := by
          intro k
          induction k with
          | zero => intro j hj; simp [monoConjAccumGates] at hj
          | succ k ih =>
              intro j hj hkn
              let prevG := monoConjAccumGates n mask k
              let stepG : List Gate := [.conj (n + k) (if lookup mask k then k else n)]
              let combG := prevG ++ stepG
              have hlk : prevG.length = k := monoConjAccumGates_length n mask k
              by_cases hjk : j < k
              · have hlt_prev : j < prevG.length := by omega
                have hge : combG[j]'hj = prevG[j]'hlt_prev :=
                  List.getElem_append_left hlt_prev
                change (combG[j]'hj).valid n (n + 1 + j) = true
                rw [hge]
                exact ih j hlt_prev (by omega)
              · have hge_prev : prevG.length ≤ j := by omega
                have hoff : j - prevG.length < stepG.length := by
                  have htot : combG.length = prevG.length + stepG.length := List.length_append
                  change j < combG.length at hj
                  omega
                have hge : combG[j]'hj = stepG[j - prevG.length]'hoff :=
                  List.getElem_append_right hge_prev
                change (combG[j]'hj).valid n (n + 1 + j) = true
                rw [hge]
                have hj_eq : j = k := by
                  have hsl : stepG.length = 1 := rfl
                  omega
                subst hj_eq
                have hzero : j - prevG.length = 0 := by omega
                simp only [hzero, stepG, List.getElem_cons_zero, Gate.valid]
                cases lookup mask j
                · simp; omega
                · simp
        have hsub_eq : n + 1 + (idx - (n + 1)) = idx := by omega
        have hres := hacc_valid n (idx - (n + 1)) hsub_lt (Nat.le_refl n)
        dsimp only at hres
        rwa [hsub_eq] at hres

/-- `monoConjCircuit mask` computes `monoConjFn mask` on `{0,1}^{mask.length}`. -/
theorem monoConjCircuit_computesSlice (mask : Word) :
    ConstructiveKarpLipton.ComputesSlice (monoConjCircuit mask) (monoConjFn mask) mask.length := by
  let n := mask.length
  refine ⟨monoConjCircuit_wellFormed mask, rfl, fun z _ => ?_⟩
  unfold evalPure evaluate monoConjCircuit monoConjFn
  dsimp only
  have hbase_len : (evalGates emptyOracle z
      ((List.range n).map Gate.input ++ [.verum]) []).length = n + 1 := by
    rw [evalGates_length, List.length_nil, List.length_append, List.length_map,
      List.length_range, List.length_singleton]
    omega
  have hbase_inp : ∀ i < n,
      lookup (evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.verum]) []) i = lookup z i := by
    intro i hi
    rw [evalGates_append]
    have hlen1 : (evalGates emptyOracle z ((List.range n).map Gate.input) []).length = n := by
      rw [evalGates_length, List.length_nil, List.length_map, List.length_range, Nat.zero_add]
    rw [lookup_evalGates_prefix emptyOracle z [.verum] _ i (by omega)]
    exact evalGates_inputs emptyOracle z n i hi
  have hbase_true :
      lookup (evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.verum]) []) n = true := by
    rw [evalGates_append]
    have hlen1 : (evalGates emptyOracle z ((List.range n).map Gate.input) []).length = n := by
      rw [evalGates_length, List.length_nil, List.length_map, List.length_range, Nat.zero_add]
    simp only [evalGates, Gate.eval]
    rw [lookup_append_right (by omega)]
    simp [hlen1, lookup]
  have hind : ∀ k ≤ n,
      let vals := evalGates emptyOracle z
        ((List.range n).map Gate.input ++ [.verum] ++ monoConjAccumGates n mask k) []
      vals.length = n + 1 + k ∧
        lookup vals (n + k) = monoConjPrefix mask z k ∧
        (∀ i < n, lookup vals i = lookup z i) ∧
        lookup vals n = true := by
    intro k hk
    induction k with
    | zero =>
        simp only [monoConjAccumGates, List.append_nil, Nat.add_zero, monoConjPrefix]
        exact ⟨hbase_len, hbase_true, hbase_inp, hbase_true⟩
    | succ k ih =>
        obtain ⟨hlen_k, hval_k, hinp_k, htr_k⟩ := ih (Nat.le_of_succ_le hk)
        dsimp only
        rw [monoConjAccumGates, ← List.append_assoc, evalGates_append]
        set prev := evalGates emptyOracle z
          ((List.range n).map Gate.input ++ [.verum] ++ monoConjAccumGates n mask k) []
        simp only [evalGates, Gate.eval]
        refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
        · rw [lookup_append_right (by omega)]
          have hsub : n + (k + 1) - prev.length = 0 := by omega
          rw [hsub]
          have hlook0 : ∀ b : Bool, lookup [b] 0 = b := fun _ => rfl
          rw [hlook0, hval_k]
          simp only [monoConjPrefix]
          cases hmk : lookup mask k with
          | false => simp [htr_k]
          | true => simp [hinp_k k (by omega)]
        · intro i hi
          rw [lookup_append_left (by omega)]
          exact hinp_k i hi
        · rw [lookup_append_left (by omega)]
          exact htr_k
  exact (hind n (Nat.le_refl n)).2.1

/-- `monoConjCircuit mask` has encoded bit-length at most `40 * (mask.length + 1)^2`. -/
theorem monoConjCircuit_encode_length_le (mask : Word) :
    (OracleCircuit.encode (monoConjCircuit mask)).length ≤ 40 * (mask.length + 1) ^ 2 := by
  let n := mask.length
  have hwf := monoConjCircuit_wellFormed mask
  have hnoOracle : ∀ g ∈ (monoConjCircuit mask).gates, ∀ is, g ≠ .oracle is := by
    intro g hg is
    simp only [monoConjCircuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨_, _, rfl⟩ | rfl) | hacc
    · intro h; cases h
    · intro h; cases h
    · have hacc_no : ∀ k, ∀ g ∈ monoConjAccumGates n mask k, ∀ js, g ≠ .oracle js := by
        intro k
        induction k with
        | zero => intro _ h _; simp [monoConjAccumGates] at h
        | succ k ih =>
            intro g' hg' js
            simp only [monoConjAccumGates, List.mem_append, List.mem_singleton] at hg'
            rcases hg' with h1 | rfl
            · exact ih g' h1 js
            · intro h; cases h
      exact hacc_no n g hacc is
  have hglen : (monoConjCircuit mask).gates.length = 2 * n + 1 := by
    simp only [monoConjCircuit, List.length_append, List.length_map, List.length_range,
      List.length_singleton, monoConjAccumGates_length]
    omega
  have hgl := encodeGates_length_le n (monoConjCircuit mask).gates hwf.2 hnoOracle
  rw [hglen] at hgl
  have hvc : (monoConjCircuit mask).varCount = n := rfl
  have hout : (monoConjCircuit mask).output = n + n := rfl
  unfold OracleCircuit.encode
  simp only [List.length_append, unary_length, hvc, hglen, hout]
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  rw [hsq]
  nlinarith

/-- Circuit class of all `n`-variable monotone conjunction circuits. -/
def monoConjCircuitClass : CircuitClass where
  sizeBound := fun n => 40 * (n + 1) ^ 2
  mem := fun n C => ∃ mask : Word, mask.length = n ∧ C = monoConjCircuit mask
  wellFormed := by
    rintro n C ⟨mask, rfl, rfl⟩
    exact ⟨monoConjCircuit_wellFormed mask, rfl⟩
  size_le := by
    rintro n C ⟨mask, rfl, rfl⟩
    exact monoConjCircuit_encode_length_le mask

/-- Deterministic exact `EQ`-only learner for monotone conjunctions (Valiant / Angluin
elimination algorithm): starts with the all-`true` mask `x_1 ∧ ⋯ ∧ x_n` and, upon every
positive counterexample `x`, deletes all variables `i` with `x[i] = false` via `wordBitAnd`.
Learns any `n`-variable monotone conjunction in at most `n + 1` equivalence queries. -/
def monoConjEQLearner : DetMQEQLearner Word where
  State := Word
  evalHyp := monoConjFn
  defaultHyp := fun n => List.replicate n true
  init := fun n => List.replicate n true
  query := fun _ h => .eq h
  transition := fun _ h ans =>
    match ans with
    | .eqCounterexample x _ => wordBitAnd h x
    | _ => h
  maxQueries := fun n => n + 1

private theorem hammingWeight_le_length (w : Word) : hammingWeight w ≤ w.length :=
  List.length_filter_le _ _

private theorem hammingWeight_wordBitAnd_le : ∀ (xs ys : Word),
    hammingWeight (wordBitAnd xs ys) ≤ hammingWeight xs
  | [], _ => by simp [wordBitAnd, hammingWeight]
  | _ :: _, [] => by simp [wordBitAnd, hammingWeight]
  | u :: us, v :: vs => by
      have hrec := hammingWeight_wordBitAnd_le us vs
      unfold hammingWeight at hrec ⊢
      simp only [wordBitAnd, List.filter_cons]
      cases u <;> cases v <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

private theorem hammingWeight_wordBitAnd_lt {h x : Word} (hlen : h.length = x.length)
    (i : Nat) (hi : i < h.length) (hh : lookup h i = true) (hx : lookup x i = false) :
    hammingWeight (wordBitAnd h x) < hammingWeight h := by
  induction h generalizing x i with
  | nil => simp at hi
  | cons a xs ih =>
      cases x with
      | nil => simp at hlen
      | cons b ys =>
          simp only [List.length_cons] at hlen hi
          cases i with
          | zero =>
              simp only [lookup, List.getElem?_cons_zero, Option.getD_some] at hh hx
              subst hh; subst hx
              have hle := hammingWeight_wordBitAnd_le xs ys
              simp only [wordBitAnd, hammingWeight, Bool.true_and, List.filter_cons]
              unfold hammingWeight at hle
              simp; omega
          | succ i' =>
              have hlt := ih (by omega) i' (by omega) hh hx
              simp only [wordBitAnd, hammingWeight, List.filter_cons]
              unfold hammingWeight at hlt
              cases a <;> cases b <;> simp <;> omega

private theorem monoConjEQLearner_trace_exact (n : Nat) (target : Word)
    (htlen : target.length = n)
    (mqAns : Word → Bool) (eqAns : Word → Option (Word × Bool))
    (hcons : ExactOracleConsistent (monoConjFn target) n monoConjFn mqAns eqAns) :
    ∀ (fuel : Nat) (h : Word) (log : List (Word × Bool)),
      h.length = n →
      (∀ i < n, lookup target i = true → lookup h i = true) →
      hammingWeight h < fuel + hammingWeight target →
      ∀ x : Word, x.length = n →
        monoConjFn (runDetMQEQTrace monoConjEQLearner n mqAns eqAns fuel h log).1 x =
          monoConjFn target x := by
  intro fuel
  induction fuel with
  | zero =>
      intro h _ hhlen hsup hwt
      have hge : hammingWeight target ≤ hammingWeight h := by
        have hgen : ∀ (u v : Word), u.length = v.length →
            (∀ i < u.length, lookup u i = true → lookup v i = true) →
            hammingWeight u ≤ hammingWeight v := by
          intro u
          induction u with
          | nil => intro v _ _; simp [hammingWeight]
          | cons a us ih =>
              intro v hlv hsub
              cases v with
              | nil => simp at hlv
              | cons b vs =>
                  have hrest := ih vs (by simp at hlv; exact hlv) fun i hi hai =>
                    hsub (i + 1) (by simp; omega) hai
                  simp only [hammingWeight, List.filter_cons]
                  unfold hammingWeight at hrest
                  cases a with
                  | false => cases b <;> simp <;> omega
                  | true =>
                      have hb : b = true := hsub 0 (by simp) rfl
                      subst hb
                      simp; omega
        exact hgen target h (by omega) (by simpa [htlen] using hsup)
      omega
  | succ fuel ih =>
      intro h log hhlen hsup hwt x hx
      simp only [runDetMQEQTrace, monoConjEQLearner]
      cases heq : eqAns h with
      | none =>
          have hall := hcons.2 h
          rw [heq] at hall
          exact hall x hx
      | some xb =>
          have hspec := hcons.2 h
          rw [heq] at hspec
          rcases hspec with ⟨hxlen, hxb, hdis⟩
          have htx : monoConjFn target xb.1 = true := by
            cases htv : monoConjFn target xb.1 with
            | true => rfl
            | false =>
                exfalso
                have hhx : monoConjFn h xb.1 = true := by
                  cases hhv : monoConjFn h xb.1 with
                  | true => rfl
                  | false => exact absurd (hhv.trans htv.symm) hdis
                have htrue_t : monoConjFn target xb.1 = true := by
                  rw [monoConjFn_eq_true_iff]
                  intro i hi hti
                  exact (monoConjFn_eq_true_iff h xb.1).mp hhx i (by omega)
                    (hsup i (by omega) hti)
                rw [htrue_t] at htv; cases htv
          have hhx_false : monoConjFn h xb.1 = false := by
            cases hhv : monoConjFn h xb.1 with
            | false => rfl
            | true => exact absurd (hhv.trans htx.symm) hdis
          have hex_drop : ∃ i < n, lookup h i = true ∧ lookup xb.1 i = false := by
            by_contra hnone
            have hall : ∀ i < h.length, lookup h i = true → lookup xb.1 i = true := by
              intro i hi hhi
              cases hxi : lookup xb.1 i with
              | true => rfl
              | false => exact absurd ⟨i, by omega, hhi, hxi⟩ hnone
            have htr := (monoConjFn_eq_true_iff h xb.1).mpr hall
            rw [htr] at hhx_false; cases hhx_false
          obtain ⟨i, hi, hhi, hxi⟩ := hex_drop
          have hwt_lt : hammingWeight (wordBitAnd h xb.1) < hammingWeight h :=
            hammingWeight_wordBitAnd_lt (by omega) i (by omega) hhi hxi
          have hlen' : (wordBitAnd h xb.1).length = n := by
            rw [wordBitAnd_length, hhlen, hxlen, Nat.min_self]
          have hsup' : ∀ j < n, lookup target j = true → lookup (wordBitAnd h xb.1) j = true := by
            intro j hj htj
            rw [lookup_wordBitAnd, hsup j hj htj]
            have hxj := (monoConjFn_eq_true_iff target xb.1).mp htx j (by omega) htj
            simp [hxj]
          exact ih (wordBitAnd h xb.1) (xb :: log) hlen' hsup' (by omega) x hx

/-- **Concrete Non-Vacuity Witness 2 (`monoConjEQLearner_exact`):** `monoConjEQLearner`
deterministically exact-learns `monoConjCircuitClass` in at most `n + 1` equivalence queries
and `0` membership queries. -/
theorem monoConjEQLearner_exact : ExactLearnsDet monoConjEQLearner monoConjCircuitClass := by
  intro n f ⟨C, ⟨mask, hmask, hC⟩, _, _, hcomp⟩ mqAns eqAns hcons x hx
  subst hC
  have hf_eq : ∀ y : Word, y.length = n → f y = monoConjFn mask y := by
    intro y hy
    have hmc := (monoConjCircuit_computesSlice mask).2.2 y (by omega)
    exact (hcomp y hy).symm.trans hmc
  have hcons' : ExactOracleConsistent (monoConjFn mask) n monoConjFn mqAns eqAns := by
    refine ⟨fun y hy => (hcons.1 y hy).trans (hf_eq y hy), fun h => ?_⟩
    have hc := hcons.2 h
    cases heq : eqAns h with
    | none =>
        rw [heq] at hc
        intro y hy
        exact (hc y hy).trans (hf_eq y hy)
    | some xb =>
        rw [heq] at hc
        rcases hc with ⟨hxl, hxb, hdis⟩
        exact ⟨hxl, hxb.trans (hf_eq xb.1 hxl), by rw [← hf_eq xb.1 hxl]; exact hdis⟩
  have hinit_len : (List.replicate n true).length = n := List.length_replicate
  have hinit_sup : ∀ i < n, lookup mask i = true → lookup (List.replicate n true) i = true := by
    intro i hi _
    unfold lookup
    simp [hi]
  have hinit_wt : hammingWeight (List.replicate n true) < (n + 1) + hammingWeight mask := by
    have hle := hammingWeight_le_length (List.replicate n true)
    rw [List.length_replicate] at hle
    omega
  have hres := monoConjEQLearner_trace_exact n mask hmask mqAns eqAns hcons'
    (n + 1) (List.replicate n true) [] hinit_len hinit_sup hinit_wt x hx
  exact hres.trans (hf_eq x hx).symm

/-! ### Witness 3: Finite `k`-Juntas / Bounded-Concept Classes via Halving -/

/-- Dictator function (`1`-junta) returning bit `i` (or its negation if `neg = true`). -/
def dictatorFn (i : Nat) (neg : Bool) (x : Word) : Bool :=
  if neg then !lookup x i else lookup x i

/-- All `2 * n` signed dictator (`1`-junta) descriptors on `n` variables. -/
def allDictators (n : Nat) : List (Nat × Bool) :=
  (List.range n).flatMap fun i => [(i, false), (i, true)]

/-- There are exactly `2 * n` signed dictators on `n` variables. -/
theorem allDictators_length (n : Nat) : (allDictators n).length = 2 * n := by
  unfold allDictators
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [List.flatMap_cons]
      omega

/-- **Concrete Non-Vacuity Witness 3 (`junta_halving_exact_bound`):** any finite `k`-junta or
bounded-concept family `concepts n` with `(concepts n).length < 2 ^ (eqBudget n)` (in
particular, `allDictators n` with `eqBudget n = n + 2`) is exact-learned by
`halvingExactLearner` in at most `eqBudget n` equivalence queries and `0` membership queries. -/
theorem junta_halving_exact_bound {H : Type} (evalH : H → Word → Bool)
    (concepts : Nat → List H) (eqBudget : Nat → Nat)
    (n : Nat) (f : Word → Bool)
    (hmem : ∃ c ∈ concepts n, ∀ x : Word, x.length = n → evalH c x = f x)
    (hcard : (concepts n).length < 2 ^ (eqBudget n))
    (mqAns : Word → Bool) (eqAns : List H → Option (Word × Bool))
    (hcons : ExactOracleConsistent f n (majHyp evalH) mqAns eqAns) :
    ∀ x : Word, x.length = n →
      majHyp evalH (runDetMQEQ (halvingExactLearner evalH concepts eqBudget) n mqAns eqAns) x =
        f x := by
  rcases hmem with ⟨c, hc, hcf⟩
  exact halving_eq_bound evalH concepts eqBudget n f c hc hcf hcard mqAns eqAns hcons

end PNP.FK09LearningModelsCore
