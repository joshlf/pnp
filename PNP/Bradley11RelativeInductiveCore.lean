/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# Relative Inductiveness and Five-Invariant Frame Traces (Bradley 2011 IC3/PDR)

This module formalizes the state-transition and relative-inductiveness foundation of Aaron R.
Bradley's VMCAI 2011 landmark *SAT-Based Model Checking without Unrolling* (LNCS 6538, pp. 70–87,
`doi:10.1007/978-3-642-18275-4_7`), together with the bitvector clause/cube representation used
in IC3 and Property-Directed Reachability (PDR; Een, Mishchenko, and Brayton, FMCAD 2011;
Bradley, *Understanding IC3*, SAT 2012):

1. **Finite Symbolic Transition Systems (`FinTS S`):**
   - Boolean-predicate transition systems `(I, T, P)` over any state type `S` (including `Fin n`
     and Boolean bitvectors `BitState m := Fin m → Bool`), forward/backward image operators
     (`Post`, `PreImg`), bounded and unbounded reachability (`ReachIn`, `ReachInAtMost`,
     `Reachable`), concrete execution traces (`ValidPath`, `ValidCounterexample`), and safety
     (`Safe ts`).
   - Exact equivalence `not_safe_iff_exists_counterexample` between unsafety and existence of a
     finite counterexample trace from `I` to `¬P`.
2. **Inductive Invariants & Relative Inductiveness (`IndInv`, `RelInd`):**
   - Standard 1-inductive invariants (`IndInv ts Inv`: `I ⊆ Inv`, `Post T Inv ⊆ Inv`, `Inv ⊆ P`)
     with `indInv_implies_safe` and `safe_iff_exists_indInv`.
   - **Inductiveness Relative to a Frame (`RelInd ts F c`):** `I ⊆ c` and
     `∀ s s', F s → c s → T s s' → c s'`, with conjunction closure (`relInd_and`), frame
     antitonicity (`relInd_anti_frame`), and the point-blocking characterization
     `relInd_pointBlock_iff` (note that self-loops `T s s` do not obstruct `RelInd ts F (≠ s)`).
3. **IC3/PDR Monotone Frame Trace & Five Invariants (`FrameTrace`, `FiveFrameInvariants`):**
   - Formalizes Bradley's five frame-trace invariants on `frames = [F_0, …, F_k]`:
     1. `F_0 = I` (`init_eq`),
     2. Monotonicity `F_i ⊆ F_{i+1}` (`monotone`),
     3. Safety `F_i ⊆ P` (`safe`),
     4. One-step over-approximation `Post T F_i ⊆ F_{i+1}` (`step_overapprox`),
     5. Bounded reachability containment `ReachInAtMost ts i ⊆ F_i`
        (`frameTrace_reachInAtMost`, bundled in `FiveFrameInvariants`).
   - **IC3 Inductive Fixpoint Convergence Lemma (`frameTrace_fixpoint_indInv`):** Whenever
     `F_{i+1} ⊆ F_i` (equivalently `F_i = F_{i+1}`) for any `0 ≤ i < k`, `F_i` is a genuine
     inductive invariant (`IndInvBool ts F_i`) and `Safe ts` holds unconditionally.
   - **Pigeonhole Convergence Bound (`frameTrace_pigeonhole_fixpoint`):** Any valid trace with
     more than `|S| + 1` frames necessarily contains a fixpoint `F_{i+1} ⊆ F_i`.
4. **Propositional Bitvector Clauses & Cubes (`BitState m`, `Lit m`, `Cube m`, `Clause m`):**
   - Evaluators `evalLit`, `evalCube`, `evalClause`, cube-blocking clauses `blockCubeClause`,
     minterm cubes `pointCube`, exhaustive enumeration `allBitStates`, and subclause
     strengthening (`subclause_implies`).

## Prior Art & Honest Scope Notes

- IC3 was introduced by Aaron R. Bradley (VMCAI 2011) and refined as PDR by Niklas Een,
  Alan Mishchenko, and Robert Brayton (FMCAD 2011) and Bradley (SAT 2012). Prior formalizations
  of symbolic model checking, k-induction, and IC3/PDR invariants exist across Coq, Isabelle/HOL,
  and Lean ecosystems; this module provides a self-contained, computable-predicate Lean 4 core
  designed to support the fully verified executable IC3 loop in the companion modules.
-/

namespace PNP.Bradley11RelativeInductiveCore

/-! ## Section 1: Finite Symbolic Transition Systems & Predicates -/

/-- A finite-state symbolic transition system `(I, T, P)` over state type `S`, represented by
computable Boolean predicates for initial states, one-step transitions, and safety property. -/
structure FinTS (S : Type) where
  -- Initial-state predicate `I`.
  init : S → Bool
  -- One-step transition relation `T`.
  trans : S → S → Bool
  -- Safety property predicate `P`.
  prop : S → Bool

/-- A decidable Boolean predicate on states, representing a frame, clause, or candidate invariant. -/
abbrev StatePred (S : Type) := S → Bool

/-- Pointwise conjunction of two state predicates. -/
def predAnd {S : Type} (A B : StatePred S) : StatePred S :=
  fun s => A s && B s

/-- Pointwise disjunction of two state predicates. -/
def predOr {S : Type} (A B : StatePred S) : StatePred S :=
  fun s => A s || B s

/-- Pointwise negation of a state predicate. -/
def predNot {S : Type} (A : StatePred S) : StatePred S :=
  fun s => !A s

/-- Semantic inclusion `A ⊆ B` between Boolean state predicates. -/
def predSub {S : Type} (A B : StatePred S) : Prop :=
  ∀ s : S, A s = true → B s = true

/-- Pointwise extensional equality `A = B` between Boolean state predicates. -/
def predEq {S : Type} (A B : StatePred S) : Prop :=
  ∀ s : S, A s = B s

/-- The point-blocking predicate `fun t => decide (t ≠ s)` excluding exactly state `s`. -/
def blockPoint {S : Type} [DecidableEq S] (s : S) : StatePred S :=
  fun t => decide (t ≠ s)

/-- `blockPoint s t = true` iff `t ≠ s`. -/
@[simp] theorem blockPoint_eq_true {S : Type} [DecidableEq S] (s t : S) :
    blockPoint s t = true ↔ t ≠ s := by
  simp [blockPoint]

/-- `blockPoint s s = false`. -/
@[simp] theorem blockPoint_self {S : Type} [DecidableEq S] (s : S) :
    blockPoint s s = false := by
  simp [blockPoint]

/-- Reflexivity of predicate inclusion `predSub`. -/
theorem predSub_refl {S : Type} (A : StatePred S) : predSub A A :=
  fun _ h => h

/-- Transitivity of predicate inclusion `predSub`. -/
theorem predSub_trans {S : Type} {A B C : StatePred S}
    (h1 : predSub A B) (h2 : predSub B C) : predSub A C :=
  fun s hs => h2 s (h1 s hs)

/-- Antisymmetry of `predSub` up to pointwise equality `predEq`. -/
theorem predEq_of_sub_both {S : Type} {A B : StatePred S}
    (h1 : predSub A B) (h2 : predSub B A) : predEq A B := by
  intro s
  cases hA : A s <;> cases hB : B s
  · rfl
  · exact absurd (h2 s hB) (by rw [hA]; decide)
  · exact absurd (h1 s hA) (by rw [hB]; decide)
  · rfl

/-- Forward one-step image `Post T A` of a state predicate `A : S → Prop`. -/
def Post {S : Type} (ts : FinTS S) (A : S → Prop) : S → Prop :=
  fun s' => ∃ s : S, A s ∧ ts.trans s s' = true

/-- Backward one-step preimage `PreImg T B` of a state predicate `B : S → Prop`. -/
def PreImg {S : Type} (ts : FinTS S) (B : S → Prop) : S → Prop :=
  fun s => ∃ s' : S, ts.trans s s' = true ∧ B s'

/-- Forward one-step image of a Boolean state predicate `A`. -/
def PostBool {S : Type} (ts : FinTS S) (A : StatePred S) : S → Prop :=
  Post ts (fun s => A s = true)

/-- Backward one-step preimage of a Boolean state predicate `B`. -/
def PreImgBool {S : Type} (ts : FinTS S) (B : StatePred S) : S → Prop :=
  PreImg ts (fun s => B s = true)

/-- Monotonicity of `Post` under predicate implication. -/
theorem post_mono {S : Type} {ts : FinTS S} {A B : S → Prop}
    (hAB : ∀ s, A s → B s) {s' : S} (h : Post ts A s') : Post ts B s' := by
  rcases h with ⟨s, hs, ht⟩
  exact ⟨s, hAB s hs, ht⟩

/-! ## Section 2: Complete State Enumerations & Computable Cardinality -/

/-- A list `states : List S` exhaustively enumerates the state space `S`. -/
def CompleteEnum {S : Type} (states : List S) : Prop :=
  ∀ s : S, s ∈ states

/-- `List.finRange n` is a complete enumeration of `Fin n`. -/
theorem completeEnum_finRange (n : ℕ) : CompleteEnum (List.finRange n) :=
  fun i => List.mem_finRange i

/-- Computable cardinality of a Boolean state predicate `A` measured along `states`. -/
def predCard {S : Type} (states : List S) (A : StatePred S) : ℕ :=
  (states.filter A).length

/-- `predCard states A` is bounded by `states.length`. -/
theorem predCard_le_length {S : Type} (states : List S) (A : StatePred S) :
    predCard states A ≤ states.length := by
  unfold predCard
  exact List.length_filter_le A states

/-- Monotonicity of `predCard`: if `A ⊆ B`, then `predCard states A ≤ predCard states B`. -/
theorem predCard_mono {S : Type} (states : List S) {A B : StatePred S}
    (hAB : predSub A B) : predCard states A ≤ predCard states B := by
  unfold predCard
  induction states with
  | nil => simp
  | cons x xs ih =>
    cases hAx : A x with
    | false =>
      simp only [List.filter_cons, hAx, Bool.false_eq_true, ↓reduceIte]
      cases hBx : B x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      · exact ih
      · omega
    | true =>
      have hBx : B x = true := hAB x hAx
      simp only [List.filter_cons, hAx, hBx, ↓reduceIte, List.length_cons]
      omega

/-- Strict cardinality decrease when `A ⊆ B` and `states` contains a witness in `B \ A`. -/
theorem predCard_lt_of_sub_and_witness {S : Type} (states : List S) {A B : StatePred S}
    (hAB : predSub A B) {s : S} (hs : s ∈ states) (hA : A s = false) (hB : B s = true) :
    predCard states A < predCard states B := by
  unfold predCard
  induction states with
  | nil => cases hs
  | cons x xs ih =>
    rcases List.mem_cons.mp hs with rfl | hxs
    · simp only [List.filter_cons, hA, hB, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : (xs.filter A).length ≤ (xs.filter B).length := predCard_mono xs hAB
      omega
    · have hlt := ih hxs
      cases hAx : A x with
      | false =>
        simp only [List.filter_cons, hAx, Bool.false_eq_true, ↓reduceIte]
        cases hBx : B x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      | true =>
        have hBx : B x = true := hAB x hAx
        simp only [List.filter_cons, hAx, hBx, ↓reduceIte, List.length_cons]
        omega

/-- If `A ⊆ B` and `predCard states B ≤ predCard states A` on a complete enumeration, then
`B ⊆ A`. -/
theorem predSub_of_sub_and_card_le {S : Type} {states : List S} (hcomp : CompleteEnum states)
    {A B : StatePred S} (hAB : predSub A B) (hcard : predCard states B ≤ predCard states A) :
    predSub B A := by
  intro s hBs
  cases hAs : A s with
  | true => rfl
  | false =>
    have hlt := predCard_lt_of_sub_and_witness states hAB (hcomp s) hAs hBs
    omega

/-- On a duplicate-free complete enumeration of a `Fintype S`, `predCard` equals the `Finset`
cardinality of `{s | A s = true}`. -/
theorem predCard_eq_finset_card {S : Type} [Fintype S] [DecidableEq S]
    {states : List S} (hcomp : CompleteEnum states) (hnodup : states.Nodup) (A : StatePred S) :
    predCard states A = (Finset.univ.filter (fun s : S => A s = true)).card := by
  have hnd : (states.filter A).Nodup := hnodup.filter A
  have hlen : (states.filter A).length = (states.filter A).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  unfold predCard
  rw [hlen]
  congr 1
  ext s
  simp [List.mem_toFinset, hcomp s]

/-! ## Section 3: Reachability, Execution Traces, Counterexamples & Safety -/

/-- Exact `k`-step reachability from an initial state of `ts`. -/
def ReachIn {S : Type} (ts : FinTS S) : ℕ → S → Prop
  | 0, s => ts.init s = true
  | k + 1, s' => ∃ s : S, ReachIn ts k s ∧ ts.trans s s' = true

/-- Reachability in at most `k` steps from an initial state of `ts`. -/
def ReachInAtMost {S : Type} (ts : FinTS S) (k : ℕ) (s : S) : Prop :=
  ∃ j : ℕ, j ≤ k ∧ ReachIn ts j s

/-- Unbounded reachability from an initial state of `ts`. -/
def Reachable {S : Type} (ts : FinTS S) (s : S) : Prop :=
  ∃ k : ℕ, ReachIn ts k s

/-- Safety: every reachable state satisfies `ts.prop`. -/
def Safe {S : Type} (ts : FinTS S) : Prop :=
  ∀ s : S, Reachable ts s → ts.prop s = true

/-- Every initial state is reachable in `0` steps. -/
theorem reachIn_zero_of_init {S : Type} {ts : FinTS S} {s : S} (h : ts.init s = true) :
    ReachIn ts 0 s :=
  h

/-- `ReachIn` is closed under a single transition step. -/
theorem reachIn_step {S : Type} {ts : FinTS S} {k : ℕ} {s s' : S}
    (hr : ReachIn ts k s) (ht : ts.trans s s' = true) : ReachIn ts (k + 1) s' :=
  ⟨s, hr, ht⟩

/-- `ReachInAtMost` is monotone in the step bound. -/
theorem reachInAtMost_mono {S : Type} {ts : FinTS S} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {s : S}
    (hr : ReachInAtMost ts k₁ s) : ReachInAtMost ts k₂ s := by
  rcases hr with ⟨j, hj, h⟩
  exact ⟨j, Nat.le_trans hj hle, h⟩

/-- Every `k`-step reachable state is reachable in at most `k` steps. -/
theorem reachIn_implies_reachInAtMost {S : Type} {ts : FinTS S} {k : ℕ} {s : S}
    (hr : ReachIn ts k s) : ReachInAtMost ts k s :=
  ⟨k, Nat.le_refl k, hr⟩

/-- Every `ReachInAtMost` state is `Reachable`. -/
theorem reachInAtMost_implies_reachable {S : Type} {ts : FinTS S} {k : ℕ} {s : S}
    (hr : ReachInAtMost ts k s) : Reachable ts s := by
  rcases hr with ⟨j, _, h⟩
  exact ⟨j, h⟩

/-- A list of states is a valid transition path of `ts` when every consecutive pair satisfies
`ts.trans`. -/
def ValidPath {S : Type} (ts : FinTS S) : List S → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ts.trans a b = true ∧ ValidPath ts (b :: rest)

/-- A concrete counterexample trace for `ts`: a nonempty valid path starting in `I` and ending
in a state violating `P`. -/
structure ValidCounterexample {S : Type} (ts : FinTS S) (π : List S) : Prop where
  -- The trace is nonempty.
  nonempty : π ≠ []
  -- The first state is initial.
  init_head : ts.init (π.head nonempty) = true
  -- Every adjacent pair in `π` is a valid transition.
  valid_path : ValidPath ts π
  -- The final state violates the safety property `P`.
  bad_last : ts.prop (π.getLast nonempty) = false

/-- If the head of a nonempty `ValidPath` is reachable in `k` steps, then its last state is
reachable in `k + (π.length - 1)` steps. -/
theorem reachIn_getLast_of_validPath {S : Type} {ts : FinTS S} :
    ∀ (π : List S) (hne : π ≠ []) (k : ℕ),
      ValidPath ts π → ReachIn ts k (π.head hne) →
      ReachIn ts (k + (π.length - 1)) (π.getLast hne)
  | [], hne, _, _, _ => absurd rfl hne
  | [s], _, k, _, hr => by simpa using hr
  | a :: b :: rest, _, k, ⟨hab, hrest⟩, hr => by
    have hstep : ReachIn ts (k + 1) b := ⟨a, hr, hab⟩
    have ih := reachIn_getLast_of_validPath (b :: rest) (List.cons_ne_nil b rest) (k + 1)
      hrest hstep
    have hlen : k + 1 + ((b :: rest).length - 1) = k + ((a :: b :: rest).length - 1) := by
      simp; omega
    rw [hlen] at ih
    simpa [List.getLast_cons (List.cons_ne_nil b rest)] using ih

/-- Existence of a valid counterexample trace refutes `Safe ts`. -/
theorem validCounterexample_implies_not_safe {S : Type} {ts : FinTS S} {π : List S}
    (hcex : ValidCounterexample ts π) : ¬ Safe ts := by
  intro hsafe
  have hr0 : ReachIn ts 0 (π.head hcex.nonempty) := hcex.init_head
  have hrLast : ReachIn ts (0 + (π.length - 1)) (π.getLast hcex.nonempty) :=
    reachIn_getLast_of_validPath π hcex.nonempty 0 hcex.valid_path hr0
  have hp : ts.prop (π.getLast hcex.nonempty) = true := hsafe _ ⟨_, hrLast⟩
  rw [hcex.bad_last] at hp
  cases hp

/-- Appending a transition step to the end of a nonempty valid path preserves `ValidPath`. -/
theorem validPath_append_singleton {S : Type} {ts : FinTS S} :
    ∀ (π : List S) (hne : π ≠ []) (s' : S),
      ValidPath ts π → ts.trans (π.getLast hne) s' = true → ValidPath ts (π ++ [s'])
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, s', _, ht => ⟨ht, trivial⟩
  | a :: b :: rest, _, s', ⟨hab, hrest⟩, ht => by
    have ht' : ts.trans ((b :: rest).getLast (List.cons_ne_nil b rest)) s' = true := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using ht
    exact ⟨hab, validPath_append_singleton (b :: rest) (List.cons_ne_nil b rest) s' hrest ht'⟩

/-- Every `k`-step reachable state admits a nonempty `ValidPath` of length `k + 1` from an
initial state to `s`. -/
theorem exists_validPath_of_reachIn {S : Type} {ts : FinTS S} :
    ∀ {k : ℕ} {s : S}, ReachIn ts k s →
      ∃ (π : List S) (hne : π ≠ []),
        π.length = k + 1 ∧ ts.init (π.head hne) = true ∧
        ValidPath ts π ∧ π.getLast hne = s
  | 0, s, hinit =>
    ⟨[s], List.cons_ne_nil s [], rfl, hinit, trivial, rfl⟩
  | k + 1, s', ⟨s, hr, ht⟩ => by
    rcases exists_validPath_of_reachIn hr with ⟨π, hne, hlen, hinit, hvp, hlast⟩
    have ht' : ts.trans (π.getLast hne) s' = true := by rw [hlast]; exact ht
    have hne' : π ++ [s'] ≠ [] := by simp
    refine ⟨π ++ [s'], hne', ?_, ?_, validPath_append_singleton π hne s' hvp ht', ?_⟩
    · simp [hlen]
    · cases π with
      | nil => exact absurd rfl hne
      | cons a as => simpa using hinit
    · simp

/-- Exact equivalence: a transition system is unsafe iff it admits a finite counterexample trace. -/
theorem not_safe_iff_exists_counterexample {S : Type} (ts : FinTS S) :
    ¬ Safe ts ↔ ∃ π : List S, ValidCounterexample ts π := by
  constructor
  · intro hns
    have hbad : ∃ s : S, Reachable ts s ∧ ts.prop s = false := by
      by_contra hall
      apply hns
      intro s hr
      cases hp : ts.prop s with
      | true => rfl
      | false => exact absurd ⟨s, hr, hp⟩ hall
    rcases hbad with ⟨s, ⟨k, hr⟩, hbad⟩
    rcases exists_validPath_of_reachIn hr with ⟨π, hne, _, hinit, hvp, hlast⟩
    refine ⟨π, ⟨hne, hinit, hvp, ?_⟩⟩
    rw [hlast]
    exact hbad
  · rintro ⟨π, hcex⟩
    exact validCounterexample_implies_not_safe hcex

/-! ## Section 4: Inductive Invariants and Relative Inductiveness -/

/-- A 1-inductive invariant `Inv` of `ts`: contains `I`, is closed under `T`, and implies `P`. -/
structure IndInv {S : Type} (ts : FinTS S) (Inv : S → Prop) : Prop where
  -- Every initial state lies in `Inv`.
  init_sub : ∀ s : S, ts.init s = true → Inv s
  -- Every transition from a state in `Inv` stays in `Inv`.
  step_closed : ∀ s s' : S, Inv s → ts.trans s s' = true → Inv s'
  -- Every state in `Inv` satisfies the safety property `P`.
  safe_sub : ∀ s : S, Inv s → ts.prop s = true

/-- Boolean-predicate form of an inductive invariant. -/
abbrev IndInvBool {S : Type} (ts : FinTS S) (Inv : StatePred S) : Prop :=
  IndInv ts (fun s => Inv s = true)

/-- A system is 1-inductive when its safety property `P` is already an inductive invariant. -/
abbrev IsOneInductive {S : Type} (ts : FinTS S) : Prop :=
  IndInvBool ts ts.prop

/-- Every inductive invariant contains all `k`-step reachable states. -/
theorem indInv_contains_reachIn {S : Type} {ts : FinTS S} {Inv : S → Prop}
    (hInv : IndInv ts Inv) : ∀ (k : ℕ) (s : S), ReachIn ts k s → Inv s
  | 0, s, h => hInv.init_sub s h
  | k + 1, s', ⟨s, hr, ht⟩ => hInv.step_closed s s' (indInv_contains_reachIn hInv k s hr) ht

/-- Existence of an inductive invariant implies unconditional safety. -/
theorem indInv_implies_safe {S : Type} {ts : FinTS S} {Inv : S → Prop}
    (hInv : IndInv ts Inv) : Safe ts := by
  intro s ⟨k, hr⟩
  exact hInv.safe_sub s (indInv_contains_reachIn hInv k s hr)

/-- Safety holds iff there exists an inductive invariant (namely `Reachable ts` in the converse). -/
theorem safe_iff_exists_indInv {S : Type} (ts : FinTS S) :
    Safe ts ↔ ∃ Inv : S → Prop, IndInv ts Inv := by
  constructor
  · intro hsafe
    exact ⟨Reachable ts,
      ⟨fun s h => ⟨0, h⟩,
       fun s s' ⟨k, hr⟩ ht => ⟨k + 1, s, hr, ht⟩,
       fun s hr => hsafe s hr⟩⟩
  · rintro ⟨Inv, hInv⟩
    exact indInv_implies_safe hInv

/-- 1-inductive safety immediately implies `Safe ts`. -/
theorem isOneInductive_implies_safe {S : Type} {ts : FinTS S} (h : IsOneInductive ts) :
    Safe ts :=
  indInv_implies_safe h

/-- **Inductiveness Relative to a Frame (`RelInd ts F c`):**
A clause `c` is inductive relative to frame `F` in `ts` iff `I ⊆ c` and
`∀ s s', F s → c s → T s s' → c s'`. -/
structure RelInd {S : Type} (ts : FinTS S) (F c : StatePred S) : Prop where
  -- Initial containment `I ⊆ c`.
  init_sub : ∀ s : S, ts.init s = true → c s = true
  -- Relative consecution `F ∧ c ∧ T → c'`.
  step_rel : ∀ s s' : S, F s = true → c s = true → ts.trans s s' = true → c s' = true

/-- The constant-true clause is inductive relative to any frame. -/
theorem relInd_true {S : Type} (ts : FinTS S) (F : StatePred S) :
    RelInd ts F (fun _ => true) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Conjunction of two clauses inductive relative to `F` is again inductive relative to `F`. -/
theorem relInd_and {S : Type} {ts : FinTS S} {F c₁ c₂ : StatePred S}
    (h₁ : RelInd ts F c₁) (h₂ : RelInd ts F c₂) : RelInd ts F (predAnd c₁ c₂) where
  init_sub s hi := by
    simp [predAnd, h₁.init_sub s hi, h₂.init_sub s hi]
  step_rel s s' hF hc ht := by
    simp only [predAnd, Bool.and_eq_true] at hc ⊢
    exact ⟨h₁.step_rel s s' hF hc.1 ht, h₂.step_rel s s' hF hc.2 ht⟩

/-- Frame antitonicity: if `F₁ ⊆ F₂` and `c` is inductive relative to `F₂`, then `c` is
inductive relative to `F₁`. -/
theorem relInd_anti_frame {S : Type} {ts : FinTS S} {F₁ F₂ c : StatePred S}
    (hF : predSub F₁ F₂) (hrel : RelInd ts F₂ c) : RelInd ts F₁ c where
  init_sub := hrel.init_sub
  step_rel s s' hF₁ hc ht := hrel.step_rel s s' (hF s hF₁) hc ht

/-- Every Boolean inductive invariant is inductive relative to every frame. -/
theorem relInd_of_indInvBool {S : Type} {ts : FinTS S} {Inv : StatePred S}
    (hInv : IndInvBool ts Inv) (F : StatePred S) : RelInd ts F Inv where
  init_sub := hInv.init_sub
  step_rel s s' _ hc ht := hInv.step_closed s s' hc ht

/-- A safe frame that is inductive relative to itself is a genuine inductive invariant. -/
theorem relInd_self_to_indInv {S : Type} {ts : FinTS S} {F : StatePred S}
    (hrel : RelInd ts F F) (hsafe : predSub F ts.prop) : IndInvBool ts F where
  init_sub := hrel.init_sub
  step_closed s s' hF ht := hrel.step_rel s s' hF hF ht
  safe_sub := hsafe

/-- Point-blocking characterization: `blockPoint s` is inductive relative to `F` iff `s` is not
initial and `s` has no strict predecessor `p ≠ s` inside `F`. Note that a self-loop `T s s`
does not prevent `blockPoint s` from being relatively inductive. -/
theorem relInd_pointBlock_iff {S : Type} [DecidableEq S] (ts : FinTS S) (F : StatePred S) (s : S) :
    RelInd ts F (blockPoint s) ↔
      ts.init s = false ∧ ∀ p : S, F p = true → p ≠ s → ts.trans p s = false := by
  constructor
  · intro hrel
    refine ⟨?_, ?_⟩
    · cases hi : ts.init s with
      | false => rfl
      | true =>
        have h := hrel.init_sub s hi
        simp [blockPoint] at h
    · intro p hFp hpne
      cases ht : ts.trans p s with
      | false => rfl
      | true =>
        have h := hrel.step_rel p s hFp (by simp [blockPoint, hpne]) ht
        simp [blockPoint] at h
  · rintro ⟨hni, hnopred⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [blockPoint_eq_true]
      rintro rfl
      rw [hni] at ht
      cases ht
    · intro t t' hFt hne ht
      rw [blockPoint_eq_true] at hne ⊢
      rintro rfl
      have hf := hnopred t hFt hne
      rw [hf] at ht
      cases ht

/-! ## Section 5: IC3/PDR Monotone Frame Trace & Five Bradley Invariants -/

/-- **Bradley's IC3/PDR Monotone Frame Trace (`FrameTrace ts frames`):**
A nonempty list `frames = [F_0, …, F_k]` of state predicates satisfying Bradley's core trace
invariants: (1) `F_0 = I`, (2) monotonicity `F_i ⊆ F_{i+1}`, (3) safety `F_i ⊆ P`, and
(4) step over-approximation `Post T F_i ⊆ F_{i+1}`. Invariant (5) (`ReachInAtMost ts i ⊆ F_i`)
follows deductively in `frameTrace_reachInAtMost`. -/
structure FrameTrace {S : Type} (ts : FinTS S) (frames : List (StatePred S)) : Prop where
  -- At least the initial frame `F_0` is present.
  nonempty : 0 < frames.length
  -- Invariant 1: `F_0 = I`.
  init_eq : ∀ s : S, (frames[0]'nonempty) s = ts.init s
  -- Invariant 2: monotonicity `F_i ⊆ F_{i+1}` for all `i + 1 < frames.length`.
  monotone : ∀ (i : ℕ) (hi : i + 1 < frames.length) (s : S),
    (frames[i]'(Nat.lt_of_succ_lt hi)) s = true → (frames[i + 1]'hi) s = true
  -- Invariant 3: safety `F_i ⊆ P` for all `i < frames.length`.
  safe : ∀ (i : ℕ) (hi : i < frames.length) (s : S),
    (frames[i]'hi) s = true → ts.prop s = true
  -- Invariant 4: one-step over-approximation `Post T F_i ⊆ F_{i+1}`.
  step_overapprox : ∀ (i : ℕ) (hi : i + 1 < frames.length) (s s' : S),
    (frames[i]'(Nat.lt_of_succ_lt hi)) s = true → ts.trans s s' = true →
    (frames[i + 1]'hi) s' = true

/-- Transitive monotonicity along a `FrameTrace`: if `i ≤ j < frames.length`, then `F_i ⊆ F_j`. -/
theorem frameTrace_mono_le {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < frames.length),
      predSub (frames[i]'(Nat.lt_of_le_of_lt hij hj)) (frames[j]'hj) := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact predSub_refl _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact predSub_refl _
    · have him : i ≤ m := Nat.le_of_lt_succ hlt
      have hm : m < frames.length := Nat.lt_of_succ_lt hj
      exact predSub_trans (ih him hm) (fun s hs => htr.monotone m hj s hs)

/-- Initial containment `I ⊆ F_i` holds for every frame `i < frames.length`. -/
theorem frameTrace_init_sub {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) {i : ℕ} (hi : i < frames.length) :
    predSub ts.init (frames[i]'hi) := by
  intro s hs
  have h0 : (frames[0]'htr.nonempty) s = true := by rw [htr.init_eq]; exact hs
  exact frameTrace_mono_le htr (Nat.zero_le i) hi s h0

/-- Exact `j`-step reachability containment: `ReachIn ts j s → frames[j] s = true`. -/
theorem frameTrace_reachIn {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) :
    ∀ (j : ℕ) (hj : j < frames.length) (s : S), ReachIn ts j s → (frames[j]'hj) s = true
  | 0, _, s, h => by rw [htr.init_eq]; exact h
  | j + 1, hj, s', ⟨s, hr, ht⟩ =>
    htr.step_overapprox j hj s s' (frameTrace_reachIn htr j (Nat.lt_of_succ_lt hj) s hr) ht

/-- **Bradley Invariant 5 (`frameTrace_reachInAtMost`):**
Every state reachable in at most `i` steps is contained in frame `F_i`. -/
theorem frameTrace_reachInAtMost {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) (i : ℕ) (hi : i < frames.length) (s : S)
    (hr : ReachInAtMost ts i s) : (frames[i]'hi) s = true := by
  rcases hr with ⟨j, hji, hrj⟩
  have hj : j < frames.length := Nat.lt_of_le_of_lt hji hi
  exact frameTrace_mono_le htr hji hi s (frameTrace_reachIn htr j hj s hrj)

/-- Explicit bundle of all five Bradley IC3/PDR trace invariants on `frames`. -/
structure FiveFrameInvariants {S : Type} (ts : FinTS S) (frames : List (StatePred S)) : Prop where
  -- Nonempty frame trace.
  nonempty : 0 < frames.length
  -- Invariant 1: `F_0 = I`.
  inv1_init : ∀ s : S, (frames[0]'nonempty) s = ts.init s
  -- Invariant 2: `F_i ⊆ F_{i+1}`.
  inv2_mono : ∀ (i : ℕ) (hi : i + 1 < frames.length),
    predSub (frames[i]'(Nat.lt_of_succ_lt hi)) (frames[i + 1]'hi)
  -- Invariant 3: `F_i ⊆ P`.
  inv3_safe : ∀ (i : ℕ) (hi : i < frames.length), predSub (frames[i]'hi) ts.prop
  -- Invariant 4: `Post T F_i ⊆ F_{i+1}`.
  inv4_step : ∀ (i : ℕ) (hi : i + 1 < frames.length) (s' : S),
    PostBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) s' → (frames[i + 1]'hi) s' = true
  -- Invariant 5: `ReachInAtMost ts i ⊆ F_i`.
  inv5_reach : ∀ (i : ℕ) (hi : i < frames.length) (s : S),
    ReachInAtMost ts i s → (frames[i]'hi) s = true

/-- `FrameTrace` is logically equivalent to all five explicit Bradley invariants. -/
theorem frameTrace_iff_fiveInvariants {S : Type} (ts : FinTS S) (frames : List (StatePred S)) :
    FrameTrace ts frames ↔ FiveFrameInvariants ts frames := by
  constructor
  · intro htr
    refine ⟨htr.nonempty, htr.init_eq, fun i hi s hs => htr.monotone i hi s hs,
      fun i hi s hs => htr.safe i hi s hs, ?_, fun i hi s hr => frameTrace_reachInAtMost htr i hi s hr⟩
    rintro i hi s' ⟨s, hs, ht⟩
    exact htr.step_overapprox i hi s s' hs ht
  · intro h5
    refine ⟨h5.nonempty, h5.inv1_init, fun i hi s hs => h5.inv2_mono i hi s hs,
      fun i hi s hs => h5.inv3_safe i hi s hs, fun i hi s s' hs ht => h5.inv4_step i hi s' ⟨s, hs, ht⟩⟩

/-- **IC3 Inductive Fixpoint Convergence Lemma:**
If a valid `FrameTrace` satisfies `F_{i+1} ⊆ F_i` (equivalently `F_i = F_{i+1}`) at any
index `i` with `i + 1 < frames.length`, then `F_i` is a genuine inductive invariant and `Safe ts`
holds unconditionally. -/
theorem frameTrace_fixpoint_indInv {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) {i : ℕ} (hi : i + 1 < frames.length)
    (hfix : predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi))) :
    IndInvBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) ∧ Safe ts := by
  have hInv : IndInvBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) := {
    init_sub := frameTrace_init_sub htr (Nat.lt_of_succ_lt hi)
    step_closed := fun s s' hs ht => hfix s' (htr.step_overapprox i hi s s' hs ht)
    safe_sub := htr.safe i (Nat.lt_of_succ_lt hi)
  }
  exact ⟨hInv, indInv_implies_safe hInv⟩

/-- Corollary when adjacent frames are extensionally equal (`predEq F_i F_{i+1}`). -/
theorem frameTrace_fixpoint_of_eq {S : Type} {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) {i : ℕ} (hi : i + 1 < frames.length)
    (heq : predEq (frames[i]'(Nat.lt_of_succ_lt hi)) (frames[i + 1]'hi)) :
    IndInvBool ts (frames[i]'(Nat.lt_of_succ_lt hi)) ∧ Safe ts :=
  frameTrace_fixpoint_indInv htr hi (fun s hs => by rw [heq s]; exact hs)

/-- Helper: if every consecutive frame strictly increases `predCard`, then `predCard F_j ≥ j`. -/
private theorem frameTrace_card_ge_of_strict {S : Type} {states : List S}
    (frames : List (StatePred S))
    (hstrict : ∀ (i : ℕ) (hi : i + 1 < frames.length),
      predCard states (frames[i]'(Nat.lt_of_succ_lt hi)) < predCard states (frames[i + 1]'hi)) :
    ∀ (j : ℕ) (hj : j < frames.length), j ≤ predCard states (frames[j]'hj)
  | 0, _ => Nat.zero_le _
  | j + 1, hj => by
    have ih := frameTrace_card_ge_of_strict frames hstrict j (Nat.lt_of_succ_lt hj)
    have hlt := hstrict j hj
    omega

/-- **Pigeonhole Fixpoint Convergence Theorem (List Enumeration Form):**
If `states` completely enumerates `S` and a valid `FrameTrace` has strictly more than
`states.length + 1` frames, then some adjacent pair satisfies `F_{i+1} ⊆ F_i`, certifying
`IndInvBool ts F_i` and `Safe ts`. -/
theorem frameTrace_pigeonhole_fixpoint {S : Type} {ts : FinTS S} {states : List S}
    (hcomp : CompleteEnum states) {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) (hlen : states.length + 1 < frames.length) :
    ∃ (i : ℕ) (hi : i + 1 < frames.length),
      predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi)) := by
  by_contra hno
  have hstrict : ∀ (i : ℕ) (hi : i + 1 < frames.length),
      predCard states (frames[i]'(Nat.lt_of_succ_lt hi)) < predCard states (frames[i + 1]'hi) := by
    intro i hi
    have hnot : ¬ predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi)) :=
      fun hsub => hno ⟨i, hi, hsub⟩
    have hmono : predSub (frames[i]'(Nat.lt_of_succ_lt hi)) (frames[i + 1]'hi) :=
      fun s hs => htr.monotone i hi s hs
    by_contra hge
    have hle : predCard states (frames[i + 1]'hi) ≤
        predCard states (frames[i]'(Nat.lt_of_succ_lt hi)) := Nat.le_of_not_lt hge
    exact hnot (predSub_of_sub_and_card_le hcomp hmono hle)
  have hge := frameTrace_card_ge_of_strict frames hstrict (states.length + 1) hlen
  have hle := predCard_le_length states (frames[states.length + 1]'hlen)
  omega

/-- **Pigeonhole Fixpoint Convergence Theorem (`Fintype` Form):**
Over any `[Fintype S]`, a valid `FrameTrace` with more than `Fintype.card S + 1` frames
necessarily reaches an inductive fixpoint `F_{i+1} ⊆ F_i`. -/
theorem frameTrace_fintype_pigeonhole_fixpoint {S : Type} [Fintype S] [DecidableEq S]
    {ts : FinTS S} {frames : List (StatePred S)}
    (htr : FrameTrace ts frames) (hlen : Fintype.card S + 1 < frames.length) :
    ∃ (i : ℕ) (hi : i + 1 < frames.length),
      predSub (frames[i + 1]'hi) (frames[i]'(Nat.lt_of_succ_lt hi)) := by
  let states : List S := (Finset.univ : Finset S).toList
  have hcomp : CompleteEnum states := fun s => Finset.mem_toList.mpr (Finset.mem_univ s)
  have hslen : states.length = Fintype.card S := by
    change (Finset.univ : Finset S).toList.length = (Finset.univ : Finset S).card
    exact Finset.length_toList _
  rw [← hslen] at hlen
  exact frameTrace_pigeonhole_fixpoint hcomp htr hlen

/-! ## Section 6: Propositional Bitvector States, Cubes & Clauses -/

/-- A Boolean bitvector state over `m` propositional state variables. -/
abbrev BitState (m : ℕ) := Fin m → Bool

/-- A propositional literal `(var, pol)` asserting `s var = pol`. -/
structure Lit (m : ℕ) where
  -- State variable index.
  var : Fin m
  -- Expected Boolean polarity (`true` = positive literal, `false` = negated literal).
  pol : Bool
  deriving DecidableEq, Repr

/-- A cube (conjunction of literals) over `m` Boolean state variables. -/
abbrev Cube (m : ℕ) := List (Lit m)

/-- A clause (disjunction of literals) over `m` Boolean state variables. -/
abbrev Clause (m : ℕ) := List (Lit m)

/-- Negates a propositional literal by flipping its polarity. -/
def negLit {m : ℕ} (l : Lit m) : Lit m :=
  ⟨l.var, !l.pol⟩

/-- Evaluates a single literal on a bitvector state `s`. -/
def evalLit {m : ℕ} (l : Lit m) (s : BitState m) : Bool :=
  s l.var == l.pol

/-- Evaluates a cube (conjunction of literals) on a bitvector state `s`. -/
def evalCube {m : ℕ} (cube : Cube m) (s : BitState m) : Bool :=
  cube.all (fun l => evalLit l s)

/-- Evaluates a clause (disjunction of literals) on a bitvector state `s`. -/
def evalClause {m : ℕ} (cl : Clause m) (s : BitState m) : Bool :=
  cl.any (fun l => evalLit l s)

/-- The blocking clause `¬cube` formed by disjoining the negations of all literals in `cube`. -/
def blockCubeClause {m : ℕ} (cube : Cube m) : Clause m :=
  cube.map negLit

/-- The full minterm cube characterizing a single bitvector state `s`. -/
def pointCube {m : ℕ} (s : BitState m) : Cube m :=
  (List.finRange m).map (fun i => ⟨i, s i⟩)

/-- Evaluating `negLit l` negates `evalLit l`. -/
@[simp] theorem evalLit_negLit {m : ℕ} (l : Lit m) (s : BitState m) :
    evalLit (negLit l) s = !evalLit l s := by
  unfold evalLit negLit
  cases s l.var <;> cases l.pol <;> rfl

/-- De Morgan duality: `evalClause (blockCubeClause cube) s = !evalCube cube s`. -/
theorem evalClause_blockCubeClause {m : ℕ} (cube : Cube m) (s : BitState m) :
    evalClause (blockCubeClause cube) s = !evalCube cube s := by
  induction cube with
  | nil => rfl
  | cons l ls ih =>
    simp only [blockCubeClause, List.map_cons, evalClause, List.any_cons, evalCube, List.all_cons,
      evalLit_negLit, Bool.not_and]
    exact congrArg (fun b => (!evalLit l s) || b) ih

/-- `evalCube (pointCube s) t = true` iff `t = s`. -/
theorem evalCube_pointCube {m : ℕ} (s t : BitState m) :
    evalCube (pointCube s) t = true ↔ t = s := by
  unfold evalCube pointCube
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi : ⟨i, s i⟩ ∈ (List.finRange m).map (fun j => (⟨j, s j⟩ : Lit m)) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hv := h ⟨i, s i⟩ hi
    simpa [evalLit] using hv
  · rintro rfl l hl
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    simp [evalLit]

/-- Blocking the minterm `pointCube s` evaluates identically to `blockPoint s`. -/
theorem evalClause_blockPoint_eq {m : ℕ} (s t : BitState m) :
    evalClause (blockCubeClause (pointCube s)) t = blockPoint s t := by
  rw [evalClause_blockCubeClause]
  cases hc : evalCube (pointCube s) t with
  | true =>
    have heq : t = s := (evalCube_pointCube s t).mp hc
    subst heq
    simp [blockPoint]
  | false =>
    have hne : t ≠ s := fun heq => by
      have ht := (evalCube_pointCube s t).mpr heq
      rw [hc] at ht
      cases ht
    simp [blockPoint, hne]

/-- Subclause strengthening: if every literal of `c₁` belongs to `c₂`, then `c₁` implies `c₂`
(i.e. `c₁` is logically stronger and blocks a superset of states). -/
theorem subclause_implies {m : ℕ} {c₁ c₂ : Clause m} (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    predSub (evalClause c₁) (evalClause c₂) := by
  intro s hs
  unfold evalClause at hs ⊢
  rw [List.any_eq_true] at hs ⊢
  rcases hs with ⟨l, hl, hev⟩
  exact ⟨l, hsub l hl, hev⟩

/-- Cons a leading Boolean bit onto a `BitState m` to obtain a `BitState (m + 1)`. -/
def bitCons {m : ℕ} (b : Bool) (s : BitState m) : BitState (m + 1) :=
  Fin.cases b s

/-- Exhaustive executable list of all `2^m` Boolean bitvector states of width `m`. -/
def allBitStates : (m : ℕ) → List (BitState m)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allBitStates m).map (bitCons false) ++ (allBitStates m).map (bitCons true)

/-- `allBitStates m` has length `2 ^ m`. -/
theorem allBitStates_length (m : ℕ) : (allBitStates m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allBitStates, ih, pow_succ, Nat.mul_two]

/-- `allBitStates m` is a complete enumeration of `BitState m`. -/
theorem completeEnum_allBitStates (m : ℕ) : CompleteEnum (allBitStates m) := by
  induction m with
  | zero =>
    intro s
    have hs : s = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst hs
    simp [allBitStates]
  | succ m ih =>
    intro s
    let tail : BitState m := fun i => s i.succ
    have htail : tail ∈ allBitStates m := ih tail
    have hrec : bitCons (s 0) tail = s := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    rw [← hrec]
    cases s 0 with
    | false =>
      simp only [allBitStates, List.mem_append, List.mem_map]
      exact Or.inl ⟨tail, htail, rfl⟩
    | true =>
      simp only [allBitStates, List.mem_append, List.mem_map]
      exact Or.inr ⟨tail, htail, rfl⟩

end PNP.Bradley11RelativeInductiveCore
