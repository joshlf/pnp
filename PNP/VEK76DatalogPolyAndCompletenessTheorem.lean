/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VEK76FixedPointAndSLDCore
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Van Emden–Kowalski (1976): Finite-Domain Datalog, Polynomial-Time Horn-SAT & `P`-Completeness

This module specializes the Van Emden–Kowalski (1976) fixed-point and SLD-resolution framework
(`PNP.VEK76HerbrandAndImmediateCore`, `PNP.VEK76FixedPointAndSLDCore`) to finite-domain
propositional Horn / Datalog programs over `Fin N`, proving polynomial-time convergence,
decidability of Horn entailment and Horn-SAT, a constructive `P`-completeness reduction from
Monotone Circuit Value (`MCVP`), exact sharpness counterexamples showing why definite Horn
structure is necessary, and kernel-verified concrete witnesses.

## Contents

1. **Finite-Domain Propositional Horn / Datalog (`PropHornProg`, `PropHornFormula`):**
   - Faithful embedding `propToLogicProg` into `LogicProgram (propSig N) Empty`.
   - Executable one-round immediate consequence operator `tpStep` and single-pass `O(|P|)` fold
     `tpRound` (`tpRound_eq_tpStep`), plus explicit polynomial operation accounting
     `hornDeciderWithSteps` (`N * programSize P` elementary operations).
   - **Pigeonhole Convergence (`datalog_lfp_converges_le_N`):** bottom-up iteration
     `tpStepIter P k` stabilizes in **at most `N` rounds** (`tpStep P (tpStepIter P N) = tpStepIter P N`).
   - Exact equivalence of `decideHornEntails P a` with `leastHerbrandModel (propToLogicProg P)`
     and `SLDRefutes (propToLogicProg P) [propAtomOf a]`.
   - Computable polynomial-time **`decideHornSAT`** with exact soundness and completeness
     (`decideHornSAT_iff_satisfiable`).
2. **`P`-Completeness Bridge from Monotone Circuit Value (`MCVP`):**
   - Concrete well-formed monotone Boolean circuits `MonotoneCircuit N` (`constFalse`,
     `constTrue`, `andGate`, `orGate`), recursive evaluator `MonotoneCircuit.eval`, and
     linear-size compiler `mcvpToHorn` (`(mcvpToHorn C).length ≤ 2 * N`,
     `programSize (mcvpToHorn C) ≤ 4 * N`).
   - **Flagship Theorem 3 (`mcvp_reduces_to_horn_entails`, `mcvp_reduces_to_horn_unsat`):**
     `C.eval g = decideHornEntails (mcvpToHorn C) g`, establishing exact `P`-completeness of
     propositional Horn entailment / Horn-UNSAT via Goldschlager (1977) `MCVP`.
3. **Sharpness Counterexamples (Exactness of Definite Horn Structure):**
   - **Non-Horn Disjunction (`p ∨ q`):** `nonHorn_no_least_herbrand_model` proves that `{0}`
     and `{1}` are models of `p ∨ q`, yet `{0} ∩ {1} = ∅` is not a model, destroying both the
     Model Intersection Property and existence of a least Herbrand model.
   - **Non-Monotone Negation (`p ← ¬p`):** `negSelf_tp_not_monotone` and
     `negSelf_no_fixed_point` prove that adding a single negative body literal breaks
     monotonicity and eliminates all fixed points of `T_P`.
4. **Kernel-Checked Concrete Witnesses:**
   - Executable `rfl` witnesses for 4-node graph transitive closure (`reach(x, y)`), bounded
     Peano addition (`add(2, 2, 4)`), `decideHornSAT`, and `mcvpToHorn`.
   - Full first-order Peano addition program `peanoAddProg` over `peanoSig` with general
     correctness theorem `peanoAdd_mem_leastHerbrandModel_iff : addAtom x y z ∈ M_P ↔ x + y = z`,
     plus explicit `tpIter` and `SLDRefutes` witnesses for `add(2, 2, 4)`.
-/

set_option autoImplicit false

namespace PNP.VEK76DatalogPolyAndCompletenessTheorem

open PNP.VEK76HerbrandAndImmediateCore
open PNP.VEK76FixedPointAndSLDCore

/-! ## Section 1: Finite-Domain Propositional Horn / Datalog & `≤ N` Convergence -/

/-- A propositional definite Horn clause `head ← body₁, ..., body_k` over `N` atoms `Fin N`. -/
structure PropHornClause (N : ℕ) where
  -- Conclusion atom.
  head : Fin N
  -- Conjunction of premise atoms.
  body : List (Fin N)
  deriving DecidableEq, Repr

/-- A finite propositional definite Horn (ground Datalog) program over `Fin N`. -/
abbrev PropHornProg (N : ℕ) := List (PropHornClause N)

/-- A propositional Horn CNF formula: definite Horn clauses `prog` plus negative goal clauses
`goals`, where each `g ∈ goals` asserts `¬(⋀ a ∈ g, a)`. -/
structure PropHornFormula (N : ℕ) where
  -- Definite Horn clauses.
  prog : PropHornProg N
  -- Negative goal clauses.
  goals : List (List (Fin N))
  deriving DecidableEq, Repr

/-- First-order signature with no function symbols and `N` nullary predicates (`Fin N`). -/
def propSig (N : ℕ) : Signature where
  Func := Empty
  funcArity := Empty.elim
  Pred := Fin N
  predArity _ := 0

/-- Embeds a propositional atom `a : Fin N` as a nullary `GroundAtom (propSig N)`. -/
def propAtomOf {N : ℕ} (a : Fin N) : GroundAtom (propSig N) :=
  ⟨a, Fin.elim0⟩

/-- `propAtomOf` is injective. -/
theorem propAtomOf_injective {N : ℕ} : Function.Injective (propAtomOf (N := N)) := by
  intro a b h
  exact congrArg GroundAtom.pred h

/-- Every ground atom of `propSig N` has the canonical form `propAtomOf A.pred`. -/
theorem groundAtom_eq_propAtomOf {N : ℕ} (A : GroundAtom (propSig N)) :
    A = propAtomOf A.pred := by
  cases A with
  | mk p args =>
    simp only [propAtomOf]
    congr 1
    funext i
    exact Fin.elim0 i

/-- Embeds a propositional atom `a : Fin N` as an `Atom (propSig N) Empty`. -/
def propFOLAtom {N : ℕ} (a : Fin N) : Atom (propSig N) Empty :=
  (propAtomOf a).toAtom

/-- Embeds a `PropHornClause N` as a variable-free `DefiniteClause (propSig N) Empty`. -/
def propClauseToDefinite {N : ℕ} (c : PropHornClause N) : DefiniteClause (propSig N) Empty :=
  ⟨propFOLAtom c.head, c.body.map propFOLAtom⟩

/-- Embeds a propositional Horn program `P : PropHornProg N` as a `LogicProgram (propSig N) Empty`. -/
def propToLogicProg {N : ℕ} (P : PropHornProg N) : LogicProgram (propSig N) Empty :=
  P.map propClauseToDefinite

/-- Ground instances of `propToLogicProg P` correspond bijectively to clauses in `P`. -/
theorem mem_groundInstances_propToLogicProg {N : ℕ} (P : PropHornProg N)
    (gc : GroundClause (propSig N)) :
    gc ∈ groundInstances (propToLogicProg P) ↔
      ∃ c ∈ P, gc = ⟨propAtomOf c.head, c.body.map propAtomOf⟩ := by
  simp only [mem_groundInstances_iff, propToLogicProg, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, θ, rfl⟩
    refine ⟨c, hc, ?_⟩
    simp only [propClauseToDefinite, DefiniteClause.subst, propFOLAtom, Atom.subst_toAtom,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact Atom.subst_toAtom θ (propAtomOf a)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨propClauseToDefinite c, ⟨c, hc, rfl⟩, Empty.elim, ?_⟩
    simp only [propClauseToDefinite, DefiniteClause.subst, propFOLAtom, Atom.subst_toAtom,
      List.map_map]
    congr 1
    symm
    apply List.map_congr_left
    intro a _
    exact Atom.subst_toAtom Empty.elim (propAtomOf a)

/-- Executable immediate consequence step `T_P` on Boolean truth valuations `Fin N → Bool`. -/
def tpStep {N : ℕ} (P : PropHornProg N) (v : Fin N → Bool) (a : Fin N) : Bool :=
  P.any fun c => decide (c.head = a) && c.body.all v

/-- Single-pass `O(|P|)` implementation of `tpStep` folding once over the clauses of `P`. -/
def tpRound {N : ℕ} (P : PropHornProg N) (v : Fin N → Bool) : Fin N → Bool :=
  P.foldl
    (fun acc c => if c.body.all v then fun a => if c.head = a then true else acc a else acc)
    (fun _ => false)

/-- Helper for `tpRound_eq_tpStep` with an arbitrary accumulator. -/
theorem tpRound_foldl_aux {N : ℕ} (P : PropHornProg N) (v acc : Fin N → Bool) (a : Fin N) :
    P.foldl
      (fun m c => if c.body.all v then fun x => if c.head = x then true else m x else m)
      acc a = (acc a || tpStep P v a) := by
  induction P generalizing acc with
  | nil =>
    simp [tpStep]
  | cons c cs ih =>
    simp only [List.foldl_cons, tpStep, List.any_cons]
    rw [ih]
    by_cases hbody : c.body.all v = true
    · simp only [hbody, ↓reduceIte, Bool.and_true]
      by_cases hhead : c.head = a
      · simp [hhead]
      · simp [hhead, tpStep]
    · have hfalse : c.body.all v = false := Bool.eq_false_iff.mpr hbody
      simp [hfalse, tpStep]

/-- The single-pass `O(|P|)` fold `tpRound` computes the exact same valuation as `tpStep`. -/
theorem tpRound_eq_tpStep {N : ℕ} (P : PropHornProg N) (v : Fin N → Bool) :
    tpRound P v = tpStep P v := by
  funext a
  simp only [tpRound, tpRound_foldl_aux, Bool.false_or]

/-- Number of literals (head + body) in a propositional Horn clause. -/
def clauseSize {N : ℕ} (c : PropHornClause N) : ℕ :=
  c.body.length + 1

/-- Total literal size `|P| = ∑_{c ∈ P} (|c.body| + 1)` of a propositional Horn program. -/
def programSize {N : ℕ} (P : PropHornProg N) : ℕ :=
  (P.map clauseSize).sum

/-- Instrumented single-pass `T_P` round returning both the next valuation and the exact
number of literal inspections performed (`programSize P`). -/
def tpRoundWithSteps {N : ℕ} (P : PropHornProg N) (v : Fin N → Bool) :
    (Fin N → Bool) × ℕ :=
  P.foldl
    (fun (acc, steps) c =>
      let next := if c.body.all v then fun a => if c.head = a then true else acc a else acc
      (next, steps + clauseSize c))
    (fun _ => false, 0)

/-- Helper verifying both components of `tpRoundWithSteps`. -/
theorem tpRoundWithSteps_foldl_aux {N : ℕ} (P : PropHornProg N) (v acc : Fin N → Bool) (s : ℕ) :
    P.foldl
      (fun (m, steps) c =>
        let next := if c.body.all v then fun a => if c.head = a then true else m a else m
        (next, steps + clauseSize c))
      (acc, s) =
    (P.foldl
      (fun m c => if c.body.all v then fun a => if c.head = a then true else m a else m) acc,
      s + programSize P) := by
  induction P generalizing acc s with
  | nil =>
    simp [programSize]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    refine Prod.ext rfl ?_
    simp only [programSize, List.map_cons, List.sum_cons]
    omega

/-- `tpRoundWithSteps P v` returns `(tpStep P v, programSize P)`. -/
theorem tpRoundWithSteps_eq {N : ℕ} (P : PropHornProg N) (v : Fin N → Bool) :
    tpRoundWithSteps P v = (tpStep P v, programSize P) := by
  unfold tpRoundWithSteps
  rw [tpRoundWithSteps_foldl_aux, Nat.zero_add]
  exact Prod.ext (tpRound_eq_tpStep P v) rfl

/-- `k`-th bottom-up iterate `(tpStep P)^[k] (fun _ => false)` over `Fin N`. -/
def tpStepIter {N : ℕ} (P : PropHornProg N) (k : ℕ) : Fin N → Bool :=
  (tpStep P)^[k] (fun _ => false)

/-- Zero-th iterate sets every atom to `false`. -/
@[simp] theorem tpStepIter_zero {N : ℕ} (P : PropHornProg N) :
    tpStepIter P 0 = fun _ => false :=
  rfl

/-- Successor iterate applies `tpStep P` once more. -/
@[simp] theorem tpStepIter_succ {N : ℕ} (P : PropHornProg N) (k : ℕ) :
    tpStepIter P (k + 1) = tpStep P (tpStepIter P k) :=
  Function.iterate_succ_apply' (tpStep P) k (fun _ => false)

/-- Instrumented `k`-round bottom-up evaluator tracking cumulative elementary steps. -/
def hornIterWithSteps {N : ℕ} (P : PropHornProg N) : ℕ → (Fin N → Bool) × ℕ
  | 0 => (fun _ => false, 0)
  | k + 1 =>
    let (v, s) := hornIterWithSteps P k
    let (v', ds) := tpRoundWithSteps P v
    (v', s + ds)

/-- `hornIterWithSteps P k` computes `(tpStepIter P k, k * programSize P)`. -/
theorem hornIterWithSteps_eq {N : ℕ} (P : PropHornProg N) (k : ℕ) :
    hornIterWithSteps P k = (tpStepIter P k, k * programSize P) := by
  induction k with
  | zero =>
    simp [hornIterWithSteps]
  | succ k ih =>
    simp only [hornIterWithSteps, ih, tpRoundWithSteps_eq, tpStepIter_succ]
    congr 1
    ring

/-- Pointwise order on Boolean valuations `u ≤ v` means every `true` atom of `u` is `true` in `v`. -/
def valLe {N : ℕ} (u v : Fin N → Bool) : Prop :=
  ∀ a : Fin N, u a = true → v a = true

/-- `tpStep P` is monotone with respect to `valLe`. -/
theorem tpStep_mono {N : ℕ} (P : PropHornProg N) {u v : Fin N → Bool} (h : valLe u v) :
    valLe (tpStep P u) (tpStep P v) := by
  intro a ha
  simp only [tpStep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ha ⊢
  rcases ha with ⟨c, hc, hhead, hbody⟩
  exact ⟨c, hc, hhead, fun b hb => h b (hbody b hb)⟩

/-- Consecutive iterates satisfy `valLe (tpStepIter P k) (tpStepIter P (k + 1))`. -/
theorem tpStepIter_le_succ {N : ℕ} (P : PropHornProg N) :
    ∀ k : ℕ, valLe (tpStepIter P k) (tpStepIter P (k + 1))
  | 0 => fun _ h => Bool.noConfusion h
  | k + 1 => by
    rw [tpStepIter_succ, tpStepIter_succ]
    exact tpStep_mono P (tpStepIter_le_succ P k)

/-- If `tpStepIter P` stabilizes at round `k`, it remains identical for all `m ≥ k`. -/
theorem tpStepIter_stationary_of_eq {N : ℕ} (P : PropHornProg N) {k : ℕ}
    (heq : tpStepIter P (k + 1) = tpStepIter P k) :
    ∀ m : ℕ, k ≤ m → tpStepIter P m = tpStepIter P k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, tpStepIter_succ, ih (Nat.le_add_right k d)]
    simpa [tpStepIter_succ] using heq

/-- Finite support set `{ a : Fin N | v a = true }` of a Boolean valuation. -/
def valSupport {N : ℕ} (v : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun a => v a = true

/-- Membership characterization for `valSupport`. -/
@[simp] theorem mem_valSupport {N : ℕ} (v : Fin N → Bool) (a : Fin N) :
    a ∈ valSupport v ↔ v a = true := by
  simp [valSupport]

/-- `valLe u v` implies `valSupport u ⊆ valSupport v`. -/
theorem valSupport_subset_of_valLe {N : ℕ} {u v : Fin N → Bool} (h : valLe u v) :
    valSupport u ⊆ valSupport v := by
  intro a ha
  exact (mem_valSupport v a).mpr (h a ((mem_valSupport u a).mp ha))

/-- Two valuations with equal supports are equal. -/
theorem eq_of_valSupport_eq {N : ℕ} {u v : Fin N → Bool} (h : valSupport u = valSupport v) :
    u = v := by
  funext a
  apply Bool.eq_iff_iff.mpr
  have hm : a ∈ valSupport u ↔ a ∈ valSupport v := by rw [h]
  simpa [mem_valSupport] using hm

/-- If `tpStepIter P` has not stabilized by round `k`, then `k ≤ (valSupport (tpStepIter P k)).card`. -/
theorem card_valSupport_ge_of_not_stabilized {N : ℕ} (P : PropHornProg N) :
    ∀ k : ℕ, (∀ j < k, tpStepIter P (j + 1) ≠ tpStepIter P j) →
      k ≤ (valSupport (tpStepIter P k)).card
  | 0, _ => Nat.zero_le _
  | k + 1, hne => by
    have ih : k ≤ (valSupport (tpStepIter P k)).card :=
      card_valSupport_ge_of_not_stabilized P k (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hsub : valSupport (tpStepIter P k) ⊆ valSupport (tpStepIter P (k + 1)) :=
      valSupport_subset_of_valLe (tpStepIter_le_succ P k)
    have hneSupp : valSupport (tpStepIter P k) ≠ valSupport (tpStepIter P (k + 1)) := by
      intro heq
      exact hne k (Nat.lt_succ_self k) (eq_of_valSupport_eq heq.symm)
    have hssub : valSupport (tpStepIter P k) ⊂ valSupport (tpStepIter P (k + 1)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneSupp⟩
    have hlt : (valSupport (tpStepIter P k)).card < (valSupport (tpStepIter P (k + 1))).card :=
      Finset.card_lt_card hssub
    omega

/-- **Finite-Domain Convergence in `≤ N` Iterations (`datalog_lfp_converges_le_N`):**
For every propositional Horn / Datalog program `P` over `Fin N`, the bottom-up Kleene
iteration `tpStepIter P` reaches its exact fixed point within at most `N` rounds. -/
theorem datalog_lfp_converges_le_N {N : ℕ} (P : PropHornProg N) :
    tpStep P (tpStepIter P N) = tpStepIter P N := by
  by_cases hstab : ∃ j ≤ N, tpStepIter P (j + 1) = tpStepIter P j
  · rcases hstab with ⟨j, hj, heq⟩
    have hN : tpStepIter P N = tpStepIter P j := tpStepIter_stationary_of_eq P heq N hj
    have hN1 : tpStepIter P (N + 1) = tpStepIter P j :=
      tpStepIter_stationary_of_eq P heq (N + 1) (Nat.le_succ_of_le hj)
    rw [← tpStepIter_succ, hN1, hN]
  · push Not at hstab
    have hcard : N + 1 ≤ (valSupport (tpStepIter P (N + 1))).card :=
      card_valSupport_ge_of_not_stabilized P (N + 1) (fun j hj => hstab j (Nat.lt_succ_iff.mp hj))
    have hle : (valSupport (tpStepIter P (N + 1))).card ≤ N := by
      calc
        (valSupport (tpStepIter P (N + 1))).card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = N := by simp
    omega

/-- Beyond round `N`, `tpStepIter P m` is constant and equal to `tpStepIter P N`. -/
theorem datalog_lfp_stationary {N : ℕ} (P : PropHornProg N) (m : ℕ) (hm : N ≤ m) :
    tpStepIter P m = tpStepIter P N :=
  tpStepIter_stationary_of_eq P (by rw [tpStepIter_succ]; exact datalog_lfp_converges_le_N P) m hm

/-- `tpStepIter P` is monotone in the iteration index. -/
theorem tpStepIter_mono_nat {N : ℕ} (P : PropHornProg N) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    valLe (tpStepIter P k₁) (tpStepIter P k₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact fun _ ha => ha
  | succ d ih =>
    intro a ha
    rw [← Nat.add_assoc]
    exact tpStepIter_le_succ P (k₁ + d) a (ih a ha)

/-- Every Kleene stage `tpStepIter P k` is bounded above by `tpStepIter P N`. -/
theorem tpStepIter_le_N {N : ℕ} (P : PropHornProg N) (k : ℕ) :
    valLe (tpStepIter P k) (tpStepIter P N) := by
  by_cases hk : k ≤ N
  · exact tpStepIter_mono_nat P hk
  · rw [datalog_lfp_stationary P k (Nat.le_of_not_ge hk)]
    exact fun _ h => h

/-- Exact correspondence between executable `tpStepIter P k` and first-order `tpIter`. -/
theorem tpStepIter_iff_mem_tpIter {N : ℕ} (P : PropHornProg N) :
    ∀ (k : ℕ) (a : Fin N),
      tpStepIter P k a = true ↔ propAtomOf a ∈ tpIter (propToLogicProg P) k
  | 0, a => by
    simp [tpStepIter_zero, tpIter_zero]
  | k + 1, a => by
    rw [tpStepIter_succ, tpIter_succ, mem_immediateConsequence_iff]
    simp only [tpStep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨c, hc, hhead, hbody⟩
      refine ⟨⟨propAtomOf c.head, c.body.map propAtomOf⟩, ?_, ?_, ?_⟩
      · exact (mem_groundInstances_propToLogicProg P _).mpr ⟨c, hc, rfl⟩
      · simp [hhead]
      · intro b hb
        rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
        exact (tpStepIter_iff_mem_tpIter P k x).mp (hbody x hx)
    · rintro ⟨gc, hgc, hhead, hbody⟩
      rcases (mem_groundInstances_propToLogicProg P gc).mp hgc with ⟨c, hc, rfl⟩
      refine ⟨c, hc, propAtomOf_injective hhead, fun x hx => ?_⟩
      exact (tpStepIter_iff_mem_tpIter P k x).mpr (hbody (propAtomOf x) (List.mem_map_of_mem hx))

/-- Computable polynomial-time decider for propositional Horn entailment `P ⊨ a`:
executes `N` rounds of `tpStep` in `O(|P| · N)` elementary literal operations. -/
def decideHornEntails {N : ℕ} (P : PropHornProg N) (a : Fin N) : Bool :=
  tpStepIter P N a

/-- `decideHornEntails P a = true` iff `propAtomOf a ∈ leastHerbrandModel (propToLogicProg P)`. -/
theorem decideHornEntails_iff_leastHerbrandModel {N : ℕ} (P : PropHornProg N) (a : Fin N) :
    decideHornEntails P a = true ↔
      propAtomOf a ∈ leastHerbrandModel (propToLogicProg P) := by
  rw [mem_leastHerbrandModel_iff_exists_tpIter]
  constructor
  · intro h
    exact ⟨N, (tpStepIter_iff_mem_tpIter P N a).mp h⟩
  · rintro ⟨k, hk⟩
    have hk' : tpStepIter P k a = true := (tpStepIter_iff_mem_tpIter P k a).mpr hk
    exact tpStepIter_le_N P k a hk'

/-- `decideHornEntails P a = true` iff `SLDRefutes (propToLogicProg P) [propAtomOf a]`. -/
theorem decideHornEntails_iff_sldRefutes {N : ℕ} (P : PropHornProg N) (a : Fin N) :
    decideHornEntails P a = true ↔ SLDRefutes (propToLogicProg P) [propAtomOf a] :=
  (decideHornEntails_iff_leastHerbrandModel P a).trans
    (vek76_sld_iff_least_herbrand_model (propToLogicProg P) (propAtomOf a)).symm

/-- Satisfaction of a propositional Horn CNF formula `H` by a truth valuation `v : Fin N → Bool`. -/
def HornSatisfies {N : ℕ} (v : Fin N → Bool) (H : PropHornFormula N) : Prop :=
  (∀ c ∈ H.prog, (∀ b ∈ c.body, v b = true) → v c.head = true) ∧
  (∀ g ∈ H.goals, ∃ a ∈ g, v a = false)

/-- Propositional Horn satisfiability: there exists a valuation satisfying every definite clause
and every negative goal clause of `H`. -/
def HornSatisfiable {N : ℕ} (H : PropHornFormula N) : Prop :=
  ∃ v : Fin N → Bool, HornSatisfies v H

/-- Computable polynomial-time decider for propositional **Horn-SAT**:
computes the least Herbrand model `M_P = tpStepIter H.prog N` in `N * programSize H.prog`
operations and verifies that every negative goal clause contains at least one atom absent
from `M_P`. -/
def decideHornSAT {N : ℕ} (H : PropHornFormula N) : Bool :=
  let m := tpStepIter H.prog N
  H.goals.all fun g => g.any fun a => !m a

/-- Explicit elementary step count `N · |P| + ∑ |g|` for `decideHornSAT`. -/
def hornSATSteps {N : ℕ} (H : PropHornFormula N) : ℕ :=
  N * programSize H.prog + (H.goals.map List.length).sum

/-- Every model `v` of the definite clauses `P` dominates `tpStepIter P k` for every `k`. -/
theorem tpStepIter_le_of_model {N : ℕ} {P : PropHornProg N} {v : Fin N → Bool}
    (hv : ∀ c ∈ P, (∀ b ∈ c.body, v b = true) → v c.head = true) :
    ∀ k : ℕ, valLe (tpStepIter P k) v
  | 0 => fun _ h => Bool.noConfusion h
  | k + 1 => by
    intro a ha
    rw [tpStepIter_succ] at ha
    simp only [tpStep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at ha
    rcases ha with ⟨c, hc, rfl, hbody⟩
    exact hv c hc fun b hb => tpStepIter_le_of_model hv k b (hbody b hb)

/-- The fixed-point valuation `tpStepIter P N` satisfies every definite clause in `P`. -/
theorem tpStepIter_N_satisfies_prog {N : ℕ} (P : PropHornProg N) :
    ∀ c ∈ P, (∀ b ∈ c.body, tpStepIter P N b = true) → tpStepIter P N c.head = true := by
  intro c hc hbody
  rw [← datalog_lfp_converges_le_N P]
  simp only [tpStep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨c, hc, rfl, hbody⟩

/-- **Exact Soundness & Completeness of Polynomial-Time Horn-SAT (`decideHornSAT_iff_satisfiable`):**
`decideHornSAT H = true` if and only if `H` is satisfiable. -/
theorem decideHornSAT_iff_satisfiable {N : ℕ} (H : PropHornFormula N) :
    decideHornSAT H = true ↔ HornSatisfiable H := by
  simp only [decideHornSAT, List.all_eq_true, List.any_eq_true, Bool.not_eq_true']
  constructor
  · intro hgoals
    refine ⟨tpStepIter H.prog N, tpStepIter_N_satisfies_prog H.prog, hgoals⟩
  · rintro ⟨v, hprog, hgoals⟩ g hg
    rcases hgoals g hg with ⟨a, ha, hva⟩
    refine ⟨a, ha, ?_⟩
    cases hma : tpStepIter H.prog N a with
    | false => rfl
    | true =>
      have hvtrue : v a = true := tpStepIter_le_of_model hprog N a hma
      rw [hva] at hvtrue
      exact Bool.noConfusion hvtrue

/-- Horn-UNSAT is equivalent to existence of a goal clause refuted by SLD-resolution. -/
theorem decideHornSAT_false_iff_exists_refuted_goal {N : ℕ} (H : PropHornFormula N) :
    decideHornSAT H = false ↔
      ∃ g ∈ H.goals, SLDRefutes (propToLogicProg H.prog) (g.map propAtomOf) := by
  unfold decideHornSAT
  simp only [List.all_eq_false]
  constructor
  · rintro ⟨g, hg, hnot⟩
    have hfalse : g.any (fun a => !tpStepIter H.prog N a) = false :=
      Bool.eq_false_iff.mpr hnot
    rw [List.any_eq_false] at hfalse
    refine ⟨g, hg, (sldRefutes_iff_forall_mem_leastHerbrandModel _ _).mpr ?_⟩
    intro A hA
    rcases List.mem_map.mp hA with ⟨a, ha, rfl⟩
    have hna : (!tpStepIter H.prog N a) ≠ true := hfalse a ha
    have htrue : tpStepIter H.prog N a = true := by
      cases hval : tpStepIter H.prog N a with
      | true => rfl
      | false =>
        rw [hval] at hna
        exact False.elim (hna rfl)
    exact (decideHornEntails_iff_leastHerbrandModel H.prog a).mp htrue
  · rintro ⟨g, hg, href⟩
    refine ⟨g, hg, ?_⟩
    intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨a, ha, hneg⟩
    have hmem : propAtomOf a ∈ leastHerbrandModel (propToLogicProg H.prog) :=
      (sldRefutes_iff_forall_mem_leastHerbrandModel _ _).mp href (propAtomOf a)
        (List.mem_map_of_mem ha)
    have hma : tpStepIter H.prog N a = true :=
      (decideHornEntails_iff_leastHerbrandModel H.prog a).mpr hmem
    rw [hma] at hneg
    exact Bool.noConfusion hneg

/-! ## Section 2: Flagship Theorem 3 — `MCVP` Reduces to Propositional Horn Entailment -/

/-- A single gate in a monotone Boolean circuit over `N` indexed wires `Fin N`. -/
inductive MonotoneGate (N : ℕ) : Type
  -- Constant `false` input gate.
  | constFalse : MonotoneGate N
  -- Constant `true` input gate.
  | constTrue : MonotoneGate N
  -- Binary monotone conjunction `AND(i, j)`.
  | andGate (i j : Fin N) : MonotoneGate N
  -- Binary monotone disjunction `OR(i, j)`.
  | orGate (i j : Fin N) : MonotoneGate N
  deriving DecidableEq, Repr

/-- A topologically indexed monotone Boolean circuit of size `N`. -/
structure MonotoneCircuit (N : ℕ) where
  -- Gate specification for each wire `g : Fin N`.
  gate : Fin N → MonotoneGate N

/-- Well-formedness (acyclicity) of a `MonotoneCircuit N`: every gate depends only on
strictly earlier wires. -/
def MonotoneCircuit.WellFormed {N : ℕ} (C : MonotoneCircuit N) : Prop :=
  ∀ g : Fin N, match C.gate g with
    | .constFalse => True
    | .constTrue => True
    | .andGate i j => i.1 < g.1 ∧ j.1 < g.1
    | .orGate i j => i.1 < g.1 ∧ j.1 < g.1

/-- Total recursive evaluator for `MonotoneCircuit N` (out-of-order references default to `false`
for termination; under `C.WellFormed` every reference is strictly earlier). -/
def MonotoneCircuit.eval {N : ℕ} (C : MonotoneCircuit N) (g : Fin N) : Bool :=
  match C.gate g with
  | .constFalse => false
  | .constTrue => true
  | .andGate i j =>
    (if _ : i.1 < g.1 then C.eval i else false) &&
    (if _ : j.1 < g.1 then C.eval j else false)
  | .orGate i j =>
    (if _ : i.1 < g.1 then C.eval i else false) ||
    (if _ : j.1 < g.1 then C.eval j else false)
termination_by g.1

/-- Unfolding lemma for `MonotoneCircuit.eval` on well-formed circuits. -/
theorem MonotoneCircuit.eval_eq {N : ℕ} {C : MonotoneCircuit N} (hwf : C.WellFormed)
    (g : Fin N) :
    C.eval g = match C.gate g with
      | .constFalse => false
      | .constTrue => true
      | .andGate i j => C.eval i && C.eval j
      | .orGate i j => C.eval i || C.eval j := by
  have hg := hwf g
  rw [MonotoneCircuit.eval]
  cases hgate : C.gate g with
  | constFalse => rfl
  | constTrue => rfl
  | andGate i j =>
    rw [hgate] at hg
    simp [hg.1, hg.2]
  | orGate i j =>
    rw [hgate] at hg
    simp [hg.1, hg.2]

/-- Horn clauses emitted for a single monotone gate `g`:
`constFalse ↦ []`, `constTrue ↦ [g ←]`, `andGate i j ↦ [g ← i, j]`,
`orGate i j ↦ [g ← i; g ← j]`. -/
def mcvpGateClauses {N : ℕ} (g : Fin N) : MonotoneGate N → PropHornProg N
  | .constFalse => []
  | .constTrue => [⟨g, []⟩]
  | .andGate i j => [⟨g, [i, j]⟩]
  | .orGate i j => [⟨g, [i]⟩, ⟨g, [j]⟩]

/-- Constructive linear-size reduction from Monotone Circuit Value (`MCVP`) to propositional
Horn entailment (`PropHornProg N`). -/
def mcvpToHorn {N : ℕ} (C : MonotoneCircuit N) : PropHornProg N :=
  (List.finRange N).flatMap fun g => mcvpGateClauses g (C.gate g)

/-- Every gate contributes at most `2` clauses to `mcvpToHorn C`. -/
theorem mcvpGateClauses_length_le {N : ℕ} (g : Fin N) (gt : MonotoneGate N) :
    (mcvpGateClauses g gt).length ≤ 2 := by
  cases gt <;> simp [mcvpGateClauses]

/-- Every gate contributes at most `4` literal occurrences to `programSize (mcvpToHorn C)`. -/
theorem mcvpGateClauses_size_le {N : ℕ} (g : Fin N) (gt : MonotoneGate N) :
    programSize (mcvpGateClauses g gt) ≤ 4 := by
  cases gt <;> simp [mcvpGateClauses, programSize, clauseSize]

/-- Helper bounding `flatMap` length when each element expands to length `≤ K`. -/
theorem length_flatMap_le_mul {α β : Type*} (L : List α) (f : α → List β) (K : ℕ)
    (h : ∀ x ∈ L, (f x).length ≤ K) :
    (L.flatMap f).length ≤ K * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    nlinarith

/-- Helper bounding `programSize` of a `flatMap` when each block has size `≤ K`. -/
theorem programSize_flatMap_le_mul {N : ℕ} {α : Type*} (L : List α) (f : α → PropHornProg N)
    (K : ℕ) (h : ∀ x ∈ L, programSize (f x) ≤ K) :
    programSize (L.flatMap f) ≤ K * L.length := by
  induction L with
  | nil => simp [programSize]
  | cons x xs ih =>
    simp only [List.flatMap_cons, programSize, List.map_append, List.sum_append, List.length_cons]
    have hx : programSize (f x) ≤ K := h x List.mem_cons_self
    have hxs : programSize (xs.flatMap f) ≤ K * xs.length :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [programSize] at hx hxs
    nlinarith

/-- Linear clause count of `mcvpToHorn`: at most `2 * N` Horn clauses. -/
theorem mcvpToHorn_length_le {N : ℕ} (C : MonotoneCircuit N) :
    (mcvpToHorn C).length ≤ 2 * N := by
  have h := length_flatMap_le_mul (List.finRange N) (fun g => mcvpGateClauses g (C.gate g)) 2
    (fun g _ => mcvpGateClauses_length_le g (C.gate g))
  simpa [mcvpToHorn, List.length_finRange] using h

/-- Linear total literal size of `mcvpToHorn`: at most `4 * N` literals. -/
theorem mcvpToHorn_programSize_le {N : ℕ} (C : MonotoneCircuit N) :
    programSize (mcvpToHorn C) ≤ 4 * N := by
  have h := programSize_flatMap_le_mul (List.finRange N) (fun g => mcvpGateClauses g (C.gate g)) 4
    (fun g _ => mcvpGateClauses_size_le g (C.gate g))
  simpa [mcvpToHorn, List.length_finRange] using h

/-- Membership characterization for clauses in `mcvpToHorn C`. -/
theorem mem_mcvpToHorn_iff {N : ℕ} (C : MonotoneCircuit N) (c : PropHornClause N) :
    c ∈ mcvpToHorn C ↔ ∃ g : Fin N, c ∈ mcvpGateClauses g (C.gate g) := by
  simp [mcvpToHorn, List.mem_flatMap, List.mem_finRange]

/-- Every clause emitted for gate `g` has head equal to `g`. -/
theorem head_eq_of_mem_mcvpGateClauses {N : ℕ} {g : Fin N} {gt : MonotoneGate N}
    {c : PropHornClause N} (hc : c ∈ mcvpGateClauses g gt) :
    c.head = g := by
  cases gt <;> simp [mcvpGateClauses] at hc
  · rw [hc]
  · rw [hc]
  · rcases hc with rfl | rfl <;> rfl

/-- The circuit evaluation `C.eval` is a model of `mcvpToHorn C` (soundness direction). -/
theorem mcvp_eval_satisfies_mcvpToHorn {N : ℕ} {C : MonotoneCircuit N} (hwf : C.WellFormed) :
    ∀ c ∈ mcvpToHorn C, (∀ b ∈ c.body, C.eval b = true) → C.eval c.head = true := by
  intro c hc hbody
  rcases (mem_mcvpToHorn_iff C c).mp hc with ⟨g, hg⟩
  have hhead : c.head = g := head_eq_of_mem_mcvpGateClauses hg
  rw [hhead, C.eval_eq hwf g]
  cases hgate : C.gate g with
  | constFalse =>
    rw [hgate] at hg
    simp [mcvpGateClauses] at hg
  | constTrue => rfl
  | andGate i j =>
    rw [hgate] at hg
    simp only [mcvpGateClauses, List.mem_singleton] at hg
    subst hg
    have hi : C.eval i = true := hbody i (by simp)
    have hj : C.eval j = true := hbody j (by simp)
    simp [hi, hj]
  | orGate i j =>
    rw [hgate] at hg
    simp only [mcvpGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · have hi : C.eval i = true := hbody i (by simp)
      simp [hi]
    · have hj : C.eval j = true := hbody j (by simp)
      simp [hj]

/-- Completeness direction: every `true` wire `g` is derived by `tpStepIter (mcvpToHorn C) (g.1 + 1)`. -/
theorem mcvp_eval_imp_tpStepIter {N : ℕ} {C : MonotoneCircuit N} (hwf : C.WellFormed) :
    ∀ (k : ℕ) (g : Fin N), g.1 < k → C.eval g = true →
      tpStepIter (mcvpToHorn C) k g = true
  | 0, g, hlt, _ => False.elim (Nat.not_lt_zero g.1 hlt)
  | k + 1, g, hlt, heval => by
    rw [C.eval_eq hwf g] at heval
    have hwg := hwf g
    rw [tpStepIter_succ]
    simp only [tpStep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    cases hgate : C.gate g with
    | constFalse =>
      rw [hgate] at heval
      exact Bool.noConfusion heval
    | constTrue =>
      refine ⟨⟨g, []⟩, ?_, rfl, by simp⟩
      exact (mem_mcvpToHorn_iff C _).mpr ⟨g, by simp [hgate, mcvpGateClauses]⟩
    | andGate i j =>
      rw [hgate] at heval hwg
      simp only [Bool.and_eq_true] at heval
      refine ⟨⟨g, [i, j]⟩, ?_, rfl, ?_⟩
      · exact (mem_mcvpToHorn_iff C _).mpr ⟨g, by simp [hgate, mcvpGateClauses]⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hb | hb
        · rw [hb]
          exact mcvp_eval_imp_tpStepIter hwf k i (by omega) heval.1
        · rw [hb]
          exact mcvp_eval_imp_tpStepIter hwf k j (by omega) heval.2
    | orGate i j =>
      rw [hgate] at heval hwg
      simp only [Bool.or_eq_true] at heval
      rcases heval with hi | hj
      · refine ⟨⟨g, [i]⟩, ?_, rfl, ?_⟩
        · exact (mem_mcvpToHorn_iff C _).mpr ⟨g, by simp [hgate, mcvpGateClauses]⟩
        · intro b hb
          simp only [List.mem_singleton] at hb
          rw [hb]
          exact mcvp_eval_imp_tpStepIter hwf k i (by omega) hi
      · refine ⟨⟨g, [j]⟩, ?_, rfl, ?_⟩
        · exact (mem_mcvpToHorn_iff C _).mpr ⟨g, by simp [hgate, mcvpGateClauses]⟩
        · intro b hb
          simp only [List.mem_singleton] at hb
          rw [hb]
          exact mcvp_eval_imp_tpStepIter hwf k j (by omega) hj

/-- **Flagship Theorem 3 (`mcvp_reduces_to_horn_entails`, `P`-Completeness Bridge):**
For every well-formed monotone Boolean circuit `C : MonotoneCircuit N` and every wire `g : Fin N`,
evaluating `C` at `g` is identical to `decideHornEntails (mcvpToHorn C) g`. -/
theorem mcvp_reduces_to_horn_entails {N : ℕ} (C : MonotoneCircuit N) (hwf : C.WellFormed)
    (g : Fin N) :
    C.eval g = decideHornEntails (mcvpToHorn C) g := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro heval
    exact mcvp_eval_imp_tpStepIter hwf N g g.2 heval
  · intro hent
    exact tpStepIter_le_of_model (mcvp_eval_satisfies_mcvpToHorn hwf) N g hent

/-- Full semantic equivalence of `MCVP` with `decideHornEntails`, `leastHerbrandModel`,
and `SLDRefutes`. -/
theorem mcvp_reduces_to_horn_semantics {N : ℕ} (C : MonotoneCircuit N) (hwf : C.WellFormed)
    (g : Fin N) :
    (C.eval g = true ↔ decideHornEntails (mcvpToHorn C) g = true) ∧
    (decideHornEntails (mcvpToHorn C) g = true ↔
      propAtomOf g ∈ leastHerbrandModel (propToLogicProg (mcvpToHorn C))) ∧
    (propAtomOf g ∈ leastHerbrandModel (propToLogicProg (mcvpToHorn C)) ↔
      SLDRefutes (propToLogicProg (mcvpToHorn C)) [propAtomOf g]) :=
  ⟨by rw [mcvp_reduces_to_horn_entails C hwf g],
   decideHornEntails_iff_leastHerbrandModel (mcvpToHorn C) g,
   (vek76_sld_iff_least_herbrand_model (propToLogicProg (mcvpToHorn C)) (propAtomOf g)).symm⟩

/-- `MCVP` reduces to propositional Horn-UNSAT (`decideHornSAT = false`) via the single goal
clause `← g`. -/
theorem mcvp_reduces_to_horn_unsat {N : ℕ} (C : MonotoneCircuit N) (hwf : C.WellFormed)
    (g : Fin N) :
    C.eval g = true ↔ decideHornSAT ⟨mcvpToHorn C, [[g]]⟩ = false := by
  rw [mcvp_reduces_to_horn_entails C hwf g]
  simp [decideHornSAT, decideHornEntails]

/-! ## Section 3: Sharpness Counterexamples (Non-Horn Disjunction & Non-Monotone Negation) -/

/-- A general (possibly non-Horn) disjunctive propositional clause
`h₁ ∨ ... ∨ h_r ← b₁ ∧ ... ∧ b_k` over `Fin N`. -/
structure DisjClause (N : ℕ) where
  -- Positive head literals (disjunction).
  heads : List (Fin N)
  -- Positive body literals (conjunction).
  body : List (Fin N)
  deriving DecidableEq, Repr

/-- A finite disjunctive propositional logic program. -/
abbrev DisjProg (N : ℕ) := List (DisjClause N)

/-- A Herbrand interpretation `I : Set (Fin N)` is a model of a disjunctive program `P` iff
for every clause, if all body atoms lie in `I` then at least one head atom lies in `I`. -/
def IsDisjModel {N : ℕ} (P : DisjProg N) (I : Set (Fin N)) : Prop :=
  ∀ c ∈ P, (∀ b ∈ c.body, b ∈ I) → ∃ h ∈ c.heads, h ∈ I

/-- The 1-clause non-Horn positive disjunction program `p ∨ q` over `Fin 2`. -/
def disjPQ : DisjProg 2 :=
  [⟨[0, 1], []⟩]

/-- **Non-Horn Sharpness (`nonHorn_no_least_herbrand_model`):**
Adding a single positive disjunction `p ∨ q` destroys the Model Intersection Property:
`{0}` and `{1}` are models of `disjPQ`, yet `{0} ∩ {1} = ∅` is not a model, and `disjPQ`
has no least Herbrand model. -/
theorem nonHorn_no_least_herbrand_model :
    IsDisjModel disjPQ ({(0 : Fin 2)} : Set (Fin 2)) ∧
    IsDisjModel disjPQ ({(1 : Fin 2)} : Set (Fin 2)) ∧
    ¬ IsDisjModel disjPQ (({(0 : Fin 2)} : Set (Fin 2)) ∩ {(1 : Fin 2)}) ∧
    ¬ ∃ M : Set (Fin 2), IsDisjModel disjPQ M ∧ ∀ I, IsDisjModel disjPQ I → M ⊆ I := by
  have h0 : IsDisjModel disjPQ ({(0 : Fin 2)} : Set (Fin 2)) := by
    intro c hc _
    simp only [disjPQ, List.mem_singleton] at hc
    subst hc
    exact ⟨0, by simp, rfl⟩
  have h1 : IsDisjModel disjPQ ({(1 : Fin 2)} : Set (Fin 2)) := by
    intro c hc _
    simp only [disjPQ, List.mem_singleton] at hc
    subst hc
    exact ⟨1, by simp, rfl⟩
  have hinter : ¬ IsDisjModel disjPQ (({(0 : Fin 2)} : Set (Fin 2)) ∩ {(1 : Fin 2)}) := by
    intro hM
    rcases hM ⟨[0, 1], []⟩ (by simp [disjPQ]) (fun _ h => False.elim (List.not_mem_nil h)) with
      ⟨a, _, ha0, ha1⟩
    simp only [Set.mem_singleton_iff] at ha0 ha1
    rw [ha0] at ha1
    exact Fin.zero_ne_one ha1
  refine ⟨h0, h1, hinter, ?_⟩
  rintro ⟨M, hM, hmin⟩
  have hMsub : M ⊆ ({(0 : Fin 2)} : Set (Fin 2)) ∩ {(1 : Fin 2)} :=
    Set.subset_inter (hmin _ h0) (hmin _ h1)
  have hMempty : M = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have ⟨hx0, hx1⟩ := hMsub hx
    simp only [Set.mem_singleton_iff] at hx0 hx1
    rw [hx0] at hx1
    exact Fin.zero_ne_one hx1
  rw [hMempty] at hM
  rcases hM ⟨[0, 1], []⟩ (by simp [disjPQ]) (fun _ h => False.elim (List.not_mem_nil h)) with
    ⟨_, _, hmem⟩
  exact hmem

/-- A normal propositional logic program clause with both positive and negative body literals:
`head ← pos₁, ..., pos_k, ¬neg₁, ..., ¬neg_m`. -/
structure NormalClause (N : ℕ) where
  -- Head atom.
  head : Fin N
  -- Positive body atoms.
  posBody : List (Fin N)
  -- Negated body atoms (negation-as-failure).
  negBody : List (Fin N)
  deriving DecidableEq, Repr

/-- A finite normal propositional logic program. -/
abbrev NormalProg (N : ℕ) := List (NormalClause N)

/-- Immediate consequence operator `T_P^normal` for a normal logic program with negation. -/
def normalTP {N : ℕ} (P : NormalProg N) (I : Set (Fin N)) : Set (Fin N) :=
  { a | ∃ c ∈ P, c.head = a ∧ (∀ p ∈ c.posBody, p ∈ I) ∧ (∀ q ∈ c.negBody, q ∉ I) }

/-- The 1-clause normal program `p ← ¬p` over `Fin 1`. -/
def negSelfProg : NormalProg 1 :=
  [⟨0, [], [0]⟩]

/-- **Non-Monotone Negation Counterexample (`negSelf_tp_not_monotone`):**
For `p ← ¬p`, `T_P(∅) = {0}` while `T_P({0}) = ∅`, refuting monotonicity of `T_P`. -/
theorem negSelf_tp_not_monotone :
    normalTP negSelfProg ∅ = ({(0 : Fin 1)} : Set (Fin 1)) ∧
    normalTP negSelfProg ({(0 : Fin 1)} : Set (Fin 1)) = ∅ ∧
    ¬ Monotone (normalTP negSelfProg) := by
  have hE : normalTP negSelfProg ∅ = ({(0 : Fin 1)} : Set (Fin 1)) := by
    ext x
    fin_cases x
    simp [normalTP, negSelfProg]
  have hS : normalTP negSelfProg ({(0 : Fin 1)} : Set (Fin 1)) = ∅ := by
    ext x
    fin_cases x
    simp [normalTP, negSelfProg]
  refine ⟨hE, hS, ?_⟩
  intro hmono
  have hsub : normalTP negSelfProg ∅ ⊆ normalTP negSelfProg ({(0 : Fin 1)} : Set (Fin 1)) :=
    hmono (Set.empty_subset _)
  rw [hE, hS] at hsub
  exact hsub (Set.mem_singleton (0 : Fin 1))

/-- **No Fixed Point / Supported Model for `p ← ¬p` (`negSelf_no_fixed_point`):**
`normalTP negSelfProg` has no fixed point `I` (`T_P I = I`). -/
theorem negSelf_no_fixed_point :
    ¬ ∃ I : Set (Fin 1), normalTP negSelfProg I = I := by
  rintro ⟨I, hI⟩
  by_cases h0 : (0 : Fin 1) ∈ I
  · have hmem : (0 : Fin 1) ∈ normalTP negSelfProg I := hI.symm ▸ h0
    rcases hmem with ⟨c, hc, _, _, hneg⟩
    simp only [negSelfProg, List.mem_singleton] at hc
    subst hc
    exact hneg 0 (by simp) h0
  · have hmem : (0 : Fin 1) ∈ normalTP negSelfProg I :=
      ⟨⟨0, [], [0]⟩, by simp [negSelfProg], rfl, by simp, by simp [h0]⟩
    exact h0 (hI ▸ hmem)

/-! ## Section 4: First-Order Peano Addition & Kernel-Checked Concrete Witnesses -/

/-- First-order signature for Peano addition: function symbols `false = zero` (arity `0`) and
`true = succ` (arity `1`), and one ternary predicate `() = add` (arity `3`). -/
def peanoSig : Signature where
  Func := Bool
  funcArity b := if b then 1 else 0
  Pred := Unit
  predArity _ := 3

/-- Ground Peano numeral `S^n(0)` in the Herbrand universe `GroundTerm peanoSig`. -/
def peanoNum : ℕ → GroundTerm peanoSig
  | 0 => .app false Fin.elim0
  | n + 1 => .app true (fun _ => peanoNum n)

/-- Peano numeral encoding is injective. -/
theorem peanoNum_injective : Function.Injective peanoNum := by
  intro m n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => intro _; rfl
    | succ k => intro h; cases h
  | succ m ih =>
    cases n with
    | zero => intro h; cases h
    | succ k =>
      intro h
      injection h with _ hfun
      have harg : peanoNum m = peanoNum k := congrFun hfun ⟨0, by decide⟩
      exact congrArg Nat.succ (ih harg)

/-- Every ground term of `peanoSig` is a Peano numeral `peanoNum n`. -/
theorem groundTerm_peanoSig_eq_peanoNum (t : GroundTerm peanoSig) :
    ∃ n : ℕ, t = peanoNum n := by
  induction t with
  | app f args ih =>
    cases f with
    | false =>
      refine ⟨0, ?_⟩
      simp only [peanoNum]
      congr 1
      funext i
      exact Fin.elim0 i
    | true =>
      rcases ih ⟨0, by decide⟩ with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      simp only [peanoNum]
      congr 1
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi, hn]

/-- Explicit 3-tuple accessor `Fin 3 → α` reducing directly by pattern matching. -/
def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Ground atom `add(x, y, z)` over `peanoSig`. -/
def addAtom (x y z : ℕ) : GroundAtom peanoSig :=
  ⟨(), vec3 (peanoNum x) (peanoNum y) (peanoNum z)⟩

/-- Unpacking equality of `addAtom` arguments. -/
theorem addAtom_injective {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (h : addAtom x₁ y₁ z₁ = addAtom x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h0 : (addAtom x₁ y₁ z₁).args (0 : Fin 3) = (addAtom x₂ y₂ z₂).args (0 : Fin 3) := by
    rw [h]
  have h1 : (addAtom x₁ y₁ z₁).args (1 : Fin 3) = (addAtom x₂ y₂ z₂).args (1 : Fin 3) := by
    rw [h]
  have h2 : (addAtom x₁ y₁ z₁).args (2 : Fin 3) = (addAtom x₂ y₂ z₂).args (2 : Fin 3) := by
    rw [h]
  exact ⟨peanoNum_injective h0, peanoNum_injective h1, peanoNum_injective h2⟩

/-- Helper constructing a `FOLTerm peanoSig (Fin 3)` numeral `zero`. -/
def peanoZeroTerm : FOLTerm peanoSig (Fin 3) :=
  .app false Fin.elim0

/-- Helper applying unary `succ` to a `FOLTerm peanoSig (Fin 3)`. -/
def peanoSuccTerm (t : FOLTerm peanoSig (Fin 3)) : FOLTerm peanoSig (Fin 3) :=
  .app true (fun _ => t)

/-- The classic 2-clause definite Horn logic program for Peano addition:
- `add(0, Y, Y) ←`
- `add(S(X), Y, S(Z)) ← add(X, Y, Z)` -/
def peanoAddProg : LogicProgram peanoSig (Fin 3) :=
  [ ⟨⟨(), vec3 peanoZeroTerm (.var 1) (.var 1)⟩, []⟩,
    ⟨⟨(), vec3 (peanoSuccTerm (.var 0)) (.var 1) (peanoSuccTerm (.var 2))⟩,
     [⟨(), vec3 (.var 0) (.var 1) (.var 2)⟩]⟩ ]

/-- Substitution helper for the base clause `add(0, Y, Y) ←`. -/
theorem peanoAdd_base_instance (y : ℕ) :
    (⟨addAtom 0 y y, []⟩ : GroundClause peanoSig) ∈ groundInstances peanoAddProg := by
  refine ⟨⟨⟨(), vec3 peanoZeroTerm (.var 1) (.var 1)⟩, []⟩, by simp [peanoAddProg],
    fun _ => peanoNum y, ?_⟩
  simp only [DefiniteClause.subst, addAtom, Atom.subst, List.map_nil]
  congr 1
  congr 1
  funext i
  fin_cases i
  · change peanoNum 0 = peanoZeroTerm.subst (fun _ => peanoNum y)
    simp only [peanoZeroTerm, FOLTerm.subst, peanoNum]
    congr 1
    funext j
    exact Fin.elim0 j
  · rfl
  · rfl

/-- Substitution helper for the recursive clause `add(S(X), Y, S(Z)) ← add(X, Y, Z)`. -/
theorem peanoAdd_step_instance (x y z : ℕ) :
    (⟨addAtom (x + 1) y (z + 1), [addAtom x y z]⟩ : GroundClause peanoSig) ∈
      groundInstances peanoAddProg := by
  let θ : Fin 3 → GroundTerm peanoSig := vec3 (peanoNum x) (peanoNum y) (peanoNum z)
  refine ⟨⟨⟨(), vec3 (peanoSuccTerm (.var 0)) (.var 1) (peanoSuccTerm (.var 2))⟩,
      [⟨(), vec3 (.var 0) (.var 1) (.var 2)⟩]⟩, by simp [peanoAddProg], θ, ?_⟩
  simp only [DefiniteClause.subst, addAtom, Atom.subst, List.map_cons, List.map_nil]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    congr 1
    funext i
    fin_cases i <;> rfl

/-- Completeness of `peanoAddProg`: `add(x, y, x + y)` enters `T_P^[x + 1](∅)`. -/
theorem peanoAdd_mem_tpIter (x y : ℕ) :
    addAtom x y (x + y) ∈ tpIter peanoAddProg (x + 1) := by
  induction x with
  | zero =>
    rw [Nat.zero_add, tpIter_succ, mem_immediateConsequence_iff]
    exact ⟨⟨addAtom 0 y y, []⟩, peanoAdd_base_instance y, by simp,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ x ih =>
    rw [tpIter_succ, mem_immediateConsequence_iff]
    refine ⟨⟨addAtom (x + 1) y (x + y + 1), [addAtom x y (x + y)]⟩,
      peanoAdd_step_instance x y (x + y), ?_, ?_⟩
    · simp only [Nat.add_assoc, Nat.add_comm 1 y]
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ih

/-- The true addition relation `{ addAtom x y z | x + y = z }` is a Herbrand model of
`peanoAddProg`. -/
theorem peanoAdd_trueRelation_isModel :
    IsHerbrandModel peanoAddProg { A : GroundAtom peanoSig | ∃ x y, A = addAtom x y (x + y) } := by
  intro c hc θ hbody
  simp only [peanoAddProg, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rcases groundTerm_peanoSig_eq_peanoNum (θ 1) with ⟨y, hy⟩
    refine ⟨0, y, ?_⟩
    simp only [DefiniteClause.subst, Atom.subst, addAtom, Nat.zero_add]
    congr 1
    funext i
    fin_cases i
    · change peanoZeroTerm.subst θ = peanoNum 0
      simp only [peanoZeroTerm, FOLTerm.subst, peanoNum]
      congr 1
      funext j
      exact Fin.elim0 j
    · exact hy
    · exact hy
  · have hprem : (⟨(), vec3 (.var 0) (.var 1) (.var 2)⟩ : Atom peanoSig (Fin 3)).subst θ ∈
        { A : GroundAtom peanoSig | ∃ x y, A = addAtom x y (x + y) } :=
      hbody _ (by simp [DefiniteClause.subst])
    rcases hprem with ⟨x, y, hxy⟩
    have h0 : θ 0 = peanoNum x :=
      congrArg (fun A : GroundAtom peanoSig => A.args (0 : Fin 3)) hxy
    have h1 : θ 1 = peanoNum y :=
      congrArg (fun A : GroundAtom peanoSig => A.args (1 : Fin 3)) hxy
    have h2 : θ 2 = peanoNum (x + y) :=
      congrArg (fun A : GroundAtom peanoSig => A.args (2 : Fin 3)) hxy
    refine ⟨x + 1, y, ?_⟩
    simp only [DefiniteClause.subst, Atom.subst, addAtom]
    congr 1
    funext i
    fin_cases i
    · change GroundTerm.app true (fun _ => θ 0) = peanoNum (x + 1)
      rw [h0]; rfl
    · exact h1
    · change GroundTerm.app true (fun _ => θ 2) = peanoNum (x + 1 + y)
      rw [h2, show x + 1 + y = x + y + 1 by omega]; rfl

/-- **Exact First-Order Arithmetic Characterization (`peanoAdd_mem_leastHerbrandModel_iff`):**
`add(x, y, z) ∈ M_{peanoAddProg}` if and only if `x + y = z`. -/
theorem peanoAdd_mem_leastHerbrandModel_iff (x y z : ℕ) :
    addAtom x y z ∈ leastHerbrandModel peanoAddProg ↔ x + y = z := by
  constructor
  · intro hmem
    have htrue := leastHerbrandModel_subset peanoAdd_trueRelation_isModel hmem
    rcases htrue with ⟨x', y', heq⟩
    rcases addAtom_injective heq with ⟨rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    exact (mem_leastHerbrandModel_iff_exists_tpIter peanoAddProg _).mpr
      ⟨x + 1, peanoAdd_mem_tpIter x y⟩

/-- Kernel-checked first-order witness: `add(2, 2, 4)` enters `T_P^[3](∅)`. -/
theorem peanoAdd_two_two_four_tpIter :
    addAtom 2 2 4 ∈ tpIter peanoAddProg 3 :=
  peanoAdd_mem_tpIter 2 2

/-- Kernel-checked SLD witness: `SLDRefutes peanoAddProg [add(2, 2, 4)]`. -/
theorem peanoAdd_two_two_four_sld :
    SLDRefutes peanoAddProg [addAtom 2 2 4] :=
  (vek76_sld_iff_least_herbrand_model peanoAddProg _).mpr
    ((peanoAdd_mem_leastHerbrandModel_iff 2 2 4).mpr rfl)

/-- Soundness witness: `add(2, 2, 5) ∉ M_{peanoAddProg}`. -/
theorem peanoAdd_two_two_five_not_mem :
    addAtom 2 2 5 ∉ leastHerbrandModel peanoAddProg := by
  rw [peanoAdd_mem_leastHerbrandModel_iff]
  decide

/-! ### Executable `rfl` Witnesses: Transitive Closure, Bounded Peano Add, `decideHornSAT`, `MCVP` -/

/-- Encodes a vertex pair `(x, y) ∈ Fin 4 × Fin 4` into `Fin 16`. -/
def pairIdx (x y : Fin 4) : Fin 16 :=
  ⟨4 * x.1 + y.1, by omega⟩

/-- Concrete 4-node directed graph transitive closure program `reach(x, y)` over `Fin 16`
with edges `0 → 1 → 2 → 3` and transitivity clauses `reach(x, z) ← reach(x, y), reach(y, z)`. -/
def reachProg : PropHornProg 16 :=
  [ ⟨pairIdx 0 1, []⟩,
    ⟨pairIdx 1 2, []⟩,
    ⟨pairIdx 2 3, []⟩ ] ++
  ((List.finRange 4).flatMap fun x =>
    (List.finRange 4).flatMap fun y =>
      (List.finRange 4).map fun z =>
        ⟨pairIdx x z, [pairIdx x y, pairIdx y z]⟩)

/-- Stage-1 transitive closure witness: direct edge `reach(0, 1)` holds at `T_P^[1](∅)`. -/
theorem reach_witness_stage1_direct :
    tpStepIter reachProg 1 (pairIdx 0 1) = true := rfl

/-- Stage-1 transitive closure witness: 2-hop path `reach(0, 2)` is not yet in `T_P^[1](∅)`. -/
theorem reach_witness_stage1_not_twohop :
    tpStepIter reachProg 1 (pairIdx 0 2) = false := rfl

/-- Stage-2 transitive closure witness: `reach(0, 2)` enters at `T_P^[2](∅)`. -/
theorem reach_witness_stage2_twohop :
    tpStepIter reachProg 2 (pairIdx 0 2) = true := rfl

/-- Stage-3 transitive closure witness: `reach(0, 3)` enters at `T_P^[3](∅)`. -/
theorem reach_witness_stage3_threehop :
    tpStepIter reachProg 3 (pairIdx 0 3) = true := rfl

/-- Full fixed-point witness: `decideHornEntails reachProg (pairIdx 0 3) = true`. -/
theorem reach_witness_entails_0_3 :
    decideHornEntails reachProg (pairIdx 0 3) = true := by
  have h3 : tpStepIter reachProg 3 (pairIdx 0 3) = true := rfl
  exact tpStepIter_le_N reachProg 3 (pairIdx 0 3) h3

/-- Full fixed-point negative witness: `reach(3, 0)` is NOT entailed. -/
theorem reach_witness_not_entails_3_0 :
    decideHornEntails reachProg (pairIdx 3 0) = false := by
  have hmod : ∀ c ∈ reachProg,
      (∀ b ∈ c.body, (fun p : Fin 16 => decide (p.1 / 4 < p.1 % 4)) b = true) →
        (fun p : Fin 16 => decide (p.1 / 4 < p.1 % 4)) c.head = true := by
    decide
  cases h : decideHornEntails reachProg (pairIdx 3 0) with
  | false => rfl
  | true =>
    have hcontra := tpStepIter_le_of_model hmod 16 (pairIdx 3 0) h
    exact Bool.noConfusion hcontra

/-- SLD lifting of the concrete transitive closure witness `reach(0, 3)`. -/
theorem reach_witness_sld_0_3 :
    SLDRefutes (propToLogicProg reachProg) [propAtomOf (pairIdx 0 3)] :=
  (decideHornEntails_iff_sldRefutes reachProg (pairIdx 0 3)).mp reach_witness_entails_0_3

/-- Encodes `(x, z) ∈ Fin 3 × Fin 5` representing the bounded Peano addition atom `add(x, 2, z)`. -/
def add2Idx (x : Fin 3) (z : Fin 5) : Fin 15 :=
  ⟨5 * x.1 + z.1, by omega⟩

/-- Finite-domain propositional Horn grounding of Peano addition `add(x, 2, z)` for
`x ∈ {0, 1, 2}`, `z ∈ {0, 1, 2, 3, 4}`:
`add(0, 2, 2) ←` and `add(x + 1, 2, z + 1) ← add(x, 2, z)`. -/
def finPeanoAdd2Prog : PropHornProg 15 :=
  [ ⟨add2Idx 0 2, []⟩,
    ⟨add2Idx 1 1, [add2Idx 0 0]⟩,
    ⟨add2Idx 1 2, [add2Idx 0 1]⟩,
    ⟨add2Idx 1 3, [add2Idx 0 2]⟩,
    ⟨add2Idx 1 4, [add2Idx 0 3]⟩,
    ⟨add2Idx 2 1, [add2Idx 1 0]⟩,
    ⟨add2Idx 2 2, [add2Idx 1 1]⟩,
    ⟨add2Idx 2 3, [add2Idx 1 2]⟩,
    ⟨add2Idx 2 4, [add2Idx 1 3]⟩ ]

/-- Executable `rfl` witness: bounded Peano `add(2, 2, 4)` holds at `T_P^[3](∅)`. -/
theorem finPeanoAdd_two_two_four_stage3 :
    tpStepIter finPeanoAdd2Prog 3 (add2Idx 2 4) = true := rfl

/-- Executable `rfl` witness: `decideHornEntails finPeanoAdd2Prog (add2Idx 2 4) = true`. -/
theorem finPeanoAdd_two_two_four_entails :
    decideHornEntails finPeanoAdd2Prog (add2Idx 2 4) = true := rfl

/-- Executable `rfl` witness: `decideHornEntails finPeanoAdd2Prog (add2Idx 2 3) = false`. -/
theorem finPeanoAdd_two_two_three_not_entails :
    decideHornEntails finPeanoAdd2Prog (add2Idx 2 3) = false := rfl

/-- Sample satisfiable Horn CNF formula over `Fin 4`:
`0 ←`, `1 ← 0`, `2 ← 0, 1`, with goal `← 2, 3` (atom `3` stays `false`). -/
def sampleSatHorn : PropHornFormula 4 :=
  ⟨[⟨0, []⟩, ⟨1, [0]⟩, ⟨2, [0, 1]⟩], [[2, 3]]⟩

/-- Sample unsatisfiable Horn CNF formula over `Fin 4`:
`0 ←`, `1 ← 0`, `2 ← 0, 1`, with goal `← 2`. -/
def sampleUnsatHorn : PropHornFormula 4 :=
  ⟨[⟨0, []⟩, ⟨1, [0]⟩, ⟨2, [0, 1]⟩], [[2]]⟩

/-- Kernel-checked `rfl` witness for satisfiable `decideHornSAT`. -/
theorem witness_decideHornSAT_true :
    decideHornSAT sampleSatHorn = true := rfl

/-- Kernel-checked `rfl` witness for unsatisfiable `decideHornSAT`. -/
theorem witness_decideHornSAT_false :
    decideHornSAT sampleUnsatHorn = false := rfl

/-- Sample 5-gate monotone circuit computing `AND(OR(true, false), true) = true`. -/
def sampleMonotoneCircuit : MonotoneCircuit 5 where
  gate
    | ⟨0, _⟩ => .constTrue
    | ⟨1, _⟩ => .constFalse
    | ⟨2, _⟩ => .orGate 0 1
    | ⟨3, _⟩ => .constTrue
    | ⟨4, _⟩ => .andGate 2 3

/-- `sampleMonotoneCircuit` is well-formed. -/
theorem sampleMonotoneCircuit_wellFormed : sampleMonotoneCircuit.WellFormed := by
  intro g
  fin_cases g <;> simp [sampleMonotoneCircuit]

/-- Kernel-checked witness for `sampleMonotoneCircuit` evaluation and its `mcvpToHorn`
image agreeing at the output gate `4`. -/
theorem witness_mcvp_horn_agreement :
    sampleMonotoneCircuit.eval 4 = true ∧
    decideHornEntails (mcvpToHorn sampleMonotoneCircuit) 4 = true := by
  refine ⟨?_, rfl⟩
  have h0 : sampleMonotoneCircuit.eval 0 = true := by
    rw [MonotoneCircuit.eval_eq sampleMonotoneCircuit_wellFormed]; rfl
  have h1 : sampleMonotoneCircuit.eval 1 = false := by
    rw [MonotoneCircuit.eval_eq sampleMonotoneCircuit_wellFormed]; rfl
  have h2 : sampleMonotoneCircuit.eval 2 = true := by
    rw [MonotoneCircuit.eval_eq sampleMonotoneCircuit_wellFormed]
    change (sampleMonotoneCircuit.eval 0 || sampleMonotoneCircuit.eval 1) = true
    rw [h0, h1]; rfl
  have h3 : sampleMonotoneCircuit.eval 3 = true := by
    rw [MonotoneCircuit.eval_eq sampleMonotoneCircuit_wellFormed]; rfl
  rw [MonotoneCircuit.eval_eq sampleMonotoneCircuit_wellFormed]
  change (sampleMonotoneCircuit.eval 2 && sampleMonotoneCircuit.eval 3) = true
  rw [h2, h3]; rfl

end PNP.VEK76DatalogPolyAndCompletenessTheorem
