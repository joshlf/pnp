/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-!
# Aczel Program/Environment Trace Semantics for Rely-Guarantee Verification (Jones 1983)

This module formalizes the shared-memory concurrent imperative language, Aczel-style
program/environment interleaved trace semantics, assertion and relational stability, and the
semantic rely-guarantee quintuple `RGValid` underlying Cliff B. Jones's TOPLAS 1983 landmark
(*Tentative steps toward a development method for interfering programs*, *ACM Transactions on
Programming Languages and Systems* **5**(4):596–619, October 1983, `doi:10.1145/69575.69577`).

## Architecture

1. **Shared-Memory Concurrent `While` Language (`AExpr`, `BExpr`, `Cmd`):**
   - Natural-number arithmetic expressions (`const`, `var`, `add`, `sub`, `max`, `min`, `ite`)
     and Boolean expressions (`const`, `eq`, `lt`, `le`, `not`, `and`, `or`, `pred`) over an
     arbitrary variable type `Var`.
   - Commands: `skip`, atomic assignment (`assign`), hardware compare-and-swap (`cas`), blocking
     guarded atomic update (`await`), sequential composition (`seq`), conditional (`if_`),
     loop (`while_`), and parallel composition (`par`).
2. **Aczel Program/Environment Trace Semantics (`StepKind`, `ProgStep`, `RGStep`, `RGTrace`):**
   - Every transition in a trace is explicitly tagged as either a **program step (`prog`)** of
     the component under specification or an **environment step (`env`)** representing arbitrary
     concurrent interference.
   - Structural trace decomposition lemmas for `skip`, `assign`, `cas`, `await`, `seq`, `if_`,
     `while_`, and crucially **Aczel trace projection** for `par c₁ c₂` (`rgTrace_par_project`),
     which splits any interleaved trace of `par c₁ c₂` into coupled component traces where each
     thread's `prog` steps appear as `env` steps to its peer.
3. **Stability, Relational Stability, & Semantic Quintuple (`RGValid`):**
   - Unary assertion stability `Stable P R` (`∀ σ σ', P σ → R σ σ' → P σ'`) and closure under
     reflexive-transitive environment chains (`Stable.reflTransGen`).
   - Relational postcondition stability (`StableLeft`, `StableRight`, `StableRel`) capturing
     invariance of binary input–output specifications `Q σ₀ σ_f` under pre- and post-execution
     environment interference.
   - Semantic quintuple `RGValid P R G Q c`: starting from `σ₀` satisfying `P`, along every
     Aczel trace whose `env` steps satisfy `R`, (a) every `prog` step satisfies `G`, and
     (b) upon termination at `σ_f`, the pair `(σ₀, σ_f)` satisfies `Q`.
4. **Closed-System Execution & Computable Trace Simulator (`ClosedTrace`, `execStep`, `execTrace`):**
   - Closed-system (zero-interference) executions embed directly into `RGTrace`
     (`closedTrace_to_rgTrace`) and satisfy `EnvAssumes R` for any reflexive `R` (including `Eq`).
   - Computable trace interpreter `execTrace` proved sound against `RGTrace` (`execTrace_sound`),
     enabling kernel-verified `rfl`/`decide` witnesses of interleaved executions.

## Prior Art

Rely-guarantee concurrency verification was introduced by Cliff B. Jones (1981 PhD thesis;
1983 TOPLAS, `doi:10.1145/69575.69577`), building on Aczel's interleaved trace semantics and
generalizing the non-compositional Owicki–Gries (1976) interference-freedom method. Subsequent
landmark treatments and mechanizations include Xu, de Roever, and He (1997) on compositional
soundness and completeness, Leonor Prensa Nieto's Isabelle/HOL mechanization (`HOL-Rely_Guarantee`,
2003), Vafeiadis and Parkinson's RGSep (2007), and Coq/Isabelle/Lean rely-guarantee frameworks.
-/

set_option autoImplicit false

namespace PNP.Jones83RelyGuaranteeSemCore

/-! ### Section 1: States, Predicates, Relations, and Stability -/

/-- A shared-memory state mapping program variables in `Var` to natural-number values. -/
abbrev State (Var : Type) := Var → ℕ

/-- A unary state assertion (precondition or invariant). -/
abbrev Pred (Var : Type) := State Var → Prop

/-- A binary state relation (rely, guarantee, or input–output postcondition). -/
abbrev Rel (Var : Type) := State Var → State Var → Prop

/-- Pointwise state update replacing variable `x` with value `v`. -/
def updateState {Var : Type} [DecidableEq Var] (σ : State Var) (x : Var) (v : ℕ) : State Var :=
  fun y => if y = x then v else σ y

/-- Optional state update: updates variable `x` when `ox = some x`, otherwise leaves `σ` unchanged. -/
def updateOpt {Var : Type} [DecidableEq Var] (σ : State Var) (ox : Option Var) (v : ℕ) : State Var :=
  match ox with
  | none => σ
  | some x => updateState σ x v

/-- Looking up the updated variable `x` in `updateState σ x v` returns `v`. -/
@[simp] theorem updateState_self {Var : Type} [DecidableEq Var] (σ : State Var) (x : Var) (v : ℕ) :
    updateState σ x v x = v := by
  simp [updateState]

/-- Looking up a variable `y ≠ x` in `updateState σ x v` returns `σ y`. -/
@[simp] theorem updateState_other {Var : Type} [DecidableEq Var] (σ : State Var) {x y : Var}
    (h : y ≠ x) (v : ℕ) :
    updateState σ x v y = σ y := by
  simp [updateState, h]

/-- Predicate inclusion `P ⊆ Q`. -/
def SubPred {Var : Type} (P Q : Pred Var) : Prop :=
  ∀ σ, P σ → Q σ

/-- Relation inclusion `R₁ ⊆ R₂`. -/
def SubRel {Var : Type} (R₁ R₂ : Rel Var) : Prop :=
  ∀ σ σ', R₁ σ σ' → R₂ σ σ'

/-- Reflexivity of a state relation. -/
def ReflRel {Var : Type} (R : Rel Var) : Prop :=
  ∀ σ, R σ σ

/-- Transitivity of a state relation. -/
def TransRel {Var : Type} (R : Rel Var) : Prop :=
  ∀ σ₁ σ₂ σ₃, R σ₁ σ₂ → R σ₂ σ₃ → R σ₁ σ₃

/-- Intersection of two state relations (`R₁ ∩ R₂`). -/
def RelInter {Var : Type} (R₁ R₂ : Rel Var) : Rel Var :=
  fun σ σ' => R₁ σ σ' ∧ R₂ σ σ'

/-- Union of two state relations (`G₁ ∪ G₂`). -/
def RelUnion {Var : Type} (G₁ G₂ : Rel Var) : Rel Var :=
  fun σ σ' => G₁ σ σ' ∨ G₂ σ σ'

/-- Relational composition (`Q₁ ; Q₂`). -/
def RelComp {Var : Type} (Q₁ Q₂ : Rel Var) : Rel Var :=
  fun σ₀ σ₂ => ∃ σ₁, Q₁ σ₀ σ₁ ∧ Q₂ σ₁ σ₂

/-- Unary assertion stability: `P` is stable under environment relation `R` iff every `R`-step
preserves `P`. -/
def Stable {Var : Type} (P : Pred Var) (R : Rel Var) : Prop :=
  ∀ σ σ', P σ → R σ σ' → P σ'

/-- Left relational stability (`R ; Q ⊆ Q`): `Q` is preserved under pre-execution `R`-steps. -/
def StableLeft {Var : Type} (Q R : Rel Var) : Prop :=
  ∀ σ₀ σ₁ σ₂, R σ₀ σ₁ → Q σ₁ σ₂ → Q σ₀ σ₂

/-- Right relational stability (`Q ; R ⊆ Q`): `Q` is preserved under post-execution `R`-steps. -/
def StableRight {Var : Type} (Q R : Rel Var) : Prop :=
  ∀ σ₀ σ₁ σ₂, Q σ₀ σ₁ → R σ₁ σ₂ → Q σ₀ σ₂

/-- Two-sided relational postcondition stability (`R ; Q ⊆ Q` and `Q ; R ⊆ Q`). -/
def StableRel {Var : Type} (Q R : Rel Var) : Prop :=
  StableLeft Q R ∧ StableRight Q R

/-- Stability under `R` extends to any finite sequence of `R`-steps (`Relation.ReflTransGen R`). -/
theorem Stable.reflTransGen {Var : Type} {P : Pred Var} {R : Rel Var}
    (hS : Stable P R) {σ σ' : State Var} (h : Relation.ReflTransGen R σ σ') (hP : P σ) :
    P σ' := by
  induction h with
  | refl => exact hP
  | tail _ hstep ih => exact hS _ _ ih hstep

/-- Left stability under `R` extends to any finite prefix of `R`-steps. -/
theorem StableLeft.reflTransGen {Var : Type} {Q R : Rel Var}
    (hL : StableLeft Q R) {σ₀ σ₁ σ₂ : State Var}
    (h : Relation.ReflTransGen R σ₀ σ₁) (hQ : Q σ₁ σ₂) :
    Q σ₀ σ₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hQ
  | head hstep _ ih => exact hL _ _ _ hstep ih

/-- Right stability under `R` extends to any finite suffix of `R`-steps. -/
theorem StableRight.reflTransGen {Var : Type} {Q R : Rel Var}
    (hR : StableRight Q R) {σ₀ σ₁ σ₂ : State Var}
    (hQ : Q σ₀ σ₁) (h : Relation.ReflTransGen R σ₁ σ₂) :
    Q σ₀ σ₂ := by
  induction h with
  | refl => exact hQ
  | tail _ hstep ih => exact hR _ _ _ ih hstep

/-- Stability is contravariant in the rely relation: strengthening `R` preserves stability. -/
theorem Stable.antitone {Var : Type} {P : Pred Var} {R₁ R₂ : Rel Var}
    (hS : Stable P R₂) (hSub : SubRel R₁ R₂) : Stable P R₁ :=
  fun σ σ' hP hR => hS σ σ' hP (hSub σ σ' hR)

/-- Every predicate is stable under the equality relation `Eq` (closed system). -/
theorem stable_eq {Var : Type} (P : Pred Var) : Stable P Eq :=
  fun _ _ hP hEq => hEq ▸ hP

/-- Every binary relation is both left- and right-stable under `Eq`. -/
theorem stableRel_eq {Var : Type} (Q : Rel Var) : StableRel Q Eq :=
  ⟨fun _ _ _ hEq hQ => hEq ▸ hQ, fun _ _ _ hQ hEq => hEq ▸ hQ⟩

/-- Any reflexive, transitive relation containing `R` is two-sided stable under `R`. -/
theorem stableRel_of_reflTrans {Var : Type} {Q R : Rel Var}
    (hTrans : TransRel Q) (hSub : SubRel R Q) : StableRel Q R :=
  ⟨fun _ _ _ hR hQ => hTrans _ _ _ (hSub _ _ hR) hQ,
   fun _ _ _ hQ hR => hTrans _ _ _ hQ (hSub _ _ hR)⟩

/-- Reflexive-transitive closure of `R` is contained in any reflexive-transitive relation `Q ⊇ R`. -/
theorem reflTransGen_sub {Var : Type} {R Q : Rel Var}
    (hRefl : ReflRel Q) (hTrans : TransRel Q) (hSub : SubRel R Q)
    {σ σ' : State Var} (h : Relation.ReflTransGen R σ σ') : Q σ σ' := by
  induction h with
  | refl => exact hRefl _
  | tail _ hstep ih => exact hTrans _ _ _ ih (hSub _ _ hstep)

/-- Conjunction of stable predicates is stable. -/
theorem Stable.and {Var : Type} {P₁ P₂ : Pred Var} {R : Rel Var}
    (h₁ : Stable P₁ R) (h₂ : Stable P₂ R) : Stable (fun σ => P₁ σ ∧ P₂ σ) R :=
  fun σ σ' ⟨hP₁, hP₂⟩ hR => ⟨h₁ σ σ' hP₁ hR, h₂ σ σ' hP₂ hR⟩

/-- Disjunction of stable predicates is stable. -/
theorem Stable.or {Var : Type} {P₁ P₂ : Pred Var} {R : Rel Var}
    (h₁ : Stable P₁ R) (h₂ : Stable P₂ R) : Stable (fun σ => P₁ σ ∨ P₂ σ) R :=
  fun σ σ' hP hR => hP.elim (fun h => Or.inl (h₁ σ σ' h hR)) (fun h => Or.inr (h₂ σ σ' h hR))

/-- Intersection of right-stable relations is right-stable. -/
theorem StableRight.inter {Var : Type} {Q₁ Q₂ R : Rel Var}
    (h₁ : StableRight Q₁ R) (h₂ : StableRight Q₂ R) : StableRight (RelInter Q₁ Q₂) R :=
  fun σ₀ σ₁ σ₂ ⟨hQ₁, hQ₂⟩ hR => ⟨h₁ σ₀ σ₁ σ₂ hQ₁ hR, h₂ σ₀ σ₁ σ₂ hQ₂ hR⟩

/-! ### Section 2: Concrete Shared-Memory Concurrent `While` Language -/

mutual
  /-- Natural-number arithmetic expressions over shared variables `Var`. -/
  inductive AExpr (Var : Type) : Type where
    | const : ℕ → AExpr Var
    | var : Var → AExpr Var
    | add : AExpr Var → AExpr Var → AExpr Var
    | sub : AExpr Var → AExpr Var → AExpr Var
    | max : AExpr Var → AExpr Var → AExpr Var
    | min : AExpr Var → AExpr Var → AExpr Var
    | ite : BExpr Var → AExpr Var → AExpr Var → AExpr Var

  /-- Boolean expressions over shared variables `Var`, including decidable unary predicates. -/
  inductive BExpr (Var : Type) : Type where
    | const : Bool → BExpr Var
    | eq : AExpr Var → AExpr Var → BExpr Var
    | lt : AExpr Var → AExpr Var → BExpr Var
    | le : AExpr Var → AExpr Var → BExpr Var
    | not : BExpr Var → BExpr Var
    | and : BExpr Var → BExpr Var → BExpr Var
    | or : BExpr Var → BExpr Var → BExpr Var
    | pred : (ℕ → Bool) → AExpr Var → BExpr Var
end

mutual
  /-- Evaluates an arithmetic expression `AExpr Var` in state `σ`. -/
  def AExpr.eval {Var : Type} (σ : State Var) : AExpr Var → ℕ
    | .const n => n
    | .var x => σ x
    | .add e₁ e₂ => e₁.eval σ + e₂.eval σ
    | .sub e₁ e₂ => e₁.eval σ - e₂.eval σ
    | .max e₁ e₂ => Nat.max (e₁.eval σ) (e₂.eval σ)
    | .min e₁ e₂ => Nat.min (e₁.eval σ) (e₂.eval σ)
    | .ite b t e => if b.eval σ then t.eval σ else e.eval σ

  /-- Evaluates a Boolean expression `BExpr Var` in state `σ`. -/
  def BExpr.eval {Var : Type} (σ : State Var) : BExpr Var → Bool
    | .const b => b
    | .eq e₁ e₂ => decide (e₁.eval σ = e₂.eval σ)
    | .lt e₁ e₂ => decide (e₁.eval σ < e₂.eval σ)
    | .le e₁ e₂ => decide (e₁.eval σ ≤ e₂.eval σ)
    | .not b => !(b.eval σ)
    | .and b₁ b₂ => b₁.eval σ && b₂.eval σ
    | .or b₁ b₂ => b₁.eval σ || b₂.eval σ
    | .pred p e => p (e.eval σ)
end

/-- Concrete shared-memory concurrent `While` commands with atomic `assign`, `cas`, `await`,
and parallel composition `par`. -/
inductive Cmd (Var : Type) : Type where
  | skip : Cmd Var
  | assign : Var → AExpr Var → Cmd Var
  | cas : Var → AExpr Var → AExpr Var → Option Var → Cmd Var
  | await : BExpr Var → (State Var → State Var) → Cmd Var
  | seq : Cmd Var → Cmd Var → Cmd Var
  | if_ : BExpr Var → Cmd Var → Cmd Var → Cmd Var
  | while_ : BExpr Var → Cmd Var → Cmd Var
  | par : Cmd Var → Cmd Var → Cmd Var

/-- Single-step state transformer for hardware compare-and-swap `cas x expected desired res`:
if `σ x = expected`, sets `x := desired` (and `res := 1` if present); otherwise leaves `x`
unchanged (and sets `res := 0` if present). -/
def casUpdate {Var : Type} [DecidableEq Var]
    (x : Var) (expected desired : AExpr Var) (res : Option Var) (σ : State Var) : State Var :=
  if σ x = expected.eval σ then
    updateOpt (updateState σ x (desired.eval σ)) res 1
  else
    updateOpt σ res 0

/-! ### Section 3: Aczel Program/Environment Operational & Trace Semantics -/

/-- Tag distinguishing a program step of the specified component (`prog`) from an interference
step of its concurrent environment (`env`). -/
inductive StepKind : Type where
  | prog : StepKind
  | env : StepKind
  deriving DecidableEq, Repr

/-- Small-step program transition relation `ProgStep c σ oc' σ'`, where `oc' = none` denotes
termination of `c`. -/
inductive ProgStep {Var : Type} [DecidableEq Var] :
    Cmd Var → State Var → Option (Cmd Var) → State Var → Prop where
  | skip (σ : State Var) :
      ProgStep .skip σ none σ
  | assign (x : Var) (e : AExpr Var) (σ : State Var) :
      ProgStep (.assign x e) σ none (updateState σ x (e.eval σ))
  | cas (x : Var) (expected desired : AExpr Var) (res : Option Var) (σ : State Var) :
      ProgStep (.cas x expected desired res) σ none (casUpdate x expected desired res σ)
  | await (b : BExpr Var) (f : State Var → State Var) (σ : State Var)
      (hb : b.eval σ = true) :
      ProgStep (.await b f) σ none (f σ)
  | seqCont {c₁ c₁' c₂ : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₁ σ (some c₁') σ') :
      ProgStep (.seq c₁ c₂) σ (some (.seq c₁' c₂)) σ'
  | seqDone {c₁ c₂ : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₁ σ none σ') :
      ProgStep (.seq c₁ c₂) σ (some c₂) σ'
  | ifTrue (b : BExpr Var) (c₁ c₂ : Cmd Var) (σ : State Var) (hb : b.eval σ = true) :
      ProgStep (.if_ b c₁ c₂) σ (some c₁) σ
  | ifFalse (b : BExpr Var) (c₁ c₂ : Cmd Var) (σ : State Var) (hb : b.eval σ = false) :
      ProgStep (.if_ b c₁ c₂) σ (some c₂) σ
  | whileTrue (b : BExpr Var) (c : Cmd Var) (σ : State Var) (hb : b.eval σ = true) :
      ProgStep (.while_ b c) σ (some (.seq c (.while_ b c))) σ
  | whileFalse (b : BExpr Var) (c : Cmd Var) (σ : State Var) (hb : b.eval σ = false) :
      ProgStep (.while_ b c) σ none σ
  | parLeftCont {c₁ c₁' c₂ : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₁ σ (some c₁') σ') :
      ProgStep (.par c₁ c₂) σ (some (.par c₁' c₂)) σ'
  | parLeftDone {c₁ c₂ : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₁ σ none σ') :
      ProgStep (.par c₁ c₂) σ (some c₂) σ'
  | parRightCont {c₁ c₂ c₂' : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₂ σ (some c₂') σ') :
      ProgStep (.par c₁ c₂) σ (some (.par c₁ c₂')) σ'
  | parRightDone {c₁ c₂ : Cmd Var} {σ σ' : State Var}
      (h : ProgStep c₂ σ none σ') :
      ProgStep (.par c₁ c₂) σ (some c₁) σ'

/-- An Aczel configuration pairs an optional remaining command (`none` = terminated) with the
current shared state. -/
abbrev Config (Var : Type) := Option (Cmd Var) × State Var

/-- An Aczel trace event records the transition tag (`prog` or `env`), pre-state, and post-state. -/
abbrev TraceEvent (Var : Type) := StepKind × State Var × State Var

/-- Single-step Aczel transition: either a `prog` step of a running command or an arbitrary
`env` step leaving the control point unchanged (including after termination at `none`). -/
inductive RGStep {Var : Type} [DecidableEq Var] :
    StepKind → Config Var → Config Var → Prop where
  | prog {c : Cmd Var} {oc' : Option (Cmd Var)} {σ σ' : State Var}
      (h : ProgStep c σ oc' σ') :
      RGStep .prog (some c, σ) (oc', σ')
  | env (oc : Option (Cmd Var)) (σ σ' : State Var) :
      RGStep .env (oc, σ) (oc, σ')

/-- Finite Aczel trace `RGTrace cfg₀ tr cfg_f`: a sequence of interleaved `prog` and `env`
transitions from `cfg₀` to `cfg_f`, recording every step's kind and state pair in `tr`. -/
inductive RGTrace {Var : Type} [DecidableEq Var] :
    Config Var → List (TraceEvent Var) → Config Var → Prop where
  | nil (cfg : Config Var) :
      RGTrace cfg [] cfg
  | cons {k : StepKind} {cfg₀ cfg₁ cfg₂ : Config Var} {tr : List (TraceEvent Var)}
      (hstep : RGStep k cfg₀ cfg₁)
      (hrest : RGTrace cfg₁ tr cfg₂) :
      RGTrace cfg₀ ((k, cfg₀.2, cfg₁.2) :: tr) cfg₂

/-- Appending two compatible Aczel traces yields a valid Aczel trace. -/
theorem RGTrace.append {Var : Type} [DecidableEq Var]
    {cfg₀ cfg₁ cfg₂ : Config Var} {tr₁ tr₂ : List (TraceEvent Var)}
    (h₁ : RGTrace cfg₀ tr₁ cfg₁) (h₂ : RGTrace cfg₁ tr₂ cfg₂) :
    RGTrace cfg₀ (tr₁ ++ tr₂) cfg₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Extending an Aczel trace by a single step at the end. -/
theorem RGTrace.snoc {Var : Type} [DecidableEq Var]
    {k : StepKind} {cfg₀ cfg₁ cfg₂ : Config Var} {tr : List (TraceEvent Var)}
    (h : RGTrace cfg₀ tr cfg₁) (hstep : RGStep k cfg₁ cfg₂) :
    RGTrace cfg₀ (tr ++ [(k, cfg₁.2, cfg₂.2)]) cfg₂ :=
  h.append (.cons hstep (.nil cfg₂))

/-- Every `env` transition in `tr` satisfies rely relation `R`. -/
def EnvAssumes {Var : Type} (R : Rel Var) (tr : List (TraceEvent Var)) : Prop :=
  ∀ σ σ', (StepKind.env, σ, σ') ∈ tr → R σ σ'

/-- Every `prog` transition in `tr` satisfies guarantee relation `G`. -/
def ProgGuarantees {Var : Type} (G : Rel Var) (tr : List (TraceEvent Var)) : Prop :=
  ∀ σ σ', (StepKind.prog, σ, σ') ∈ tr → G σ σ'

/-- `EnvAssumes` holds on the empty trace. -/
@[simp] theorem envAssumes_nil {Var : Type} (R : Rel Var) : EnvAssumes R [] :=
  fun _ _ h => nomatch h

/-- `ProgGuarantees` holds on the empty trace. -/
@[simp] theorem progGuarantees_nil {Var : Type} (G : Rel Var) : ProgGuarantees G [] :=
  fun _ _ h => nomatch h

/-- `EnvAssumes` splits across trace concatenation. -/
theorem envAssumes_append {Var : Type} {R : Rel Var} {tr₁ tr₂ : List (TraceEvent Var)} :
    EnvAssumes R (tr₁ ++ tr₂) ↔ EnvAssumes R tr₁ ∧ EnvAssumes R tr₂ := by
  constructor
  · intro h
    exact ⟨fun σ σ' hm => h σ σ' (List.mem_append_left tr₂ hm),
           fun σ σ' hm => h σ σ' (List.mem_append_right tr₁ hm)⟩
  · rintro ⟨h₁, h₂⟩ σ σ' hm
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · exact h₁ σ σ' hm₁
    · exact h₂ σ σ' hm₂

/-- `ProgGuarantees` splits across trace concatenation. -/
theorem progGuarantees_append {Var : Type} {G : Rel Var} {tr₁ tr₂ : List (TraceEvent Var)} :
    ProgGuarantees G (tr₁ ++ tr₂) ↔ ProgGuarantees G tr₁ ∧ ProgGuarantees G tr₂ := by
  constructor
  · intro h
    exact ⟨fun σ σ' hm => h σ σ' (List.mem_append_left tr₂ hm),
           fun σ σ' hm => h σ σ' (List.mem_append_right tr₁ hm)⟩
  · rintro ⟨h₁, h₂⟩ σ σ' hm
    rcases List.mem_append.mp hm with hm₁ | hm₂
    · exact h₁ σ σ' hm₁
    · exact h₂ σ σ' hm₂

/-- `EnvAssumes` on a `cons` trace with a `prog` step reduces to the tail. -/
theorem envAssumes_cons_prog {Var : Type} {R : Rel Var} {σ σ' : State Var}
    {tr : List (TraceEvent Var)} :
    EnvAssumes R ((StepKind.prog, σ, σ') :: tr) ↔ EnvAssumes R tr := by
  constructor
  · intro h a b hm
    exact h a b (List.mem_cons_of_mem _ hm)
  · intro h a b hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
    · exact h a b htail

/-- `EnvAssumes` on a `cons` trace with an `env` step decomposes into head and tail. -/
theorem envAssumes_cons_env {Var : Type} {R : Rel Var} {σ σ' : State Var}
    {tr : List (TraceEvent Var)} :
    EnvAssumes R ((StepKind.env, σ, σ') :: tr) ↔ R σ σ' ∧ EnvAssumes R tr := by
  constructor
  · intro h
    exact ⟨h σ σ' List.mem_cons_self, fun a b hm => h a b (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨hhead, htail⟩ a b hm
    rcases List.mem_cons.mp hm with heq | hmem
    · cases heq; exact hhead
    · exact htail a b hmem

/-- `ProgGuarantees` on a `cons` trace with an `env` step reduces to the tail. -/
theorem progGuarantees_cons_env {Var : Type} {G : Rel Var} {σ σ' : State Var}
    {tr : List (TraceEvent Var)} :
    ProgGuarantees G ((StepKind.env, σ, σ') :: tr) ↔ ProgGuarantees G tr := by
  constructor
  · intro h a b hm
    exact h a b (List.mem_cons_of_mem _ hm)
  · intro h a b hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
    · exact h a b htail

/-- `ProgGuarantees` on a `cons` trace with a `prog` step decomposes into head and tail. -/
theorem progGuarantees_cons_prog {Var : Type} {G : Rel Var} {σ σ' : State Var}
    {tr : List (TraceEvent Var)} :
    ProgGuarantees G ((StepKind.prog, σ, σ') :: tr) ↔ G σ σ' ∧ ProgGuarantees G tr := by
  constructor
  · intro h
    exact ⟨h σ σ' List.mem_cons_self, fun a b hm => h a b (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨hhead, htail⟩ a b hm
    rcases List.mem_cons.mp hm with heq | hmem
    · cases heq; exact hhead
    · exact htail a b hmem

/-- `EnvAssumes` is monotone in the rely relation `R`. -/
theorem EnvAssumes.mono {Var : Type} {R₁ R₂ : Rel Var} {tr : List (TraceEvent Var)}
    (h : EnvAssumes R₁ tr) (hSub : SubRel R₁ R₂) : EnvAssumes R₂ tr :=
  fun σ σ' hm => hSub σ σ' (h σ σ' hm)

/-- `ProgGuarantees` is monotone in the guarantee relation `G`. -/
theorem ProgGuarantees.mono {Var : Type} {G₁ G₂ : Rel Var} {tr : List (TraceEvent Var)}
    (h : ProgGuarantees G₁ tr) (hSub : SubRel G₁ G₂) : ProgGuarantees G₂ tr :=
  fun σ σ' hm => hSub σ σ' (h σ σ' hm)

/-! ### Section 4: Semantic Rely-Guarantee Quintuple (`RGValid`) -/

/-- **Semantic Rely-Guarantee Quintuple (`RGValid P R G Q c`):**
Starting from any initial state `σ₀` satisfying `P`, along every finite Aczel trace of `c`
whose environment steps all satisfy `R`, (1) every program step satisfies `G`, and
(2) whenever the trace terminates (`oc_f = none`) in state `σ_f`, the input–output pair
`(σ₀, σ_f)` satisfies `Q`. -/
def RGValid {Var : Type} [DecidableEq Var]
    (P : Pred Var) (R G Q : Rel Var) (c : Cmd Var) : Prop :=
  ∀ (σ₀ σ_f : State Var) (oc_f : Option (Cmd Var)) (tr : List (TraceEvent Var)),
    P σ₀ →
    RGTrace (some c, σ₀) tr (oc_f, σ_f) →
    EnvAssumes R tr →
    ProgGuarantees G tr ∧ (oc_f = none → Q σ₀ σ_f)

/-! ### Section 5: Structural Aczel Trace Decomposition Lemmas -/

/-- Any Aczel trace starting from the terminated configuration `(none, σ₀)` stays terminated,
performs zero `prog` steps, and links `σ₀` to `σ_f` by `Relation.ReflTransGen R` whenever
`EnvAssumes R tr`. -/
theorem rgTrace_none_inv {Var : Type} [DecidableEq Var]
    {σ₀ σ_f : State Var} {oc_f : Option (Cmd Var)} {tr : List (TraceEvent Var)} {R : Rel Var}
    (htr : RGTrace (none, σ₀) tr (oc_f, σ_f)) (hEnv : EnvAssumes R tr) :
    oc_f = none ∧ ProgGuarantees (fun _ _ => False) tr ∧ Relation.ReflTransGen R σ₀ σ_f := by
  generalize hcfg₀ : (none, σ₀) = cfg₀ at htr
  generalize hcfgf : (oc_f, σ_f) = cfgf at htr
  induction htr generalizing σ₀ oc_f σ_f with
  | nil _ =>
    cases hcfg₀
    cases hcfgf
    exact ⟨rfl, progGuarantees_nil _, .refl⟩
  | cons hstep hrest ih =>
    subst hcfg₀
    cases hstep with
    | env _ _ σ₁ =>
      rcases envAssumes_cons_env.mp hEnv with ⟨hR, hEnvRest⟩
      rcases ih hEnvRest rfl hcfgf with ⟨hoc, hPG, hRT⟩
      exact ⟨hoc, progGuarantees_cons_env.mpr hPG, .head hR hRT⟩

/-- Splits any Aczel trace starting at `(some c, σ₀)` into either:
(a) pure environment steps (no `prog` step occurred, so `oc_f = some c`), or
(b) a prefix of `env` steps `σ₀ —R*→ σ₁`, followed by the first `prog` step
    `ProgStep c σ₁ oc₁ σ₂`, followed by the remaining trace from `(oc₁, σ₂)`. -/
theorem rgTrace_split_first_prog {Var : Type} [DecidableEq Var]
    {c : Cmd Var} {σ₀ σ_f : State Var} {oc_f : Option (Cmd Var)}
    {tr : List (TraceEvent Var)} {R : Rel Var}
    (htr : RGTrace (some c, σ₀) tr (oc_f, σ_f)) (hEnv : EnvAssumes R tr) :
    (oc_f = some c ∧ ProgGuarantees (fun _ _ => False) tr ∧ Relation.ReflTransGen R σ₀ σ_f) ∨
    (∃ (σ₁ σ₂ : State Var) (oc₁ : Option (Cmd Var)) (tr₁ tr₂ : List (TraceEvent Var)),
      tr = tr₁ ++ (StepKind.prog, σ₁, σ₂) :: tr₂ ∧
      Relation.ReflTransGen R σ₀ σ₁ ∧
      ProgGuarantees (fun _ _ => False) tr₁ ∧
      ProgStep c σ₁ oc₁ σ₂ ∧
      RGTrace (oc₁, σ₂) tr₂ (oc_f, σ_f) ∧
      EnvAssumes R tr₂) := by
  generalize hcfg₀ : (some c, σ₀) = cfg₀ at htr
  generalize hcfgf : (oc_f, σ_f) = cfgf at htr
  induction htr generalizing σ₀ oc_f σ_f with
  | nil _ =>
    cases hcfg₀
    cases hcfgf
    exact Or.inl ⟨rfl, progGuarantees_nil _, .refl⟩
  | cons hstep hrest ih =>
    subst hcfg₀
    cases hstep with
    | prog hps =>
      subst hcfgf
      exact Or.inr ⟨σ₀, _, _, [], _, rfl, .refl, progGuarantees_nil _, hps, hrest,
        envAssumes_cons_prog.mp hEnv⟩
    | env _ _ σ₁ =>
      rcases envAssumes_cons_env.mp hEnv with ⟨hR, hEnvRest⟩
      rcases ih hEnvRest rfl hcfgf with ⟨hoc, hPG, hRT⟩ |
        ⟨σa, σb, oc₁, tr₁, tr₂, htrEq, hRT, hPG₁, hps, hrest', hEnv₂⟩
      · exact Or.inl ⟨hoc, progGuarantees_cons_env.mpr hPG, .head hR hRT⟩
      · refine Or.inr ⟨σa, σb, oc₁, (StepKind.env, σ₀, σ₁) :: tr₁, tr₂, ?_,
          .head hR hRT, progGuarantees_cons_env.mpr hPG₁, hps, hrest', hEnv₂⟩
        simp [htrEq]

/-- Splits an Aczel trace of sequential composition `seq c₁ c₂` into either:
(a) an unfinished trace of `c₁` alone (never terminating `seq c₁ c₂`), or
(b) a terminating trace `tr₁` of `c₁` to `(none, σ₁)` concatenated with a trace `tr₂` of `c₂`
    from `(some c₂, σ₁)` to `(oc_f, σ_f)`. -/
theorem rgTrace_seq_split {Var : Type} [DecidableEq Var]
    {c₁ c₂ : Cmd Var} {σ₀ σ_f : State Var} {oc_f : Option (Cmd Var)}
    {tr : List (TraceEvent Var)}
    (htr : RGTrace (some (.seq c₁ c₂), σ₀) tr (oc_f, σ_f)) :
    (∃ c₁' : Cmd Var, oc_f = some (.seq c₁' c₂) ∧
      RGTrace (some c₁, σ₀) tr (some c₁', σ_f)) ∨
    (∃ (σ₁ : State Var) (tr₁ tr₂ : List (TraceEvent Var)),
      tr = tr₁ ++ tr₂ ∧
      RGTrace (some c₁, σ₀) tr₁ (none, σ₁) ∧
      RGTrace (some c₂, σ₁) tr₂ (oc_f, σ_f)) := by
  generalize hcfg₀ : (some (Cmd.seq c₁ c₂), σ₀) = cfg₀ at htr
  generalize hcfgf : (oc_f, σ_f) = cfgf at htr
  induction htr generalizing c₁ σ₀ oc_f σ_f with
  | nil _ =>
    cases hcfg₀
    cases hcfgf
    exact Or.inl ⟨c₁, rfl, .nil (some c₁, σ₀)⟩
  | cons hstep hrest ih =>
    subst hcfg₀
    cases hstep with
    | env _ _ σ₁ =>
      dsimp only
      rcases ih rfl hcfgf with ⟨c₁', hoc, htr₁⟩ | ⟨σm, tr₁, tr₂, htrEq, htr₁, htr₂⟩
      · exact Or.inl ⟨c₁', hoc, .cons (.env (some c₁) σ₀ σ₁) htr₁⟩
      · refine Or.inr ⟨σm, (StepKind.env, σ₀, σ₁) :: tr₁, tr₂, ?_,
          .cons (.env (some c₁) σ₀ σ₁) htr₁, htr₂⟩
        simp [htrEq]
    | prog hps =>
      dsimp only
      cases hps with
      | seqCont hps₁ =>
        rcases ih rfl hcfgf with ⟨c₁', hoc, htr₁⟩ | ⟨σm, tr₁, tr₂, htrEq, htr₁, htr₂⟩
        · exact Or.inl ⟨c₁', hoc, .cons (.prog hps₁) htr₁⟩
        · refine Or.inr ⟨σm, (StepKind.prog, σ₀, _) :: tr₁, tr₂, ?_,
            .cons (.prog hps₁) htr₁, htr₂⟩
          simp [htrEq]
      | seqDone hps₁ =>
        subst hcfgf
        exact Or.inr ⟨_, [(StepKind.prog, σ₀, _)], _, rfl,
          .cons (.prog hps₁) (.nil (none, _)), hrest⟩

/-- Combines the control points of two parallel branches `oc₁, oc₂ : Option (Cmd Var)` into the
corresponding control point of their parallel composition (`none` iff both have terminated). -/
def parCtrl {Var : Type} : Option (Cmd Var) → Option (Cmd Var) → Option (Cmd Var)
  | some c₁, some c₂ => some (.par c₁ c₂)
  | some c₁, none => some c₁
  | none, some c₂ => some c₂
  | none, none => none

/-- `parCtrl oc₁ oc₂ = none` if and only if both `oc₁ = none` and `oc₂ = none`. -/
theorem parCtrl_eq_none_iff {Var : Type} (oc₁ oc₂ : Option (Cmd Var)) :
    parCtrl oc₁ oc₂ = none ↔ oc₁ = none ∧ oc₂ = none := by
  cases oc₁ <;> cases oc₂ <;> simp [parCtrl]

/-- **Aczel Parallel-Step Projection Lemma:**
Every single `RGStep` of `parCtrl oc₁ oc₂` projects to coupled single steps of `oc₁` and `oc₂`:
- an `env` step of the composite is an `env` step of both components;
- a `prog` step of the composite is either a `prog` step of component 1 and an `env` step of
  component 2, or an `env` step of component 1 and a `prog` step of component 2. -/
theorem rgStep_parCtrl_project {Var : Type} [DecidableEq Var]
    {k : StepKind} {oc₁ oc₂ oc' : Option (Cmd Var)} {σ σ' : State Var}
    (hstep : RGStep k (parCtrl oc₁ oc₂, σ) (oc', σ')) :
    ∃ (k₁ k₂ : StepKind) (oc₁' oc₂' : Option (Cmd Var)),
      oc' = parCtrl oc₁' oc₂' ∧
      RGStep k₁ (oc₁, σ) (oc₁', σ') ∧
      RGStep k₂ (oc₂, σ) (oc₂', σ') ∧
      ((k = .env ∧ k₁ = .env ∧ k₂ = .env) ∨
       (k = .prog ∧ k₁ = .prog ∧ k₂ = .env) ∨
       (k = .prog ∧ k₁ = .env ∧ k₂ = .prog)) := by
  generalize hcfg₀ : (parCtrl oc₁ oc₂, σ) = cfg₀ at hstep
  generalize hcfg₁ : (oc', σ') = cfg₁ at hstep
  cases hstep with
  | env oc_a σa σb =>
    cases hcfg₀
    cases hcfg₁
    exact ⟨.env, .env, oc₁, oc₂, rfl, .env oc₁ σ σ', .env oc₂ σ σ', Or.inl ⟨rfl, rfl, rfl⟩⟩
  | @prog c oc_b σa σb hps =>
    cases hcfg₁
    obtain ⟨hoc, hσ⟩ := Prod.mk.inj hcfg₀
    subst hσ
    cases oc₁ with
    | none =>
      cases oc₂ with
      | none => simp [parCtrl] at hoc
      | some c₂ =>
        simp only [parCtrl, Option.some.injEq] at hoc
        subst hoc
        exact ⟨.env, .prog, none, oc', by cases oc' <;> rfl,
          .env none σ σ', .prog hps, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    | some c₁ =>
      cases oc₂ with
      | none =>
        simp only [parCtrl, Option.some.injEq] at hoc
        subst hoc
        exact ⟨.prog, .env, oc', none, by cases oc' <;> rfl,
          .prog hps, .env none σ σ', Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      | some c₂ =>
        simp only [parCtrl, Option.some.injEq] at hoc
        subst hoc
        cases hps with
        | parLeftCont h₁ =>
          exact ⟨.prog, .env, some _, some c₂, rfl,
            .prog h₁, .env (some c₂) σ σ', Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        | parLeftDone h₁ =>
          exact ⟨.prog, .env, none, some c₂, rfl,
            .prog h₁, .env (some c₂) σ σ', Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        | parRightCont h₂ =>
          exact ⟨.env, .prog, some c₁, some _, rfl,
            .env (some c₁) σ σ', .prog h₂, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
        | parRightDone h₂ =>
          exact ⟨.env, .prog, some c₁, none, rfl,
            .env (some c₁) σ σ', .prog h₂, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Coupling invariant relating a composite trace `tr` of `par c₁ c₂` to its projected component
traces `tr₁` and `tr₂`: at every index, an `env` step of `tr` projects to `(env, env)`, and a
`prog` step of `tr` projects to either `(prog, env)` or `(env, prog)` on the same state pair. -/
inductive ParCoupled {Var : Type} :
    List (TraceEvent Var) → List (TraceEvent Var) → List (TraceEvent Var) → Prop where
  | nil : ParCoupled [] [] []
  | env {σ σ' : State Var} {tr tr₁ tr₂ : List (TraceEvent Var)}
      (h : ParCoupled tr tr₁ tr₂) :
      ParCoupled ((.env, σ, σ') :: tr) ((.env, σ, σ') :: tr₁) ((.env, σ, σ') :: tr₂)
  | left {σ σ' : State Var} {tr tr₁ tr₂ : List (TraceEvent Var)}
      (h : ParCoupled tr tr₁ tr₂) :
      ParCoupled ((.prog, σ, σ') :: tr) ((.prog, σ, σ') :: tr₁) ((.env, σ, σ') :: tr₂)
  | right {σ σ' : State Var} {tr tr₁ tr₂ : List (TraceEvent Var)}
      (h : ParCoupled tr tr₁ tr₂) :
      ParCoupled ((.prog, σ, σ') :: tr) ((.env, σ, σ') :: tr₁) ((.prog, σ, σ') :: tr₂)

/-- Appending coupled traces preserves `ParCoupled`. -/
theorem ParCoupled.append {Var : Type}
    {tr tr₁ tr₂ tr' tr₁' tr₂' : List (TraceEvent Var)}
    (h : ParCoupled tr tr₁ tr₂) (h' : ParCoupled tr' tr₁' tr₂') :
    ParCoupled (tr ++ tr') (tr₁ ++ tr₁') (tr₂ ++ tr₂') := by
  induction h with
  | nil => exact h'
  | env _ ih => exact .env ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Inversion lemma for a `snoc`-extended coupled trace: splits `ParCoupled (p ++ [ev]) tr₁ tr₂`
into coupled prefixes `p₁, p₂` and coupled final events `ev₁, ev₂`. -/
theorem ParCoupled.concat_inv {Var : Type}
    {p tr₁ tr₂ : List (TraceEvent Var)} {ev : TraceEvent Var}
    (h : ParCoupled (p ++ [ev]) tr₁ tr₂) :
    ∃ (p₁ p₂ : List (TraceEvent Var)) (ev₁ ev₂ : TraceEvent Var),
      tr₁ = p₁ ++ [ev₁] ∧
      tr₂ = p₂ ++ [ev₂] ∧
      ParCoupled p p₁ p₂ ∧
      ((∃ σ σ', ev = (.env, σ, σ') ∧ ev₁ = (.env, σ, σ') ∧ ev₂ = (.env, σ, σ')) ∨
       (∃ σ σ', ev = (.prog, σ, σ') ∧ ev₁ = (.prog, σ, σ') ∧ ev₂ = (.env, σ, σ')) ∨
       (∃ σ σ', ev = (.prog, σ, σ') ∧ ev₁ = (.env, σ, σ') ∧ ev₂ = (.prog, σ, σ'))) := by
  induction p generalizing tr₁ tr₂ with
  | nil =>
    cases h with
    | env h' =>
      cases h'
      exact ⟨[], [], _, _, rfl, rfl, .nil, Or.inl ⟨_, _, rfl, rfl, rfl⟩⟩
    | left h' =>
      cases h'
      exact ⟨[], [], _, _, rfl, rfl, .nil, Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)⟩
    | right h' =>
      cases h'
      exact ⟨[], [], _, _, rfl, rfl, .nil, Or.inr (Or.inr ⟨_, _, rfl, rfl, rfl⟩)⟩
  | cons e rest ih =>
    cases h with
    | env h' =>
      rcases ih h' with ⟨p₁, p₂, ev₁, ev₂, rfl, rfl, hc, hlast⟩
      exact ⟨_ :: p₁, _ :: p₂, ev₁, ev₂, rfl, rfl, .env hc, hlast⟩
    | left h' =>
      rcases ih h' with ⟨p₁, p₂, ev₁, ev₂, rfl, rfl, hc, hlast⟩
      exact ⟨_ :: p₁, _ :: p₂, ev₁, ev₂, rfl, rfl, .left hc, hlast⟩
    | right h' =>
      rcases ih h' with ⟨p₁, p₂, ev₁, ev₂, rfl, rfl, hc, hlast⟩
      exact ⟨_ :: p₁, _ :: p₂, ev₁, ev₂, rfl, rfl, .right hc, hlast⟩

/-- **Aczel Trace Projection Theorem (`rgTrace_parCtrl_project`):**
Every Aczel trace of `parCtrl oc₁ oc₂` projects to two coupled component traces `tr₁`, `tr₂`
such that `ParCoupled tr tr₁ tr₂` and `oc_f = parCtrl oc₁' oc₂'`. -/
theorem rgTrace_parCtrl_project {Var : Type} [DecidableEq Var]
    {oc₁ oc₂ oc_f : Option (Cmd Var)} {σ₀ σ_f : State Var} {tr : List (TraceEvent Var)}
    (htr : RGTrace (parCtrl oc₁ oc₂, σ₀) tr (oc_f, σ_f)) :
    ∃ (oc₁' oc₂' : Option (Cmd Var)) (tr₁ tr₂ : List (TraceEvent Var)),
      oc_f = parCtrl oc₁' oc₂' ∧
      RGTrace (oc₁, σ₀) tr₁ (oc₁', σ_f) ∧
      RGTrace (oc₂, σ₀) tr₂ (oc₂', σ_f) ∧
      ParCoupled tr tr₁ tr₂ := by
  generalize hcfg₀ : (parCtrl oc₁ oc₂, σ₀) = cfg₀ at htr
  generalize hcfgf : (oc_f, σ_f) = cfgf at htr
  induction htr generalizing oc₁ oc₂ σ₀ oc_f σ_f with
  | nil _ =>
    cases hcfg₀
    cases hcfgf
    exact ⟨oc₁, oc₂, [], [], rfl, .nil (oc₁, σ₀), .nil (oc₂, σ₀), .nil⟩
  | @cons k cfg₀ cfg₁ cfg₂ tr' hstep hrest ih =>
    subst hcfg₀
    rcases cfg₁ with ⟨ocm, σm⟩
    rcases rgStep_parCtrl_project hstep with
      ⟨k₁, k₂, oc₁m, oc₂m, hocm, hs₁, hs₂, hkind⟩
    subst hocm
    rcases ih rfl hcfgf with ⟨oc₁', oc₂', tr₁, tr₂, hocf, htr₁, htr₂, hcoup⟩
    refine ⟨oc₁', oc₂', (k₁, σ₀, σm) :: tr₁, (k₂, σ₀, σm) :: tr₂, hocf,
      .cons hs₁ htr₁, .cons hs₂ htr₂, ?_⟩
    rcases hkind with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .env hcoup
    · exact .left hcoup
    · exact .right hcoup

/-- Specialization of `rgTrace_parCtrl_project` to `par c₁ c₂`. -/
theorem rgTrace_par_project {Var : Type} [DecidableEq Var]
    {c₁ c₂ : Cmd Var} {oc_f : Option (Cmd Var)} {σ₀ σ_f : State Var}
    {tr : List (TraceEvent Var)}
    (htr : RGTrace (some (.par c₁ c₂), σ₀) tr (oc_f, σ_f)) :
    ∃ (oc₁' oc₂' : Option (Cmd Var)) (tr₁ tr₂ : List (TraceEvent Var)),
      oc_f = parCtrl oc₁' oc₂' ∧
      RGTrace (some c₁, σ₀) tr₁ (oc₁', σ_f) ∧
      RGTrace (some c₂, σ₀) tr₂ (oc₂', σ_f) ∧
      ParCoupled tr tr₁ tr₂ :=
  rgTrace_parCtrl_project (oc₁ := some c₁) (oc₂ := some c₂) htr

/-- Prefix extraction for `RGTrace`: taking a prefix `tr = trPre ++ trSuf` splits the trace at
an intermediate configuration `cfgm`. -/
theorem rgTrace_split_append {Var : Type} [DecidableEq Var]
    {cfg₀ cfg_f : Config Var} {trPre trSuf : List (TraceEvent Var)}
    (htr : RGTrace cfg₀ (trPre ++ trSuf) cfg_f) :
    ∃ cfgm : Config Var, RGTrace cfg₀ trPre cfgm ∧ RGTrace cfgm trSuf cfg_f := by
  induction trPre generalizing cfg₀ with
  | nil => exact ⟨cfg₀, .nil cfg₀, htr⟩
  | cons ev rest ih =>
    cases htr with
    | cons hstep hrest =>
      rcases ih hrest with ⟨cfgm, h₁, h₂⟩
      exact ⟨cfgm, .cons hstep h₁, h₂⟩

/-! ### Section 6: Closed-System Execution & Computable Trace Simulator -/

/-- Closed-system (zero-interference) multi-step execution consisting solely of `ProgStep`s. -/
inductive ClosedTrace {Var : Type} [DecidableEq Var] :
    Config Var → Config Var → Prop where
  | nil (cfg : Config Var) : ClosedTrace cfg cfg
  | step {c : Cmd Var} {oc' : Option (Cmd Var)} {σ σ' : State Var} {cfg_f : Config Var}
      (h : ProgStep c σ oc' σ') (hrest : ClosedTrace (oc', σ') cfg_f) :
      ClosedTrace (some c, σ) cfg_f

/-- Every closed-system execution lifts to an Aczel trace with zero `env` steps, hence satisfies
`EnvAssumes R` for ANY rely relation `R` (even `fun _ _ => False` or `Eq`). -/
theorem closedTrace_to_rgTrace {Var : Type} [DecidableEq Var]
    {cfg₀ cfg_f : Config Var} (h : ClosedTrace cfg₀ cfg_f) :
    ∃ tr : List (TraceEvent Var),
      RGTrace cfg₀ tr cfg_f ∧ EnvAssumes (fun _ _ => False) tr := by
  induction h with
  | nil cfg => exact ⟨[], .nil cfg, envAssumes_nil _⟩
  | step hps _ ih =>
    rcases ih with ⟨tr, htr, hEnv⟩
    exact ⟨(.prog, _, _) :: tr, .cons (.prog hps) htr, envAssumes_cons_prog.mpr hEnv⟩

/-- Scheduling directive for the computable Aczel trace simulator `execTrace`. -/
inductive SchedChoice (Var : Type) : Type where
  | left : SchedChoice Var
  | right : SchedChoice Var
  | env : State Var → SchedChoice Var

/-- Computable single program step choosing left/right branches inside `par` according to `goLeft`. -/
def execProgStep {Var : Type} [DecidableEq Var] (goLeft : Bool) :
    Cmd Var → State Var → Option (Option (Cmd Var) × State Var)
  | .skip, σ => some (none, σ)
  | .assign x e, σ => some (none, updateState σ x (e.eval σ))
  | .cas x exp des res, σ => some (none, casUpdate x exp des res σ)
  | .await b f, σ => if b.eval σ then some (none, f σ) else none
  | .seq c₁ c₂, σ =>
      match execProgStep goLeft c₁ σ with
      | none => none
      | some (none, σ') => some (some c₂, σ')
      | some (some c₁', σ') => some (some (.seq c₁' c₂), σ')
  | .if_ b c₁ c₂, σ => some (some (if b.eval σ then c₁ else c₂), σ)
  | .while_ b c, σ =>
      if b.eval σ then some (some (.seq c (.while_ b c)), σ) else some (none, σ)
  | .par c₁ c₂, σ =>
      if goLeft then
        match execProgStep goLeft c₁ σ with
        | none => none
        | some (none, σ') => some (some c₂, σ')
        | some (some c₁', σ') => some (some (.par c₁' c₂), σ')
      else
        match execProgStep goLeft c₂ σ with
        | none => none
        | some (none, σ') => some (some c₁, σ')
        | some (some c₂', σ') => some (some (.par c₁ c₂'), σ')

/-- Soundness of the computable single-step program evaluator `execProgStep` against `ProgStep`. -/
theorem execProgStep_sound {Var : Type} [DecidableEq Var] (goLeft : Bool)
    (c : Cmd Var) (σ : State Var) (oc' : Option (Cmd Var)) (σ' : State Var)
    (h : execProgStep goLeft c σ = some (oc', σ')) :
    ProgStep c σ oc' σ' := by
  induction c generalizing oc' σ' with
  | skip =>
    simp [execProgStep] at h
    rcases h with ⟨rfl, rfl⟩
    exact .skip σ
  | assign x e =>
    simp [execProgStep] at h
    rcases h with ⟨rfl, rfl⟩
    exact .assign x e σ
  | cas x exp des res =>
    simp [execProgStep] at h
    rcases h with ⟨rfl, rfl⟩
    exact .cas x exp des res σ
  | await b f =>
    simp only [execProgStep] at h
    split at h
    · rename_i hb
      cases h
      exact .await b f σ hb
    · cases h
  | seq c₁ c₂ ih₁ _ =>
    simp only [execProgStep] at h
    cases h₁ : execProgStep goLeft c₁ σ with
    | none => simp [h₁] at h
    | some p =>
      rcases p with ⟨oc₁, σ₁⟩
      cases oc₁ with
      | none =>
        simp [h₁] at h
        rcases h with ⟨rfl, rfl⟩
        exact .seqDone (ih₁ none σ₁ h₁)
      | some c₁' =>
        simp [h₁] at h
        rcases h with ⟨rfl, rfl⟩
        exact .seqCont (ih₁ (some c₁') σ₁ h₁)
  | if_ b c₁ c₂ _ _ =>
    simp only [execProgStep] at h
    cases hb : b.eval σ <;> simp [hb] at h <;> rcases h with ⟨rfl, rfl⟩
    · exact .ifFalse b c₁ c₂ σ hb
    · exact .ifTrue b c₁ c₂ σ hb
  | while_ b c _ =>
    simp only [execProgStep] at h
    cases hb : b.eval σ <;> simp [hb] at h <;> rcases h with ⟨rfl, rfl⟩
    · exact .whileFalse b c σ hb
    · exact .whileTrue b c σ hb
  | par c₁ c₂ ih₁ ih₂ =>
    simp only [execProgStep] at h
    cases goLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h₂ : execProgStep false c₂ σ with
      | none => simp [h₂] at h
      | some p =>
        rcases p with ⟨oc₂, σ₂⟩
        cases oc₂ with
        | none =>
          simp [h₂] at h
          rcases h with ⟨rfl, rfl⟩
          exact .parRightDone (ih₂ none σ₂ h₂)
        | some c₂' =>
          simp [h₂] at h
          rcases h with ⟨rfl, rfl⟩
          exact .parRightCont (ih₂ (some c₂') σ₂ h₂)
    · simp only [↓reduceIte] at h
      cases h₁ : execProgStep true c₁ σ with
      | none => simp [h₁] at h
      | some p =>
        rcases p with ⟨oc₁, σ₁⟩
        cases oc₁ with
        | none =>
          simp [h₁] at h
          rcases h with ⟨rfl, rfl⟩
          exact .parLeftDone (ih₁ none σ₁ h₁)
        | some c₁' =>
          simp [h₁] at h
          rcases h with ⟨rfl, rfl⟩
          exact .parLeftCont (ih₁ (some c₁') σ₁ h₁)

/-- Computable Aczel trace simulator executing a schedule `sched : List (SchedChoice Var)` from
configuration `cfg`, returning the final configuration and recorded trace events if every step
succeeds. -/
def execTrace {Var : Type} [DecidableEq Var] :
    Config Var → List (SchedChoice Var) → Option (Config Var × List (TraceEvent Var))
  | cfg, [] => some (cfg, [])
  | (oc, σ), (.env σ') :: rest =>
      match execTrace (oc, σ') rest with
      | none => none
      | some (cfg_f, tr) => some (cfg_f, (.env, σ, σ') :: tr)
  | (none, _), (.left) :: _ => none
  | (none, _), (.right) :: _ => none
  | (some c, σ), (.left) :: rest =>
      match execProgStep true c σ with
      | none => none
      | some (oc', σ') =>
          match execTrace (oc', σ') rest with
          | none => none
          | some (cfg_f, tr) => some (cfg_f, (.prog, σ, σ') :: tr)
  | (some c, σ), (.right) :: rest =>
      match execProgStep false c σ with
      | none => none
      | some (oc', σ') =>
          match execTrace (oc', σ') rest with
          | none => none
          | some (cfg_f, tr) => some (cfg_f, (.prog, σ, σ') :: tr)

/-- Soundness of the computable Aczel trace simulator `execTrace` against `RGTrace`. -/
theorem execTrace_sound {Var : Type} [DecidableEq Var]
    (cfg : Config Var) (sched : List (SchedChoice Var))
    (cfg_f : Config Var) (tr : List (TraceEvent Var))
    (h : execTrace cfg sched = some (cfg_f, tr)) :
    RGTrace cfg tr cfg_f := by
  induction sched generalizing cfg tr with
  | nil =>
    simp [execTrace] at h
    rcases h with ⟨rfl, rfl⟩
    exact .nil cfg
  | cons ch rest ih =>
    rcases cfg with ⟨oc, σ⟩
    cases ch with
    | env σ' =>
      simp only [execTrace] at h
      cases hr : execTrace (oc, σ') rest with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨cf, tr'⟩
        simp [hr] at h
        rcases h with ⟨rfl, rfl⟩
        exact .cons (.env oc σ σ') (ih (oc, σ') tr' hr)
    | left =>
      cases oc with
      | none => simp [execTrace] at h
      | some c =>
        simp only [execTrace] at h
        cases hs : execProgStep true c σ with
        | none => simp [hs] at h
        | some p₁ =>
          rcases p₁ with ⟨oc', σ'⟩
          simp only [hs] at h
          cases hr : execTrace (oc', σ') rest with
          | none => simp [hr] at h
          | some p₂ =>
            rcases p₂ with ⟨cf, tr'⟩
            simp [hr] at h
            rcases h with ⟨rfl, rfl⟩
            exact .cons (.prog (execProgStep_sound true c σ oc' σ' hs)) (ih (oc', σ') tr' hr)
    | right =>
      cases oc with
      | none => simp [execTrace] at h
      | some c =>
        simp only [execTrace] at h
        cases hs : execProgStep false c σ with
        | none => simp [hs] at h
        | some p₁ =>
          rcases p₁ with ⟨oc', σ'⟩
          simp only [hs] at h
          cases hr : execTrace (oc', σ') rest with
          | none => simp [hr] at h
          | some p₂ =>
            rcases p₂ with ⟨cf, tr'⟩
            simp [hr] at h
            rcases h with ⟨rfl, rfl⟩
            exact .cons (.prog (execProgStep_sound false c σ oc' σ' hs)) (ih (oc', σ') tr' hr)

end PNP.Jones83RelyGuaranteeSemCore
