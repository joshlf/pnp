/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lamport94ActionStutterCore

/-!
# TLA Temporal Formulas, Fairness (`WF`/`SF`), Deductive Rules (`INV1`/`WF1`/`SF1`), and Leads-To Lattice

This module formalizes the syntactic temporal logic, fairness operators, and deductive proof
system of Leslie Lamport, *"The temporal logic of actions"*, *ACM Transactions on Programming
Languages and Systems* **16**(3):872–923 (May 1994, `doi:10.1145/177492.177726`, Sections 3–5,
Figures 4–5).

## Contents

1. **Syntactic TLA Formulas (`TLAForm S`) & Canonical Specifications (`TLASpec S V`):**
   - Primitive constructors: state predicates (`statePred`), boxed stuttering actions
     (`boxAction` for `□[A]_f`), negation (`not`), conjunction (`and`), and `always` (`□`).
   - Derived syntactic forms: `or`, `imp`, `iff`, `eventually` (`◇`), `diaAction` (`◇⟨A⟩_f`),
     `infOften` (`□◇`), `evAlways` (`◇□`), `leadsTo` (`φ ↝ ψ`), `enabled` (`Enabled A`),
     weak fairness `wf` (`WF_f(A)`), strong fairness `sf` (`SF_f(A)`), and finite conjunctions
     `andList`.
   - Exact semantic equivalences for weak and strong fairness in both disjunctive and implicational
     forms:
     - `WF_f(A) ↔ □◇⟨A⟩_f ∨ □◇¬Enabled ⟨A⟩_f ↔ (◇□Enabled ⟨A⟩_f → □◇⟨A⟩_f)`,
     - `SF_f(A) ↔ □◇⟨A⟩_f ∨ ◇□¬Enabled ⟨A⟩_f ↔ (□◇Enabled ⟨A⟩_f → □◇⟨A⟩_f)`.
2. **Fundamental Theorem of TLA Syntax (`tla_stutter_invariant`):**
   - Structural induction proving that EVERY syntactic `TLAForm S` (and every canonical
     `TLASpec S V`) denotes a stuttering-invariant temporal property (`StutterInv φ.eval`).
3. **Complete TLA Deductive Proof Rules (Lamport 1994 Figure 5):**
   - Simple temporal logic rules `STL1`–`STL6` and action rules `TLA1`, `TLA2`.
   - **`INV1` & `INV2`:** Step-inductive invariance (`I ∧ [N]_f → I'` yields `I ∧ □[N]_f ⊨ □I`)
     and action strengthening (`□I ∧ □[N]_f ⊨ □[N ∧ I ∧ I']_f`).
   - **`WF1` (Weak Fairness Leads-To):** `P ∧ [N]_f → P' ∨ Q'`, `P ∧ ⟨N ∧ A⟩_f → Q'`,
     `P → Enabled ⟨A⟩_f` yield `□[N]_f ∧ WF_f(A) ⊨ P ↝ Q`.
   - **`SF1` (Strong Fairness Leads-To):** `P ∧ [N]_f → P' ∨ Q'`, `P ∧ ⟨N ∧ A⟩_f → Q'`,
     `□P ∧ □[N]_f ∧ □F ⊨ ◇Enabled ⟨A⟩_f` yield `□[N]_f ∧ SF_f(A) ∧ □F ⊨ P ↝ Q` (together with
     the general suffix-closed version `sf1_suffix_closed`).
   - **Leads-To Lattice:** Reflexivity, implication, transitivity, disjunction, existential
     quantification, and **Well-Founded Induction (`leadsTo_wf_induction`,
     `tla_leadsTo_wf_induction`, `tla_leadsTo_nat_induction`)**.
   - **Fairness Algebra:** `SF_f(A) ⊨ WF_f(A)` (`tla_sf_entails_wf`), suffix closure of `WF`/`SF`,
     and invariant-strengthening lemmas for fairness.

## Prior-Art Credit

Credits Leslie Lamport (1994 TOPLAS, `doi:10.1145/177492.177726`; 2002 *Specifying Systems*),
Chandy & Misra (1988 *UNITY* leads-to lattice), Abadi & Lamport (1991, 1995), Stephan Merz
(Isabelle/HOL `HOL-TLA`), and prior Coq/Lean mechanizations of TLA deductive rules.
-/

namespace PNP.Lamport94TLAFormulaFairnessCore

open PNP.Lamport94ActionStutterCore

universe u v

/-! ## Section 1: Syntactic TLA Temporal Formulas and Fairness Operators -/

/-- Deep-embedded syntactic TLA temporal formulas over state space `S` (Lamport 1994 Fig. 4).
By construction, every action occurs only inside the stuttering-bracketed form `□[A]_f`. -/
inductive TLAForm (S : Type u) : Type (u + 1) where
  -- A state predicate evaluated at the initial state of a behavior.
  | statePred (P : StatePred S) : TLAForm S
  -- A boxed stuttering action `□[A]_f` for an observation function `f : S → V`.
  | boxAction {V : Type u} (A : Action S) (f : S → V) : TLAForm S
  -- Temporal negation `¬φ`.
  | not (φ : TLAForm S) : TLAForm S
  -- Temporal conjunction `φ ∧ ψ`.
  | and (φ ψ : TLAForm S) : TLAForm S
  -- Temporal necessity `□φ`.
  | always (φ : TLAForm S) : TLAForm S

namespace TLAForm

/-- Derived truth constant `⊤` as a `TLAForm`. -/
def top {S : Type u} : TLAForm S := .statePred (fun _ => True)

/-- Derived falsity constant `⊥` as a `TLAForm`. -/
def bot {S : Type u} : TLAForm S := .statePred (fun _ => False)

/-- Derived disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def or {S : Type u} (φ ψ : TLAForm S) : TLAForm S :=
  .not (.and (.not φ) (.not ψ))

/-- Derived implication `φ → ψ := ¬φ ∨ ψ`. -/
def imp {S : Type u} (φ ψ : TLAForm S) : TLAForm S :=
  .or (.not φ) ψ

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff {S : Type u} (φ ψ : TLAForm S) : TLAForm S :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Derived eventuality `◇φ := ¬□¬φ`. -/
def eventually {S : Type u} (φ : TLAForm S) : TLAForm S :=
  .not (.always (.not φ))

/-- Derived non-stuttering action eventuality `◇⟨A⟩_f := ¬□[¬A]_f` (Lamport §2.3). -/
def diaAction {S : Type u} {V : Type u} (A : Action S) (f : S → V) : TLAForm S :=
  .not (.boxAction (fun s t => ¬ A s t) f)

/-- Derived infinitely-often operator `□◇φ`. -/
def infOften {S : Type u} (φ : TLAForm S) : TLAForm S :=
  .always (.eventually φ)

/-- Derived eventually-always operator `◇□φ`. -/
def evAlways {S : Type u} (φ : TLAForm S) : TLAForm S :=
  .eventually (.always φ)

/-- Derived leads-to operator `φ ↝ ψ := □(φ → ◇ψ)` (Lamport §5). -/
def leadsTo {S : Type u} (φ ψ : TLAForm S) : TLAForm S :=
  .always (.imp φ (.eventually ψ))

/-- State predicate `ENABLED A` embedded as a `TLAForm`. -/
def enabled {S : Type u} (A : Action S) : TLAForm S :=
  .statePred (Enabled A)

/-- Lamport's Weak Fairness formula `WF_f(A) := □◇⟨A⟩_f ∨ □◇¬Enabled ⟨A⟩_f` (Lamport §4.2). -/
def wf {S : Type u} {V : Type u} (A : Action S) (f : S → V) : TLAForm S :=
  .or (.always (.diaAction A f)) (.infOften (.not (.enabled (angleAction A f))))

/-- Lamport's Strong Fairness formula `SF_f(A) := □◇⟨A⟩_f ∨ ◇□¬Enabled ⟨A⟩_f` (Lamport §4.2). -/
def sf {S : Type u} {V : Type u} (A : Action S) (f : S → V) : TLAForm S :=
  .or (.always (.diaAction A f)) (.evAlways (.not (.enabled (angleAction A f))))

/-- Finite conjunction of a list of TLA formulas. -/
def andList {S : Type u} : List (TLAForm S) → TLAForm S
  | [] => .top
  | φ :: rest => .and φ (andList rest)

/-- Denotational semantics mapping every syntactic `TLAForm S` to a `TemporalProp S`. -/
def eval {S : Type u} : TLAForm S → TemporalProp S
  | .statePred P => liftPred P
  | .boxAction A f => BoxAction A f
  | .not φ => TNot (eval φ)
  | .and φ ψ => TAnd (eval φ) (eval ψ)
  | .always φ => Always (eval φ)

/-- Evaluation of `top`. -/
@[simp] theorem eval_top {S : Type u} (σ : Behavior S) : (top : TLAForm S).eval σ ↔ True :=
  Iff.rfl

/-- Evaluation of `bot`. -/
@[simp] theorem eval_bot {S : Type u} (σ : Behavior S) : (bot : TLAForm S).eval σ ↔ False :=
  Iff.rfl

/-- Evaluation of `statePred`. -/
@[simp] theorem eval_statePred {S : Type u} (P : StatePred S) (σ : Behavior S) :
    (statePred P).eval σ ↔ P (σ 0) :=
  Iff.rfl

/-- Evaluation of `boxAction`. -/
@[simp] theorem eval_boxAction {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (boxAction A f).eval σ ↔ BoxAction A f σ :=
  Iff.rfl

/-- Evaluation of `not`. -/
@[simp] theorem eval_not {S : Type u} (φ : TLAForm S) (σ : Behavior S) :
    (not φ).eval σ ↔ ¬ φ.eval σ :=
  Iff.rfl

/-- Evaluation of `and`. -/
@[simp] theorem eval_and {S : Type u} (φ ψ : TLAForm S) (σ : Behavior S) :
    (and φ ψ).eval σ ↔ φ.eval σ ∧ ψ.eval σ :=
  Iff.rfl

/-- Evaluation of `always`. -/
@[simp] theorem eval_always {S : Type u} (φ : TLAForm S) (σ : Behavior S) :
    (always φ).eval σ ↔ Always φ.eval σ :=
  Iff.rfl

/-- Evaluation of derived disjunction `or`. -/
@[simp] theorem eval_or {S : Type u} (φ ψ : TLAForm S) (σ : Behavior S) :
    (or φ ψ).eval σ ↔ φ.eval σ ∨ ψ.eval σ := by
  simp only [or, eval, TNot, TAnd]
  constructor
  · intro h
    by_cases hφ : φ.eval σ
    · exact Or.inl hφ
    · right
      exact Classical.byContradiction fun hψ => h ⟨hφ, hψ⟩
  · rintro (hφ | hψ) ⟨hnφ, hnψ⟩
    · exact hnφ hφ
    · exact hnψ hψ

/-- Evaluation of derived implication `imp`. -/
@[simp] theorem eval_imp {S : Type u} (φ ψ : TLAForm S) (σ : Behavior S) :
    (imp φ ψ).eval σ ↔ (φ.eval σ → ψ.eval σ) := by
  simp only [imp, eval_or, eval_not]
  constructor
  · rintro (hnφ | hψ) hφ
    · exact False.elim (hnφ hφ)
    · exact hψ
  · intro h
    by_cases hφ : φ.eval σ
    · exact Or.inr (h hφ)
    · exact Or.inl hφ

/-- Evaluation of derived biconditional `iff`. -/
@[simp] theorem eval_iff {S : Type u} (φ ψ : TLAForm S) (σ : Behavior S) :
    (iff φ ψ).eval σ ↔ (φ.eval σ ↔ ψ.eval σ) := by
  simp only [iff, eval_and, eval_imp, iff_iff_implies_and_implies]

/-- Evaluation of derived eventuality `eventually`. -/
@[simp] theorem eval_eventually {S : Type u} (φ : TLAForm S) (σ : Behavior S) :
    (eventually φ).eval σ ↔ Eventually φ.eval σ := by
  simp only [eventually, eval_not, eval_always, not_always_iff_eventually_not]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Classical.byContradiction hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun h => h hk⟩

/-- Evaluation of derived non-stuttering action eventuality `diaAction`. -/
@[simp] theorem eval_diaAction {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (diaAction A f).eval σ ↔ DiaAction A f σ := by
  simp only [diaAction, eval_not, eval_boxAction]
  rw [← not_diaAction_iff_boxAction_not]
  exact Classical.not_not

/-- Evaluation of `infOften`. -/
@[simp] theorem eval_infOften {S : Type u} (φ : TLAForm S) (σ : Behavior S) :
    (infOften φ).eval σ ↔ InfOften φ.eval σ := by
  simp only [infOften, eval_always, Always, InfOften, eval_eventually]

/-- Evaluation of `evAlways`. -/
@[simp] theorem eval_evAlways {S : Type u} (φ : TLAForm S) (σ : Behavior S) :
    (evAlways φ).eval σ ↔ EvAlways φ.eval σ := by
  simp only [evAlways, eval_eventually, EvAlways]
  rfl

/-- Evaluation of `leadsTo`. -/
@[simp] theorem eval_leadsTo {S : Type u} (φ ψ : TLAForm S) (σ : Behavior S) :
    (leadsTo φ ψ).eval σ ↔ LeadsTo φ.eval ψ.eval σ := by
  simp only [leadsTo, eval_always, Always, LeadsTo, TImp, eval_imp, eval_eventually]

/-- Evaluation of `enabled`. -/
@[simp] theorem eval_enabled {S : Type u} (A : Action S) (σ : Behavior S) :
    (enabled A).eval σ ↔ Enabled A (σ 0) :=
  Iff.rfl

/-- Evaluation of `andList`. -/
theorem eval_andList {S : Type u} (fs : List (TLAForm S)) (σ : Behavior S) :
    (andList fs).eval σ ↔ ∀ φ ∈ fs, φ.eval σ := by
  induction fs with
  | nil => simp [andList]
  | cons φ rest ih =>
    simp only [andList, eval_and, ih, List.mem_cons]
    constructor
    · rintro ⟨hφ, hrest⟩ ψ (rfl | hmem)
      · exact hφ
      · exact hrest ψ hmem
    · intro h
      exact ⟨h φ (Or.inl rfl), fun ψ hmem => h ψ (Or.inr hmem)⟩

/-- Disjunctive semantics of Weak Fairness:
`WF_f(A) σ ↔ □◇⟨A⟩_f σ ∨ □◇¬Enabled ⟨A⟩_f σ`. -/
theorem wf_eval_iff {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (wf A f).eval σ ↔
      InfOften (actionStep (angleAction A f)) σ ∨
      InfOften (TNot (liftPred (Enabled (angleAction A f)))) σ := by
  simp only [wf, eval_or, eval_always, eval_infOften]
  constructor
  · rintro (h | h)
    · left
      intro k
      exact (eval_diaAction A f (suffix σ k)).mp (h k)
    · right
      exact h
  · rintro (h | h)
    · left
      intro k
      exact (eval_diaAction A f (suffix σ k)).mpr (h k)
    · right
      exact h

/-- Implicational semantics of Weak Fairness (Lamport §4.2):
`WF_f(A) σ ↔ (◇□Enabled ⟨A⟩_f σ → □◇⟨A⟩_f σ)`. -/
theorem wf_eval_iff_imp {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (wf A f).eval σ ↔
      (EvAlways (liftPred (Enabled (angleAction A f))) σ →
        InfOften (actionStep (angleAction A f)) σ) := by
  rw [wf_eval_iff, ← not_evAlways_iff_infOften_not]
  constructor
  · rintro (hact | hnot) hev
    · exact hact
    · exact False.elim (hnot hev)
  · intro himp
    by_cases hev : EvAlways (liftPred (Enabled (angleAction A f))) σ
    · exact Or.inl (himp hev)
    · exact Or.inr hev

/-- Disjunctive semantics of Strong Fairness:
`SF_f(A) σ ↔ □◇⟨A⟩_f σ ∨ ◇□¬Enabled ⟨A⟩_f σ`. -/
theorem sf_eval_iff {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (sf A f).eval σ ↔
      InfOften (actionStep (angleAction A f)) σ ∨
      EvAlways (TNot (liftPred (Enabled (angleAction A f)))) σ := by
  simp only [sf, eval_or, eval_always, eval_evAlways]
  constructor
  · rintro (h | h)
    · left
      intro k
      exact (eval_diaAction A f (suffix σ k)).mp (h k)
    · right
      exact h
  · rintro (h | h)
    · left
      intro k
      exact (eval_diaAction A f (suffix σ k)).mpr (h k)
    · right
      exact h

/-- Implicational semantics of Strong Fairness (Lamport §4.2):
`SF_f(A) σ ↔ (□◇Enabled ⟨A⟩_f σ → □◇⟨A⟩_f σ)`. -/
theorem sf_eval_iff_imp {S : Type u} {V : Type u}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    (sf A f).eval σ ↔
      (InfOften (liftPred (Enabled (angleAction A f))) σ →
        InfOften (actionStep (angleAction A f)) σ) := by
  rw [sf_eval_iff, ← not_infOften_iff_evAlways_not]
  constructor
  · rintro (hact | hnot) hinf
    · exact hact
    · exact False.elim (hnot hinf)
  · intro himp
    by_cases hinf : InfOften (liftPred (Enabled (angleAction A f))) σ
    · exact Or.inl (himp hinf)
    · exact Or.inr hinf

end TLAForm

/-! ## Section 2: Fundamental Theorem — Every Syntactic TLA Formula Is Stuttering-Invariant -/

/-- **Fundamental Theorem of TLA Syntax (Lamport 1994 §3):** Every syntactic TLA formula
`φ : TLAForm S` — including `□[A]_f`, `◇⟨A⟩_f`, `WF_f(A)`, `SF_f(A)`, and `φ ↝ ψ` — denotes a
stuttering-invariant temporal property. -/
theorem tla_stutter_invariant {S : Type u} (φ : TLAForm S) : StutterInv φ.eval := by
  induction φ with
  | statePred P => exact stutterInv_liftPred P
  | boxAction A f => exact stutterInv_boxAction A f
  | not ψ ih => exact stutterInv_tnot ih
  | and ψ χ ihψ ihχ => exact stutterInv_tand ihψ ihχ
  | always ψ ih => exact stutterInv_always ih

/-- Canonical TLA specification `Init ∧ □[Next]_vars ∧ ⋀ WF_vars(A) ∧ ⋀ SF_vars(B)`
(Lamport 1994 §4.3). -/
structure TLASpec (S : Type u) (V : Type u) where
  -- Initial state predicate `Init`.
  init : StatePred S
  -- Next-state transition relation `Next`.
  next : Action S
  -- State observation tuple `vars : S → V` governing stuttering `[Next]_vars`.
  vars : S → V
  -- List of weakly fair subactions `WF_vars(A)`.
  weakFair : List (Action S)
  -- List of strongly fair subactions `SF_vars(B)`.
  strongFair : List (Action S)

/-- Compiles a canonical `TLASpec` into a single syntactic `TLAForm S`. -/
def TLASpec.toForm {S : Type u} {V : Type u} (spec : TLASpec S V) : TLAForm S :=
  .and (.statePred spec.init)
    (.and (.boxAction spec.next spec.vars)
      (.and (TLAForm.andList (spec.weakFair.map (fun A => TLAForm.wf A spec.vars)))
            (TLAForm.andList (spec.strongFair.map (fun B => TLAForm.sf B spec.vars)))))

/-- Unfolded evaluation characterization of a canonical `TLASpec`. -/
theorem TLASpec.eval_toForm {S : Type u} {V : Type u}
    (spec : TLASpec S V) (σ : Behavior S) :
    spec.toForm.eval σ ↔
      spec.init (σ 0) ∧
      BoxAction spec.next spec.vars σ ∧
      (∀ A ∈ spec.weakFair, (TLAForm.wf A spec.vars).eval σ) ∧
      (∀ B ∈ spec.strongFair, (TLAForm.sf B spec.vars).eval σ) := by
  simp only [TLASpec.toForm, TLAForm.eval_and, TLAForm.eval_statePred, TLAForm.eval_boxAction,
    TLAForm.eval_andList, List.mem_map]
  constructor
  · rintro ⟨hI, hN, hWF, hSF⟩
    exact ⟨hI, hN,
      fun A hA => hWF _ ⟨A, hA, rfl⟩,
      fun B hB => hSF _ ⟨B, hB, rfl⟩⟩
  · rintro ⟨hI, hN, hWF, hSF⟩
    exact ⟨hI, hN,
      by rintro _ ⟨A, hA, rfl⟩; exact hWF A hA,
      by rintro _ ⟨B, hB, rfl⟩; exact hSF B hB⟩

/-- Every canonical TLA specification is stuttering-invariant. -/
theorem tlaSpec_stutter_invariant {S : Type u} {V : Type u} (spec : TLASpec S V) :
    StutterInv spec.toForm.eval :=
  tla_stutter_invariant spec.toForm

/-! ## Section 3: Validity, Entailment, and Simple Temporal Logic Rules (`STL1`–`STL6`, `TLA1`–`TLA2`) -/

/-- Semantic validity `⊨ φ`: `φ` holds on every infinite behavior over `S`. -/
def TLAValid {S : Type u} (φ : TLAForm S) : Prop :=
  ∀ σ : Behavior S, φ.eval σ

/-- Semantic entailment `φ ⊨ ψ`: every behavior satisfying `φ` also satisfies `ψ`. -/
def TLAEntails {S : Type u} (φ ψ : TLAForm S) : Prop :=
  ∀ σ : Behavior S, φ.eval σ → ψ.eval σ

/-- Entailment `φ ⊨ ψ` is equivalent to validity of `φ → ψ`. -/
theorem tlaEntails_iff_valid_imp {S : Type u} (φ ψ : TLAForm S) :
    TLAEntails φ ψ ↔ TLAValid (.imp φ ψ) := by
  simp [TLAEntails, TLAValid]

/-- Reflexivity of TLA entailment. -/
theorem tlaEntails_refl {S : Type u} (φ : TLAForm S) : TLAEntails φ φ :=
  fun _ h => h

/-- Transitivity of TLA entailment. -/
theorem tlaEntails_trans {S : Type u} {φ ψ χ : TLAForm S}
    (h₁ : TLAEntails φ ψ) (h₂ : TLAEntails ψ χ) : TLAEntails φ χ :=
  fun σ h => h₂ σ (h₁ σ h)

/-- Lamport Fig. 5 `STL1` (Generalization): if `⊨ φ`, then `⊨ □φ`. -/
theorem tla_stl1 {S : Type u} {φ : TLAForm S} (h : TLAValid φ) : TLAValid (.always φ) :=
  fun σ k => h (suffix σ k)

/-- Lamport Fig. 5 `STL2` (Reflexivity of `□`): `□φ ⊨ φ`. -/
theorem tla_stl2 {S : Type u} (φ : TLAForm S) : TLAEntails (.always φ) φ :=
  fun _ h => always_imp_self h

/-- Lamport Fig. 5 `STL3` (Idempotence of `□`): `⊨ □□φ ↔ □φ`. -/
theorem tla_stl3 {S : Type u} (φ : TLAForm S) :
    TLAValid (.iff (.always (.always φ)) (.always φ)) :=
  fun σ => (TLAForm.eval_iff _ _ σ).mpr (always_idem φ.eval σ)

/-- Lamport Fig. 5 `STL4` (Monotonicity of `□`): `(φ ⊨ ψ) → (□φ ⊨ □ψ)`. -/
theorem tla_stl4 {S : Type u} {φ ψ : TLAForm S} (h : TLAEntails φ ψ) :
    TLAEntails (.always φ) (.always ψ) :=
  fun _ hφ => always_mono h hφ

/-- Lamport Fig. 5 `STL5` (Conjunction distribution of `□`): `⊨ □(φ ∧ ψ) ↔ □φ ∧ □ψ`. -/
theorem tla_stl5 {S : Type u} (φ ψ : TLAForm S) :
    TLAValid (.iff (.always (.and φ ψ)) (.and (.always φ) (.always ψ))) :=
  fun σ => (TLAForm.eval_iff _ _ σ).mpr (always_and φ.eval ψ.eval σ)

/-- Lamport Fig. 5 `STL6` (Conjunction distribution of `◇□`): `⊨ ◇□(φ ∧ ψ) ↔ ◇□φ ∧ ◇□ψ`. -/
theorem tla_stl6 {S : Type u} (φ ψ : TLAForm S) :
    TLAValid (.iff (.evAlways (.and φ ψ)) (.and (.evAlways φ) (.evAlways ψ))) := by
  intro σ
  rw [TLAForm.eval_iff, TLAForm.eval_evAlways, TLAForm.eval_and,
      TLAForm.eval_evAlways, TLAForm.eval_evAlways]
  exact evAlways_and φ.eval ψ.eval σ

/-- Lamport Fig. 5 `TLA2` (Action Implication): if `[A]_f → [B]_g` pointwise on all steps,
then `□[A]_f ⊨ □[B]_g`. -/
theorem tla_tla2 {S : Type u} {V W : Type u}
    {A B : Action S} {f : S → V} {g : S → W}
    (hstep : ∀ s t, stutterAction A f s t → stutterAction B g s t) :
    TLAEntails (.boxAction A f) (.boxAction B g) := by
  intro σ hA
  rw [TLAForm.eval_boxAction, boxAction_iff] at hA ⊢
  intro k
  exact hstep (σ k) (σ (k + 1)) (hA k)

/-! ## Section 4: Invariance Rules (`INV1` and `INV2`) -/

/-- Semantic **`INV1` (Lamport 1994 Fig. 5):** if `I` is preserved by every `[N]_f` step,
then `I ∧ □[N]_f` implies `□I`. -/
theorem inv1 {S : Type u} {V : Type v} {I : StatePred S} {N : Action S} {f : S → V}
    (hstep : ∀ s t, I s → stutterAction N f s t → I t)
    {σ : Behavior S} (hInit : liftPred I σ) (hBox : BoxAction N f σ) :
    Always (liftPred I) σ := by
  rw [boxAction_iff] at hBox
  intro k
  change I (σ (0 + k))
  rw [Nat.zero_add]
  induction k with
  | zero => exact hInit
  | succ k ih => exact hstep (σ k) (σ (k + 1)) ih (hBox k)

/-- Syntactic **`INV1` (Lamport 1994 Fig. 5):**
`(∀ s t, I s → [N]_f s t → I t) → (I ∧ □[N]_f ⊨ □I)`. -/
theorem tla_inv1 {S : Type u} {V : Type u} {I : StatePred S} {N : Action S} {f : S → V}
    (hstep : ∀ s t, I s → stutterAction N f s t → I t) :
    TLAEntails (.and (.statePred I) (.boxAction N f)) (.always (.statePred I)) := by
  intro σ ⟨hI, hN⟩
  exact inv1 hstep hI hN

/-- **`INV1` specialization when `I` depends only on the state function `f`:**
stuttering steps `f t = f s` preserve `I` automatically, leaving only `I ∧ N → I'`. -/
theorem tla_inv1_of_state_fn {S : Type u} {V : Type u} {I : StatePred S} {N : Action S} {f : S → V}
    (hdep : ∀ s t, f t = f s → I s → I t)
    (hN : ∀ s t, I s → N s t → I t) :
    TLAEntails (.and (.statePred I) (.boxAction N f)) (.always (.statePred I)) := by
  refine tla_inv1 fun s t hI hst => ?_
  rcases hst with hact | heq
  · exact hN s t hI hact
  · exact hdep s t heq hI

/-- Semantic **`INV2` (Lamport 1994 Fig. 5):** `□I ∧ □[N]_f` strengthens the action to
`□[N ∧ I ∧ I']_f`. -/
theorem inv2 {S : Type u} {V : Type v} {I : StatePred S} {N : Action S} {f : S → V}
    {σ : Behavior S} (hI : Always (liftPred I) σ) (hBox : BoxAction N f σ) :
    BoxAction (fun s t => N s t ∧ I s ∧ I t) f σ := by
  rw [boxAction_iff] at hBox ⊢
  intro k
  have hIk : I (σ k) := by simpa [Always, liftPred, suffix] using hI k
  have hIk1 : I (σ (k + 1)) := by simpa [Always, liftPred, suffix] using hI (k + 1)
  rcases hBox k with hN | heq
  · exact Or.inl ⟨hN, hIk, hIk1⟩
  · exact Or.inr heq

/-- Syntactic **`INV2` (Lamport 1994 Fig. 5):**
`□I ∧ □[N]_f ⊨ □[N ∧ I ∧ I']_f`. -/
theorem tla_inv2 {S : Type u} {V : Type u} (I : StatePred S) (N : Action S) (f : S → V) :
    TLAEntails (.and (.always (.statePred I)) (.boxAction N f))
               (.boxAction (fun s t => N s t ∧ I s ∧ I t) f) :=
  fun _ ⟨hI, hN⟩ => inv2 hI hN

/-- Lamport Fig. 5 `TLA1` (State-Predicate Characterization of `□P`): if `f t = f s` preserves
`P`, then `P ∧ □[P → P']_f ⊨ □P`. -/
theorem tla_tla1 {S : Type u} {V : Type u} {P : StatePred S} {f : S → V}
    (hdep : ∀ s t, f t = f s → P s → P t) :
    TLAEntails (.and (.statePred P) (.boxAction (fun s t => P s → P t) f))
               (.always (.statePred P)) :=
  tla_inv1_of_state_fn hdep (fun _ _ hP hImp => hImp hP)

/-! ## Section 5: Fairness Leads-To Proof Rules (`WF1` and `SF1`) -/

/-- Semantic **`WF1` (Lamport 1994 Fig. 5):**
If:
1. `P ∧ [N]_f → P' ∨ Q'`,
2. `P ∧ ⟨N ∧ A⟩_f → Q'`,
3. `P → Enabled ⟨A⟩_f`,
then `□[N]_f ∧ WF_f(A)` implies `P ↝ Q`. -/
theorem wf1 {S : Type u} {V : Type u}
    {P Q : StatePred S} {N A : Action S} {f : S → V}
    (h1 : ∀ s t, P s → stutterAction N f s t → P t ∨ Q t)
    (h2 : ∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t)
    (h3 : ∀ s, P s → Enabled (angleAction A f) s)
    {σ : Behavior S} (hN : BoxAction N f σ) (hWF : (TLAForm.wf A f).eval σ) :
    LeadsTo (liftPred P) (liftPred Q) σ := by
  rw [boxAction_iff] at hN
  rw [TLAForm.wf_eval_iff_imp] at hWF
  intro k hPk
  have hPk' : P (σ k) := by simpa [liftPred, suffix] using hPk
  -- Prove `∃ d, Q (σ (d + k))` by contradiction.
  by_contra hnoQ
  have hnoQ' : ∀ j, k ≤ j → ¬ Q (σ j) := by
    intro j hkj hQj
    apply hnoQ
    refine ⟨j - k, ?_⟩
    simpa [liftPred, suffix, Nat.sub_add_cancel hkj] using hQj
  -- By induction, `P (σ j)` holds for every `j ≥ k`.
  have hP_all : ∀ j, k ≤ j → P (σ j) := by
    intro j hkj
    have hdiff : ∀ d, P (σ (k + d)) := by
      intro d
      induction d with
      | zero => simpa using hPk'
      | succ d ih =>
        have hstep := h1 (σ (k + d)) (σ (k + d + 1)) ih (hN (k + d))
        rcases hstep with hPnext | hQnext
        · exact hPnext
        · exact False.elim (hnoQ' (k + d + 1) (by omega) hQnext)
    simpa [Nat.add_sub_cancel' hkj] using hdiff (j - k)
  -- Hence `Enabled ⟨A⟩_f` holds forever from `k` onward (`◇□Enabled ⟨A⟩_f`).
  have hev : EvAlways (liftPred (Enabled (angleAction A f))) σ := by
    rw [evAlways_iff]
    exact ⟨k, fun j hkj => by simpa [liftPred, suffix] using h3 (σ j) (hP_all j hkj)⟩
  -- Weak fairness triggers an `⟨A⟩_f` step at some `j ≥ k`.
  have hinf := hWF hev
  rw [infOften_iff] at hinf
  obtain ⟨j, hkj, hstepA⟩ := hinf k
  have hstepA' : angleAction A f (σ j) (σ (j + 1)) := by
    simpa [actionStep, suffix, Nat.add_comm] using hstepA
  have hNA := stutterAction_and_angleAction (hN j) hstepA'
  have hQj1 : Q (σ (j + 1)) := h2 (σ j) (σ (j + 1)) (hP_all j hkj) hNA
  exact hnoQ' (j + 1) (by omega) hQj1

/-- Syntactic **`WF1` (Lamport 1994 Fig. 5):**
`□[N]_f ∧ WF_f(A) ⊨ P ↝ Q`. -/
theorem tla_wf1 {S : Type u} {V : Type u}
    {P Q : StatePred S} {N A : Action S} {f : S → V}
    (h1 : ∀ s t, P s → stutterAction N f s t → P t ∨ Q t)
    (h2 : ∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t)
    (h3 : ∀ s, P s → Enabled (angleAction A f) s) :
    TLAEntails (.and (.boxAction N f) (.wf A f))
               (.leadsTo (.statePred P) (.statePred Q)) := by
  intro σ ⟨hN, hWF⟩
  rw [TLAForm.eval_leadsTo]
  exact wf1 h1 h2 h3 hN hWF

/-- Semantic **`SF1` (general suffix-closed helper `F`, Lamport 1994 Fig. 5):**
If:
1. `P ∧ [N]_f → P' ∨ Q'`,
2. `P ∧ ⟨N ∧ A⟩_f → Q'`,
3. `F` is suffix-closed (`F σ → ∀ m, F (suffix σ m)`), and
4. `□P ∧ □[N]_f ∧ F ⊨ ◇Enabled ⟨A⟩_f`,
then `□[N]_f ∧ SF_f(A) ∧ F` implies `P ↝ Q`. -/
theorem sf1_suffix_closed {S : Type u} {V : Type u}
    {P Q : StatePred S} {N A : Action S} {f : S → V} {F : TemporalProp S}
    (h1 : ∀ s t, P s → stutterAction N f s t → P t ∨ Q t)
    (h2 : ∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t)
    (hF_suf : ∀ τ m, F τ → F (suffix τ m))
    (h3 : ∀ τ, Always (liftPred P) τ → BoxAction N f τ → F τ →
               Eventually (liftPred (Enabled (angleAction A f))) τ)
    {σ : Behavior S} (hN : BoxAction N f σ) (hSF : (TLAForm.sf A f).eval σ) (hF : F σ) :
    LeadsTo (liftPred P) (liftPred Q) σ := by
  have hN_steps : ∀ n, stutterAction N f (σ n) (σ (n + 1)) := (boxAction_iff N f σ).mp hN
  rw [TLAForm.sf_eval_iff_imp] at hSF
  intro k hPk
  have hPk' : P (σ k) := by simpa [liftPred, suffix] using hPk
  by_contra hnoQ
  have hnoQ' : ∀ j, k ≤ j → ¬ Q (σ j) := by
    intro j hkj hQj
    apply hnoQ
    refine ⟨j - k, ?_⟩
    simpa [liftPred, suffix, Nat.sub_add_cancel hkj] using hQj
  have hP_all : ∀ j, k ≤ j → P (σ j) := by
    intro j hkj
    have hdiff : ∀ d, P (σ (k + d)) := by
      intro d
      induction d with
      | zero => simpa using hPk'
      | succ d ih =>
        have hstep := h1 (σ (k + d)) (σ (k + d + 1)) ih (hN_steps (k + d))
        rcases hstep with hPnext | hQnext
        · exact hPnext
        · exact False.elim (hnoQ' (k + d + 1) (by omega) hQnext)
    simpa [Nat.add_sub_cancel' hkj] using hdiff (j - k)
  -- Show `□◇Enabled ⟨A⟩_f` holds on `σ` by applying `h3` to every suffix `suffix σ (max n k)`.
  have hinfEn : InfOften (liftPred (Enabled (angleAction A f))) σ := by
    rw [infOften_iff]
    intro n
    let m := max n k
    have hmk : k ≤ m := le_max_right n k
    have hP_suf : Always (liftPred P) (suffix σ m) := by
      intro d
      simpa [liftPred, suffix] using hP_all (d + m) (by omega)
    have hN_suf : BoxAction N f (suffix σ m) := by
      rw [boxAction_iff]
      intro d
      simpa [suffix, Nat.add_right_comm] using hN_steps (d + m)
    have hF_m : F (suffix σ m) := hF_suf σ m hF
    obtain ⟨d, hd⟩ := h3 (suffix σ m) hP_suf hN_suf hF_m
    rw [suffix_suffix] at hd
    exact ⟨d + m, le_trans (le_max_left n k) (Nat.le_add_left m d), hd⟩
  -- Strong fairness triggers an `⟨A⟩_f` step at some `j ≥ k`.
  have hinfAct := hSF hinfEn
  rw [infOften_iff] at hinfAct
  obtain ⟨j, hkj, hstepA⟩ := hinfAct k
  have hstepA' : angleAction A f (σ j) (σ (j + 1)) := by
    simpa [actionStep, suffix, Nat.add_comm] using hstepA
  have hNA := stutterAction_and_angleAction (hN_steps j) hstepA'
  have hQj1 : Q (σ (j + 1)) := h2 (σ j) (σ (j + 1)) (hP_all j hkj) hNA
  exact hnoQ' (j + 1) (by omega) hQj1

/-- Syntactic **`SF1` (Lamport 1994 Fig. 5, with boxed helper `□F`):**
If `P ∧ [N]_f → P' ∨ Q'`, `P ∧ ⟨N ∧ A⟩_f → Q'`, and
`□P ∧ □[N]_f ∧ □F ⊨ ◇Enabled ⟨A⟩_f`, then
`□[N]_f ∧ SF_f(A) ∧ □F ⊨ P ↝ Q`. -/
theorem tla_sf1 {S : Type u} {V : Type u}
    {P Q : StatePred S} {N A : Action S} {f : S → V} {F : TLAForm S}
    (h1 : ∀ s t, P s → stutterAction N f s t → P t ∨ Q t)
    (h2 : ∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t)
    (h3 : TLAEntails (.and (.always (.statePred P)) (.and (.boxAction N f) (.always F)))
                     (.eventually (.enabled (angleAction A f)))) :
    TLAEntails (.and (.boxAction N f) (.and (.sf A f) (.always F)))
               (.leadsTo (.statePred P) (.statePred Q)) := by
  intro σ ⟨hN, hSF, hF⟩
  rw [TLAForm.eval_leadsTo]
  refine sf1_suffix_closed h1 h2 (fun τ m hτ => (always_idem F.eval τ).mpr hτ m) ?_ hN hSF hF
  intro τ hPτ hNτ hFτ
  have h := h3 τ ⟨hPτ, hNτ, hFτ⟩
  exact (TLAForm.eval_eventually _ τ).mp h

/-- Syntactic **`SF1` for any `□`-idempotent helper `F`** (i.e. `F ⊨ □F`, such as any
conjunction of `□[M]_g`, `WF`, `SF`, or `↝` formulas):
if `□P ∧ □[N]_f ∧ F ⊨ ◇Enabled ⟨A⟩_f`, then `□[N]_f ∧ SF_f(A) ∧ F ⊨ P ↝ Q`. -/
theorem tla_sf1_of_always_self {S : Type u} {V : Type u}
    {P Q : StatePred S} {N A : Action S} {f : S → V} {F : TLAForm S}
    (h1 : ∀ s t, P s → stutterAction N f s t → P t ∨ Q t)
    (h2 : ∀ s t, P s → angleAction (fun a b => N a b ∧ A a b) f s t → Q t)
    (hF_box : TLAEntails F (.always F))
    (h3 : TLAEntails (.and (.always (.statePred P)) (.and (.boxAction N f) F))
                     (.eventually (.enabled (angleAction A f)))) :
    TLAEntails (.and (.boxAction N f) (.and (.sf A f) F))
               (.leadsTo (.statePred P) (.statePred Q)) := by
  intro σ ⟨hN, hSF, hF⟩
  rw [TLAForm.eval_leadsTo]
  refine sf1_suffix_closed h1 h2 (fun τ m hτ => hF_box τ hτ m) ?_ hN hSF hF
  intro τ hPτ hNτ hFτ
  have h := h3 τ ⟨hPτ, hNτ, hFτ⟩
  exact (TLAForm.eval_eventually _ τ).mp h

/-! ## Section 6: Leads-To Lattice Rules and Well-Founded Induction -/

/-- Reflexivity of leads-to: `P ↝ P`. -/
theorem leadsTo_refl {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    LeadsTo P P σ :=
  fun _ hP => self_imp_eventually hP

/-- Entailment implies leads-to: if `∀ τ, P τ → Q τ`, then `P ↝ Q`. -/
theorem leadsTo_of_imp {S : Type u} {P Q : TemporalProp S}
    (hPQ : ∀ τ, P τ → Q τ) (σ : Behavior S) :
    LeadsTo P Q σ :=
  fun k hP => self_imp_eventually (hPQ (suffix σ k) hP)

/-- Transitivity of leads-to: `(P ↝ Q) → (Q ↝ R) → (P ↝ R)`. -/
theorem leadsTo_trans {S : Type u} {P Q R : TemporalProp S} {σ : Behavior S}
    (h₁ : LeadsTo P Q σ) (h₂ : LeadsTo Q R σ) :
    LeadsTo P R σ := by
  intro k hP
  obtain ⟨j, hj⟩ := h₁ k hP
  rw [suffix_suffix] at hj
  obtain ⟨m, hm⟩ := h₂ (j + k) hj
  rw [suffix_suffix] at hm
  refine ⟨m + j, ?_⟩
  rw [suffix_suffix, Nat.add_assoc]
  exact hm

/-- Left disjunction of leads-to: `(P₁ ↝ Q) → (P₂ ↝ Q) → ((P₁ ∨ P₂) ↝ Q)`. -/
theorem leadsTo_disj {S : Type u} {P₁ P₂ Q : TemporalProp S} {σ : Behavior S}
    (h₁ : LeadsTo P₁ Q σ) (h₂ : LeadsTo P₂ Q σ) :
    LeadsTo (TOr P₁ P₂) Q σ := by
  intro k hP
  rcases hP with hP₁ | hP₂
  · exact h₁ k hP₁
  · exact h₂ k hP₂

/-- Parallel disjunction of leads-to: `(P₁ ↝ Q₁) → (P₂ ↝ Q₂) → ((P₁ ∨ P₂) ↝ (Q₁ ∨ Q₂))`. -/
theorem leadsTo_disj_right {S : Type u} {P₁ P₂ Q₁ Q₂ : TemporalProp S} {σ : Behavior S}
    (h₁ : LeadsTo P₁ Q₁ σ) (h₂ : LeadsTo P₂ Q₂ σ) :
    LeadsTo (TOr P₁ P₂) (TOr Q₁ Q₂) σ := by
  refine leadsTo_disj ?_ ?_
  · exact leadsTo_trans h₁ (leadsTo_of_imp (fun _ => Or.inl) σ)
  · exact leadsTo_trans h₂ (leadsTo_of_imp (fun _ => Or.inr) σ)

/-- Arbitrary existential disjunction of leads-to:
`(∀ i, P i ↝ Q) → ((∃ i, P i) ↝ Q)`. -/
theorem leadsTo_exists {S : Type u} {ι : Sort*} {P : ι → TemporalProp S} {Q : TemporalProp S}
    {σ : Behavior S} (h : ∀ i, LeadsTo (P i) Q σ) :
    LeadsTo (fun τ => ∃ i, P i τ) Q σ := by
  rintro k ⟨i, hi⟩
  exact h i k hi

/-- **Well-Founded Lattice Induction for Leads-To (Lamport 1994 §5 / UNITY Lattice Rule):**
Given a well-founded relation `r` on index type `α`, if every `P a` leads to `Q` or to some
strictly `r`-smaller `P b`, then every `P a` leads to `Q`. -/
theorem leadsTo_wf_induction {S : Type u} {α : Type v} {r : α → α → Prop}
    (hr : WellFounded r) (P : α → TemporalProp S) (Q : TemporalProp S) {σ : Behavior S}
    (hstep : ∀ a, LeadsTo (P a) (TOr Q (fun τ => ∃ b, r b a ∧ P b τ)) σ) :
    ∀ a, LeadsTo (P a) Q σ := by
  intro a
  refine hr.induction (C := fun x => LeadsTo (P x) Q σ) a ?_
  intro x ih
  refine leadsTo_trans (hstep x) ?_
  refine leadsTo_disj (leadsTo_refl Q σ) ?_
  intro k ⟨b, hbx, hPb⟩
  exact ih b hbx k hPb

/-- Natural-number specialization of well-founded leads-to induction:
if `∀ n, P n ↝ (Q ∨ ∃ m < n, P m)`, then `∀ n, P n ↝ Q`. -/
theorem leadsTo_nat_induction {S : Type u}
    (P : ℕ → TemporalProp S) (Q : TemporalProp S) {σ : Behavior S}
    (hstep : ∀ n, LeadsTo (P n) (TOr Q (fun τ => ∃ m < n, P m τ)) σ) :
    ∀ n, LeadsTo (P n) Q σ :=
  leadsTo_wf_induction Nat.lt_wfRel.wf P Q hstep

/-- Syntactic leads-to reflexivity: `⊨ φ ↝ φ`. -/
theorem tla_leadsTo_refl {S : Type u} (φ : TLAForm S) : TLAValid (.leadsTo φ φ) :=
  fun σ => (TLAForm.eval_leadsTo φ φ σ).mpr (leadsTo_refl φ.eval σ)

/-- Syntactic leads-to from entailment: `(φ ⊨ ψ) → (⊨ φ ↝ ψ)`. -/
theorem tla_leadsTo_of_entails {S : Type u} {φ ψ : TLAForm S} (h : TLAEntails φ ψ) :
    TLAValid (.leadsTo φ ψ) :=
  fun σ => (TLAForm.eval_leadsTo φ ψ σ).mpr (leadsTo_of_imp h σ)

/-- Syntactic leads-to transitivity: `(φ ↝ ψ) ∧ (ψ ↝ χ) ⊨ (φ ↝ χ)`. -/
theorem tla_leadsTo_trans {S : Type u} (φ ψ χ : TLAForm S) :
    TLAEntails (.and (.leadsTo φ ψ) (.leadsTo ψ χ)) (.leadsTo φ χ) := by
  intro σ ⟨h₁, h₂⟩
  rw [TLAForm.eval_leadsTo] at h₁ h₂ ⊢
  exact leadsTo_trans h₁ h₂

/-- Syntactic leads-to disjunction: `(φ₁ ↝ ψ) ∧ (φ₂ ↝ ψ) ⊨ ((φ₁ ∨ φ₂) ↝ ψ)`. -/
theorem tla_leadsTo_disj {S : Type u} (φ₁ φ₂ ψ : TLAForm S) :
    TLAEntails (.and (.leadsTo φ₁ ψ) (.leadsTo φ₂ ψ)) (.leadsTo (.or φ₁ φ₂) ψ) := by
  intro σ ⟨h₁, h₂⟩
  rw [TLAForm.eval_leadsTo] at h₁ h₂ ⊢
  have h := leadsTo_disj h₁ h₂
  intro k hor
  exact h k ((TLAForm.eval_or φ₁ φ₂ (suffix σ k)).mp hor)

/-- Syntactic well-founded leads-to induction on state predicates:
if `F ⊨ P a ↝ (Q ∨ ∃ b, r b a ∧ P b)` for every `a`, then `F ⊨ P a ↝ Q` for every `a`. -/
theorem tla_leadsTo_wf_induction {S : Type u} {α : Type v} {r : α → α → Prop}
    (hr : WellFounded r) (F : TLAForm S) (P : α → StatePred S) (Q : StatePred S)
    (hstep : ∀ a, TLAEntails F
      (.leadsTo (.statePred (P a))
                (.statePred (fun s => Q s ∨ ∃ b, r b a ∧ P b s)))) :
    ∀ a, TLAEntails F (.leadsTo (.statePred (P a)) (.statePred Q)) := by
  intro a σ hF
  rw [TLAForm.eval_leadsTo]
  refine leadsTo_wf_induction hr (fun x => liftPred (P x)) (liftPred Q) ?_ a
  intro x
  have hx := hstep x σ hF
  rw [TLAForm.eval_leadsTo] at hx
  exact hx

/-- Syntactic natural-number leads-to induction on state predicates:
if `F ⊨ P n ↝ (Q ∨ ∃ m < n, P m)` for every `n : ℕ`, then `F ⊨ P n ↝ Q` for every `n : ℕ`. -/
theorem tla_leadsTo_nat_induction {S : Type u}
    (F : TLAForm S) (P : ℕ → StatePred S) (Q : StatePred S)
    (hstep : ∀ n, TLAEntails F
      (.leadsTo (.statePred (P n))
                (.statePred (fun s => Q s ∨ ∃ m < n, P m s)))) :
    ∀ n, TLAEntails F (.leadsTo (.statePred (P n)) (.statePred Q)) :=
  tla_leadsTo_wf_induction Nat.lt_wfRel.wf F P Q hstep

/-! ## Section 7: Fairness Algebra (`SF ⊨ WF`, Suffix Closure, and Transfer Helpers) -/

/-- Strong fairness always implies weak fairness (`SF_f(A) ⊨ WF_f(A)`, Lamport §4.2). -/
theorem sf_imp_wf {S : Type u} {V : Type u} (A : Action S) (f : S → V) {σ : Behavior S}
    (hSF : (TLAForm.sf A f).eval σ) : (TLAForm.wf A f).eval σ := by
  rw [TLAForm.sf_eval_iff_imp] at hSF
  rw [TLAForm.wf_eval_iff_imp]
  exact fun hev => hSF (evAlways_imp_infOften hev)

/-- Syntactic inclusion `SF_f(A) ⊨ WF_f(A)`. -/
theorem tla_sf_entails_wf {S : Type u} {V : Type u} (A : Action S) (f : S → V) :
    TLAEntails (.sf A f) (.wf A f) :=
  fun _ h => sf_imp_wf A f h

/-- Any behavior executing `⟨A⟩_f` infinitely often automatically satisfies `WF_f(A)`. -/
theorem wf_of_infOften_step {S : Type u} {V : Type u} (A : Action S) (f : S → V)
    {σ : Behavior S} (h : InfOften (actionStep (angleAction A f)) σ) :
    (TLAForm.wf A f).eval σ :=
  (TLAForm.wf_eval_iff A f σ).mpr (Or.inl h)

/-- Any behavior executing `⟨A⟩_f` infinitely often automatically satisfies `SF_f(A)`. -/
theorem sf_of_infOften_step {S : Type u} {V : Type u} (A : Action S) (f : S → V)
    {σ : Behavior S} (h : InfOften (actionStep (angleAction A f)) σ) :
    (TLAForm.sf A f).eval σ :=
  (TLAForm.sf_eval_iff A f σ).mpr (Or.inl h)

/-- `□◇P` is suffix-closed: `□◇P σ → □(□◇P) σ`. -/
theorem infOften_suffix_closed {S : Type u} (P : TemporalProp S) {σ : Behavior S}
    (h : InfOften P σ) : Always (InfOften P) σ :=
  (always_idem (Eventually P) σ).mpr h

/-- `◇□P` is suffix-closed: `◇□P σ → □(◇□P) σ`. -/
theorem evAlways_suffix_closed {S : Type u} (P : TemporalProp S) {σ : Behavior S}
    (h : EvAlways P σ) : Always (EvAlways P) σ := by
  rw [evAlways_iff] at h
  obtain ⟨n, hn⟩ := h
  intro k
  rw [evAlways_iff]
  refine ⟨n, fun j hnj => ?_⟩
  rw [suffix_suffix]
  exact hn (j + k) (le_trans hnj (Nat.le_add_right j k))

/-- Weak fairness is `□`-idempotent: `WF_f(A) ⊨ □WF_f(A)`. -/
theorem tla_wf_always_self {S : Type u} {V : Type u} (A : Action S) (f : S → V) :
    TLAEntails (.wf A f) (.always (.wf A f)) := by
  intro σ hWF k
  rw [TLAForm.wf_eval_iff] at hWF ⊢
  rcases hWF with hact | hdis
  · exact Or.inl (infOften_suffix_closed _ hact k)
  · exact Or.inr (infOften_suffix_closed _ hdis k)

/-- Strong fairness is `□`-idempotent: `SF_f(A) ⊨ □SF_f(A)`. -/
theorem tla_sf_always_self {S : Type u} {V : Type u} (A : Action S) (f : S → V) :
    TLAEntails (.sf A f) (.always (.sf A f)) := by
  intro σ hSF k
  rw [TLAForm.sf_eval_iff] at hSF ⊢
  rcases hSF with hact | hdis
  · exact Or.inl (infOften_suffix_closed _ hact k)
  · exact Or.inr (evAlways_suffix_closed _ hdis k)

/-- Leads-to formulas are `□`-idempotent: `(φ ↝ ψ) ⊨ □(φ ↝ ψ)`. -/
theorem tla_leadsTo_always_self {S : Type u} (φ ψ : TLAForm S) :
    TLAEntails (.leadsTo φ ψ) (.always (.leadsTo φ ψ)) :=
  fun σ h => ((TLAForm.eval_iff _ _ σ).mp (tla_stl3 (.imp φ (.eventually ψ)) σ)).mpr h

end PNP.Lamport94TLAFormulaFairnessCore
