/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McMillan03BoundedUnrollCore
import Mathlib.Data.List.FinRange

/-!
# State-Space Craig Interpolants, Resolution Interpolation, and the IMC Inner Loop (McMillan 2003)

This module formalizes the interpolation and over-approximation fixed-point engine of Kenneth L.
McMillan, *"Interpolation and SAT-Based Model Checking"* (*Computer Aided Verification (CAV 2003)*,
LNCS 2725, pp. 1–13, 2003, `doi:10.1007/978-3-540-45069-6_1`; expanded in *Theoretical Computer
Science* **345**(1):101–121, 2005), building on Craig's interpolation theorem (1957) and Pudlák's
resolution interpolation construction (1997).

## Contents

1. **State-Space Craig Interpolants (`IsStateInterpolant`):**
   - A predicate `P : S → Prop` on the frontier state `s₁` satisfying `Post T R ⊆ P` (`A(R) → P`)
     and `P ∩ CumSuffix TS k = ∅` (`P ∧ B_k` UNSAT).
   - Constructive existence characterization (`exists_stateInterpolant_iff_not_unrollSat`), minimal
     exact-image interpolant `minInterpolant` (`Post T R`), maximal complement-cone interpolant
     `maxInterpolant` (`¬ CumSuffix TS k`), sandwich theorem (`stateInterpolant_sandwich_iff`),
     lattice closure under union and intersection, depth monotonicity, and reverse-diameter
     safety disjointness.
2. **Propositional CNF & McMillan's Resolution Interpolant Extractor (`mcmillanInterp`):**
   - Propositional literals, clauses, CNF formulas, positive/negation-normal interpolant circuits
     `PropFormula V`, resolution proofs `ResProof V A B C`, and soundness `resProof_sound`.
   - McMillan's asymmetric resolution interpolant extractor (`mcmillanInterp`) with complete
     proof of **McMillan's Resolution Interpolation Theorem**
     (`mcmillan_resolution_interpolation_theorem`): common-variable restriction, `A ⊨ I`, and
     `I ∧ B` UNSAT.
   - Boolean bitvector state-space bridge (`BitState n`, `UnrollVar n`,
     `bitvec_resolution_gives_stateInterpolant`) converting any resolution refutation of a CNF
     encoding of `A(R) ∧ B_k` into a genuine `IsStateInterpolant`, plus a kernel-computable 2-bit
     resolution interpolation witness verified by `rfl`.
3. **Executable Finite Transition Systems (`FinTS n`) and McMillan's Inner Fixed-Point Loop:**
   - Computable Boolean state masks `StateMask n := Fin n → Bool` with exact semantic bridges to
     `TransitionSystem (Fin n)` (`postMask`, `preMask`, `cumSuffixMask`, `unrollSatB`, `maskCard`).
   - Executable counterexample path reconstructor (`findCounterexampleFromInit`) with exact
     soundness and completeness (`findCounterexampleFromInit_of_unrollSatB`).
   - Valid interpolator oracle interface `InterpolatorOracle M` with canonical minimal
     (`minOracle`) and maximal (`maxOracle`) instances.
   - McMillan's inner fixed-point loop `imcInner`: returns `.safe inv` (inductive invariant),
     `.counterexample π` (real bug at `iter = 0`), or `.spurious` (spurious SAT at `iter > 0`
     requiring unrolling-depth increase `k := k + 1`), with proofs of soundness and guaranteed
     fixed-point convergence whenever `CumSuffix M.toTS k = CanReachBad M.toTS`.

## Prior-Art Credit

Formalizes McMillan's (2003 CAV, `doi:10.1007/978-3-540-45069-6_1`; 2005 TCS) asymmetric resolution
interpolation system and inner over-approximation loop, crediting Craig (1957), Pudlák (1997),
Biere et al. (1999 BMC), and prior Coq, Isabelle/HOL, and Lean mechanizations of resolution
interpolation and symbolic model checking.
-/

namespace PNP.McMillan03InterpolantOverApproxCore

open PNP.McMillan03BoundedUnrollCore

universe u

/-! ## Section 1: State-Space Craig Interpolants & Minimal/Maximal Lattice -/

/-- A state-space Craig interpolant `P` for McMillan's bounded unrolling `(A(R), B_k)` at frontier
state `s₁`: `P` over-approximates `Post TS.trans R` and is disjoint from `CumSuffix TS k`. -/
def IsStateInterpolant {S : Type u} (TS : TransitionSystem S) (k : ℕ)
    (R P : S → Prop) : Prop :=
  SubsetP (Post TS.trans R) P ∧ DisjointP P (CumSuffix TS k)

/-- The minimal (strongest) state interpolant: the exact 1-step forward image `Post TS.trans R`. -/
def minInterpolant {S : Type u} (TS : TransitionSystem S) (R : S → Prop) : S → Prop :=
  Post TS.trans R

/-- The maximal (weakest / coarsest) state interpolant at depth `k`: the complement of the
`(≤ k - 1)`-step backward bad cone `CumSuffix TS k`. -/
def maxInterpolant {S : Type u} (TS : TransitionSystem S) (k : ℕ) : S → Prop :=
  ComplP (CumSuffix TS k)

/-- Whenever `A(R) ∧ B_k` is UNSAT, `minInterpolant TS R` is a valid state interpolant. -/
theorem minInterpolant_isStateInterpolant {S : Type u} {TS : TransitionSystem S}
    {k : ℕ} {R : S → Prop} (hunsat : ¬ UnrollSat TS k R) :
    IsStateInterpolant TS k R (minInterpolant TS R) :=
  ⟨fun _ h => h, (not_unrollSat_iff_post_disjoint_cumSuffix TS k R).mp hunsat⟩

/-- Whenever `A(R) ∧ B_k` is UNSAT, `maxInterpolant TS k` is a valid state interpolant. -/
theorem maxInterpolant_isStateInterpolant {S : Type u} {TS : TransitionSystem S}
    {k : ℕ} {R : S → Prop} (hunsat : ¬ UnrollSat TS k R) :
    IsStateInterpolant TS k R (maxInterpolant TS k) := by
  have hdisj := (not_unrollSat_iff_post_disjoint_cumSuffix TS k R).mp hunsat
  exact ⟨fun s hpost => hdisj s hpost, fun _ hnot hcum => hnot hcum⟩

/-- **Existence of State-Space Craig Interpolants:** A state interpolant for `(A(R), B_k)` exists
iff `A(R) ∧ B_k` is UNSAT. -/
theorem exists_stateInterpolant_iff_not_unrollSat {S : Type u} (TS : TransitionSystem S)
    (k : ℕ) (R : S → Prop) :
    (∃ P, IsStateInterpolant TS k R P) ↔ ¬ UnrollSat TS k R := by
  constructor
  · rintro ⟨P, hpost, hdisj⟩ hsat
    rcases (unrollSat_iff_post_inter_cumSuffix TS k R).mp hsat with ⟨s₁, hp, hsuf⟩
    exact hdisj s₁ (hpost s₁ hp) hsuf
  · intro hunsat
    exact ⟨minInterpolant TS R, minInterpolant_isStateInterpolant hunsat⟩

/-- **Interpolant Sandwich Characterization:** `P` is a valid state interpolant for `(A(R), B_k)`
iff `minInterpolant TS R ⊆ P ⊆ maxInterpolant TS k`. -/
theorem stateInterpolant_sandwich_iff {S : Type u} (TS : TransitionSystem S)
    (k : ℕ) (R P : S → Prop) :
    IsStateInterpolant TS k R P ↔
      SubsetP (minInterpolant TS R) P ∧ SubsetP P (maxInterpolant TS k) :=
  Iff.rfl

/-- State interpolants are closed under pointwise union. -/
theorem stateInterpolant_union {S : Type u} {TS : TransitionSystem S} {k : ℕ}
    {R P₁ P₂ : S → Prop} (h₁ : IsStateInterpolant TS k R P₁)
    (h₂ : IsStateInterpolant TS k R P₂) :
    IsStateInterpolant TS k R (UnionP P₁ P₂) := by
  refine ⟨fun s hp => Or.inl (h₁.1 s hp), fun s hp hcum => ?_⟩
  rcases hp with h1 | h2
  · exact h₁.2 s h1 hcum
  · exact h₂.2 s h2 hcum

/-- State interpolants are closed under pointwise intersection. -/
theorem stateInterpolant_inter {S : Type u} {TS : TransitionSystem S} {k : ℕ}
    {R P₁ P₂ : S → Prop} (h₁ : IsStateInterpolant TS k R P₁)
    (h₂ : IsStateInterpolant TS k R P₂) :
    IsStateInterpolant TS k R (InterP P₁ P₂) :=
  ⟨fun s hp => ⟨h₁.1 s hp, h₂.1 s hp⟩, fun s hp hcum => h₁.2 s hp.1 hcum⟩

/-- Monotonicity in unrolling depth: any state interpolant at depth `k₂` is also a valid state
interpolant at any smaller depth `k₁ ≤ k₂`. -/
theorem stateInterpolant_mono_depth {S : Type u} {TS : TransitionSystem S}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {R P : S → Prop}
    (hP : IsStateInterpolant TS k₂ R P) :
    IsStateInterpolant TS k₁ R P :=
  ⟨hP.1, fun s hs hcum => hP.2 s hs (cumSuffix_mono hle s hcum)⟩

/-- For `k ≥ 1`, every state interpolant is disjoint from `TS.bad`. -/
theorem stateInterpolant_disjoint_bad {S : Type u} {TS : TransitionSystem S}
    {k : ℕ} (hk : 1 ≤ k) {R P : S → Prop} (hP : IsStateInterpolant TS k R P) :
    DisjointP P TS.bad :=
  fun s hs hbad => hP.2 s hs (bad_subset_cumSuffix TS hk s hbad)

/-- At or above `reverseDiameter TS + 1`, every state interpolant is strictly disjoint from the
entire unbounded backward bad set `CanReachBad TS`. -/
theorem stateInterpolant_disjoint_canReachBad_of_ge_reverseDiameter {S : Type u} [Fintype S]
    {TS : TransitionSystem S} {k : ℕ} (hk : reverseDiameter TS + 1 ≤ k)
    {R P : S → Prop} (hP : IsStateInterpolant TS k R P) :
    DisjointP P (CanReachBad TS) :=
  fun s hs hcan => hP.2 s hs ((cumSuffix_iff_canReachBad_of_ge_reverseDiameter TS hk s).mpr hcan)

/-! ## Section 2: Propositional CNF & McMillan's Resolution Craig Interpolant Extractor -/

/-- A propositional literal over variable type `V`: positive when `pos = true`, negated when
`pos = false`. -/
structure Lit (V : Type u) where
  -- Underlying propositional variable.
  var : V
  -- Polarity (`true` for positive literal `v`, `false` for negated literal `¬v`).
  pos : Bool
  deriving DecidableEq, Repr

/-- A propositional clause represented as a list of literals (disjunction; `[]` is falsity). -/
abbrev Clause (V : Type u) := List (Lit V)

/-- A propositional CNF formula represented as a list of clauses (conjunction). -/
abbrev CNF (V : Type u) := List (Clause V)

/-- Evaluate a propositional literal under truth assignment `σ : V → Bool`. -/
def evalLit {V : Type u} (σ : V → Bool) (l : Lit V) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Evaluate a propositional clause (disjunction of literals) under `σ`. -/
def evalClause {V : Type u} (σ : V → Bool) (C : Clause V) : Bool :=
  C.any (evalLit σ)

/-- Evaluate a propositional CNF formula (conjunction of clauses) under `σ`. -/
def evalCNF {V : Type u} (σ : V → Bool) (F : CNF V) : Bool :=
  F.all (evalClause σ)

/-- Negation-normal propositional circuit syntax for extracted Craig interpolants. -/
inductive PropFormula (V : Type u) : Type u where
  -- Constant falsity `⊥`.
  | ff : PropFormula V
  -- Constant truth `⊤`.
  | tt : PropFormula V
  -- Literal `l`.
  | lit : Lit V → PropFormula V
  -- Conjunction `φ ∧ ψ`.
  | and : PropFormula V → PropFormula V → PropFormula V
  -- Disjunction `φ ∨ ψ`.
  | or : PropFormula V → PropFormula V → PropFormula V
  deriving DecidableEq, Repr

/-- Evaluate a `PropFormula` under truth assignment `σ : V → Bool`. -/
def evalFormula {V : Type u} (σ : V → Bool) : PropFormula V → Bool
  | .ff => false
  | .tt => true
  | .lit l => evalLit σ l
  | .and φ ψ => evalFormula σ φ && evalFormula σ ψ
  | .or φ ψ => evalFormula σ φ || evalFormula σ ψ

/-- Convert a clause into an equivalent disjunction `PropFormula`. -/
def clauseToFormula {V : Type u} : Clause V → PropFormula V
  | [] => .ff
  | l :: ls => .or (.lit l) (clauseToFormula ls)

/-- `clauseToFormula` preserves truth value under every assignment `σ`. -/
@[simp] theorem evalFormula_clauseToFormula {V : Type u} (σ : V → Bool) (C : Clause V) :
    evalFormula σ (clauseToFormula C) = evalClause σ C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
    simp [clauseToFormula, evalFormula, evalClause, ih]

/-- Predicate asserting that every variable appearing in `φ` satisfies `P`. -/
def UsesOnlyVars {V : Type u} (P : V → Bool) : PropFormula V → Prop
  | .ff => True
  | .tt => True
  | .lit l => P l.var = true
  | .and φ ψ => UsesOnlyVars P φ ∧ UsesOnlyVars P ψ
  | .or φ ψ => UsesOnlyVars P φ ∧ UsesOnlyVars P ψ

/-- `UsesOnlyVars` for `clauseToFormula C` holds iff every literal in `C` satisfies `P`. -/
theorem usesOnlyVars_clauseToFormula {V : Type u} (P : V → Bool) (C : Clause V)
    (h : ∀ l ∈ C, P l.var = true) :
    UsesOnlyVars P (clauseToFormula C) := by
  induction C with
  | nil => trivial
  | cons l ls ih =>
    exact ⟨h l (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem l hx))⟩

/-- Semantic invariance: if two assignments agree on all variables satisfying `P`, then any
formula with `UsesOnlyVars P φ` evaluates identically under both assignments. -/
theorem evalFormula_congr_of_usesOnlyVars {V : Type u} {P : V → Bool} {φ : PropFormula V}
    (huses : UsesOnlyVars P φ) {σ τ : V → Bool}
    (hagree : ∀ v, P v = true → σ v = τ v) :
    evalFormula σ φ = evalFormula τ φ := by
  induction φ with
  | ff => rfl
  | tt => rfl
  | lit l =>
    simp only [evalFormula, evalLit]
    rw [hagree l.var huses]
  | and φ ψ ih₁ ih₂ =>
    simp only [evalFormula, ih₁ huses.1, ih₂ huses.2]
  | or φ ψ ih₁ ih₂ =>
    simp only [evalFormula, ih₁ huses.1, ih₂ huses.2]

/-- Predicate asserting every literal occurring in CNF `F` uses a variable satisfying `P`. -/
def CNFUsesVars {V : Type u} (P : V → Bool) (F : CNF V) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, P l.var = true

/-- Binary resolution operator on pivot variable `v`, removing `+v` from `C₁` and `¬v` from
`C₂`. -/
def resolvent {V : Type u} [DecidableEq V] (v : V) (C₁ C₂ : Clause V) : Clause V :=
  (C₁.filter (fun l => decide (l ≠ ⟨v, true⟩))) ++
  (C₂.filter (fun l => decide (l ≠ ⟨v, false⟩)))

/-- Resolution proof tree deriving clause `C` from partitioned CNF hypotheses `A` and `B`. -/
inductive ResProof (V : Type u) [DecidableEq V] (A B : CNF V) : Clause V → Type u where
  -- Input clause from partition `A`.
  | leafA (C : Clause V) (hC : C ∈ A) : ResProof V A B C
  -- Input clause from partition `B`.
  | leafB (C : Clause V) (hC : C ∈ B) : ResProof V A B C
  -- Resolution step on pivot variable `v` combining `C₁` and `C₂`.
  | resolve (v : V) {C₁ C₂ : Clause V}
      (p₁ : ResProof V A B C₁) (p₂ : ResProof V A B C₂) :
      ResProof V A B (resolvent v C₁ C₂)

/-- Soundness of a single resolution step. -/
theorem resolvent_sound {V : Type u} [DecidableEq V] {σ : V → Bool} {v : V}
    {C₁ C₂ : Clause V} (h₁ : evalClause σ C₁ = true) (h₂ : evalClause σ C₂ = true) :
    evalClause σ (resolvent v C₁ C₂) = true := by
  simp only [evalClause, List.any_eq_true] at h₁ h₂ ⊢
  cases hv : σ v with
  | false =>
    rcases h₁ with ⟨l, hlC₁, hlit⟩
    have hne : l ≠ ⟨v, true⟩ := by
      intro heq
      subst heq
      simp [evalLit, hv] at hlit
    refine ⟨l, ?_, hlit⟩
    simp [resolvent, List.mem_append, List.mem_filter, hlC₁, hne]
  | true =>
    rcases h₂ with ⟨l, hlC₂, hlit⟩
    have hne : l ≠ ⟨v, false⟩ := by
      intro heq
      subst heq
      simp [evalLit, hv] at hlit
    refine ⟨l, ?_, hlit⟩
    simp [resolvent, List.mem_append, List.mem_filter, hlC₂, hne]

/-- Soundness of resolution proofs: any derivable clause is satisfied by every joint model of
`A` and `B`. -/
theorem resProof_sound {V : Type u} [DecidableEq V] {A B : CNF V} {C : Clause V}
    (p : ResProof V A B C) {σ : V → Bool}
    (hA : evalCNF σ A = true) (hB : evalCNF σ B = true) :
    evalClause σ C = true := by
  induction p with
  | leafA C hC =>
    simp only [evalCNF, List.all_eq_true] at hA
    exact hA C hC
  | leafB C hC =>
    simp only [evalCNF, List.all_eq_true] at hB
    exact hB C hC
  | resolve v _ _ ih₁ ih₂ =>
    exact resolvent_sound ih₁ ih₂

/-- **McMillan's Asymmetric Resolution Interpolant Extractor (CAV 2003, Definition 2):**
Given `isBVar : V → Bool` marking variables that may appear in `B` (both common and `B`-local),
extracts a propositional circuit `PropFormula V` from a resolution proof `p : ResProof V A B C`:
- `A`-leaves project onto `B`-visible (hence common) literals `C.filter (fun l => isBVar l.var)`;
- `B`-leaves map to `⊤`;
- Resolution on an `A`-local pivot (`isBVar v = false`) forms a disjunction `I₁ ∨ I₂`;
- Resolution on a common or `B`-local pivot (`isBVar v = true`) forms a conjunction `I₁ ∧ I₂`. -/
def mcmillanInterp {V : Type u} [DecidableEq V] {A B : CNF V}
    (isBVar : V → Bool) : {C : Clause V} → ResProof V A B C → PropFormula V
  | _, .leafA C _ => clauseToFormula (C.filter (fun l => isBVar l.var))
  | _, .leafB _ _ => .tt
  | _, .resolve v p₁ p₂ =>
    if isBVar v then
      .and (mcmillanInterp isBVar p₁) (mcmillanInterp isBVar p₂)
    else
      .or (mcmillanInterp isBVar p₁) (mcmillanInterp isBVar p₂)

/-- Every variable appearing in `mcmillanInterp isBVar p` is a common variable (`isAVar ∧ isBVar`). -/
theorem mcmillanInterp_usesOnlyVars {V : Type u} [DecidableEq V] {A B : CNF V}
    {isAVar isBVar : V → Bool} (hA : CNFUsesVars isAVar A) {C : Clause V}
    (p : ResProof V A B C) :
    UsesOnlyVars (fun v => isAVar v && isBVar v) (mcmillanInterp isBVar p) := by
  induction p with
  | leafA C hC =>
    apply usesOnlyVars_clauseToFormula
    intro l hl
    simp only [List.mem_filter] at hl
    simp [hA C hC l hl.1, hl.2]
  | leafB _ _ =>
    trivial
  | resolve v _ _ ih₁ ih₂ =>
    simp only [mcmillanInterp]
    cases isBVar v <;> exact ⟨ih₁, ih₂⟩

/-- **McMillan's `A`-Implication Inductive Invariant:** If `σ ⊨ A` and `σ` falsifies the
`A`-local literals of `C` (`!isBVar l.var`), then `σ ⊨ mcmillanInterp isBVar p`. -/
theorem mcmillanInterp_a_invariant {V : Type u} [DecidableEq V] {A B : CNF V}
    (isBVar : V → Bool) {C : Clause V} (p : ResProof V A B C) {σ : V → Bool}
    (hA : evalCNF σ A = true)
    (hC : evalClause σ (C.filter (fun l => !(isBVar l.var))) = false) :
    evalFormula σ (mcmillanInterp isBVar p) = true := by
  induction p with
  | leafA C hmem =>
    simp only [mcmillanInterp, evalFormula_clauseToFormula]
    simp only [evalCNF, List.all_eq_true] at hA
    have hsatC := hA C hmem
    simp only [evalClause, List.any_eq_true] at hsatC ⊢
    rcases hsatC with ⟨l, hlC, hlit⟩
    cases hb : isBVar l.var with
    | true =>
      exact ⟨l, List.mem_filter.mpr ⟨hlC, hb⟩, hlit⟩
    | false =>
      have hfalse : ∀ x ∈ C.filter (fun l => !(isBVar l.var)), evalLit σ x = false := by
        simpa [evalClause, List.any_eq_false] using hC
      have hcontra := hfalse l (List.mem_filter.mpr ⟨hlC, by simp [hb]⟩)
      rw [hlit] at hcontra
      cases hcontra
  | leafB _ _ =>
    rfl
  | @resolve v C₁ C₂ p₁ p₂ ih₁ ih₂ =>
    have hR : ∀ l ∈ resolvent v C₁ C₂, isBVar l.var = false → evalLit σ l = false := by
      intro l hl hnotb
      have hfalse : ∀ x ∈ (resolvent v C₁ C₂).filter (fun l => !(isBVar l.var)),
          evalLit σ x = false := by
        simpa [evalClause, List.any_eq_false] using hC
      exact hfalse l (List.mem_filter.mpr ⟨hl, by simp [hnotb]⟩)
    simp only [mcmillanInterp]
    cases hbv : isBVar v with
    | true =>
      simp only [↓reduceIte, evalFormula, Bool.and_eq_true]
      refine ⟨ih₁ ?_, ih₂ ?_⟩
      · simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₁, hnotb⟩
        have hb0 : isBVar l.var = false := by simpa using hnotb
        have hne : l ≠ ⟨v, true⟩ := by
          intro heq; subst heq; simp [hbv] at hb0
        have hmem : l ∈ resolvent v C₁ C₂ := by
          simp [resolvent, List.mem_append, List.mem_filter, hlC₁, hne]
        simp [hR l hmem hb0]
      · simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₂, hnotb⟩
        have hb0 : isBVar l.var = false := by simpa using hnotb
        have hne : l ≠ ⟨v, false⟩ := by
          intro heq; subst heq; simp [hbv] at hb0
        have hmem : l ∈ resolvent v C₁ C₂ := by
          simp [resolvent, List.mem_append, List.mem_filter, hlC₂, hne]
        simp [hR l hmem hb0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalFormula, Bool.or_eq_true]
      cases hσv : σ v with
      | false =>
        refine Or.inl (ih₁ ?_)
        simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₁, hnotb⟩
        have hb0 : isBVar l.var = false := by simpa using hnotb
        by_cases heq : l = ⟨v, true⟩
        · subst heq; simp [evalLit, hσv]
        · have hmem : l ∈ resolvent v C₁ C₂ := by
            simp [resolvent, List.mem_append, List.mem_filter, hlC₁, heq]
          simp [hR l hmem hb0]
      | true =>
        refine Or.inr (ih₂ ?_)
        simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₂, hnotb⟩
        have hb0 : isBVar l.var = false := by simpa using hnotb
        by_cases heq : l = ⟨v, false⟩
        · subst heq; simp [evalLit, hσv]
        · have hmem : l ∈ resolvent v C₁ C₂ := by
            simp [resolvent, List.mem_append, List.mem_filter, hlC₂, heq]
          simp [hR l hmem hb0]

/-- **McMillan's `B`-Contradiction Inductive Invariant:** If `σ ⊨ B` and `σ` falsifies the
`B`-visible literals of `C` (`isBVar l.var`), then `evalFormula σ (mcmillanInterp isBVar p) = false`. -/
theorem mcmillanInterp_b_invariant {V : Type u} [DecidableEq V] {A B : CNF V}
    (isBVar : V → Bool) (hBvars : CNFUsesVars isBVar B) {C : Clause V}
    (p : ResProof V A B C) {σ : V → Bool} (hB : evalCNF σ B = true)
    (hC : evalClause σ (C.filter (fun l => isBVar l.var)) = false) :
    evalFormula σ (mcmillanInterp isBVar p) = false := by
  induction p with
  | leafA C _ =>
    simp [mcmillanInterp, hC]
  | leafB C hmem =>
    simp only [evalCNF, List.all_eq_true] at hB
    have hsatC := hB C hmem
    simp only [evalClause, List.any_eq_true] at hsatC
    rcases hsatC with ⟨l, hlC, hlit⟩
    have hb : isBVar l.var = true := hBvars C hmem l hlC
    have hfalse : ∀ x ∈ C.filter (fun l => isBVar l.var), evalLit σ x = false := by
      simpa [evalClause, List.any_eq_false] using hC
    have hcontra := hfalse l (List.mem_filter.mpr ⟨hlC, hb⟩)
    rw [hlit] at hcontra
    cases hcontra
  | @resolve v C₁ C₂ p₁ p₂ ih₁ ih₂ =>
    have hR : ∀ l ∈ resolvent v C₁ C₂, isBVar l.var = true → evalLit σ l = false := by
      intro l hl hb
      have hfalse : ∀ x ∈ (resolvent v C₁ C₂).filter (fun l => isBVar l.var),
          evalLit σ x = false := by
        simpa [evalClause, List.any_eq_false] using hC
      exact hfalse l (List.mem_filter.mpr ⟨hl, hb⟩)
    simp only [mcmillanInterp]
    cases hbv : isBVar v with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalFormula, Bool.or_eq_false_iff]
      refine ⟨ih₁ ?_, ih₂ ?_⟩
      · simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₁, hb⟩
        have hne : l ≠ ⟨v, true⟩ := by
          intro heq; subst heq; simp [hbv] at hb
        have hmem : l ∈ resolvent v C₁ C₂ := by
          simp [resolvent, List.mem_append, List.mem_filter, hlC₁, hne]
        simp [hR l hmem hb]
      · simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₂, hb⟩
        have hne : l ≠ ⟨v, false⟩ := by
          intro heq; subst heq; simp [hbv] at hb
        have hmem : l ∈ resolvent v C₁ C₂ := by
          simp [resolvent, List.mem_append, List.mem_filter, hlC₂, hne]
        simp [hR l hmem hb]
    | true =>
      simp only [↓reduceIte, evalFormula, Bool.and_eq_false_iff]
      cases hσv : σ v with
      | false =>
        refine Or.inl (ih₁ ?_)
        simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₁, hb⟩
        by_cases heq : l = ⟨v, true⟩
        · subst heq; simp [evalLit, hσv]
        · have hmem : l ∈ resolvent v C₁ C₂ := by
            simp [resolvent, List.mem_append, List.mem_filter, hlC₁, heq]
          simp [hR l hmem hb]
      | true =>
        refine Or.inr (ih₂ ?_)
        simp only [evalClause, List.any_eq_false, List.mem_filter]
        intro l ⟨hlC₂, hb⟩
        by_cases heq : l = ⟨v, false⟩
        · subst heq; simp [evalLit, hσv]
        · have hmem : l ∈ resolvent v C₁ C₂ := by
            simp [resolvent, List.mem_append, List.mem_filter, hlC₂, heq]
          simp [hR l hmem hb]

/-- **McMillan's Resolution Craig Interpolation Theorem (CAV 2003, Theorem 1):**
From any propositional resolution refutation `p : ResProof V A B []`, `I := mcmillanInterp isBVar p`
is a genuine Craig interpolant:
1. `I` uses only common variables (`isAVar v && isBVar v`);
2. `A ⊨ I` (`evalCNF σ A = true → evalFormula σ I = true`);
3. `I ∧ B` is UNSAT (`evalCNF σ B = true → evalFormula σ I = false`). -/
theorem mcmillan_resolution_interpolation_theorem {V : Type u} [DecidableEq V]
    {A B : CNF V} {isAVar isBVar : V → Bool}
    (hAvars : CNFUsesVars isAVar A) (hBvars : CNFUsesVars isBVar B)
    (p : ResProof V A B []) :
    let I := mcmillanInterp isBVar p
    UsesOnlyVars (fun v => isAVar v && isBVar v) I ∧
    (∀ σ, evalCNF σ A = true → evalFormula σ I = true) ∧
    (∀ σ, evalCNF σ B = true → evalFormula σ I = false) := by
  refine ⟨mcmillanInterp_usesOnlyVars hAvars p, ?_, ?_⟩
  · intro σ hA
    exact mcmillanInterp_a_invariant isBVar p hA rfl
  · intro σ hB
    exact mcmillanInterp_b_invariant isBVar hBvars p hB rfl

/-! ### Boolean Bitvector State-Space Bridge for Resolution Interpolants -/

/-- `n`-bit Boolean bitvector state. -/
abbrev BitState (n : ℕ) := Fin n → Bool

/-- Variable space for a bounded unrolling over `n`-bit Boolean states:
`aLocal i` encodes step-0 state `s₀`, `common i` encodes the shared frontier state `s₁`,
and `bLocal j i` encodes suffix states `s_{j+2}` (and auxiliary Tseitin variables). -/
inductive UnrollVar (n : ℕ) : Type where
  -- Prefix-local variable (step 0 state bit).
  | aLocal : Fin n → UnrollVar n
  -- Shared frontier variable (step 1 state bit).
  | common : Fin n → UnrollVar n
  -- Suffix-local variable (suffix step `j` bit `i`).
  | bLocal : ℕ → Fin n → UnrollVar n
  deriving DecidableEq, Repr

/-- Predicate marking `A`-partition variables (`aLocal` and `common`). -/
def isUnrollAVar {n : ℕ} : UnrollVar n → Bool
  | .aLocal _ => true
  | .common _ => true
  | .bLocal _ _ => false

/-- Predicate marking `B`-partition variables (`common` and `bLocal`). -/
def isUnrollBVar {n : ℕ} : UnrollVar n → Bool
  | .aLocal _ => false
  | .common _ => true
  | .bLocal _ _ => true

/-- Lift a frontier bitvector state `s₁ : BitState n` into an `UnrollVar n` assignment
(defaulting non-frontier bits to `false`). -/
def liftFrontier {n : ℕ} (s₁ : BitState n) : UnrollVar n → Bool
  | .common i => s₁ i
  | .aLocal _ => false
  | .bLocal _ _ => false

/-- Extract the frontier state predicate induced by a resolution refutation `p` over
`UnrollVar n`. -/
def extractBitStateInterpolant {n : ℕ} {A B : CNF (UnrollVar n)}
    (p : ResProof (UnrollVar n) A B []) : BitState n → Prop :=
  fun s₁ => evalFormula (liftFrontier s₁) (mcmillanInterp isUnrollBVar p) = true

/-- **Bitvector Resolution-to-State-Interpolant Bridge:** If `A` soundly encodes `PrefixRel TS R`
over `aLocal`/`common` variables and `B` soundly encodes `CumSuffix TS k` over `common`/`bLocal`
variables, then extracting `mcmillanInterp` from any resolution refutation `p : ResProof _ A B []`
produces a genuine `IsStateInterpolant TS k R` on `BitState n`. -/
theorem bitvec_resolution_gives_stateInterpolant {n : ℕ}
    {TS : TransitionSystem (BitState n)} {k : ℕ} {R : BitState n → Prop}
    {A B : CNF (UnrollVar n)}
    (hAvars : CNFUsesVars isUnrollAVar A) (hBvars : CNFUsesVars isUnrollBVar B)
    (hAenc : ∀ s₀ s₁, PrefixRel TS R s₀ s₁ →
      ∃ σ : UnrollVar n → Bool, (∀ i, σ (.common i) = s₁ i) ∧ evalCNF σ A = true)
    (hBenc : ∀ s₁, CumSuffix TS k s₁ →
      ∃ σ : UnrollVar n → Bool, (∀ i, σ (.common i) = s₁ i) ∧ evalCNF σ B = true)
    (p : ResProof (UnrollVar n) A B []) :
    IsStateInterpolant TS k R (extractBitStateInterpolant p) := by
  have hmain := mcmillan_resolution_interpolation_theorem hAvars hBvars p
  rcases hmain with ⟨huses, hAimp, hBunsat⟩
  have hagree : ∀ (s₁ : BitState n) (σ : UnrollVar n → Bool),
      (∀ i, σ (.common i) = s₁ i) →
      ∀ v, (isUnrollAVar v && isUnrollBVar v) = true → liftFrontier s₁ v = σ v := by
    intro s₁ σ hσ v hv
    cases v with
    | aLocal _ => simp [isUnrollAVar, isUnrollBVar] at hv
    | common i => simp [liftFrontier, hσ i]
    | bLocal _ _ => simp [isUnrollAVar, isUnrollBVar] at hv
  refine ⟨?_, ?_⟩
  · intro s₁ ⟨s₀, hR, hstep⟩
    rcases hAenc s₀ s₁ ⟨hR, hstep⟩ with ⟨σ, hσ, hsatA⟩
    have heq := evalFormula_congr_of_usesOnlyVars huses (hagree s₁ σ hσ)
    simpa [extractBitStateInterpolant, heq] using hAimp σ hsatA
  · intro s₁ hP hcum
    rcases hBenc s₁ hcum with ⟨σ, hσ, hsatB⟩
    have heq := evalFormula_congr_of_usesOnlyVars huses (hagree s₁ σ hσ)
    have hfalse := hBunsat σ hsatB
    rw [extractBitStateInterpolant, heq, hfalse] at hP
    cases hP

/-- Concrete 2-bit CNF partition `A`: `aLocal 0 = true` and `aLocal 0 → common 0`
(i.e. `s₀[0] = 1` transitions to `s₁[0] = 1`). -/
def sampleBitA : CNF (UnrollVar 2) :=
  [[⟨.aLocal 0, true⟩], [⟨.aLocal 0, false⟩, ⟨.common 0, true⟩]]

/-- Concrete 2-bit CNF partition `B`: `common 0 → bLocal 0 0` and `¬ bLocal 0 0`
(i.e. `s₁[0] = 1` cannot reach a bad state requiring `bLocal 0 0 = false`). -/
def sampleBitB : CNF (UnrollVar 2) :=
  [[⟨.common 0, false⟩, ⟨.bLocal 0 0, true⟩], [⟨.bLocal 0 0, false⟩]]

/-- Explicit resolution refutation of `sampleBitA ∧ sampleBitB`. -/
def sampleBitRefutation : ResProof (UnrollVar 2) sampleBitA sampleBitB [] :=
  let pA0 : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.aLocal 0, true⟩] :=
    .leafA _ (by simp [sampleBitA])
  let pA1 : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.aLocal 0, false⟩, ⟨.common 0, true⟩] :=
    .leafA _ (by simp [sampleBitA])
  let pCommon : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.common 0, true⟩] :=
    .resolve (UnrollVar.aLocal 0) pA0 pA1
  let pB0 : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.common 0, false⟩, ⟨.bLocal 0 0, true⟩] :=
    .leafB _ (by simp [sampleBitB])
  let pB1 : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.bLocal 0 0, false⟩] :=
    .leafB _ (by simp [sampleBitB])
  let pNotCommon : ResProof (UnrollVar 2) sampleBitA sampleBitB [⟨.common 0, false⟩] :=
    .resolve (UnrollVar.bLocal 0 0) pB0 pB1
  .resolve (UnrollVar.common 0) pCommon pNotCommon

/-- Kernel-computable witness: McMillan's resolution extractor on `sampleBitRefutation` produces
an interpolant evaluating to `true` iff frontier bit `s₁[0] = true`. -/
theorem sampleBitRefutation_interp_eval :
    evalFormula (liftFrontier (fun i : Fin 2 => i == 0))
      (mcmillanInterp isUnrollBVar sampleBitRefutation) = true ∧
    evalFormula (liftFrontier (fun _ : Fin 2 => false))
      (mcmillanInterp isUnrollBVar sampleBitRefutation) = false := by
  decide

/-! ## Section 3: Computable `FinTS n`, Path Reconstructor, and McMillan's Inner Loop -/

/-- A computable Boolean state mask over `Fin n`. -/
abbrev StateMask (n : ℕ) := Fin n → Bool

/-- A computable finite transition system on `Fin n`. -/
structure FinTS (n : ℕ) where
  -- Initial state indicator mask.
  init : StateMask n
  -- Transition relation indicator.
  trans : Fin n → Fin n → Bool
  -- Bad state indicator mask.
  bad : StateMask n

/-- Semantic `TransitionSystem (Fin n)` induced by a computable `FinTS n`. -/
def FinTS.toTS {n : ℕ} (M : FinTS n) : TransitionSystem (Fin n) where
  init := fun s => M.init s = true
  trans := fun s t => M.trans s t = true
  bad := fun s => M.bad s = true

/-- State predicate denoted by a Boolean mask `R : StateMask n`. -/
def maskMem {n : ℕ} (R : StateMask n) : Fin n → Prop :=
  fun s => R s = true

/-- Computable subset test `R₁ ⊆ R₂` for Boolean state masks. -/
def maskSubsetB {n : ℕ} (R₁ R₂ : StateMask n) : Bool :=
  (List.finRange n).all (fun s => !R₁ s || R₂ s)

/-- Pointwise union of two Boolean state masks. -/
def maskUnion {n : ℕ} (R₁ R₂ : StateMask n) : StateMask n :=
  fun s => R₁ s || R₂ s

/-- Cardinality of a Boolean state mask (number of `true` entries in `Fin n`). -/
def maskCard {n : ℕ} (R : StateMask n) : ℕ :=
  (List.finRange n).countP R

/-- Computable 1-step forward image `Post` on `StateMask n`. -/
def postMask {n : ℕ} (M : FinTS n) (R : StateMask n) : StateMask n :=
  fun t => (List.finRange n).any (fun s => R s && M.trans s t)

/-- Computable 1-step backward preimage `Pre` on `StateMask n`. -/
def preMask {n : ℕ} (M : FinTS n) (Q : StateMask n) : StateMask n :=
  fun s => (List.finRange n).any (fun t => M.trans s t && Q t)

/-- Computable cumulative suffix mask `B_k`: `cumSuffixMask M 0 = ∅`, `cumSuffixMask M 1 = M.bad`,
and `cumSuffixMask M (k + 1) = cumSuffixMask M k ∪ preMask M (cumSuffixMask M k)`. -/
def cumSuffixMask {n : ℕ} (M : FinTS n) : ℕ → StateMask n
  | 0 => fun _ => false
  | 1 => M.bad
  | k + 2 =>
    let prev := cumSuffixMask M (k + 1)
    maskUnion prev (preMask M prev)

/-- Computable satisfiability check for McMillan's unrolling `A(R) ∧ B_k`. -/
def unrollSatB {n : ℕ} (M : FinTS n) (k : ℕ) (R : StateMask n) : Bool :=
  (List.finRange n).any (fun s =>
    R s && (List.finRange n).any (fun t => M.trans s t && cumSuffixMask M k t))

/-- Exact bridge between `maskSubsetB` and `SubsetP`. -/
theorem maskSubsetB_eq_true_iff {n : ℕ} (R₁ R₂ : StateMask n) :
    maskSubsetB R₁ R₂ = true ↔ SubsetP (maskMem R₁) (maskMem R₂) := by
  simp only [maskSubsetB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', SubsetP, maskMem]
  constructor
  · intro h s hs
    rcases h s with hf | ht
    · rw [hs] at hf; cases hf
    · exact ht
  · intro h s
    cases h1 : R₁ s with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h s h1)

/-- Semantic bridge for `maskUnion`. -/
theorem maskMem_union {n : ℕ} (R₁ R₂ : StateMask n) (s : Fin n) :
    maskMem (maskUnion R₁ R₂) s ↔ maskMem R₁ s ∨ maskMem R₂ s := by
  simp [maskMem, maskUnion, Bool.or_eq_true]

/-- Helper: `List.countP` is monotone under pointwise Boolean implication. -/
private theorem countP_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | true =>
      have hq : q a = true := h a List.mem_cons_self hp
      rw [hq]
      simp only [↓reduceIte]
      omega

/-- Helper: `List.countP` increases strictly if `p ≤ q` on `l` and some element of `l` has
`p x = false ∧ q x = true`. -/
private theorem countP_lt_of_imp_strict {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hs : ∃ x ∈ l, p x = false ∧ q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil =>
    rcases hs with ⟨_, hmem, _⟩
    cases hmem
  | cons a as ih =>
    simp only [List.countP_cons]
    have htail_le := countP_le_of_imp as p q (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases hs with ⟨x, hmem, hpx, hqx⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_tail
    · rw [hpx, hqx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have htail_lt := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) ⟨x, hmem_tail, hpx, hqx⟩
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | true =>
        have hq : q a = true := h a List.mem_cons_self hp
        rw [hq]
        simp only [↓reduceIte]
        omega

/-- Every Boolean state mask on `Fin n` has cardinality at most `n`. -/
theorem maskCard_le {n : ℕ} (R : StateMask n) : maskCard R ≤ n := by
  have h := List.countP_le_length (p := R) (l := List.finRange n)
  simpa [maskCard] using h

/-- If `R ⊆ R'` and `maskSubsetB R' R = false`, then `maskCard R < maskCard R'`. -/
theorem maskCard_lt_of_subset_not_subset {n : ℕ} {R R' : StateMask n}
    (hsub : SubsetP (maskMem R) (maskMem R')) (hnot : maskSubsetB R' R = false) :
    maskCard R < maskCard R' := by
  have hex : ∃ s : Fin n, R s = false ∧ R' s = true := by
    by_contra hall
    have htrue : maskSubsetB R' R = true := by
      rw [maskSubsetB_eq_true_iff]
      intro s hs'
      cases hs : R s with
      | true => exact hs
      | false => exact False.elim (hall ⟨s, hs, hs'⟩)
    rw [htrue] at hnot
    cases hnot
  rcases hex with ⟨s, hs0, hs1⟩
  exact countP_lt_of_imp_strict (List.finRange n) R R'
    (fun x _ hx => hsub x hx) ⟨s, List.mem_finRange s, hs0, hs1⟩

/-- Exact semantic bridge for `postMask`. -/
theorem postMask_eq_true_iff {n : ℕ} (M : FinTS n) (R : StateMask n) (t : Fin n) :
    postMask M R t = true ↔ Post M.toTS.trans (maskMem R) t := by
  simp [postMask, Post, FinTS.toTS, maskMem]

/-- Exact semantic bridge for `preMask`. -/
theorem preMask_eq_true_iff {n : ℕ} (M : FinTS n) (Q : StateMask n) (s : Fin n) :
    preMask M Q s = true ↔ Pre M.toTS.trans (maskMem Q) s := by
  simp [preMask, Pre, FinTS.toTS, maskMem]

/-- Exact semantic bridge for `cumSuffixMask`. -/
theorem cumSuffixMask_eq_true_iff {n : ℕ} (M : FinTS n) (k : ℕ) (s : Fin n) :
    cumSuffixMask M k s = true ↔ CumSuffix M.toTS k s := by
  induction k generalizing s with
  | zero =>
    simp [cumSuffixMask, CumSuffix]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [cumSuffixMask, CumSuffix, BackwardBadWithin]
      constructor
      · intro h
        exact ⟨0, le_rfl, h⟩
      · rintro ⟨j, hj, hpre⟩
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        exact hpre
    | succ m' =>
      change (maskUnion (cumSuffixMask M (m' + 1))
        (preMask M (cumSuffixMask M (m' + 1))) s = true) ↔
        BackwardBadWithin M.toTS (m' + 1) s
      rw [backwardBadWithin_succ_iff]
      simp only [maskUnion, Bool.or_eq_true, preMask_eq_true_iff]
      have h1 : cumSuffixMask M (m' + 1) s = true ↔ BackwardBadWithin M.toTS m' s := ih s
      have h2 : Pre M.toTS.trans (maskMem (cumSuffixMask M (m' + 1))) s ↔
          Pre M.toTS.trans (BackwardBadWithin M.toTS m') s := by
        constructor
        · rintro ⟨t, hst, ht⟩
          exact ⟨t, hst, (ih t).mp ht⟩
        · rintro ⟨t, hst, ht⟩
          exact ⟨t, hst, (ih t).mpr ht⟩
      rw [h1, h2]

/-- Exact semantic bridge for `unrollSatB`. -/
theorem unrollSatB_eq_true_iff {n : ℕ} (M : FinTS n) (k : ℕ) (R : StateMask n) :
    unrollSatB M k R = true ↔ UnrollSat M.toTS k (maskMem R) := by
  simp only [unrollSatB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    UnrollSat, PrefixRel, FinTS.toTS, maskMem, cumSuffixMask_eq_true_iff]
  constructor
  · rintro ⟨s₀, hR, s₁, hstep, hsuf⟩
    exact ⟨s₀, s₁, ⟨hR, hstep⟩, hsuf⟩
  · rintro ⟨s₀, s₁, ⟨hR, hstep⟩, hsuf⟩
    exact ⟨s₀, hR, s₁, hstep, hsuf⟩

/-! ### List-Based Concrete Counterexample Paths & Computable Reconstructor -/

/-- Adjacent-step validity of a finite list of states under transition relation `T`. -/
def ValidPath {S : Type u} (T : S → S → Prop) : List S → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => T a b ∧ ValidPath T (b :: rest)

/-- A concrete list counterexample `π` starts in `TS.init`, follows `TS.trans` at every step,
and ends in `TS.bad`. -/
def IsPathCounterexample {S : Type u} (TS : TransitionSystem S) (π : List S) : Prop :=
  ∃ hne : π ≠ [],
    TS.init (π.head hne) ∧ ValidPath TS.trans π ∧ TS.bad (π.getLast hne)

/-- Every state along a valid list path starting in `R` is reachable via `PostN`. -/
theorem postN_getLast_of_validPath {S : Type u} {T : S → S → Prop} {R : S → Prop} :
    ∀ {π : List S} (hne : π ≠ []),
      R (π.head hne) → ValidPath T π → PostN T (π.length - 1) R (π.getLast hne)
  | [], hne, _, _ => False.elim (hne rfl)
  | [a], _, hR, _ => hR
  | a :: b :: rest, _, hR, ⟨hab, hrest⟩ => by
    have hrec := postN_getLast_of_validPath (R := Post T R) (π := b :: rest)
      (List.cons_ne_nil b rest) ⟨a, hR, hab⟩ hrest
    have hshift : ∀ (m : ℕ) (P : S → Prop) (x : S),
        PostN T m (Post T P) x → PostN T (m + 1) P x := by
      intro m
      induction m with
      | zero => intro P x hx; exact hx
      | succ m ih =>
        intro P x ⟨u, hu, hux⟩
        exact ⟨u, ih P u hu, hux⟩
    have hlen : (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 := by simp
    rw [hlen]
    exact hshift ((b :: rest).length - 1) R ((b :: rest).getLast (List.cons_ne_nil b rest)) hrec

/-- Every list counterexample implies `BMC TS (π.length - 1)` and refutes `Safe TS`. -/
theorem bmc_of_isPathCounterexample {S : Type u} {TS : TransitionSystem S} {π : List S}
    (hce : IsPathCounterexample TS π) :
    BMC TS (π.length - 1) := by
  rcases hce with ⟨hne, hinit, hval, hbad⟩
  exact (bmc_iff_exists_postN TS (π.length - 1)).mpr
    ⟨π.getLast hne, postN_getLast_of_validPath hne hinit hval, hbad⟩

/-- Every list counterexample refutes `Safe TS`. -/
theorem not_safe_of_isPathCounterexample {S : Type u} {TS : TransitionSystem S} {π : List S}
    (hce : IsPathCounterexample TS π) :
    ¬ Safe TS :=
  bmc_sound (bmc_of_isPathCounterexample hce)

/-- Reconstruct a concrete suffix path from state `s` to `M.bad` given `cumSuffixMask M k s = true`. -/
def buildSuffixPath {n : ℕ} (M : FinTS n) : ℕ → Fin n → Option (List (Fin n))
  | 0, _ => none
  | 1, s => if M.bad s then some [s] else none
  | k + 2, s =>
    if M.bad s then
      some [s]
    else
      match (List.finRange n).find? (fun t => M.trans s t && cumSuffixMask M (k + 1) t) with
      | some t => (buildSuffixPath M (k + 1) t).map (fun rest => s :: rest)
      | none => none

/-- Soundness of `buildSuffixPath`: any returned path starts at `s`, follows `M.trans`, and ends
in `M.bad`. -/
theorem buildSuffixPath_sound {n : ℕ} (M : FinTS n) :
    ∀ {k : ℕ} {s : Fin n} {π : List (Fin n)},
      buildSuffixPath M k s = some π →
      ∃ hne : π ≠ [], π.head hne = s ∧ ValidPath M.toTS.trans π ∧ M.toTS.bad (π.getLast hne)
  | 0, _, _, h => by simp [buildSuffixPath] at h
  | 1, s, π, h => by
    simp only [buildSuffixPath] at h
    split at h
    · rename_i hbad
      cases h
      exact ⟨List.cons_ne_nil s [], rfl, trivial, hbad⟩
    · cases h
  | k + 2, s, π, h => by
    simp only [buildSuffixPath] at h
    split at h
    · rename_i hbad
      cases h
      exact ⟨List.cons_ne_nil s [], rfl, trivial, hbad⟩
    · cases hfind :
          (List.finRange n).find? (fun t => M.trans s t && cumSuffixMask M (k + 1) t) with
      | none =>
        rw [hfind] at h
        cases h
      | some t =>
        rw [hfind] at h
        dsimp only at h
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true] at hpred
        cases hrec : buildSuffixPath M (k + 1) t with
        | none =>
          rw [hrec] at h
          cases h
        | some rest =>
          rw [hrec] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rcases buildSuffixPath_sound M hrec with ⟨hne_rest, hhead, hval, hlast⟩
          refine ⟨List.cons_ne_nil s rest, rfl, ?_, ?_⟩
          · cases rest with
            | nil => exact False.elim (hne_rest rfl)
            | cons u us =>
              have htu : u = t := hhead
              subst htu
              exact ⟨hpred.1, hval⟩
          · simpa [List.getLast_cons hne_rest] using hlast

/-- Completeness of `buildSuffixPath`: whenever `cumSuffixMask M k s = true`, `buildSuffixPath`
returns `some π`. -/
theorem buildSuffixPath_complete {n : ℕ} (M : FinTS n) :
    ∀ {k : ℕ} {s : Fin n},
      cumSuffixMask M k s = true → ∃ π, buildSuffixPath M k s = some π
  | 0, _, h => by simp [cumSuffixMask] at h
  | 1, s, h => by
    have hbad : M.bad s = true := h
    exact ⟨[s], by simp [buildSuffixPath, hbad]⟩
  | k + 2, s, h => by
    cases hbad : M.bad s with
    | true =>
      exact ⟨[s], by simp [buildSuffixPath, hbad]⟩
    | false =>
      have hcum : BackwardBadWithin M.toTS (k + 1) s := (cumSuffixMask_eq_true_iff M (k + 2) s).mp h
      rcases hcum with ⟨j, hj, hpre⟩
      cases j with
      | zero =>
        change M.bad s = true at hpre
        rw [hbad] at hpre
        cases hpre
      | succ j' =>
        rcases hpre with ⟨t, hst, ht⟩
        have htsuf : cumSuffixMask M (k + 1) t = true :=
          (cumSuffixMask_eq_true_iff M (k + 1) t).mpr ⟨j', Nat.le_of_succ_le_succ hj, ht⟩
        have hex : ∃ u ∈ List.finRange n,
            (M.trans s u && cumSuffixMask M (k + 1) u) = true :=
          ⟨t, List.mem_finRange t, by simp [show M.trans s t = true from hst, htsuf]⟩
        rcases (List.find?_isSome.mpr hex |> Option.isSome_iff_exists.mp) with ⟨u, hfind⟩
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true] at hpred
        rcases buildSuffixPath_complete M hpred.2 with ⟨rest, hrec⟩
        refine ⟨s :: rest, ?_⟩
        simp [buildSuffixPath, hbad, hfind, hrec]

/-- Reconstruct a concrete counterexample path starting from `M.init` when `A(I) ∧ B_k` is SAT. -/
def findCounterexampleFromInit {n : ℕ} (M : FinTS n) (k : ℕ) : Option (List (Fin n)) :=
  match (List.finRange n).find? (fun s =>
      M.init s && (List.finRange n).any (fun t => M.trans s t && cumSuffixMask M k t)) with
  | none => none
  | some s =>
    match (List.finRange n).find? (fun t => M.trans s t && cumSuffixMask M k t) with
    | none => none
    | some t => (buildSuffixPath M k t).map (fun rest => s :: rest)

/-- Soundness of `findCounterexampleFromInit`: any returned path is a genuine counterexample. -/
theorem findCounterexampleFromInit_sound {n : ℕ} {M : FinTS n} {k : ℕ} {π : List (Fin n)}
    (h : findCounterexampleFromInit M k = some π) :
    IsPathCounterexample M.toTS π := by
  unfold findCounterexampleFromInit at h
  cases h1 : (List.finRange n).find? (fun s =>
      M.init s && (List.finRange n).any (fun t => M.trans s t && cumSuffixMask M k t)) with
  | none => rw [h1] at h; cases h
  | some s =>
    rw [h1] at h
    dsimp only at h
    have hs := List.find?_some h1
    simp only [Bool.and_eq_true] at hs
    cases h2 : (List.finRange n).find? (fun t => M.trans s t && cumSuffixMask M k t) with
    | none => rw [h2] at h; cases h
    | some t =>
      rw [h2] at h
      dsimp only at h
      have ht := List.find?_some h2
      simp only [Bool.and_eq_true] at ht
      cases h3 : buildSuffixPath M k t with
      | none => rw [h3] at h; cases h
      | some rest =>
        rw [h3] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases buildSuffixPath_sound M h3 with ⟨hne_rest, hhead, hval, hlast⟩
        refine ⟨List.cons_ne_nil s rest, hs.1, ?_, ?_⟩
        · cases rest with
          | nil => exact False.elim (hne_rest rfl)
          | cons u us =>
            have htu : u = t := hhead
            subst htu
            exact ⟨ht.1, hval⟩
        · simpa [List.getLast_cons hne_rest] using hlast

/-- Completeness of `findCounterexampleFromInit`: whenever `unrollSatB M k M.init = true`, it
returns `some π` with `IsPathCounterexample M.toTS π`. -/
theorem findCounterexampleFromInit_of_unrollSatB {n : ℕ} {M : FinTS n} {k : ℕ}
    (hsat : unrollSatB M k M.init = true) :
    ∃ π, findCounterexampleFromInit M k = some π ∧ IsPathCounterexample M.toTS π := by
  have hex1 : ∃ s ∈ List.finRange n,
      (M.init s && (List.finRange n).any (fun t => M.trans s t && cumSuffixMask M k t)) = true := by
    simpa [unrollSatB, List.any_eq_true] using hsat
  rcases (List.find?_isSome.mpr hex1 |> Option.isSome_iff_exists.mp) with ⟨s, h1⟩
  have hs := List.find?_some h1
  simp only [Bool.and_eq_true] at hs
  have hex2 : ∃ t ∈ List.finRange n, (M.trans s t && cumSuffixMask M k t) = true :=
    List.any_eq_true.mp hs.2
  rcases (List.find?_isSome.mpr hex2 |> Option.isSome_iff_exists.mp) with ⟨t, h2⟩
  have ht := List.find?_some h2
  simp only [Bool.and_eq_true] at ht
  rcases buildSuffixPath_complete M ht.2 with ⟨rest, h3⟩
  have hres : findCounterexampleFromInit M k = some (s :: rest) := by
    simp [findCounterexampleFromInit, h1, h2, h3]
  exact ⟨s :: rest, hres, findCounterexampleFromInit_sound hres⟩

/-! ### Valid State-Interpolator Oracles & McMillan's Inner Fixed-Point Loop (`imcInner`) -/

/-- A valid state-interpolant oracle for a finite transition system `M : FinTS n`. -/
structure InterpolatorOracle {n : ℕ} (M : FinTS n) where
  -- Given unrolling depth `k` and current over-approximation mask `R`, returns an interpolant
  -- mask `P`.
  interp : ℕ → StateMask n → StateMask n
  -- Correctness: whenever `k ≥ 1` and `A(R) ∧ B_k` is UNSAT, `interp k R` is a valid state
  -- interpolant for `(A(R), B_k)`.
  valid : ∀ k ≥ 1, ∀ R : StateMask n,
    unrollSatB M k R = false → IsStateInterpolant M.toTS k (maskMem R) (maskMem (interp k R))

/-- The canonical minimal (exact-image) interpolator oracle `P = Post T R`. -/
def minOracle {n : ℕ} (M : FinTS n) : InterpolatorOracle M where
  interp := fun _ R => postMask M R
  valid := by
    intro k _ R hunsat
    have hnsat : ¬ UnrollSat M.toTS k (maskMem R) := by
      rw [← unrollSatB_eq_true_iff]
      simp [hunsat]
    have hmin := minInterpolant_isStateInterpolant hnsat
    refine ⟨?_, ?_⟩
    · intro s hp
      exact (postMask_eq_true_iff M R s).mpr hp
    · intro s hp hcum
      exact hmin.2 s ((postMask_eq_true_iff M R s).mp hp) hcum

/-- The canonical maximal (coarsest) interpolator oracle `P = ¬ CumSuffix k`. -/
def maxOracle {n : ℕ} (M : FinTS n) : InterpolatorOracle M where
  interp := fun k _ => fun s => !(cumSuffixMask M k s)
  valid := by
    intro k _ R hunsat
    have hnsat : ¬ UnrollSat M.toTS k (maskMem R) := by
      rw [← unrollSatB_eq_true_iff]
      simp [hunsat]
    have hmax := maxInterpolant_isStateInterpolant hnsat
    refine ⟨?_, ?_⟩
    · intro s hp
      have hnc : ¬ CumSuffix M.toTS k s := hmax.1 s hp
      have hcf : cumSuffixMask M k s = false := by
        cases h : cumSuffixMask M k s with
        | false => rfl
        | true => exact False.elim (hnc ((cumSuffixMask_eq_true_iff M k s).mp h))
      simp [maskMem, hcf]
    · intro s hp hcum
      have hct : cumSuffixMask M k s = true := (cumSuffixMask_eq_true_iff M k s).mpr hcum
      simp [maskMem, hct] at hp

/-- Outcome of McMillan's inner over-approximation fixed-point loop `imcInner`. -/
inductive InnerResult (n : ℕ) : Type where
  -- Fixed point reached: `inv` is a genuine inductive invariant proving `Safe`.
  | safe (inv : StateMask n)
  -- Real counterexample discovered at inner iteration `0` (`R₀ = I`).
  | counterexample (path : List (Fin n))
  -- Spurious SAT discovered at inner iteration `iter > 0`: caller must increment `k`.
  | spurious

/-- Recursive engine for McMillan's inner fixed-point loop (`imcInnerAux`).
Tracks remaining expansion `fuel`, inner iteration counter `iter`, and current over-approximation
mask `R`. -/
def imcInnerAux {n : ℕ} (M : FinTS n) (interp : ℕ → StateMask n → StateMask n)
    (k : ℕ) : ℕ → ℕ → StateMask n → InnerResult n
  | 0, _, _ => .spurious
  | fuel + 1, iter, R =>
    if unrollSatB M k R then
      if iter == 0 then
        match findCounterexampleFromInit M k with
        | some π => .counterexample π
        | none => .spurious
      else
        .spurious
    else
      let P := interp k R
      let R' := maskUnion R P
      if maskSubsetB R' R then
        .safe R
      else
        imcInnerAux M interp k fuel (iter + 1) R'

/-- **McMillan's Inner Fixed-Point Loop (`imcInner`):** Starts at `R₀ = M.init` with `n + 1`
steps of expansion fuel (strictly more than the maximum possible strict subset chain length `n`). -/
def imcInner {n : ℕ} (M : FinTS n) (interp : ℕ → StateMask n → StateMask n) (k : ℕ) :
    InnerResult n :=
  imcInnerAux M interp k (n + 1) 0 M.init

/-- Soundness of `imcInnerAux` on `.safe inv`: if the running mask `R` contains `M.init` and is
disjoint from `M.bad`, then `.safe inv` certifies a genuine inductive invariant `inv`. -/
theorem imcInnerAux_safe_sound {n : ℕ} {M : FinTS n} (O : InterpolatorOracle M)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {fuel iter : ℕ} {R inv : StateMask n},
      SubsetP M.toTS.init (maskMem R) →
      DisjointP (maskMem R) M.toTS.bad →
      imcInnerAux M O.interp k fuel iter R = .safe inv →
      IsInductiveInvariant M.toTS (maskMem inv)
  | 0, _, _, _, _, _, h => by simp [imcInnerAux] at h
  | fuel + 1, iter, R, inv, hinit, hdisj, h => by
    simp only [imcInnerAux] at h
    cases hsat : unrollSatB M k R with
    | true =>
      rw [hsat] at h
      simp only [↓reduceIte] at h
      split at h
      · cases hfind : findCounterexampleFromInit M k <;> rw [hfind] at h <;> cases h
      · cases h
    | false =>
      rw [hsat] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hP : IsStateInterpolant M.toTS k (maskMem R) (maskMem (O.interp k R)) :=
        O.valid k hk R hsat
      cases hsub : maskSubsetB (maskUnion R (O.interp k R)) R with
      | true =>
        rw [hsub] at h
        simp only [↓reduceIte, InnerResult.safe.injEq] at h
        subst h
        have hsubP := (maskSubsetB_eq_true_iff (maskUnion R (O.interp k R)) R).mp hsub
        refine ⟨hinit, ?_, hdisj⟩
        intro s hpost
        have hmemP : maskMem (O.interp k R) s := hP.1 s hpost
        exact hsubP s ((maskMem_union R (O.interp k R) s).mpr (Or.inr hmemP))
      | false =>
        rw [hsub] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hinit' : SubsetP M.toTS.init (maskMem (maskUnion R (O.interp k R))) :=
          fun s hs => (maskMem_union R (O.interp k R) s).mpr (Or.inl (hinit s hs))
        have hdisjP : DisjointP (maskMem (O.interp k R)) M.toTS.bad :=
          stateInterpolant_disjoint_bad hk hP
        have hdisj' : DisjointP (maskMem (maskUnion R (O.interp k R))) M.toTS.bad := by
          intro s hs hbad
          rcases (maskMem_union R (O.interp k R) s).mp hs with hR | hPm
          · exact hdisj s hR hbad
          · exact hdisjP s hPm hbad
        exact imcInnerAux_safe_sound O hk hinit' hdisj' h

/-- Soundness of `imcInnerAux` on `.counterexample π`: any returned path is a genuine
counterexample refuting `Safe M.toTS`. -/
theorem imcInnerAux_counterexample_sound {n : ℕ} {M : FinTS n}
    (interp : ℕ → StateMask n → StateMask n) {k : ℕ} :
    ∀ {fuel iter : ℕ} {R : StateMask n} {π : List (Fin n)},
      imcInnerAux M interp k fuel iter R = .counterexample π →
      IsPathCounterexample M.toTS π
  | 0, _, _, _, h => by simp [imcInnerAux] at h
  | fuel + 1, iter, R, π, h => by
    simp only [imcInnerAux] at h
    cases hsat : unrollSatB M k R with
    | true =>
      rw [hsat] at h
      simp only [↓reduceIte] at h
      split at h
      · cases hfind : findCounterexampleFromInit M k with
        | none => rw [hfind] at h; cases h
        | some p =>
          rw [hfind] at h
          simp only [InnerResult.counterexample.injEq] at h
          subst h
          exact findCounterexampleFromInit_sound hfind
      · cases h
    | false =>
      rw [hsat] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · exact imcInnerAux_counterexample_sound interp h

/-- **Inner Loop Soundness (`imcInner`):**
- If `M.init ∩ M.bad = ∅` and `imcInner M O.interp k = .safe inv` (`k ≥ 1`), then `inv` is an
  inductive invariant proving `Safe M.toTS`.
- If `imcInner M interp k = .counterexample π`, then `π` is a genuine concrete counterexample
  refuting `Safe M.toTS`. -/
theorem imcInner_safe_sound {n : ℕ} {M : FinTS n} (O : InterpolatorOracle M)
    {k : ℕ} (hk : 1 ≤ k) (h0 : DisjointP M.toTS.init M.toTS.bad) {inv : StateMask n}
    (h : imcInner M O.interp k = .safe inv) :
    IsInductiveInvariant M.toTS (maskMem inv) :=
  imcInnerAux_safe_sound O hk (fun _ hs => hs) h0 h

/-- Counterexample soundness for `imcInner`. -/
theorem imcInner_counterexample_sound {n : ℕ} {M : FinTS n}
    (interp : ℕ → StateMask n → StateMask n) {k : ℕ} {π : List (Fin n)}
    (h : imcInner M interp k = .counterexample π) :
    IsPathCounterexample M.toTS π :=
  imcInnerAux_counterexample_sound interp h

/-- At `k ≥ 1`, if `A(M.init) ∧ B_k` is SAT, then `imcInner` catches a real counterexample
immediately at `iter = 0`. -/
theorem imcInner_counterexample_of_unrollSatB_init {n : ℕ} {M : FinTS n}
    (interp : ℕ → StateMask n → StateMask n) {k : ℕ}
    (hsat : unrollSatB M k M.init = true) :
    ∃ π, imcInner M interp k = .counterexample π ∧ IsPathCounterexample M.toTS π := by
  rcases findCounterexampleFromInit_of_unrollSatB hsat with ⟨π, hfind, hce⟩
  refine ⟨π, ?_, hce⟩
  simp [imcInner, imcInnerAux, hsat, hfind]

/-- **Guaranteed Fixed-Point Convergence under Full Backward Capture:**
Whenever `R` is disjoint from `CanReachBad M.toTS`, `k ≥ 1`, `CumSuffix M.toTS k` captures all of
`CanReachBad M.toTS`, and `n - maskCard R < fuel`, `imcInnerAux` NEVER hits a spurious SAT and
MUST terminate at `.safe inv` within `fuel` steps! -/
theorem imcInnerAux_converges_of_full_backward_capture {n : ℕ} {M : FinTS n}
    (O : InterpolatorOracle M) {k : ℕ} (hk : 1 ≤ k)
    (hcap : ∀ s, CumSuffix M.toTS k s ↔ CanReachBad M.toTS s) :
    ∀ {fuel iter : ℕ} {R : StateMask n},
      n - maskCard R < fuel →
      DisjointP (maskMem R) (CanReachBad M.toTS) →
      ∃ inv, imcInnerAux M O.interp k fuel iter R = .safe inv
  | 0, _, _, hfuel, _ => by omega
  | fuel + 1, iter, R, hfuel, hdisj => by
    have hnsat : unrollSatB M k R = false := by
      cases h : unrollSatB M k R with
      | false => rfl
      | true =>
        rcases (unrollSatB_eq_true_iff M k R).mp h with ⟨s₀, s₁, ⟨hR, hstep⟩, hsuf⟩
        rcases (hcap s₁).mp hsuf with ⟨m, hm⟩
        exact False.elim (hdisj s₀ hR ⟨m + 1, s₁, hstep, hm⟩)
    simp only [imcInnerAux, hnsat, Bool.false_eq_true, ↓reduceIte]
    have hP : IsStateInterpolant M.toTS k (maskMem R) (maskMem (O.interp k R)) :=
      O.valid k hk R hnsat
    cases hsub : maskSubsetB (maskUnion R (O.interp k R)) R with
    | true =>
      exact ⟨R, by simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcard_lt : maskCard R < maskCard (maskUnion R (O.interp k R)) :=
        maskCard_lt_of_subset_not_subset
          (fun s hs => (maskMem_union R (O.interp k R) s).mpr (Or.inl hs)) hsub
      have hcard_le : maskCard (maskUnion R (O.interp k R)) ≤ n := maskCard_le _
      have hfuel' : n - maskCard (maskUnion R (O.interp k R)) < fuel := by omega
      have hdisj' : DisjointP (maskMem (maskUnion R (O.interp k R))) (CanReachBad M.toTS) := by
        intro s hs hcan
        rcases (maskMem_union R (O.interp k R) s).mp hs with hR | hPm
        · exact hdisj s hR hcan
        · exact hP.2 s hPm ((hcap s).mpr hcan)
      exact imcInnerAux_converges_of_full_backward_capture O hk hcap hfuel' hdisj'

/-- **Inner Loop Convergence Corollary at Reverse Diameter:** If `Safe M.toTS` and
`k ≥ reverseDiameter M.toTS + 1`, then `imcInner M O.interp k` ALWAYS converges to `.safe inv`
with a genuine inductive invariant `inv` within at most `n` strict expansions. -/
theorem imcInner_converges_of_ge_reverseDiameter {n : ℕ} {M : FinTS n}
    (O : InterpolatorOracle M) (hsafe : Safe M.toTS) {k : ℕ}
    (hk : reverseDiameter M.toTS + 1 ≤ k) :
    ∃ inv, imcInner M O.interp k = .safe inv ∧ IsInductiveInvariant M.toTS (maskMem inv) := by
  have hk1 : 1 ≤ k := by omega
  have hcap : ∀ s, CumSuffix M.toTS k s ↔ CanReachBad M.toTS s :=
    cumSuffix_iff_canReachBad_of_ge_reverseDiameter M.toTS hk
  have hdisj : DisjointP (maskMem M.init) (CanReachBad M.toTS) :=
    (safe_iff_init_disjoint_canReachBad M.toTS).mp hsafe
  have hfuel : n - maskCard M.init < n + 1 := by omega
  rcases imcInnerAux_converges_of_full_backward_capture O hk1 hcap hfuel hdisj with ⟨inv, hres⟩
  have h0 : DisjointP M.toTS.init M.toTS.bad :=
    fun s hs hbad => hdisj s hs ⟨0, hbad⟩
  exact ⟨inv, hres, imcInner_safe_sound O hk1 h0 hres⟩

end PNP.McMillan03InterpolantOverApproxCore
