/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KrajicekRLogWPHPUpperBounds

/-!
# Buss–Das–Knop (2020): Decision-Tree & Nondeterministic Decision-Tree Sequent Calculi

This module formalizes the decision-tree and nondeterministic decision-tree propositional sequent
calculi `LDT`, `Tree-LDT`, `LNDT`, and `Tree-LNDT`, together with the bounded-depth Gentzen
sequent fragments `1-LK`, `Tree-1-LK`, `2-LK`, `Tree-2-LK`, and unrestricted `LK`, following
Sam Buss, Anupam Das, and Alexander Knop (*CSL 2020*, LIPIcs Vol. 152, pp. 12:1–12:17,
`doi:10.4230/LIPIcs.CSL.2020.12`).

## Main Components

1. **Section 1 — Formulas, Semantics, & Translations (Definitions 2.1, 3.1–3.5, 4.1–4.4):**
   - `DTForm n` (deterministic decision-tree formulas with `0/1` constants and literal-branching
     `ite lo p hi`, equivalent to Buss–Das–Knop `A p B`), `NDTForm n` (nondeterministic decision
     trees adding binary `∨`), and `BDKLKForm n` (Boolean formulas over literals, `∧`, `∨`, and
     constants with explicit depth-1 clause/term and depth-2 CNF/DNF predicates).
   - Constructive translations `dtConj` / `dtDisj`, DNF/CNF expansions `dtTms` / `dtCls`, and
     normal-form expansion `ndtTms` / `ndtDTms` / `ndtNF`, with exact semantic preservation,
     explicit size bounds, and the depth-`k` parity decision-tree exponential witness.
2. **Section 2 — `LDT` / `Tree-LDT` & `LK` / `1-LK` / `2-LK` / `Tree-LK` Calculi:**
   - DAG-like and tree-like sequent calculi `LDT`, `Tree-LDT`, `LK` (and bounded-depth fragments
     `1-LK`, `2-LK`, `Tree-1-LK`, `Tree-2-LK`), with unconditional soundness, cut-free
     polynomial-size `Tree-LDT` derivations for Proposition 2.6 and Proposition 3.4, cut-free
     `Tree-1-LK` derivations for Proposition 3.6(a) (`dtTms A` to `dtCls A`), post-order
     Tree-to-DAG linearizers (`TreeLDT.toDAG`, `TreeBDKLK.toDAG`), and append-only proof buffers
     (`LDTBuf`, `LKBuf`) supporting the polynomial and quasipolynomial simulation compilers in
     `PNP.BDK20NondetDecisionTreeSimTheorem`.

## Literature Reference

- S. Buss, A. Das, & A. Knop, *Proof Complexity of Systems of (Non-Deterministic) Decision Trees
  and Branching Programs*, *28th EACSL Annual Conference on Computer Science Logic (CSL 2020)*,
  LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false

namespace PNP.BDK20DecisionTreeSequentCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)
open PNP.KrajicekRLogWPHPUpperBounds (QPSimulates qpsimulates_of_psimulates)

/-! ## Section 1: Decision-Tree, Nondeterministic Decision-Tree, & Boolean `LK` Formulas -/

/-- Deterministic decision-tree (`0/1-DT`) formula over `n` Boolean variables (Buss–Das–Knop
Definition 2.1): constants `0`/`1`, atomic literals `p`, and literal-conditioned branching
`ite lo p hi` (written `lo p hi` in Buss–Das–Knop, evaluating to `lo` when `p` is false and `hi`
when `p` is true). -/
inductive DTForm (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | ite (lo : DTForm n) (p : Lit n) (hi : DTForm n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `DTForm n` under truth assignment `α`. -/
def DTForm.eval {n : Nat} (α : Assignment n) : DTForm n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .ite lo p hi => if p.eval α then hi.eval α else lo.eval α

/-- Syntactic De Morgan negation of a `DTForm n` (preserving decision-tree structure). -/
def DTForm.neg {n : Nat} : DTForm n → DTForm n
  | .const b => .const (!b)
  | .atom p => .atom (negLit p)
  | .ite lo p hi => .ite lo.neg p hi.neg

/-- Syntactic size of a `DTForm n` (`≥ 1`). -/
def DTForm.size {n : Nat} : DTForm n → Nat
  | .const _ => 1
  | .atom _ => 1
  | .ite lo _ hi => lo.size + hi.size + 1

/-- Every `DTForm` has size at least `1`. -/
theorem DTForm.size_pos {n : Nat} : ∀ A : DTForm n, 1 ≤ A.size
  | .const _ => Nat.le_refl 1
  | .atom _ => Nat.le_refl 1
  | .ite _ _ _ => by dsimp only [DTForm.size]; omega

/-- Negation of a `Lit n` flips its Boolean truth value. -/
theorem eval_negLit {n : Nat} (α : Assignment n) (p : Lit n) :
    (negLit p).eval α = !(p.eval α) := by
  rcases p with ⟨v, (_ | _)⟩ <;> simp [Lit.eval, negLit]

/-- Negation of a `DTForm` flips its Boolean truth value identically. -/
theorem DTForm.eval_neg {n : Nat} (α : Assignment n) :
    ∀ A : DTForm n, A.neg.eval α = !(A.eval α)
  | .const _ => rfl
  | .atom p => eval_negLit α p
  | .ite lo p hi => by
      dsimp only [DTForm.neg, DTForm.eval]
      cases p.eval α <;> simp [DTForm.eval_neg α lo, DTForm.eval_neg α hi]

/-- Syntactic negation is an involution on `DTForm n`. -/
theorem DTForm.neg_neg {n : Nat} : ∀ A : DTForm n, A.neg.neg = A
  | .const _ => by simp [DTForm.neg]
  | .atom _ => by simp [DTForm.neg]
  | .ite lo _ hi => by simp [DTForm.neg, DTForm.neg_neg lo, DTForm.neg_neg hi]

/-- Syntactic negation preserves `DTForm.size`. -/
theorem DTForm.size_neg {n : Nat} : ∀ A : DTForm n, A.neg.size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by simp [DTForm.neg, DTForm.size, DTForm.size_neg lo, DTForm.size_neg hi]

/-- Pure-literal `DTForm` representation of `0` (`p p p̄`) matches `DTForm.const false`. -/
theorem dt_false_equiv_ite {n : Nat} (p : Lit n) (α : Assignment n) :
    (DTForm.ite (.atom p) p (.atom (negLit p))).eval α = (DTForm.const false).eval α := by
  rcases p with ⟨v, (_ | _)⟩ <;> cases h : α v <;> simp [DTForm.eval, Lit.eval, negLit, h]

/-- Pure-literal `DTForm` representation of `1` (`p̄ p p`) matches `DTForm.const true`. -/
theorem dt_true_equiv_ite {n : Nat} (p : Lit n) (α : Assignment n) :
    (DTForm.ite (.atom (negLit p)) p (.atom p)).eval α = (DTForm.const true).eval α := by
  rcases p with ⟨v, (_ | _)⟩ <;> cases h : α v <;> simp [DTForm.eval, Lit.eval, negLit, h]

/-- Nondeterministic decision-tree (`NDT`) formula over `n` Boolean variables (Buss–Das–Knop
Definition 4.1): `DT` constructors plus binary disjunction `or`. -/
inductive NDTForm (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | ite (lo : NDTForm n) (p : Lit n) (hi : NDTForm n)
  | or (A B : NDTForm n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of an `NDTForm n`. -/
def NDTForm.eval {n : Nat} (α : Assignment n) : NDTForm n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .ite lo p hi => if p.eval α then hi.eval α else lo.eval α
  | .or A B => A.eval α || B.eval α

/-- Syntactic size of an `NDTForm n` (`≥ 1`). -/
def NDTForm.size {n : Nat} : NDTForm n → Nat
  | .const _ => 1
  | .atom _ => 1
  | .ite lo _ hi => lo.size + hi.size + 1
  | .or A B => A.size + B.size + 1

/-- Every `NDTForm` has size at least `1`. -/
theorem NDTForm.size_pos {n : Nat} : ∀ A : NDTForm n, 1 ≤ A.size
  | .const _ => Nat.le_refl 1
  | .atom _ => Nat.le_refl 1
  | .ite _ _ _ => by dsimp only [NDTForm.size]; omega
  | .or _ _ => by dsimp only [NDTForm.size]; omega

/-- Canonical embedding of deterministic decision trees into nondeterministic decision trees. -/
def DTForm.toNDT {n : Nat} : DTForm n → NDTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ite lo p hi => .ite lo.toNDT p hi.toNDT

/-- Embedding `DTForm.toNDT` preserves semantics identically. -/
theorem DTForm.eval_toNDT {n : Nat} (α : Assignment n) :
    ∀ A : DTForm n, A.toNDT.eval α = A.eval α
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by
      dsimp only [DTForm.toNDT, NDTForm.eval, DTForm.eval]
      rw [DTForm.eval_toNDT α lo, DTForm.eval_toNDT α hi]

/-- Embedding `DTForm.toNDT` preserves size identically. -/
theorem DTForm.size_toNDT {n : Nat} : ∀ A : DTForm n, A.toNDT.size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by simp [DTForm.toNDT, NDTForm.size, DTForm.size, DTForm.size_toNDT lo,
      DTForm.size_toNDT hi]

/-- Predicate checking that an `NDTForm` is `∨`-free (a deterministic decision tree). -/
def NDTForm.isDT {n : Nat} : NDTForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .ite lo _ hi => lo.isDT && hi.isDT
  | .or _ _ => false

/-- Normal-form predicate on `NDTForm` (Buss–Das–Knop Definition 4.3): disjunctions occur only above
deterministic decision trees. -/
def NDTForm.isNormalForm {n : Nat} : NDTForm n → Bool
  | .or A B => A.isNormalForm && B.isNormalForm
  | A => A.isDT

/-- Every embedded `DTForm` satisfies `isDT = true`. -/
theorem DTForm.toNDT_isDT {n : Nat} : ∀ A : DTForm n, A.toNDT.isDT = true
  | .const _ => rfl
  | .atom _ => rfl
  | .ite lo _ hi => by simp [DTForm.toNDT, NDTForm.isDT, DTForm.toNDT_isDT lo, DTForm.toNDT_isDT hi]

/-- Every `∨`-free `NDTForm` is in normal form. -/
theorem NDTForm.isNormalForm_of_isDT {n : Nat} :
    ∀ A : NDTForm n, A.isDT = true → A.isNormalForm = true
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ite _ _ _, h => h
  | .or _ _, h => by cases h

/-- Binary Boolean formula over literals, `∧`, `∨`, and `0/1` constants for Buss–Das–Knop's `LK`,
`1-LK`, and `2-LK` sequent calculi (Section 3). -/
inductive BDKLKForm (n : Nat) where
  | const (b : Bool)
  | atom (p : Lit n)
  | and (A B : BDKLKForm n)
  | or (A B : BDKLKForm n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `BDKLKForm n`. -/
def BDKLKForm.eval {n : Nat} (α : Assignment n) : BDKLKForm n → Bool
  | .const b => b
  | .atom p => p.eval α
  | .and A B => A.eval α && B.eval α
  | .or A B => A.eval α || B.eval α

/-- Syntactic size of a `BDKLKForm n` (`≥ 1`). -/
def BDKLKForm.size {n : Nat} : BDKLKForm n → Nat
  | .const _ => 1
  | .atom _ => 1
  | .and A B => A.size + B.size + 1
  | .or A B => A.size + B.size + 1

/-- Every `BDKLKForm` has size at least `1`. -/
theorem BDKLKForm.size_pos {n : Nat} : ∀ A : BDKLKForm n, 1 ≤ A.size
  | .const _ => Nat.le_refl 1
  | .atom _ => Nat.le_refl 1
  | .and _ _ => by dsimp only [BDKLKForm.size]; omega
  | .or _ _ => by dsimp only [BDKLKForm.size]; omega

/-- Syntactic De Morgan negation of a `BDKLKForm n`. -/
def BDKLKForm.neg {n : Nat} : BDKLKForm n → BDKLKForm n
  | .const b => .const (!b)
  | .atom p => .atom (negLit p)
  | .and A B => .or A.neg B.neg
  | .or A B => .and A.neg B.neg

/-- `BDKLKForm.neg` flips Boolean evaluation identically. -/
theorem BDKLKForm.eval_neg {n : Nat} (α : Assignment n) :
    ∀ A : BDKLKForm n, A.neg.eval α = !(A.eval α)
  | .const _ => rfl
  | .atom p => eval_negLit α p
  | .and A B => by
      simp [BDKLKForm.neg, BDKLKForm.eval, BDKLKForm.eval_neg α A, BDKLKForm.eval_neg α B]
  | .or A B => by
      simp [BDKLKForm.neg, BDKLKForm.eval, BDKLKForm.eval_neg α A, BDKLKForm.eval_neg α B]

/-- `BDKLKForm.neg` preserves syntactic size. -/
theorem BDKLKForm.size_neg {n : Nat} : ∀ A : BDKLKForm n, A.neg.size = A.size
  | .const _ => rfl
  | .atom _ => rfl
  | .and A B => by simp [BDKLKForm.neg, BDKLKForm.size, BDKLKForm.size_neg A, BDKLKForm.size_neg B]
  | .or A B => by simp [BDKLKForm.neg, BDKLKForm.size, BDKLKForm.size_neg A, BDKLKForm.size_neg B]

/-- Predicate for clause formulas (disjunctions of literals/constants, depth-1 `∨`-formulas). -/
def BDKLKForm.isClause {n : Nat} : BDKLKForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .or A B => A.isClause && B.isClause
  | .and _ _ => false

/-- Predicate for term formulas (conjunctions of literals/constants, depth-1 `∧`-formulas). -/
def BDKLKForm.isTerm {n : Nat} : BDKLKForm n → Bool
  | .const _ => true
  | .atom _ => true
  | .and A B => A.isTerm && B.isTerm
  | .or _ _ => false

/-- Depth-1 Boolean formula predicate (Buss–Das–Knop Definition 3.2): either a clause or a term. -/
def BDKLKForm.isDepth1 {n : Nat} (A : BDKLKForm n) : Bool :=
  A.isClause || A.isTerm

/-- DNF formula predicate: disjunction of terms. -/
def BDKLKForm.isDNF {n : Nat} : BDKLKForm n → Bool
  | .or A B => A.isDNF && B.isDNF
  | A => A.isTerm

/-- CNF formula predicate: conjunction of clauses. -/
def BDKLKForm.isCNF {n : Nat} : BDKLKForm n → Bool
  | .and A B => A.isCNF && B.isCNF
  | A => A.isClause

/-- Depth-2 Boolean formula predicate (Buss–Das–Knop Section 4.2): either DNF or CNF. -/
def BDKLKForm.isDepth2 {n : Nat} (A : BDKLKForm n) : Bool :=
  A.isDNF || A.isCNF

/-- Negation maps terms to clauses. -/
theorem BDKLKForm.isClause_neg_iff {n : Nat} :
    ∀ A : BDKLKForm n, A.neg.isClause = A.isTerm
  | .const _ => rfl
  | .atom _ => rfl
  | .and A B => by simp [BDKLKForm.neg, BDKLKForm.isClause, BDKLKForm.isTerm,
      BDKLKForm.isClause_neg_iff A, BDKLKForm.isClause_neg_iff B]
  | .or _ _ => rfl

/-- Negation maps clauses to terms. -/
theorem BDKLKForm.isTerm_neg_iff {n : Nat} :
    ∀ A : BDKLKForm n, A.neg.isTerm = A.isClause
  | .const _ => rfl
  | .atom _ => rfl
  | .and _ _ => rfl
  | .or A B => by simp [BDKLKForm.neg, BDKLKForm.isClause, BDKLKForm.isTerm,
      BDKLKForm.isTerm_neg_iff A, BDKLKForm.isTerm_neg_iff B]

/-- Negation maps CNF formulas to DNF formulas. -/
theorem BDKLKForm.isDNF_neg_iff {n : Nat} :
    ∀ A : BDKLKForm n, A.neg.isDNF = A.isCNF
  | .const _ => rfl
  | .atom _ => rfl
  | .and A B => by simp [BDKLKForm.neg, BDKLKForm.isDNF, BDKLKForm.isCNF,
      BDKLKForm.isDNF_neg_iff A, BDKLKForm.isDNF_neg_iff B]
  | .or A B => by
      dsimp only [BDKLKForm.neg, BDKLKForm.isDNF, BDKLKForm.isCNF]
      exact BDKLKForm.isTerm_neg_iff (.or A B)

/-- Negation maps DNF formulas to CNF formulas. -/
theorem BDKLKForm.isCNF_neg_iff {n : Nat} :
    ∀ A : BDKLKForm n, A.neg.isCNF = A.isDNF
  | .const _ => rfl
  | .atom _ => rfl
  | .and A B => by
      dsimp only [BDKLKForm.neg, BDKLKForm.isCNF, BDKLKForm.isDNF]
      exact BDKLKForm.isClause_neg_iff (.and A B)
  | .or A B => by simp [BDKLKForm.neg, BDKLKForm.isCNF, BDKLKForm.isDNF,
      BDKLKForm.isCNF_neg_iff A, BDKLKForm.isCNF_neg_iff B]

/-- Every depth-1 formula is also a depth-2 formula. -/
theorem BDKLKForm.isDepth2_of_isDepth1 {n : Nat} (A : BDKLKForm n)
    (h : A.isDepth1 = true) : A.isDepth2 = true := by
  have hc : ∀ X : BDKLKForm n, X.isClause = true → X.isCNF = true := by
    intro X hX; cases X <;> simp_all [BDKLKForm.isClause, BDKLKForm.isCNF]
  have ht : ∀ X : BDKLKForm n, X.isTerm = true → X.isDNF = true := by
    intro X hX; cases X <;> simp_all [BDKLKForm.isTerm, BDKLKForm.isDNF]
  simp only [BDKLKForm.isDepth1, BDKLKForm.isDepth2, Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · exact Or.inr (hc A h1)
  · exact Or.inl (ht A h2)

/-! ### Translations Between `DTForm`, `NDTForm`, and `BDKLKForm` -/

/-- `Conj(p̃)` as a `DTForm n` (Buss–Das–Knop Definition 3.3): `Conj([p]) = p` and
`Conj(p :: ps) = p p Conj(ps)`. Empty sequence maps to `const true`. -/
def dtConj {n : Nat} : List (Lit n) → DTForm n
  | [] => .const true
  | [p] => .atom p
  | p :: ps => .ite (.atom p) p (dtConj ps)

/-- `Disj(p̃)` as a `DTForm n` (Buss–Das–Knop Definition 3.3): `Disj([p]) = p` and
`Disj(p :: ps) = Disj(ps) p p`. Empty sequence maps to `const false`. -/
def dtDisj {n : Nat} : List (Lit n) → DTForm n
  | [] => .const false
  | [p] => .atom p
  | p :: ps => .ite (dtDisj ps) p (.atom p)

/-- `dtConj` computes the exact conjunction of its literal list. -/
theorem eval_dtConj {n : Nat} (α : Assignment n) :
    ∀ ps : List (Lit n), (dtConj ps).eval α = ps.all (fun p => p.eval α)
  | [] => rfl
  | [p] => by simp [dtConj, DTForm.eval]
  | p :: q :: ps => by
      dsimp only [dtConj, DTForm.eval]
      rw [eval_dtConj α (q :: ps)]
      cases hp : p.eval α <;> simp [hp]

/-- `dtDisj` computes the exact disjunction of its literal list. -/
theorem eval_dtDisj {n : Nat} (α : Assignment n) :
    ∀ ps : List (Lit n), (dtDisj ps).eval α = ps.any (fun p => p.eval α)
  | [] => rfl
  | [p] => by simp [dtDisj, DTForm.eval]
  | p :: q :: ps => by
      dsimp only [dtDisj, DTForm.eval]
      rw [eval_dtDisj α (q :: ps)]
      cases hp : p.eval α <;> simp [hp]

/-- Linear size bound on `dtConj`: `(dtConj ps).size ≤ 2 * ps.length + 1`. -/
theorem dtConj_size_le {n : Nat} :
    ∀ ps : List (Lit n), (dtConj ps).size ≤ 2 * ps.length + 1
  | [] => by simp [dtConj, DTForm.size]
  | [_] => by simp [dtConj, DTForm.size]
  | _ :: q :: ps => by
      have ih := dtConj_size_le (q :: ps)
      simp only [dtConj, DTForm.size, List.length_cons] at ih ⊢
      omega

/-- Linear size bound on `dtDisj`: `(dtDisj ps).size ≤ 2 * ps.length + 1`. -/
theorem dtDisj_size_le {n : Nat} :
    ∀ ps : List (Lit n), (dtDisj ps).size ≤ 2 * ps.length + 1
  | [] => by simp [dtDisj, DTForm.size]
  | [_] => by simp [dtDisj, DTForm.size]
  | _ :: q :: ps => by
      have ih := dtDisj_size_le (q :: ps)
      simp only [dtDisj, DTForm.size, List.length_cons] at ih ⊢
      omega

/-- Canonical `BDKLKForm` disjunction of a list of formulas (empty list maps to `const false`). -/
def lkOrList {n : Nat} : List (BDKLKForm n) → BDKLKForm n
  | [] => .const false
  | [A] => A
  | A :: As => .or A (lkOrList As)

/-- Canonical `BDKLKForm` conjunction of a list of formulas (empty list maps to `const true`). -/
def lkAndList {n : Nat} : List (BDKLKForm n) → BDKLKForm n
  | [] => .const true
  | [A] => A
  | A :: As => .and A (lkAndList As)

/-- `lkOrList` computes `List.any` of evaluations. -/
theorem eval_lkOrList {n : Nat} (α : Assignment n) :
    ∀ As : List (BDKLKForm n), (lkOrList As).eval α = As.any (·.eval α)
  | [] => rfl
  | [_] => by simp [lkOrList]
  | A :: B :: As => by
      simp only [lkOrList, BDKLKForm.eval, List.any_cons, eval_lkOrList α (B :: As)]

/-- `lkAndList` computes `List.all` of evaluations. -/
theorem eval_lkAndList {n : Nat} (α : Assignment n) :
    ∀ As : List (BDKLKForm n), (lkAndList As).eval α = As.all (·.eval α)
  | [] => rfl
  | [_] => by simp [lkAndList]
  | A :: B :: As => by
      simp only [lkAndList, BDKLKForm.eval, List.all_cons, eval_lkAndList α (B :: As)]

/-- Convert a `Clause n` to a `BDKLKForm n` clause (`isClause = true`). -/
def clauseToBDKLK {n : Nat} (c : Clause n) : BDKLKForm n :=
  lkOrList (c.map BDKLKForm.atom)

/-- `clauseToBDKLK c` evaluates identically to `c.eval α`. -/
theorem eval_clauseToBDKLK {n : Nat} (α : Assignment n) (c : Clause n) :
    (clauseToBDKLK c).eval α = c.eval α := by
  dsimp only [clauseToBDKLK, Clause.eval]
  rw [eval_lkOrList]
  induction c with
  | nil => rfl
  | cons l ls ih => simp [BDKLKForm.eval, ih]

/-- `clauseToBDKLK c` is always a depth-1 clause formula. -/
theorem isClause_clauseToBDKLK {n : Nat} (c : Clause n) : (clauseToBDKLK c).isClause = true := by
  dsimp only [clauseToBDKLK]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      cases ls with
      | nil => rfl
      | cons l₂ ls₂ =>
          simp only [List.map_cons, lkOrList, BDKLKForm.isClause, Bool.true_and]
          exact ih

/-- Linear size bound on `clauseToBDKLK`: `(clauseToBDKLK c).size ≤ 2 * c.length + 1`. -/
theorem size_clauseToBDKLK_le {n : Nat} (c : Clause n) :
    (clauseToBDKLK c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToBDKLK]
  induction c with
  | nil => simp [lkOrList, BDKLKForm.size]
  | cons l ls ih =>
      cases ls with
      | nil => simp [lkOrList, BDKLKForm.size]
      | cons l₂ ls₂ =>
          simp only [List.map_cons, lkOrList, BDKLKForm.size, List.length_cons] at ih ⊢
          omega

/-- `Tms(A)` (Buss–Das–Knop Definition 3.5): multiset of conjunction terms representing a
`DTForm n` in DNF form. -/
def dtTms {n : Nat} : DTForm n → List (BDKLKForm n)
  | .const false => []
  | .const true => [.const true]
  | .atom p => [.atom p]
  | .ite A p B =>
      (dtTms A).map (fun D => .and (.atom (negLit p)) D) ++
      (dtTms B).map (fun D => .and (.atom p) D)

/-- `Cls(A)` (Buss–Das–Knop Definition 3.5): multiset of disjunction clauses representing a
`DTForm n` in CNF form. -/
def dtCls {n : Nat} : DTForm n → List (BDKLKForm n)
  | .const false => [.const false]
  | .const true => []
  | .atom p => [.atom p]
  | .ite A p B =>
      (dtCls A).map (fun D => .or (.atom p) D) ++
      (dtCls B).map (fun D => .or (.atom (negLit p)) D)

private theorem list_any_and_const {α : Type} (b : Bool) (f : α → Bool) :
    ∀ xs : List α, xs.any (fun x => b && f x) = (b && xs.any f)
  | [] => by cases b <;> rfl
  | x :: xs => by
      cases b
      · simp
      · simp

private theorem list_all_or_const {α : Type} (b : Bool) (f : α → Bool) :
    ∀ xs : List α, xs.all (fun x => b || f x) = (b || xs.all f)
  | [] => by cases b <;> rfl
  | x :: xs => by
      cases b
      · simp
      · simp

/-- Exact DNF semantics of `dtTms`: `A.eval α = (dtTms A).any (·.eval α)`. -/
theorem eval_dtTms {n : Nat} (α : Assignment n) :
    ∀ A : DTForm n, (dtTms A).any (·.eval α) = A.eval α
  | .const false => rfl
  | .const true => rfl
  | .atom p => by simp [dtTms, BDKLKForm.eval, DTForm.eval]
  | .ite A p B => by
      simp only [dtTms, List.any_append, List.any_map, Function.comp_def, BDKLKForm.eval,
        DTForm.eval]
      rw [list_any_and_const, list_any_and_const, eval_negLit, eval_dtTms α A, eval_dtTms α B]
      cases p.eval α <;> simp

/-- Exact CNF semantics of `dtCls`: `A.eval α = (dtCls A).all (·.eval α)`. -/
theorem eval_dtCls {n : Nat} (α : Assignment n) :
    ∀ A : DTForm n, (dtCls A).all (·.eval α) = A.eval α
  | .const false => rfl
  | .const true => rfl
  | .atom p => by simp [dtCls, BDKLKForm.eval, DTForm.eval]
  | .ite A p B => by
      simp only [dtCls, List.all_append, List.all_map, Function.comp_def, BDKLKForm.eval,
        DTForm.eval]
      rw [list_all_or_const, list_all_or_const, eval_negLit, eval_dtCls α A, eval_dtCls α B]
      cases p.eval α <;> simp

/-- Every formula in `dtTms A` is a depth-1 term (`isTerm = true`). -/
theorem dtTms_isTerm {n : Nat} : ∀ (A : DTForm n), ∀ C ∈ dtTms A, C.isTerm = true
  | .const false, _, h => by cases h
  | .const true, C, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | .atom _, C, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | .ite A _ B, C, h => by
      rcases List.mem_append.mp h with h1 | h2
      · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h1
        simp [BDKLKForm.isTerm, dtTms_isTerm A D hD]
      · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h2
        simp [BDKLKForm.isTerm, dtTms_isTerm B D hD]

/-- Every formula in `dtCls A` is a depth-1 clause (`isClause = true`). -/
theorem dtCls_isClause {n : Nat} : ∀ (A : DTForm n), ∀ D ∈ dtCls A, D.isClause = true
  | .const false, D, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | .const true, _, h => by cases h
  | .atom _, D, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | .ite A _ B, D, h => by
      rcases List.mem_append.mp h with h1 | h2
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h1
        simp [BDKLKForm.isClause, dtCls_isClause A E hE]
      · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h2
        simp [BDKLKForm.isClause, dtCls_isClause B E hE]

/-- Cardinality bound `|dtTms A| ≤ A.size` and per-term size bound `C.size ≤ 2 * A.size`. -/
theorem dtTms_bounds {n : Nat} :
    ∀ A : DTForm n, (dtTms A).length ≤ A.size ∧ ∀ C ∈ dtTms A, C.size ≤ 2 * A.size
  | .const false => ⟨by simp [dtTms, DTForm.size], fun _ h => nomatch h⟩
  | .const true => ⟨by simp [dtTms, DTForm.size],
      fun C h => by obtain rfl := List.mem_singleton.mp h; simp [BDKLKForm.size, DTForm.size]⟩
  | .atom _ => ⟨by simp [dtTms, DTForm.size],
      fun C h => by obtain rfl := List.mem_singleton.mp h; simp [BDKLKForm.size, DTForm.size]⟩
  | .ite A _ B => by
      have ⟨hlA, hsA⟩ := dtTms_bounds A
      have ⟨hlB, hsB⟩ := dtTms_bounds B
      refine ⟨?_, ?_⟩
      · simp only [dtTms, List.length_append, List.length_map, DTForm.size]; omega
      · intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h1
          have := hsA D hD; simp only [BDKLKForm.size, DTForm.size]; omega
        · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h2
          have := hsB D hD; simp only [BDKLKForm.size, DTForm.size]; omega

/-- Cardinality bound `|dtCls A| ≤ A.size` and per-clause size bound `D.size ≤ 2 * A.size`. -/
theorem dtCls_bounds {n : Nat} :
    ∀ A : DTForm n, (dtCls A).length ≤ A.size ∧ ∀ D ∈ dtCls A, D.size ≤ 2 * A.size
  | .const false => ⟨by simp [dtCls, DTForm.size],
      fun D h => by obtain rfl := List.mem_singleton.mp h; simp [BDKLKForm.size, DTForm.size]⟩
  | .const true => ⟨by simp [dtCls, DTForm.size], fun _ h => nomatch h⟩
  | .atom _ => ⟨by simp [dtCls, DTForm.size],
      fun D h => by obtain rfl := List.mem_singleton.mp h; simp [BDKLKForm.size, DTForm.size]⟩
  | .ite A _ B => by
      have ⟨hlA, hsA⟩ := dtCls_bounds A
      have ⟨hlB, hsB⟩ := dtCls_bounds B
      refine ⟨?_, ?_⟩
      · simp only [dtCls, List.length_append, List.length_map, DTForm.size]; omega
      · intro D hD
        rcases List.mem_append.mp hD with h1 | h2
        · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h1
          have := hsA E hE; simp only [BDKLKForm.size, DTForm.size]; omega
        · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h2
          have := hsB E hE; simp only [BDKLKForm.size, DTForm.size]; omega

/-- `ndtTms` extends `dtTms` to nondeterministic decision trees (Buss–Das–Knop Definition 4.4). -/
def ndtTms {n : Nat} : NDTForm n → List (BDKLKForm n)
  | .const false => []
  | .const true => [.const true]
  | .atom p => [.atom p]
  | .ite A p B =>
      (ndtTms A).map (fun D => .and (.atom (negLit p)) D) ++
      (ndtTms B).map (fun D => .and (.atom p) D)
  | .or A B => ndtTms A ++ ndtTms B

/-- `ndtDTms` extracts the multiset of deterministic decision-tree terms `DTms(A)` (Buss–Das–Knop
Definition 4.4). -/
def ndtDTms {n : Nat} : NDTForm n → List (DTForm n)
  | .const false => []
  | .const true => [.const true]
  | .atom p => [.atom p]
  | .ite A p B =>
      (ndtDTms A).map (fun D => .ite D p (.atom (negLit p))) ++
      (ndtDTms B).map (fun D => .ite (.atom p) p D)
  | .or A B => ndtDTms A ++ ndtDTms B

/-- Binary disjunction of a list of `NDTForm`s (empty list maps to `const false`). -/
def ndtOrList {n : Nat} : List (NDTForm n) → NDTForm n
  | [] => .const false
  | [A] => A
  | A :: As => .or A (ndtOrList As)

/-- Normal form `NF(A)` of an `NDTForm n` (Buss–Das–Knop Definition 4.4), structured so that
`NF(A ∨ B) = NF(A) ∨ NF(B)` directly. -/
def ndtNF {n : Nat} : NDTForm n → NDTForm n
  | .or A B => .or (ndtNF A) (ndtNF B)
  | A => ndtOrList ((ndtDTms A).map DTForm.toNDT)

/-- Exact evaluation of `ndtOrList`. -/
theorem eval_ndtOrList {n : Nat} (α : Assignment n) :
    ∀ As : List (NDTForm n), (ndtOrList As).eval α = As.any (·.eval α)
  | [] => rfl
  | [_] => by simp [ndtOrList]
  | A :: B :: As => by
      simp only [ndtOrList, NDTForm.eval, List.any_cons, eval_ndtOrList α (B :: As)]

/-- Exact evaluation of `ndtTms`. -/
theorem eval_ndtTms {n : Nat} (α : Assignment n) :
    ∀ A : NDTForm n, (ndtTms A).any (·.eval α) = A.eval α
  | .const false => rfl
  | .const true => rfl
  | .atom p => by simp [ndtTms, BDKLKForm.eval, NDTForm.eval]
  | .ite A p B => by
      simp only [ndtTms, List.any_append, List.any_map, Function.comp_def, BDKLKForm.eval,
        NDTForm.eval]
      rw [list_any_and_const, list_any_and_const, eval_negLit, eval_ndtTms α A, eval_ndtTms α B]
      cases p.eval α <;> simp
  | .or A B => by
      simp [ndtTms, List.any_append, eval_ndtTms α A, eval_ndtTms α B, NDTForm.eval]

/-- Exact evaluation of `ndtDTms`. -/
theorem eval_ndtDTms {n : Nat} (α : Assignment n) :
    ∀ A : NDTForm n, (ndtDTms A).any (·.eval α) = A.eval α
  | .const false => rfl
  | .const true => rfl
  | .atom p => by simp [ndtDTms, DTForm.eval, NDTForm.eval]
  | .ite A p B => by
      simp only [ndtDTms, List.any_append, List.any_map, Function.comp_def, DTForm.eval,
        NDTForm.eval]
      have hneg := eval_negLit α p
      have h1 : ∀ xs : List (DTForm n),
          xs.any (fun D => if p.eval α then (negLit p).eval α else D.eval α) =
          (!(p.eval α) && xs.any (·.eval α)) := by
        cases hp : p.eval α
        · intro xs; induction xs with | nil => rfl | cons x xs _ => simp
        · intro xs; induction xs with | nil => rfl | cons x xs _ => simp [hneg, hp]
      have h2 : ∀ xs : List (DTForm n),
          xs.any (fun D => if p.eval α then D.eval α else p.eval α) =
          (p.eval α && xs.any (·.eval α)) := by
        cases hp : p.eval α
        · intro xs; induction xs with | nil => rfl | cons x xs _ => simp
        · intro xs; induction xs with | nil => rfl | cons x xs _ => simp
      rw [h1, h2, eval_ndtDTms α A, eval_ndtDTms α B]
      cases p.eval α <;> simp
  | .or A B => by
      simp [ndtDTms, List.any_append, eval_ndtDTms α A, eval_ndtDTms α B, NDTForm.eval]

/-- `ndtNF A` is always in normal form (`isNormalForm = true`). -/
theorem ndtNF_isNormalForm {n : Nat} : ∀ A : NDTForm n, (ndtNF A).isNormalForm = true := by
  have hor : ∀ xs : List (DTForm n), (ndtOrList (xs.map DTForm.toNDT)).isNormalForm = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil =>
            simp only [List.map_cons, List.map_nil, ndtOrList]
            exact NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT x)
        | cons y ys =>
            simp only [List.map_cons, ndtOrList, NDTForm.isNormalForm, Bool.and_eq_true]
            exact ⟨NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT x), ih⟩
  intro A
  induction A with
  | const b => exact hor _
  | atom p => exact hor _
  | ite A p B _ _ => exact hor _
  | or A B ihA ihB => simp [ndtNF, NDTForm.isNormalForm, ihA, ihB]

/-- `ndtNF A` preserves Boolean evaluation identically. -/
theorem eval_ndtNF {n : Nat} (α : Assignment n) :
    ∀ A : NDTForm n, (ndtNF A).eval α = A.eval α := by
  have hor : ∀ A : NDTForm n, (ndtOrList ((ndtDTms A).map DTForm.toNDT)).eval α = A.eval α := by
    intro A
    rw [eval_ndtOrList, List.any_map]
    have hcomp : (NDTForm.eval α ∘ DTForm.toNDT) = DTForm.eval α := by
      funext D; exact DTForm.eval_toNDT α D
    rw [hcomp, eval_ndtDTms]
  intro A
  induction A with
  | const b => exact hor _
  | atom p => exact hor _
  | ite A p B _ _ => exact hor _
  | or A B ihA ihB => simp [ndtNF, NDTForm.eval, ihA, ihB]

/-- Explicit parity decision tree `parityDT k` over `Fin k` (size `2 ^ (k + 1) - 1` vs. linear-size
branching program). -/
def parityDT : (k : Nat) → DTForm k
  | 0 => .const false
  | k + 1 =>
      let rec liftDT {m : Nat} : DTForm m → DTForm (m + 1)
        | .const b => .const b
        | .atom l => .atom ⟨l.var.castSucc, l.sign⟩
        | .ite lo p hi => .ite (liftDT lo) ⟨p.var.castSucc, p.sign⟩ (liftDT hi)
      let prev := liftDT (parityDT k)
      .ite prev ⟨Fin.last k, true⟩ prev.neg

/-- Exact exponential size of `parityDT k`: `(parityDT k).size = 2 ^ (k + 1) - 1`. -/
theorem parityDT_size (k : Nat) : (parityDT k).size = 2 ^ (k + 1) - 1 := by
  have hlift : ∀ {m : Nat} (D : DTForm m), (parityDT.liftDT D).size = D.size := by
    intro m D
    induction D with
    | const _ => rfl
    | atom _ => rfl
    | ite lo p hi ih1 ih2 => simp [parityDT.liftDT, DTForm.size, ih1, ih2]
  induction k with
  | zero => decide
  | succ k ih =>
      dsimp only [parityDT, DTForm.size]
      rw [DTForm.size_neg, hlift, ih]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega

/-! ## Section 2: Generic Sequents, `LDT` / `Tree-LDT`, `LNDT` / `Tree-LNDT`, & `LK` / `Tree-LK` -/

/-- Generic two-sided propositional sequent `ant ⟹ suc` over formula type `F` (Buss–Das–Knop
Definition 2.3). -/
structure BDKSeq (F : Type) where
  ant : List F
  suc : List F
  deriving DecidableEq, Repr

/-- Boolean evaluation of a sequent `ant ⟹ suc`: true iff some antecedent formula is false or some
succedent formula is true. -/
def BDKSeq.eval {F : Type} (ev : F → Bool) (S : BDKSeq F) : Bool :=
  S.ant.any (fun A => !ev A) || S.suc.any ev

/-- Syntactic symbol size of a sequent (`≥ 1`). -/
def BDKSeq.size {F : Type} (sz : F → Nat) (S : BDKSeq F) : Nat :=
  (S.ant.map sz).sum + (S.suc.map sz).sum + 1

/-- Every sequent has size at least `1`. -/
theorem BDKSeq.size_pos {F : Type} (sz : F → Nat) (S : BDKSeq F) : 1 ≤ S.size sz := by
  dsimp only [BDKSeq.size]; omega

/-- Predicate checking that every formula in a sequent satisfies `P`. -/
def BDKSeq.allForm {F : Type} (P : F → Bool) (S : BDKSeq F) : Bool :=
  S.ant.all P && S.suc.all P

/-- Semantic validity of a sequent over `n` Boolean variables. -/
def BDKSeq.Valid {n : Nat} {F : Type} (ev : Assignment n → F → Bool) (S : BDKSeq F) : Prop :=
  ∀ α : Assignment n, S.eval (ev α) = true

/-- Helper decidable subset check on lists. -/
def listSubBool {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys))

/-- Soundness characterization of `listSubBool`. -/
theorem listSubBool_eq_true_iff {α : Type} [DecidableEq α] {xs ys : List α} :
    listSubBool xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  simp [listSubBool]

/-- Structural monotonicity of sequent evaluation under cedent inclusion. -/
theorem BDKSeq.eval_mono {F : Type} {ev : F → Bool} {S₁ S₂ : BDKSeq F}
    (hant : ∀ A ∈ S₁.ant, A ∈ S₂.ant) (hsuc : ∀ B ∈ S₁.suc, B ∈ S₂.suc)
    (h1 : S₁.eval ev = true) : S₂.eval ev = true := by
  simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at h1 ⊢
  rcases h1 with ⟨A, hA, hAf⟩ | ⟨B, hB, hBt⟩
  · exact Or.inl ⟨A, hant A hA, hAf⟩
  · exact Or.inr ⟨B, hsuc B hB, hBt⟩

/-- Soundness of the generalized cut rule on sequents. -/
theorem BDKSeq.eval_cut {F : Type} {ev : F → Bool} {S₁ S₂ S : BDKSeq F} {A : F}
    (h1a : ∀ X ∈ S₁.ant, X ∈ S.ant) (h1s : ∀ Y ∈ S₁.suc, Y = A ∨ Y ∈ S.suc)
    (h2a : ∀ X ∈ S₂.ant, X = A ∨ X ∈ S.ant) (h2s : ∀ Y ∈ S₂.suc, Y ∈ S.suc)
    (h1 : S₁.eval ev = true) (h2 : S₂.eval ev = true) : S.eval ev = true := by
  simp only [BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at h1 h2 ⊢
  cases hA : ev A
  · rcases h1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
    · exact Or.inl ⟨X, h1a X hX, hXf⟩
    · rcases h1s Y hY with rfl | hYs
      · rw [hA] at hYt; cases hYt
      · exact Or.inr ⟨Y, hYs, hYt⟩
  · rcases h2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
    · rcases h2a X hX with rfl | hXa
      · rw [hA] at hXf; cases hXf
      · exact Or.inl ⟨X, hXa, hXf⟩
    · exact Or.inr ⟨Y, h2s Y hY, hYt⟩

/-! ### `LDT` and `Tree-LDT` Sequent Calculi (Buss–Das–Knop Definition 2.4) -/

/-- Single inference step in DAG-like `LDT` (Buss–Das–Knop Definition 2.4). -/
inductive LDTStep (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (DTForm n))
  | axEM (p : Lit n) (S : BDKSeq (DTForm n))
  | axContra (p : Lit n) (S : BDKSeq (DTForm n))
  | axFalse (S : BDKSeq (DTForm n))
  | axTrue (S : BDKSeq (DTForm n))
  | struct (i : Nat) (S : BDKSeq (DTForm n))
  | cut (i₁ i₂ : Nat) (A : DTForm n) (S : BDKSeq (DTForm n))
  | decL (i₁ i₂ : Nat) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  | decR (i₁ i₂ : Nat) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of an `LDTStep`. -/
def LDTStep.sequent {n : Nat} : LDTStep n → BDKSeq (DTForm n)
  | .axId _ S => S
  | .axEM _ S => S
  | .axContra _ S => S
  | .axFalse S => S
  | .axTrue S => S
  | .struct _ S => S
  | .cut _ _ _ S => S
  | .decL _ _ _ _ _ S => S
  | .decR _ _ _ _ _ S => S

/-- Decidable local validity check for an `LDTStep` relative to prior sequents `prev`. -/
def LDTStep.isValid {n : Nat} (prev : List (BDKSeq (DTForm n))) : LDTStep n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc (.atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: S.ant) && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false

/-- Sequential validity checker for a list of `LDTStep`s. -/
def ldtStepsValid {n : Nat} : List (BDKSeq (DTForm n)) → List (LDTStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid prev && ldtStepsValid (prev ++ [s.sequent]) ss

/-- Soundness of a single `LDTStep`. -/
theorem LDTStep.sound {n : Nat} {prev : List (BDKSeq (DTForm n))} {s : LDTStep n}
    (hv : s.isValid prev = true) (hprev : ∀ S ∈ prev, S.Valid DTForm.eval) :
    s.sequent.Valid DTForm.eval := by
  intro α
  cases s with
  | axId p S =>
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [DTForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.2, by simp [DTForm.eval, hp]⟩
  | axEM p S =>
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inr ⟨.atom (negLit p), hv.2, by simp [DTForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.1, by simp [DTForm.eval, hp]⟩
  | axContra p S =>
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [LDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [DTForm.eval, hp]⟩
      · exact Or.inl ⟨.atom (negLit p), hv.2, by simp [DTForm.eval, hp]⟩
  | axFalse S =>
      simp only [LDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨.const false, hv, rfl⟩))
  | axTrue S =>
      simp only [LDTStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.const true, hv, rfl⟩))
  | struct i S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv
          simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
          exact BDKSeq.eval_mono hv.1 hv.2 (hprev S₁ (List.mem_of_getElem? h1) α)
  | cut i₁ i₂ A S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
              exact BDKSeq.eval_cut hv.1.1.1
                (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
                (fun X hX => List.mem_cons.mp (hv.1.2 X hX))
                hv.2
                (hprev S₁ (List.mem_of_getElem? h1) α)
                (hprev S₂ (List.mem_of_getElem? h2) α)
  | decL i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
              have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
              have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
              simp only [LDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
              cases hp : p.eval α
              · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
                · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq | hXa
                  · rw [hEq] at hXf
                    exact Or.inl ⟨.ite A p B, hv.1.1.1.1, by simp [DTForm.eval, hp, hXf]⟩
                  · exact Or.inl ⟨X, hXa, hXf⟩
                · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hYs
                  · rw [hEq] at hYt; simp [DTForm.eval, hp] at hYt
                  · exact Or.inr ⟨Y, hYs, hYt⟩
              · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
                · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hX'
                  · rw [hEq] at hXf; simp [DTForm.eval, hp] at hXf
                  · rcases List.mem_cons.mp hX' with hEq | hXa
                    · rw [hEq] at hXf
                      exact Or.inl ⟨.ite A p B, hv.1.1.1.1, by simp [DTForm.eval, hp, hXf]⟩
                    · exact Or.inl ⟨X, hXa, hXf⟩
                · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
  | decR i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
              have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
              have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
              simp only [LDTStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 hS2 ⊢
              cases hp : p.eval α
              · rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
                · exact Or.inl ⟨X, hv.1.1.1.2 X hX, hXf⟩
                · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hY'
                  · rw [hEq] at hYt
                    exact Or.inr ⟨.ite A p B, hv.1.1.1.1, by simp [DTForm.eval, hp, hYt]⟩
                  · rcases List.mem_cons.mp hY' with hEq | hYs
                    · rw [hEq] at hYt; simp [DTForm.eval, hp] at hYt
                    · exact Or.inr ⟨Y, hYs, hYt⟩
              · rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
                · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hXa
                  · rw [hEq] at hXf; simp [DTForm.eval, hp] at hXf
                  · exact Or.inl ⟨X, hXa, hXf⟩
                · rcases List.mem_cons.mp (hv.2 Y hY) with hEq | hYs
                  · rw [hEq] at hYt
                    exact Or.inr ⟨.ite A p B, hv.1.1.1.1, by simp [DTForm.eval, hp, hYt]⟩
                  · exact Or.inr ⟨Y, hYs, hYt⟩

/-- Valid DAG-like `LDT` proof of a target sequent `goal`. -/
structure LDTProof {n : Nat} (goal : BDKSeq (DTForm n)) where
  steps : List (LDTStep n)
  valid : ldtStepsValid [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of an `LDTProof`. -/
def LDTProof.size {n : Nat} {goal : BDKSeq (DTForm n)} (π : LDTProof goal) : Nat :=
  (π.steps.map (fun s => s.sequent.size DTForm.size)).sum

/-- Unconditional soundness of DAG-like `LDT`. -/
theorem ldt_sound {n : Nat} {goal : BDKSeq (DTForm n)} (π : LDTProof goal) :
    goal.Valid DTForm.eval := by
  have hinv : ∀ (prev : List (BDKSeq (DTForm n))) (ss : List (LDTStep n)),
      ldtStepsValid prev ss = true →
      (∀ S ∈ prev, S.Valid DTForm.eval) →
      ∀ s ∈ ss, s.sequent.Valid DTForm.eval := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro hv hp s hs
        simp only [ldtStepsValid, Bool.and_eq_true] at hv
        have hhd := LDTStep.sound hv.1 hp
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hhd
        · exact ih (prev ++ [hd.sequent]) hv.2 (fun S hS => by
            rcases List.mem_append.mp hS with h1 | h2
            · exact hp S h1
            · obtain rfl := List.mem_singleton.mp h2; exact hhd) s htl
  rw [← π.last_eq]
  exact hinv [] π.steps π.valid (fun _ h => nomatch h) _ (List.getLast_mem π.nonempty)

/-- Tree-like `LDT` proof tree (`Tree-LDT`, Buss–Das–Knop Definition 2.4). -/
inductive TreeLDT (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (DTForm n))
  | axEM (p : Lit n) (S : BDKSeq (DTForm n))
  | axContra (p : Lit n) (S : BDKSeq (DTForm n))
  | axFalse (S : BDKSeq (DTForm n))
  | axTrue (S : BDKSeq (DTForm n))
  | struct (t : TreeLDT n) (S : BDKSeq (DTForm n))
  | cut (t₁ t₂ : TreeLDT n) (A : DTForm n) (S : BDKSeq (DTForm n))
  | decL (t₁ t₂ : TreeLDT n) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  | decR (t₁ t₂ : TreeLDT n) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  deriving DecidableEq, Repr

/-- Root conclusion sequent of a `TreeLDT` derivation. -/
def TreeLDT.sequent {n : Nat} : TreeLDT n → BDKSeq (DTForm n)
  | .axId _ S => S
  | .axEM _ S => S
  | .axContra _ S => S
  | .axFalse S => S
  | .axTrue S => S
  | .struct _ S => S
  | .cut _ _ _ S => S
  | .decL _ _ _ _ _ S => S
  | .decR _ _ _ _ _ S => S

/-- Total symbol size of a `TreeLDT` derivation. -/
def TreeLDT.size {n : Nat} : TreeLDT n → Nat
  | .axId _ S => S.size DTForm.size
  | .axEM _ S => S.size DTForm.size
  | .axContra _ S => S.size DTForm.size
  | .axFalse S => S.size DTForm.size
  | .axTrue S => S.size DTForm.size
  | .struct t S => t.size + S.size DTForm.size
  | .cut t₁ t₂ _ S => t₁.size + t₂.size + S.size DTForm.size
  | .decL t₁ t₂ _ _ _ S => t₁.size + t₂.size + S.size DTForm.size
  | .decR t₁ t₂ _ _ _ S => t₁.size + t₂.size + S.size DTForm.size

/-- Node count of a `TreeLDT` derivation (`≥ 1`). -/
def TreeLDT.nodes {n : Nat} : TreeLDT n → Nat
  | .axId _ _ | .axEM _ _ | .axContra _ _ | .axFalse _ | .axTrue _ => 1
  | .struct t _ => t.nodes + 1
  | .cut t₁ t₂ _ _ | .decL t₁ t₂ _ _ _ _ | .decR t₁ t₂ _ _ _ _ => t₁.nodes + t₂.nodes + 1

/-- Cut-freeness predicate for `TreeLDT`. -/
def TreeLDT.cutFree {n : Nat} : TreeLDT n → Bool
  | .axId _ _ | .axEM _ _ | .axContra _ _ | .axFalse _ | .axTrue _ => true
  | .struct t _ => t.cutFree
  | .cut _ _ _ _ => false
  | .decL t₁ t₂ _ _ _ _ | .decR t₁ t₂ _ _ _ _ => t₁.cutFree && t₂.cutFree

/-- Decidable validity check for `TreeLDT`. -/
def TreeLDT.isValid {n : Nat} : TreeLDT n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct t S =>
      t.isValid && listSubBool t.sequent.ant S.ant && listSubBool t.sequent.suc S.suc
  | .cut t₁ t₂ A S =>
      t₁.isValid && t₂.isValid &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: S.suc) &&
      listSubBool t₂.sequent.ant (A :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .decL t₁ t₂ A B p S =>
      t₁.isValid && t₂.isValid && decide (.ite A p B ∈ S.ant) &&
      listSubBool t₁.sequent.ant (A :: S.ant) && listSubBool t₁.sequent.suc (.atom p :: S.suc) &&
      listSubBool t₂.sequent.ant (.atom p :: B :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .decR t₁ t₂ A B p S =>
      t₁.isValid && t₂.isValid && decide (.ite A p B ∈ S.suc) &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: .atom p :: S.suc) &&
      listSubBool t₂.sequent.ant (.atom p :: S.ant) && listSubBool t₂.sequent.suc (B :: S.suc)

/-- Valid `Tree-LDT` proof of a target sequent `goal`. -/
structure TreeLDTProof {n : Nat} (goal : BDKSeq (DTForm n)) where
  tree : TreeLDT n
  valid : tree.isValid = true
  root_eq : tree.sequent = goal

/-- Every `TreeLDT` derivation has `1 ≤ t.nodes` and `t.nodes ≤ t.size`. -/
theorem TreeLDT.nodes_le_size {n : Nat} : ∀ t : TreeLDT n, 1 ≤ t.nodes ∧ t.nodes ≤ t.size
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S =>
      ⟨Nat.le_refl 1, BDKSeq.size_pos _ S⟩
  | .struct t S => by
      have ⟨h1, h2⟩ := t.nodes_le_size; have hS := BDKSeq.size_pos DTForm.size S
      simp only [TreeLDT.nodes, TreeLDT.size]; omega
  | .cut t₁ t₂ _ S | .decL t₁ t₂ _ _ _ S | .decR t₁ t₂ _ _ _ S => by
      have ⟨_, h1⟩ := t₁.nodes_le_size; have ⟨_, h2⟩ := t₂.nodes_le_size
      have hS := BDKSeq.size_pos DTForm.size S
      simp only [TreeLDT.nodes, TreeLDT.size]; omega

/-- Unconditional soundness of `TreeLDT`. -/
theorem TreeLDT.sound {n : Nat} : ∀ t : TreeLDT n, t.isValid = true → t.sequent.Valid DTForm.eval
  | .axId p S, hv => LDTStep.sound (prev := []) (s := .axId p S) hv (fun _ h => nomatch h)
  | .axEM p S, hv => LDTStep.sound (prev := []) (s := .axEM p S) hv (fun _ h => nomatch h)
  | .axContra p S, hv => LDTStep.sound (prev := []) (s := .axContra p S) hv (fun _ h => nomatch h)
  | .axFalse S, hv => LDTStep.sound (prev := []) (s := .axFalse S) hv (fun _ h => nomatch h)
  | .axTrue S, hv => LDTStep.sound (prev := []) (s := .axTrue S) hv (fun _ h => nomatch h)
  | .struct t S, hv => by
      simp only [TreeLDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact fun α => BDKSeq.eval_mono hv.1.2 hv.2 (t.sound hv.1.1 α)
  | .cut t₁ t₂ A S, hv => by
      simp only [TreeLDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact fun α => BDKSeq.eval_cut hv.1.1.1.2
        (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
        (fun X hX => List.mem_cons.mp (hv.1.2 X hX))
        hv.2 (t₁.sound hv.1.1.1.1.1 α) (t₂.sound hv.1.1.1.1.2 α)
  | .decL t₁ t₂ A B p S, hv => by
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hv
      have h1 := t₁.sound hv.1.1.1.1.1.1
      have h2 := t₂.sound hv.1.1.1.1.1.2
      exact LDTStep.sound (prev := [t₁.sequent, t₂.sequent]) (s := .decL 0 1 A B p S)
        (by simp [LDTStep.isValid, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact h1
          · obtain rfl := List.mem_singleton.mp hX'; exact h2)
  | .decR t₁ t₂ A B p S, hv => by
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hv
      have h1 := t₁.sound hv.1.1.1.1.1.1
      have h2 := t₂.sound hv.1.1.1.1.1.2
      exact LDTStep.sound (prev := [t₁.sequent, t₂.sequent]) (s := .decR 0 1 A B p S)
        (by simp [LDTStep.isValid, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact h1
          · obtain rfl := List.mem_singleton.mp hX'; exact h2)

/-- Validity helper for `TreeLDT.struct`. -/
theorem TreeLDT.isValid_struct {n : Nat} {t : TreeLDT n} {S : BDKSeq (DTForm n)}
    (ht : t.isValid = true) (ha : ∀ X ∈ t.sequent.ant, X ∈ S.ant)
    (hs : ∀ Y ∈ t.sequent.suc, Y ∈ S.suc) : (TreeLDT.struct t S).isValid = true := by
  simp only [TreeLDT.isValid, ht, Bool.and_eq_true, listSubBool_eq_true_iff]
  exact ⟨⟨trivial, ha⟩, hs⟩

/-- Validity helper for `TreeLDT.cut`. -/
theorem TreeLDT.isValid_cut {n : Nat} {t₁ t₂ : TreeLDT n} {A : DTForm n} {S : BDKSeq (DTForm n)}
    (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ A :: S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeLDT.cut t₁ t₂ A S).isValid = true := by
  simp only [TreeLDT.isValid, h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨trivial, trivial⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLDT.decL`. -/
theorem TreeLDT.isValid_decL {n : Nat} {t₁ t₂ : TreeLDT n} {A B : DTForm n} {p : Lit n}
    {S : BDKSeq (DTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .ite A p B ∈ S.ant)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ A :: S.ant)
    (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ .atom p :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ .atom p :: B :: S.ant)
    (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeLDT.decL t₁ t₂ A B p S).isValid = true := by
  simp only [TreeLDT.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeLDT.decR`. -/
theorem TreeLDT.isValid_decR {n : Nat} {t₁ t₂ : TreeLDT n} {A B : DTForm n} {p : Lit n}
    {S : BDKSeq (DTForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .ite A p B ∈ S.suc)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant)
    (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: .atom p :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ .atom p :: S.ant)
    (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ B :: S.suc) :
    (TreeLDT.decR t₁ t₂ A B p S).isValid = true := by
  simp only [TreeLDT.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

local macro "ldt_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeLDT.sequent] at h ⊢
             first | (simp only [List.mem_cons] at h ⊢; tauto) | tauto))

/-- **Proposition 2.6(a) (Buss–Das–Knop 2020):** Cut-free `Tree-LDT` proof of `A, Γ ⟹ A, Δ` of
polynomial size. -/
def treeLDT_id {n : Nat} : DTForm n → List (DTForm n) → List (DTForm n) → TreeLDT n
  | .const false, Γ, Δ => .axFalse ⟨.const false :: Γ, .const false :: Δ⟩
  | .const true, Γ, Δ => .axTrue ⟨.const true :: Γ, .const true :: Δ⟩
  | .atom p, Γ, Δ => .axId p ⟨.atom p :: Γ, .atom p :: Δ⟩
  | .ite B p C, Γ, Δ =>
      let sL := BDKSeq.mk (.ite B p C :: Γ) (B :: .atom p :: Δ)
      let tL := TreeLDT.decL
        (treeLDT_id B Γ (.atom p :: Δ))
        (.axId p ⟨.atom p :: C :: Γ, B :: .atom p :: Δ⟩)
        B C p sL
      let sR := BDKSeq.mk (.atom p :: .ite B p C :: Γ) (C :: Δ)
      let tR := TreeLDT.decL
        (.axId p ⟨B :: .atom p :: Γ, .atom p :: C :: Δ⟩)
        (treeLDT_id C (.atom p :: Γ) Δ)
        B C p sR
      TreeLDT.decR tL tR B C p ⟨.ite B p C :: Γ, .ite B p C :: Δ⟩

/-- Validity, cut-freeness, root sequent, and polynomial size bound for `treeLDT_id`
(Buss–Das–Knop Proposition 2.6(a)). -/
theorem treeLDT_id_spec {n : Nat} :
    ∀ (A : DTForm n) (Γ Δ : List (DTForm n)),
      (treeLDT_id A Γ Δ).isValid = true ∧
      (treeLDT_id A Γ Δ).cutFree = true ∧
      (treeLDT_id A Γ Δ).sequent = ⟨A :: Γ, A :: Δ⟩ ∧
      (treeLDT_id A Γ Δ).nodes ≤ 5 * A.size ∧
      (treeLDT_id A Γ Δ).size ≤ 5 * A.size * (2 * A.size + (Γ.map DTForm.size).sum +
        (Δ.map DTForm.size).sum + 3) := by
  intro A
  induction A with
  | const b =>
      intro Γ Δ
      cases b <;> refine ⟨by simp [treeLDT_id, TreeLDT.isValid], rfl, rfl,
        by simp [treeLDT_id, TreeLDT.nodes, DTForm.size], ?_⟩
      · simp only [treeLDT_id, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          DTForm.size]; omega
      · simp only [treeLDT_id, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          DTForm.size]; omega
  | atom p =>
      intro Γ Δ
      refine ⟨by simp [treeLDT_id, TreeLDT.isValid], rfl, rfl,
        by simp [treeLDT_id, TreeLDT.nodes, DTForm.size], ?_⟩
      simp only [treeLDT_id, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons, DTForm.size]
      omega
  | ite B p C ihB ihC =>
      intro Γ Δ
      obtain ⟨hvB, hcfB, hseqB, hnB, hsB⟩ := ihB Γ (.atom p :: Δ)
      obtain ⟨hvC, hcfC, hseqC, hnC, hsC⟩ := ihC (.atom p :: Γ) Δ
      have hval : (treeLDT_id (.ite B p C) Γ Δ).isValid = true := by
        dsimp only [treeLDT_id]
        apply TreeLDT.isValid_decR
        · apply TreeLDT.isValid_decL hvB (by simp [TreeLDT.isValid]) List.mem_cons_self
          · rw [hseqB]; intro X hX
            rcases List.mem_cons.mp hX with rfl | hG
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)
          · rw [hseqB]; intro Y hY; exact List.mem_cons_of_mem _ hY
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hX' with rfl | hG
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG))
          · intro _ hY; exact hY
        · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) hvC
            (List.mem_cons_of_mem _ List.mem_cons_self)
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hX' with rfl | hG
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG))
          · intro _ hY; exact hY
          · rw [hseqC]; intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hX' with rfl | hG
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)))
          · rw [hseqC]; intro _ hY; exact hY
        · exact List.mem_cons_self
        · intro _ hX; exact hX
        · intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hY' with rfl | hD
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD))
        · intro _ hX; exact hX
        · intro Y hY
          rcases List.mem_cons.mp hY with rfl | hD
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD)
      have hcf : (treeLDT_id (.ite B p C) Γ Δ).cutFree = true := by
        simp [treeLDT_id, TreeLDT.cutFree, hcfB, hcfC]
      have hnodes : (treeLDT_id (.ite B p C) Γ Δ).nodes ≤ 5 * (DTForm.ite B p C).size := by
        simp only [treeLDT_id, TreeLDT.nodes, DTForm.size]; omega
      have hsz : (treeLDT_id (.ite B p C) Γ Δ).size ≤
          5 * (DTForm.ite B p C).size *
            (2 * (DTForm.ite B p C).size + (Γ.map DTForm.size).sum +
              (Δ.map DTForm.size).sum + 3) := by
        set g := (Γ.map DTForm.size).sum
        set d := (Δ.map DTForm.size).sum
        set M := 2 * (B.size + C.size + 1) + g + d + 3
        have hB1 : 2 * B.size + g + ((DTForm.atom p :: Δ).map DTForm.size).sum + 3 ≤ M := by
          have := C.size_pos
          simp only [List.map_cons, List.sum_cons, DTForm.size, M, d]; omega
        have hC1 : 2 * C.size + ((DTForm.atom p :: Γ).map DTForm.size).sum + d + 3 ≤ M := by
          have := B.size_pos
          simp only [List.map_cons, List.sum_cons, DTForm.size, M, g]; omega
        have hBsz : (treeLDT_id B Γ (.atom p :: Δ)).size ≤ 5 * B.size * M :=
          Nat.le_trans hsB (Nat.mul_le_mul_left _ hB1)
        have hCsz : (treeLDT_id C (.atom p :: Γ) Δ).size ≤ 5 * C.size * M :=
          Nat.le_trans hsC (Nat.mul_le_mul_left _ hC1)
        have hlocal :
            (BDKSeq.mk (.atom p :: C :: Γ) (B :: .atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (.ite B p C :: Γ) (B :: .atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (B :: .atom p :: Γ) (.atom p :: C :: Δ)).size DTForm.size +
            (BDKSeq.mk (.atom p :: .ite B p C :: Γ) (C :: Δ)).size DTForm.size +
            (BDKSeq.mk (.ite B p C :: Γ) (.ite B p C :: Δ)).size DTForm.size ≤ 5 * M := by
          simp only [BDKSeq.size, List.map_cons, List.sum_cons, DTForm.size, M, g, d]
          have := B.size_pos; have := C.size_pos; omega
        have hstep_sz : (treeLDT_id (.ite B p C) Γ Δ).size =
            (treeLDT_id B Γ (.atom p :: Δ)).size +
            (BDKSeq.mk (.atom p :: C :: Γ) (B :: .atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (.ite B p C :: Γ) (B :: .atom p :: Δ)).size DTForm.size +
            ((BDKSeq.mk (B :: .atom p :: Γ) (.atom p :: C :: Δ)).size DTForm.size +
              (treeLDT_id C (.atom p :: Γ) Δ).size +
              (BDKSeq.mk (.atom p :: .ite B p C :: Γ) (C :: Δ)).size DTForm.size) +
            (BDKSeq.mk (.ite B p C :: Γ) (.ite B p C :: Δ)).size DTForm.size := rfl
        have h5M : 5 * (DTForm.ite B p C).size * M =
            5 * B.size * M + 5 * C.size * M + 5 * M := by
          simp only [DTForm.size]; ring
        change (treeLDT_id (.ite B p C) Γ Δ).size ≤ 5 * (DTForm.ite B p C).size * M
        rw [h5M, hstep_sz]
        omega
      exact ⟨hval, hcf, rfl, hnodes, hsz⟩

/-- **Proposition 2.6(b)–(c) (Buss–Das–Knop 2020):** Cut-free `Tree-LDT` proofs of `⟹ A, Ā` and
`A, Ā ⟹` (with arbitrary side cedents `Γ, Δ`). -/
def treeLDT_em {n : Nat} : DTForm n → List (DTForm n) → List (DTForm n) → TreeLDT n
  | .const false, Γ, Δ => .axTrue ⟨Γ, .const false :: .const true :: Δ⟩
  | .const true, Γ, Δ => .axTrue ⟨Γ, .const true :: .const false :: Δ⟩
  | .atom p, Γ, Δ => .axEM p ⟨Γ, .atom p :: .atom (negLit p) :: Δ⟩
  | .ite B p C, Γ, Δ =>
      let tL := TreeLDT.decR
        (treeLDT_em B Γ (.atom p :: Δ))
        (.axId p ⟨.atom p :: Γ, B :: .atom p :: C.neg :: Δ⟩)
        B.neg C.neg p ⟨Γ, B :: .ite B.neg p C.neg :: .atom p :: Δ⟩
      let tR := TreeLDT.decR
        (.axId p ⟨.atom p :: Γ, .atom p :: B.neg :: C :: Δ⟩)
        (treeLDT_em C (.atom p :: Γ) Δ)
        B.neg C.neg p ⟨.atom p :: Γ, C :: .ite B.neg p C.neg :: Δ⟩
      TreeLDT.decR tL tR B C p ⟨Γ, .ite B p C :: .ite B.neg p C.neg :: Δ⟩

/-- Validity, cut-freeness, and polynomial size of `treeLDT_em` (Proposition 2.6(b)). -/
theorem treeLDT_em_spec {n : Nat} :
    ∀ (A : DTForm n) (Γ Δ : List (DTForm n)),
      (treeLDT_em A Γ Δ).isValid = true ∧
      (treeLDT_em A Γ Δ).cutFree = true ∧
      (treeLDT_em A Γ Δ).sequent = ⟨Γ, A :: A.neg :: Δ⟩ ∧
      (treeLDT_em A Γ Δ).size ≤ 5 * A.size * (2 * A.size + (Γ.map DTForm.size).sum +
        (Δ.map DTForm.size).sum + 3) := by
  intro A
  induction A with
  | const b =>
      intro Γ Δ
      cases b <;> refine ⟨by simp [treeLDT_em, TreeLDT.isValid], rfl, rfl, ?_⟩ <;>
        (simp only [treeLDT_em, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          DTForm.size]; omega)
  | atom p =>
      intro Γ Δ
      refine ⟨by simp [treeLDT_em, TreeLDT.isValid], rfl, rfl, ?_⟩
      simp only [treeLDT_em, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons, DTForm.size]
      omega
  | ite B p C ihB ihC =>
      intro Γ Δ
      obtain ⟨hvB, hcfB, hseqB, hsB⟩ := ihB Γ (.atom p :: Δ)
      obtain ⟨hvC, hcfC, hseqC, hsC⟩ := ihC (.atom p :: Γ) Δ
      have hval : (treeLDT_em (.ite B p C) Γ Δ).isValid = true := by
        dsimp only [treeLDT_em]
        apply TreeLDT.isValid_decR
        · apply TreeLDT.isValid_decR hvB (by simp [TreeLDT.isValid]) (by simp)
          · rw [hseqB]; ldt_sub
          · rw [hseqB]; ldt_sub
          · ldt_sub
          · ldt_sub
        · apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid]) hvC (by simp)
          · ldt_sub
          · ldt_sub
          · rw [hseqC]; ldt_sub
          · rw [hseqC]; ldt_sub
        · exact List.mem_cons_self
        all_goals ldt_sub
      have hcf : (treeLDT_em (.ite B p C) Γ Δ).cutFree = true := by
        simp [treeLDT_em, TreeLDT.cutFree, hcfB, hcfC]
      have hsz : (treeLDT_em (.ite B p C) Γ Δ).size ≤
          5 * (DTForm.ite B p C).size *
            (2 * (DTForm.ite B p C).size + (Γ.map DTForm.size).sum +
              (Δ.map DTForm.size).sum + 3) := by
        set g := (Γ.map DTForm.size).sum
        set d := (Δ.map DTForm.size).sum
        set M := 2 * (B.size + C.size + 1) + g + d + 3
        have hB1 : 2 * B.size + g + ((DTForm.atom p :: Δ).map DTForm.size).sum + 3 ≤ M := by
          have := C.size_pos; simp only [List.map_cons, List.sum_cons, DTForm.size, M, d]; omega
        have hC1 : 2 * C.size + ((DTForm.atom p :: Γ).map DTForm.size).sum + d + 3 ≤ M := by
          have := B.size_pos; simp only [List.map_cons, List.sum_cons, DTForm.size, M, g]; omega
        have hBsz := Nat.le_trans hsB (Nat.mul_le_mul_left _ hB1)
        have hCsz := Nat.le_trans hsC (Nat.mul_le_mul_left _ hC1)
        have hloc :
            (BDKSeq.mk (.atom p :: Γ) (B :: .atom p :: C.neg :: Δ)).size DTForm.size +
            (BDKSeq.mk Γ (B :: .ite B.neg p C.neg :: .atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (.atom p :: Γ) (.atom p :: B.neg :: C :: Δ)).size DTForm.size +
            (BDKSeq.mk (.atom p :: Γ) (C :: .ite B.neg p C.neg :: Δ)).size DTForm.size +
            (BDKSeq.mk Γ (.ite B p C :: .ite B.neg p C.neg :: Δ)).size DTForm.size ≤ 5 * M := by
          simp only [BDKSeq.size, List.map_cons, List.sum_cons, DTForm.size, DTForm.size_neg, M, g, d]
          have := B.size_pos; have := C.size_pos; omega
        have h5M : 5 * (DTForm.ite B p C).size * M =
            5 * B.size * M + 5 * C.size * M + 5 * M := by simp only [DTForm.size]; ring
        change (treeLDT_em (.ite B p C) Γ Δ).size ≤ 5 * (DTForm.ite B p C).size * M
        rw [h5M]; dsimp only [treeLDT_em, TreeLDT.size]; omega
      exact ⟨hval, hcf, rfl, hsz⟩

/-- Cut-free `Tree-LDT` proof of `A, Ā, Γ ⟹ Δ` (Buss–Das–Knop Proposition 2.6(c)). -/
def treeLDT_contra {n : Nat} : DTForm n → List (DTForm n) → List (DTForm n) → TreeLDT n
  | .const false, Γ, Δ => .axFalse ⟨.const false :: .const true :: Γ, Δ⟩
  | .const true, Γ, Δ => .axFalse ⟨.const true :: .const false :: Γ, Δ⟩
  | .atom p, Γ, Δ => .axContra p ⟨.atom p :: .atom (negLit p) :: Γ, Δ⟩
  | .ite B p C, Γ, Δ =>
      let tL := TreeLDT.decL
        (treeLDT_contra B Γ (.atom p :: Δ))
        (.axId p ⟨.atom p :: C.neg :: B :: Γ, .atom p :: Δ⟩)
        B.neg C.neg p ⟨B :: .ite B.neg p C.neg :: Γ, .atom p :: Δ⟩
      let tR := TreeLDT.decL
        (.axId p ⟨B.neg :: .atom p :: C :: Γ, .atom p :: Δ⟩)
        (treeLDT_contra C (.atom p :: Γ) Δ)
        B.neg C.neg p ⟨.atom p :: C :: .ite B.neg p C.neg :: Γ, Δ⟩
      TreeLDT.decL tL tR B C p ⟨.ite B p C :: .ite B.neg p C.neg :: Γ, Δ⟩

/-- Validity, cut-freeness, and polynomial size of `treeLDT_contra` (Proposition 2.6(c)). -/
theorem treeLDT_contra_spec {n : Nat} :
    ∀ (A : DTForm n) (Γ Δ : List (DTForm n)),
      (treeLDT_contra A Γ Δ).isValid = true ∧
      (treeLDT_contra A Γ Δ).cutFree = true ∧
      (treeLDT_contra A Γ Δ).sequent = ⟨A :: A.neg :: Γ, Δ⟩ ∧
      (treeLDT_contra A Γ Δ).size ≤ 5 * A.size * (2 * A.size + (Γ.map DTForm.size).sum +
        (Δ.map DTForm.size).sum + 3) := by
  intro A
  induction A with
  | const b =>
      intro Γ Δ
      cases b <;> refine ⟨by simp [treeLDT_contra, TreeLDT.isValid], rfl, rfl, ?_⟩ <;>
        (simp only [treeLDT_contra, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          DTForm.size]; omega)
  | atom p =>
      intro Γ Δ
      refine ⟨by simp [treeLDT_contra, TreeLDT.isValid], rfl, rfl, ?_⟩
      simp only [treeLDT_contra, TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
        DTForm.size]; omega
  | ite B p C ihB ihC =>
      intro Γ Δ
      obtain ⟨hvB, hcfB, hseqB, hsB⟩ := ihB Γ (.atom p :: Δ)
      obtain ⟨hvC, hcfC, hseqC, hsC⟩ := ihC (.atom p :: Γ) Δ
      have hval : (treeLDT_contra (.ite B p C) Γ Δ).isValid = true := by
        dsimp only [treeLDT_contra]
        apply TreeLDT.isValid_decL
        · apply TreeLDT.isValid_decL hvB (by simp [TreeLDT.isValid]) (by simp)
          · rw [hseqB]; ldt_sub
          · rw [hseqB]; ldt_sub
          · ldt_sub
          · ldt_sub
        · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) hvC (by simp)
          · ldt_sub
          · ldt_sub
          · rw [hseqC]; ldt_sub
          · rw [hseqC]; ldt_sub
        · exact List.mem_cons_self
        all_goals ldt_sub
      have hcf : (treeLDT_contra (.ite B p C) Γ Δ).cutFree = true := by
        simp [treeLDT_contra, TreeLDT.cutFree, hcfB, hcfC]
      have hsz : (treeLDT_contra (.ite B p C) Γ Δ).size ≤
          5 * (DTForm.ite B p C).size *
            (2 * (DTForm.ite B p C).size + (Γ.map DTForm.size).sum +
              (Δ.map DTForm.size).sum + 3) := by
        set g := (Γ.map DTForm.size).sum
        set d := (Δ.map DTForm.size).sum
        set M := 2 * (B.size + C.size + 1) + g + d + 3
        have hB1 : 2 * B.size + g + ((DTForm.atom p :: Δ).map DTForm.size).sum + 3 ≤ M := by
          have := C.size_pos; simp only [List.map_cons, List.sum_cons, DTForm.size, M, d]; omega
        have hC1 : 2 * C.size + ((DTForm.atom p :: Γ).map DTForm.size).sum + d + 3 ≤ M := by
          have := B.size_pos; simp only [List.map_cons, List.sum_cons, DTForm.size, M, g]; omega
        have hBsz := Nat.le_trans hsB (Nat.mul_le_mul_left _ hB1)
        have hCsz := Nat.le_trans hsC (Nat.mul_le_mul_left _ hC1)
        have hloc :
            (BDKSeq.mk (.atom p :: C.neg :: B :: Γ) (.atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (B :: .ite B.neg p C.neg :: Γ) (.atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (B.neg :: .atom p :: C :: Γ) (.atom p :: Δ)).size DTForm.size +
            (BDKSeq.mk (.atom p :: C :: .ite B.neg p C.neg :: Γ) Δ).size DTForm.size +
            (BDKSeq.mk (.ite B p C :: .ite B.neg p C.neg :: Γ) Δ).size DTForm.size ≤ 5 * M := by
          simp only [BDKSeq.size, List.map_cons, List.sum_cons, DTForm.size, DTForm.size_neg, M, g, d]
          have := B.size_pos; have := C.size_pos; omega
        have h5M : 5 * (DTForm.ite B p C).size * M =
            5 * B.size * M + 5 * C.size * M + 5 * M := by simp only [DTForm.size]; ring
        change (treeLDT_contra (.ite B p C) Γ Δ).size ≤ 5 * (DTForm.ite B p C).size * M
        rw [h5M]; dsimp only [treeLDT_contra, TreeLDT.size]; omega
      exact ⟨hval, hcf, rfl, hsz⟩

/-- **Proposition 2.6(d)–(g) (Buss–Das–Knop 2020):** One-step cut-free `Tree-LDT` derivations of the
four decision-tree introduction/elimination sequents `A ⟹ p, ApB`, `p, B ⟹ ApB`, `ApB ⟹ A, p`,
and `ApB, p ⟹ B`. -/
theorem prop2_6_ite_rules {n : Nat} (A B : DTForm n) (p : Lit n) :
    (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.sequent = ⟨[A], [.atom p, .ite A p B]⟩ ∧ t.size ≤ 15 * (A.size + B.size + 3) ^ 2) ∧
    (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.sequent = ⟨[.atom p, B], [.ite A p B]⟩ ∧ t.size ≤ 15 * (A.size + B.size + 3) ^ 2) ∧
    (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.sequent = ⟨[.ite A p B], [A, .atom p]⟩ ∧ t.size ≤ 15 * (A.size + B.size + 3) ^ 2) ∧
    (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
      t.sequent = ⟨[.ite A p B, .atom p], [B]⟩ ∧ t.size ≤ 15 * (A.size + B.size + 3) ^ 2) := by
  obtain ⟨hvA, hcfA, hseqA, _, hsA⟩ := treeLDT_id_spec A [] [.atom p]
  obtain ⟨hvB, hcfB, hseqB, _, hsB⟩ := treeLDT_id_spec B [.atom p] []
  have hAB : 1 ≤ A.size ∧ 1 ≤ B.size := ⟨A.size_pos, B.size_pos⟩
  refine ⟨⟨TreeLDT.decR (treeLDT_id A [] [.atom p])
      (.axId p ⟨[.atom p, A], [.atom p, B]⟩) A B p ⟨[A], [.atom p, .ite A p B]⟩, ?_,
      by simp [TreeLDT.cutFree, hcfA], rfl, ?_⟩,
    ⟨TreeLDT.decR (.axId p ⟨[.atom p, B], [A, .atom p]⟩)
      (treeLDT_id B [.atom p] []) A B p ⟨[.atom p, B], [.ite A p B]⟩, ?_,
      by simp [TreeLDT.cutFree, hcfB], rfl, ?_⟩,
    ⟨TreeLDT.decL (treeLDT_id A [] [.atom p])
      (.axId p ⟨[.atom p, B], [A, .atom p]⟩) A B p ⟨[.ite A p B], [A, .atom p]⟩, ?_,
      by simp [TreeLDT.cutFree, hcfA], rfl, ?_⟩,
    ⟨TreeLDT.decL (.axId p ⟨[A, .atom p], [.atom p, B]⟩)
      (treeLDT_id B [.atom p] []) A B p ⟨[.ite A p B, .atom p], [B]⟩, ?_,
      by simp [TreeLDT.cutFree, hcfB], rfl, ?_⟩⟩
  · apply TreeLDT.isValid_decR hvA (by simp [TreeLDT.isValid]) (by simp)
    · rw [hseqA]; ldt_sub
    · rw [hseqA]; ldt_sub
    · ldt_sub
    · ldt_sub
  · simp only [TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, DTForm.size] at hsA ⊢
    nlinarith
  · apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid]) hvB (by simp)
    · ldt_sub
    · ldt_sub
    · rw [hseqB]; ldt_sub
    · rw [hseqB]; ldt_sub
  · simp only [TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, DTForm.size] at hsB ⊢
    nlinarith
  · apply TreeLDT.isValid_decL hvA (by simp [TreeLDT.isValid]) (by simp)
    · rw [hseqA]; ldt_sub
    · rw [hseqA]; ldt_sub
    · ldt_sub
    · ldt_sub
  · simp only [TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, DTForm.size] at hsA ⊢
    nlinarith
  · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) hvB (by simp)
    · ldt_sub
    · ldt_sub
    · rw [hseqB]; ldt_sub
    · rw [hseqB]; ldt_sub
  · simp only [TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, DTForm.size] at hsB ⊢
    nlinarith

/-! ### Proposition 3.4: Cut-Free `Tree-LDT` Derivations for `Conj` & `Disj` -/

/-- Cut-free `Tree-LDT` proof of `dtConj (ps ++ qs) ⟹ dtConj ps` (Proposition 3.4(a)). -/
theorem prop3_4_conj_left {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtConj (ps ++ qs)], [dtConj ps]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      refine ⟨.axTrue ⟨[dtConj ([] ++ qs)], [.const true]⟩, by simp [TreeLDT.isValid], rfl, rfl, ?_⟩
      have hsz := dtConj_size_le qs
      simp only [List.nil_append, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, DTForm.size, List.length_nil]
      nlinarith
  | cons p ps ih =>
      cases ps with
      | nil =>
          cases qs with
          | nil =>
              refine ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeLDT.isValid], rfl, rfl, ?_⟩
              simp [TreeLDT.size, BDKSeq.size, DTForm.size]
          | cons q qs' =>
              refine ⟨TreeLDT.decL (.axId p ⟨[.atom p], [.atom p]⟩)
                  (.axId p ⟨[.atom p, dtConj (q :: qs')], [.atom p]⟩)
                  (.atom p) (dtConj (q :: qs')) p ⟨[dtConj (p :: q :: qs')], [.atom p]⟩,
                ?_, rfl, rfl, ?_⟩
              · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                  (by simp [dtConj]) <;> ldt_sub
              · have hsz := dtConj_size_le (q :: qs')
                simp only [dtConj, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, DTForm.size, List.length_cons, List.length_nil]
                  at hsz ⊢
                nlinarith
      | cons p₂ ps' =>
          obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
          have hdt : dtConj ((p :: p₂ :: ps') ++ qs) =
              .ite (.atom p) p (dtConj ((p₂ :: ps') ++ qs)) := by
            change dtConj (p :: ((p₂ :: ps') ++ qs)) = _
            cases h : (p₂ :: ps') ++ qs with
            | nil => exact absurd h (List.cons_ne_nil _ _)
            | cons _ _ => rfl
          let tR := TreeLDT.decL
            (.axId p ⟨[.atom p], [.atom p, dtConj (p₂ :: ps')]⟩)
            (TreeLDT.struct t ⟨[.atom p, dtConj ((p₂ :: ps') ++ qs)], [dtConj (p₂ :: ps')]⟩)
            (.atom p) (dtConj ((p₂ :: ps') ++ qs)) p
            ⟨[.atom p, dtConj ((p :: p₂ :: ps') ++ qs)], [dtConj (p₂ :: ps')]⟩
          let tL := TreeLDT.decL
            (.axId p ⟨[.atom p], [.atom p]⟩)
            (.axId p ⟨[.atom p, dtConj ((p₂ :: ps') ++ qs)], [.atom p]⟩)
            (.atom p) (dtConj ((p₂ :: ps') ++ qs)) p
            ⟨[dtConj ((p :: p₂ :: ps') ++ qs)], [.atom p]⟩
          let tFin := TreeLDT.decR tL tR (.atom p) (dtConj (p₂ :: ps')) p
            ⟨[dtConj ((p :: p₂ :: ps') ++ qs)], [dtConj (p :: p₂ :: ps')]⟩
          refine ⟨tFin, ?_, by simp [tFin, tL, tR, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin, tL, tR]
            apply TreeLDT.isValid_decR
            · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                (by rw [hdt]; exact List.mem_cons_self) <;> ldt_sub
            · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid])
                (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
                (by rw [hdt]; exact List.mem_cons_of_mem _ List.mem_cons_self) <;> ldt_sub
            · exact List.mem_cons_self
            all_goals ldt_sub
          · have hs1 := dtConj_size_le ((p₂ :: ps') ++ qs)
            have hs2 := dtConj_size_le (p₂ :: ps')
            simp only [tFin, tL, tR, hdt, dtConj, TreeLDT.size, BDKSeq.size, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, DTForm.size, List.length_append,
              List.length_cons] at hs1 hs2 hszt ⊢
            nlinarith

/-- Cut-free `Tree-LDT` proof of `dtConj (ps ++ qs) ⟹ dtConj qs` (Proposition 3.4(b)). -/
theorem prop3_4_conj_right {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtConj (ps ++ qs)], [dtConj qs]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      obtain ⟨hv, hcf, hseq, _, hs⟩ := treeLDT_id_spec (dtConj qs) [] []
      refine ⟨treeLDT_id (dtConj qs) [] [], hv, hcf, hseq, ?_⟩
      have hq := dtConj_size_le qs
      simp only [List.map_nil, List.sum_nil, List.length_nil] at hs ⊢
      nlinarith
  | cons p ps ih =>
      obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
      cases hpsq : ps ++ qs with
      | nil =>
          have hqnil : qs = [] := (List.append_eq_nil_iff.mp hpsq).2
          subst hqnil
          refine ⟨.axTrue ⟨[dtConj ((p :: ps) ++ [])], [.const true]⟩,
            by simp [TreeLDT.isValid], rfl, rfl, ?_⟩
          have h1 := dtConj_size_le (p :: ps)
          simp only [List.append_nil, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, DTForm.size, List.length_nil] at h1 ⊢
          nlinarith
      | cons r rs =>
          have hdt : dtConj ((p :: ps) ++ qs) = .ite (.atom p) p (dtConj (ps ++ qs)) := by
            change dtConj (p :: (ps ++ qs)) = _; rw [hpsq]; rfl
          let tFin := TreeLDT.decL
            (.axId p ⟨[.atom p], [.atom p, dtConj qs]⟩)
            (TreeLDT.struct t ⟨[.atom p, dtConj (ps ++ qs)], [dtConj qs]⟩)
            (.atom p) (dtConj (ps ++ qs)) p ⟨[dtConj ((p :: ps) ++ qs)], [dtConj qs]⟩
          refine ⟨tFin, ?_, by simp [tFin, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin]
            apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid])
              (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
              (by rw [hdt]; exact List.mem_cons_self) <;> ldt_sub
          · have hs1 := dtConj_size_le (ps ++ qs)
            have hs2 := dtConj_size_le qs
            simp only [tFin, hdt, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, DTForm.size, List.length_append, List.length_cons]
              at hs1 hs2 hszt ⊢
            nlinarith

/-- Cut-free `Tree-LDT` proof of `dtConj ps, dtConj qs ⟹ dtConj (ps ++ qs)` (Proposition 3.4(c)). -/
theorem prop3_4_conj_join {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtConj ps, dtConj qs], [dtConj (ps ++ qs)]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      obtain ⟨hv, hcf, hseq, _, hs⟩ := treeLDT_id_spec (dtConj qs) [dtConj []] []
      refine ⟨TreeLDT.struct (treeLDT_id (dtConj qs) [dtConj []] [])
          ⟨[dtConj [], dtConj qs], [dtConj ([] ++ qs)]⟩, ?_,
        by simp [TreeLDT.cutFree, hcf], rfl, ?_⟩
      · apply TreeLDT.isValid_struct hv (by rw [hseq]; ldt_sub) (by rw [hseq]; ldt_sub)
      · have hq := dtConj_size_le qs
        simp only [List.nil_append, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, dtConj, DTForm.size, List.length_nil] at hs hq ⊢
        nlinarith
  | cons p ps ih =>
      cases ps with
      | nil =>
          cases qs with
          | nil =>
              refine ⟨.axId p ⟨[.atom p, .const true], [.atom p]⟩, by simp [TreeLDT.isValid],
                rfl, rfl, ?_⟩
              simp [TreeLDT.size, BDKSeq.size, DTForm.size]
          | cons q qs' =>
              obtain ⟨hvq, hcfq, hseqq, _, hsq⟩ :=
                treeLDT_id_spec (dtConj (q :: qs')) [.atom p] []
              let tFin := TreeLDT.decR
                (.axId p ⟨[.atom p, dtConj (q :: qs')], [.atom p]⟩)
                (TreeLDT.struct (treeLDT_id (dtConj (q :: qs')) [.atom p] [])
                  ⟨[.atom p, dtConj (q :: qs')], [dtConj (q :: qs')]⟩)
                (.atom p) (dtConj (q :: qs')) p
                ⟨[.atom p, dtConj (q :: qs')], [dtConj (p :: q :: qs')]⟩
              refine ⟨tFin, ?_, by simp [tFin, TreeLDT.cutFree, hcfq], rfl, ?_⟩
              · dsimp only [tFin]
                apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid])
                  (TreeLDT.isValid_struct hvq (by rw [hseqq]; ldt_sub) (by rw [hseqq]; ldt_sub))
                  (by simp [dtConj]) <;> ldt_sub
              · have hqs := dtConj_size_le (q :: qs')
                simp only [tFin, dtConj, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, DTForm.size, List.length_cons, List.length_nil]
                  at hsq hqs ⊢
                nlinarith
      | cons p₂ ps' =>
          obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
          have hdt : dtConj ((p :: p₂ :: ps') ++ qs) =
              .ite (.atom p) p (dtConj ((p₂ :: ps') ++ qs)) := by
            change dtConj (p :: ((p₂ :: ps') ++ qs)) = _
            cases h : (p₂ :: ps') ++ qs with
            | nil => exact absurd h (List.cons_ne_nil _ _)
            | cons _ _ => rfl
          let tL := TreeLDT.decL
            (.axId p ⟨[.atom p, dtConj qs], [.atom p]⟩)
            (.axId p ⟨[.atom p, dtConj (p₂ :: ps'), dtConj qs], [.atom p]⟩)
            (.atom p) (dtConj (p₂ :: ps')) p
            ⟨[dtConj (p :: p₂ :: ps'), dtConj qs], [.atom p]⟩
          let tR := TreeLDT.decL
            (.axId p ⟨[.atom p, dtConj qs], [.atom p, dtConj ((p₂ :: ps') ++ qs)]⟩)
            (TreeLDT.struct t ⟨[.atom p, dtConj (p₂ :: ps'), dtConj qs],
              [dtConj ((p₂ :: ps') ++ qs)]⟩)
            (.atom p) (dtConj (p₂ :: ps')) p
            ⟨[.atom p, dtConj (p :: p₂ :: ps'), dtConj qs], [dtConj ((p₂ :: ps') ++ qs)]⟩
          let tFin := TreeLDT.decR tL tR (.atom p) (dtConj ((p₂ :: ps') ++ qs)) p
            ⟨[dtConj (p :: p₂ :: ps'), dtConj qs], [dtConj ((p :: p₂ :: ps') ++ qs)]⟩
          refine ⟨tFin, ?_, by simp [tFin, tL, tR, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin, tL, tR]
            apply TreeLDT.isValid_decR
            · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                (by simp [dtConj]) <;> ldt_sub
            · apply TreeLDT.isValid_decL (by simp [TreeLDT.isValid])
                (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
                (by simp [dtConj]) <;> ldt_sub
            · rw [hdt]; exact List.mem_cons_self
            all_goals ldt_sub
          · have hs1 := dtConj_size_le ((p₂ :: ps') ++ qs)
            have hs2 := dtConj_size_le (p₂ :: ps')
            have hs3 := dtConj_size_le qs
            simp only [tFin, tL, tR, hdt, dtConj, TreeLDT.size, BDKSeq.size, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, DTForm.size, List.length_append,
              List.length_cons] at hs1 hs2 hs3 hszt ⊢
            nlinarith

/-- Cut-free `Tree-LDT` proof of `dtDisj ps ⟹ dtDisj (ps ++ qs)` (Proposition 3.4(d)). -/
theorem prop3_4_disj_left {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtDisj ps], [dtDisj (ps ++ qs)]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      refine ⟨.axFalse ⟨[.const false], [dtDisj ([] ++ qs)]⟩, by simp [TreeLDT.isValid],
        rfl, rfl, ?_⟩
      have hq := dtDisj_size_le qs
      simp only [List.nil_append, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, DTForm.size, List.length_nil] at hq ⊢
      nlinarith
  | cons p ps ih =>
      cases ps with
      | nil =>
          cases qs with
          | nil =>
              refine ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeLDT.isValid], rfl, rfl, ?_⟩
              simp [TreeLDT.size, BDKSeq.size, DTForm.size]
          | cons q qs' =>
              refine ⟨TreeLDT.decR (.axId p ⟨[.atom p], [dtDisj (q :: qs'), .atom p]⟩)
                  (.axId p ⟨[.atom p], [.atom p]⟩)
                  (dtDisj (q :: qs')) (.atom p) p ⟨[.atom p], [dtDisj (p :: q :: qs')]⟩,
                ?_, rfl, rfl, ?_⟩
              · apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                  (by simp [dtDisj]) <;> ldt_sub
              · have hq := dtDisj_size_le (q :: qs')
                simp only [dtDisj, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, DTForm.size, List.length_cons, List.length_nil]
                  at hq ⊢
                nlinarith
      | cons p₂ ps' =>
          obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
          have hdt : dtDisj ((p :: p₂ :: ps') ++ qs) =
              .ite (dtDisj ((p₂ :: ps') ++ qs)) p (.atom p) := by
            change dtDisj (p :: ((p₂ :: ps') ++ qs)) = _
            cases h : (p₂ :: ps') ++ qs with
            | nil => exact absurd h (List.cons_ne_nil _ _)
            | cons _ _ => rfl
          let tL := TreeLDT.decR
            (TreeLDT.struct t ⟨[dtDisj (p₂ :: ps')], [dtDisj ((p₂ :: ps') ++ qs), .atom p]⟩)
            (.axId p ⟨[.atom p, dtDisj (p₂ :: ps')], [.atom p]⟩)
            (dtDisj ((p₂ :: ps') ++ qs)) (.atom p) p
            ⟨[dtDisj (p₂ :: ps')], [dtDisj ((p :: p₂ :: ps') ++ qs), .atom p]⟩
          let tR := TreeLDT.decR
            (.axId p ⟨[.atom p], [dtDisj ((p₂ :: ps') ++ qs), .atom p]⟩)
            (.axId p ⟨[.atom p], [.atom p]⟩)
            (dtDisj ((p₂ :: ps') ++ qs)) (.atom p) p
            ⟨[.atom p], [dtDisj ((p :: p₂ :: ps') ++ qs)]⟩
          let tFin := TreeLDT.decL tL tR (dtDisj (p₂ :: ps')) (.atom p) p
            ⟨[dtDisj (p :: p₂ :: ps')], [dtDisj ((p :: p₂ :: ps') ++ qs)]⟩
          refine ⟨tFin, ?_, by simp [tFin, tL, tR, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin, tL, tR]
            apply TreeLDT.isValid_decL
            · apply TreeLDT.isValid_decR
                (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
                (by simp [TreeLDT.isValid]) (by rw [hdt]; exact List.mem_cons_self) <;> ldt_sub
            · apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                (by rw [hdt]; exact List.mem_cons_self) <;> ldt_sub
            · exact List.mem_cons_self
            all_goals ldt_sub
          · have hs1 := dtDisj_size_le ((p₂ :: ps') ++ qs)
            have hs2 := dtDisj_size_le (p₂ :: ps')
            simp only [tFin, tL, tR, hdt, dtDisj, TreeLDT.size, BDKSeq.size, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, DTForm.size, List.length_append,
              List.length_cons] at hs1 hs2 hszt ⊢
            nlinarith

/-- Cut-free `Tree-LDT` proof of `dtDisj qs ⟹ dtDisj (ps ++ qs)` (Proposition 3.4(e)). -/
theorem prop3_4_disj_right {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtDisj qs], [dtDisj (ps ++ qs)]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      obtain ⟨hv, hcf, hseq, _, hs⟩ := treeLDT_id_spec (dtDisj qs) [] []
      refine ⟨treeLDT_id (dtDisj qs) [] [], hv, hcf, hseq, ?_⟩
      have hq := dtDisj_size_le qs
      simp only [List.map_nil, List.sum_nil, List.length_nil] at hs hq ⊢
      nlinarith
  | cons p ps ih =>
      obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
      cases hpsq : ps ++ qs with
      | nil =>
          have hqnil : qs = [] := (List.append_eq_nil_iff.mp hpsq).2
          subst hqnil
          refine ⟨.axFalse ⟨[.const false], [dtDisj ((p :: ps) ++ [])]⟩,
            by simp [TreeLDT.isValid], rfl, rfl, ?_⟩
          have h1 := dtDisj_size_le (p :: ps)
          simp only [List.append_nil, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, DTForm.size, List.length_nil] at h1 ⊢
          nlinarith
      | cons r rs =>
          have hdt : dtDisj ((p :: ps) ++ qs) = .ite (dtDisj (ps ++ qs)) p (.atom p) := by
            change dtDisj (p :: (ps ++ qs)) = _; rw [hpsq]; rfl
          let tFin := TreeLDT.decR
            (TreeLDT.struct t ⟨[dtDisj qs], [dtDisj (ps ++ qs), .atom p]⟩)
            (.axId p ⟨[.atom p, dtDisj qs], [.atom p]⟩)
            (dtDisj (ps ++ qs)) (.atom p) p ⟨[dtDisj qs], [dtDisj ((p :: ps) ++ qs)]⟩
          refine ⟨tFin, ?_, by simp [tFin, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin]
            apply TreeLDT.isValid_decR
              (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
              (by simp [TreeLDT.isValid]) (by rw [hdt]; exact List.mem_cons_self) <;> ldt_sub
          · have hs1 := dtDisj_size_le (ps ++ qs)
            have hs2 := dtDisj_size_le qs
            simp only [tFin, hdt, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, DTForm.size, List.length_append, List.length_cons]
              at hs1 hs2 hszt ⊢
            nlinarith

/-- Cut-free `Tree-LDT` proof of `dtDisj (ps ++ qs) ⟹ dtDisj ps, dtDisj qs` (Proposition 3.4(f)). -/
theorem prop3_4_disj_split {n : Nat} :
    ∀ (ps qs : List (Lit n)),
      ∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[dtDisj (ps ++ qs)], [dtDisj ps, dtDisj qs]⟩ ∧
        t.size ≤ 50 * (ps.length + qs.length + 2) ^ 2 := by
  intro ps qs
  induction ps with
  | nil =>
      obtain ⟨hv, hcf, hseq, _, hs⟩ := treeLDT_id_spec (dtDisj qs) [] [dtDisj []]
      refine ⟨TreeLDT.struct (treeLDT_id (dtDisj qs) [] [dtDisj []])
          ⟨[dtDisj ([] ++ qs)], [dtDisj [], dtDisj qs]⟩, ?_,
        by simp [TreeLDT.cutFree, hcf], rfl, ?_⟩
      · apply TreeLDT.isValid_struct hv (by rw [hseq]; ldt_sub) (by rw [hseq]; ldt_sub)
      · have hq := dtDisj_size_le qs
        simp only [List.nil_append, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, dtDisj, DTForm.size, List.length_nil] at hs hq ⊢
        nlinarith
  | cons p ps ih =>
      cases ps with
      | nil =>
          cases qs with
          | nil =>
              refine ⟨.axId p ⟨[.atom p], [.atom p, .const false]⟩, by simp [TreeLDT.isValid],
                rfl, rfl, ?_⟩
              simp [TreeLDT.size, BDKSeq.size, DTForm.size]
          | cons q qs' =>
              obtain ⟨hvq, hcfq, hseqq, _, hsq⟩ :=
                treeLDT_id_spec (dtDisj (q :: qs')) [] [.atom p]
              let tFin := TreeLDT.decL
                (TreeLDT.struct (treeLDT_id (dtDisj (q :: qs')) [] [.atom p])
                  ⟨[dtDisj (q :: qs')], [.atom p, dtDisj (q :: qs')]⟩)
                (.axId p ⟨[.atom p], [.atom p, dtDisj (q :: qs')]⟩)
                (dtDisj (q :: qs')) (.atom p) p
                ⟨[dtDisj (p :: q :: qs')], [.atom p, dtDisj (q :: qs')]⟩
              refine ⟨tFin, ?_, by simp [tFin, TreeLDT.cutFree, hcfq], rfl, ?_⟩
              · dsimp only [tFin]
                apply TreeLDT.isValid_decL
                  (TreeLDT.isValid_struct hvq (by rw [hseqq]; ldt_sub) (by rw [hseqq]; ldt_sub))
                  (by simp [TreeLDT.isValid]) (by simp [dtDisj]) <;> ldt_sub
              · have hqs := dtDisj_size_le (q :: qs')
                simp only [tFin, dtDisj, TreeLDT.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, DTForm.size, List.length_cons, List.length_nil]
                  at hsq hqs ⊢
                nlinarith
      | cons p₂ ps' =>
          obtain ⟨t, hvt, hcft, hseqt, hszt⟩ := ih
          have hdt : dtDisj ((p :: p₂ :: ps') ++ qs) =
              .ite (dtDisj ((p₂ :: ps') ++ qs)) p (.atom p) := by
            change dtDisj (p :: ((p₂ :: ps') ++ qs)) = _
            cases h : (p₂ :: ps') ++ qs with
            | nil => exact absurd h (List.cons_ne_nil _ _)
            | cons _ _ => rfl
          let tL := TreeLDT.decR
            (TreeLDT.struct t ⟨[dtDisj ((p₂ :: ps') ++ qs)],
              [dtDisj (p₂ :: ps'), .atom p, dtDisj qs]⟩)
            (.axId p ⟨[.atom p, dtDisj ((p₂ :: ps') ++ qs)], [.atom p, dtDisj qs]⟩)
            (dtDisj (p₂ :: ps')) (.atom p) p
            ⟨[dtDisj ((p₂ :: ps') ++ qs)], [dtDisj (p :: p₂ :: ps'), dtDisj qs, .atom p]⟩
          let tR := TreeLDT.decR
            (.axId p ⟨[.atom p], [dtDisj (p₂ :: ps'), .atom p, dtDisj qs]⟩)
            (.axId p ⟨[.atom p], [.atom p, dtDisj qs]⟩)
            (dtDisj (p₂ :: ps')) (.atom p) p
            ⟨[.atom p], [dtDisj (p :: p₂ :: ps'), dtDisj qs]⟩
          let tFin := TreeLDT.decL tL tR (dtDisj ((p₂ :: ps') ++ qs)) (.atom p) p
            ⟨[dtDisj ((p :: p₂ :: ps') ++ qs)], [dtDisj (p :: p₂ :: ps'), dtDisj qs]⟩
          refine ⟨tFin, ?_, by simp [tFin, tL, tR, TreeLDT.cutFree, hcft], rfl, ?_⟩
          · dsimp only [tFin, tL, tR]
            apply TreeLDT.isValid_decL
            · apply TreeLDT.isValid_decR
                (TreeLDT.isValid_struct hvt (by rw [hseqt]; ldt_sub) (by rw [hseqt]; ldt_sub))
                (by simp [TreeLDT.isValid]) (by simp [dtDisj]) <;> ldt_sub
            · apply TreeLDT.isValid_decR (by simp [TreeLDT.isValid]) (by simp [TreeLDT.isValid])
                (by simp [dtDisj]) <;> ldt_sub
            · rw [hdt]; exact List.mem_cons_self
            all_goals ldt_sub
          · have hs1 := dtDisj_size_le ((p₂ :: ps') ++ qs)
            have hs2 := dtDisj_size_le (p₂ :: ps')
            have hs3 := dtDisj_size_le qs
            simp only [tFin, tL, tR, hdt, dtDisj, TreeLDT.size, BDKSeq.size, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, DTForm.size, List.length_append,
              List.length_cons] at hs1 hs2 hs3 hszt ⊢
            nlinarith

/-! ### `LK`, `1-LK`, `2-LK`, and `Tree-LK` Sequent Calculi (Buss–Das–Knop Sections 3 & 4.2) -/

/-- Single inference step in DAG-like Gentzen `LK` over `BDKLKForm n`. -/
inductive BDKSepLKStep (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axEM (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axContra (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axFalse (S : BDKSeq (BDKLKForm n))
  | axTrue (S : BDKSeq (BDKLKForm n))
  | struct (i : Nat) (S : BDKSeq (BDKLKForm n))
  | cut (i₁ i₂ : Nat) (A : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | andL (i : Nat) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | andR (i₁ i₂ : Nat) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | orL (i₁ i₂ : Nat) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | orR (i : Nat) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  deriving DecidableEq, Repr

/-- Conclusion sequent of a `BDKSepLKStep`. -/
def BDKSepLKStep.sequent {n : Nat} : BDKSepLKStep n → BDKSeq (BDKLKForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .andL _ _ _ S | .andR _ _ _ _ S
  | .orL _ _ _ _ S | .orR _ _ _ S => S

/-- Decidable local validity check for a `BDKSepLKStep`. -/
def BDKSepLKStep.isValid {n : Nat} (prev : List (BDKSeq (BDKLKForm n))) : BDKSepLKStep n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .andL i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.and A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: B :: S.ant) && listSubBool S₁.suc S.suc
      | none => false
  | .andR i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.and A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant S.ant && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false
  | .orL i₁ i₂ A B S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.or A B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc S.suc &&
          listSubBool S₂.ant (B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .orR i A B S =>
      match prev[i]? with
      | some S₁ =>
          decide (.or A B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: B :: S.suc)
      | none => false

/-- Sequential validity checker for a list of `BDKSepLKStep`s. -/
def bdkLKStepsValid {n : Nat} : List (BDKSeq (BDKLKForm n)) → List (BDKSepLKStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid prev && bdkLKStepsValid (prev ++ [s.sequent]) ss

/-- Soundness of a single `BDKSepLKStep`. -/
theorem BDKSepLKStep.sound {n : Nat} {prev : List (BDKSeq (BDKLKForm n))} {s : BDKSepLKStep n}
    (hv : s.isValid prev = true) (hprev : ∀ S ∈ prev, S.Valid BDKLKForm.eval) :
    s.sequent.Valid BDKLKForm.eval := by
  intro α
  cases s with
  | axId p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [BDKLKForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.2, by simp [BDKLKForm.eval, hp]⟩
  | axEM p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inr ⟨.atom (negLit p), hv.2, by simp [BDKLKForm.eval, hp]⟩
      · exact Or.inr ⟨.atom p, hv.1, by simp [BDKLKForm.eval, hp]⟩
  | axContra p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true]
      cases hp : p.eval α
      · exact Or.inl ⟨.atom p, hv.1, by simp [BDKLKForm.eval, hp]⟩
      · exact Or.inl ⟨.atom (negLit p), hv.2, by simp [BDKLKForm.eval, hp]⟩
  | axFalse S =>
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨.const false, hv, rfl⟩))
  | axTrue S =>
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.const true, hv, rfl⟩))
  | struct i S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
          exact BDKSeq.eval_mono hv.1 hv.2 (hprev S₁ (List.mem_of_getElem? h1) α)
  | cut i₁ i₂ A S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
              exact BDKSeq.eval_cut hv.1.1.1
                (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
                (fun X hX => List.mem_cons.mp (hv.1.2 X hX)) hv.2
                (hprev S₁ (List.mem_of_getElem? h1) α)
                (hprev S₂ (List.mem_of_getElem? h2) α)
  | andL i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
          have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
          simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
          rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
          · rcases List.mem_cons.mp (hv.1.2 X hX) with hEq | hX'
            · rw [hEq] at hXf
              exact Or.inl ⟨.and A B, hv.1.1, by simp [BDKLKForm.eval, hXf]⟩
            · rcases List.mem_cons.mp hX' with hEq | hXa
              · rw [hEq] at hXf
                exact Or.inl ⟨.and A B, hv.1.1, by simp [BDKLKForm.eval, hXf]⟩
              · exact Or.inl ⟨X, hXa, hXf⟩
          · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
  | andR i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
              have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
              have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
              simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true,
                List.any_eq_true] at hS1 hS2 ⊢
              rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
              · exact Or.inl ⟨X, hv.1.1.1.2 X hX, hXf⟩
              · rcases List.mem_cons.mp (hv.1.1.2 Y hY) with hEq | hYs
                · rw [hEq] at hYt
                  rcases hS2 with ⟨X, hX, hXf⟩ | ⟨Z, hZ, hZt⟩
                  · exact Or.inl ⟨X, hv.1.2 X hX, hXf⟩
                  · rcases List.mem_cons.mp (hv.2 Z hZ) with hEq2 | hZs
                    · rw [hEq2] at hZt
                      exact Or.inr ⟨.and A B, hv.1.1.1.1, by simp [BDKLKForm.eval, hYt, hZt]⟩
                    · exact Or.inr ⟨Z, hZs, hZt⟩
                · exact Or.inr ⟨Y, hYs, hYt⟩
  | orL i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some S₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
              have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
              have hS2 := hprev S₂ (List.mem_of_getElem? h2) α
              simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true,
                List.any_eq_true] at hS1 hS2 ⊢
              rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
              · rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with hEq | hXa
                · rw [hEq] at hXf
                  rcases hS2 with ⟨Z, hZ, hZf⟩ | ⟨Y, hY, hYt⟩
                  · rcases List.mem_cons.mp (hv.1.2 Z hZ) with hEq2 | hZa
                    · rw [hEq2] at hZf
                      exact Or.inl ⟨.or A B, hv.1.1.1.1, by simp [BDKLKForm.eval, hXf, hZf]⟩
                    · exact Or.inl ⟨Z, hZa, hZf⟩
                  · exact Or.inr ⟨Y, hv.2 Y hY, hYt⟩
                · exact Or.inl ⟨X, hXa, hXf⟩
              · exact Or.inr ⟨Y, hv.1.1.2 Y hY, hYt⟩
  | orR i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
          have hS1 := hprev S₁ (List.mem_of_getElem? h1) α
          simp only [BDKSepLKStep.sequent, BDKSeq.eval, Bool.or_eq_true, List.any_eq_true] at hS1 ⊢
          rcases hS1 with ⟨X, hX, hXf⟩ | ⟨Y, hY, hYt⟩
          · exact Or.inl ⟨X, hv.1.2 X hX, hXf⟩
          · rcases List.mem_cons.mp (hv.2 Y hY) with hEq | hY'
            · rw [hEq] at hYt
              exact Or.inr ⟨.or A B, hv.1.1, by simp [BDKLKForm.eval, hYt]⟩
            · rcases List.mem_cons.mp hY' with hEq | hYs
              · rw [hEq] at hYt
                exact Or.inr ⟨.or A B, hv.1.1, by simp [BDKLKForm.eval, hYt]⟩
              · exact Or.inr ⟨Y, hYs, hYt⟩

/-- Valid DAG-like `LK` proof of a target sequent `goal`. -/
structure BDKSepLKProof {n : Nat} (goal : BDKSeq (BDKLKForm n)) where
  steps : List (BDKSepLKStep n)
  valid : bdkLKStepsValid [] steps = true
  nonempty : steps ≠ []
  last_eq : (steps.getLast nonempty).sequent = goal

/-- Total symbol size of a `BDKSepLKProof`. -/
def BDKSepLKProof.size {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (π : BDKSepLKProof goal) : Nat :=
  (π.steps.map (fun s => s.sequent.size BDKLKForm.size)).sum

/-- Depth-1 (`1-LK`) restriction on a `BDKSepLKProof`. -/
def BDKSepLKProof.isDepth1 {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (π : BDKSepLKProof goal) : Bool :=
  π.steps.all (fun s => s.sequent.allForm BDKLKForm.isDepth1)

/-- Depth-2 (`2-LK`) restriction on a `BDKSepLKProof`. -/
def BDKSepLKProof.isDepth2 {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (π : BDKSepLKProof goal) : Bool :=
  π.steps.all (fun s => s.sequent.allForm BDKLKForm.isDepth2)

/-- Unconditional soundness of DAG-like `LK`. -/
theorem bdkLK_sound {n : Nat} {goal : BDKSeq (BDKLKForm n)} (π : BDKSepLKProof goal) :
    goal.Valid BDKLKForm.eval := by
  have hinv : ∀ (prev : List (BDKSeq (BDKLKForm n))) (ss : List (BDKSepLKStep n)),
      bdkLKStepsValid prev ss = true →
      (∀ S ∈ prev, S.Valid BDKLKForm.eval) →
      ∀ s ∈ ss, s.sequent.Valid BDKLKForm.eval := by
    intro prev ss
    induction ss generalizing prev with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        intro hv hp s hs
        simp only [bdkLKStepsValid, Bool.and_eq_true] at hv
        have hhd := BDKSepLKStep.sound hv.1 hp
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hhd
        · exact ih (prev ++ [hd.sequent]) hv.2 (fun S hS => by
            rcases List.mem_append.mp hS with h1 | h2
            · exact hp S h1
            · obtain rfl := List.mem_singleton.mp h2; exact hhd) s htl
  rw [← π.last_eq]
  exact hinv [] π.steps π.valid (fun _ h => nomatch h) _ (List.getLast_mem π.nonempty)

/-- Tree-like `LK` derivation tree (`Tree-LK`, `Tree-1-LK`, `Tree-2-LK`). -/
inductive TreeBDKLK (n : Nat) where
  | axId (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axEM (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axContra (p : Lit n) (S : BDKSeq (BDKLKForm n))
  | axFalse (S : BDKSeq (BDKLKForm n))
  | axTrue (S : BDKSeq (BDKLKForm n))
  | struct (t : TreeBDKLK n) (S : BDKSeq (BDKLKForm n))
  | cut (t₁ t₂ : TreeBDKLK n) (A : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | andL (t : TreeBDKLK n) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | andR (t₁ t₂ : TreeBDKLK n) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | orL (t₁ t₂ : TreeBDKLK n) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  | orR (t : TreeBDKLK n) (A B : BDKLKForm n) (S : BDKSeq (BDKLKForm n))
  deriving DecidableEq, Repr

/-- Root sequent of a `TreeBDKLK` derivation. -/
def TreeBDKLK.sequent {n : Nat} : TreeBDKLK n → BDKSeq (BDKLKForm n)
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .andL _ _ _ S | .andR _ _ _ _ S
  | .orL _ _ _ _ S | .orR _ _ _ S => S

/-- Total symbol size of a `TreeBDKLK` derivation. -/
def TreeBDKLK.size {n : Nat} : TreeBDKLK n → Nat
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S => S.size BDKLKForm.size
  | .struct t S | .andL t _ _ S | .orR t _ _ S => t.size + S.size BDKLKForm.size
  | .cut t₁ t₂ _ S | .andR t₁ t₂ _ _ S | .orL t₁ t₂ _ _ S =>
      t₁.size + t₂.size + S.size BDKLKForm.size

/-- Cut-freeness check for `TreeBDKLK`. -/
def TreeBDKLK.cutFree {n : Nat} : TreeBDKLK n → Bool
  | .axId _ _ | .axEM _ _ | .axContra _ _ | .axFalse _ | .axTrue _ => true
  | .struct t _ | .andL t _ _ _ | .orR t _ _ _ => t.cutFree
  | .cut _ _ _ _ => false
  | .andR t₁ t₂ _ _ _ | .orL t₁ t₂ _ _ _ => t₁.cutFree && t₂.cutFree

/-- Formula-class predicate lifted to all sequents of a `TreeBDKLK` derivation. -/
def TreeBDKLK.allForm {n : Nat} (P : BDKLKForm n → Bool) : TreeBDKLK n → Bool
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S => S.allForm P
  | .struct t S | .andL t _ _ S | .orR t _ _ S => t.allForm P && S.allForm P
  | .cut t₁ t₂ _ S | .andR t₁ t₂ _ _ S | .orL t₁ t₂ _ _ S =>
      t₁.allForm P && t₂.allForm P && S.allForm P

/-- Decidable validity check for `TreeBDKLK`. -/
def TreeBDKLK.isValid {n : Nat} : TreeBDKLK n → Bool
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct t S =>
      t.isValid && listSubBool t.sequent.ant S.ant && listSubBool t.sequent.suc S.suc
  | .cut t₁ t₂ A S =>
      t₁.isValid && t₂.isValid &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: S.suc) &&
      listSubBool t₂.sequent.ant (A :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .andL t A B S =>
      t.isValid && decide (.and A B ∈ S.ant) &&
      listSubBool t.sequent.ant (A :: B :: S.ant) && listSubBool t.sequent.suc S.suc
  | .andR t₁ t₂ A B S =>
      t₁.isValid && t₂.isValid && decide (.and A B ∈ S.suc) &&
      listSubBool t₁.sequent.ant S.ant && listSubBool t₁.sequent.suc (A :: S.suc) &&
      listSubBool t₂.sequent.ant S.ant && listSubBool t₂.sequent.suc (B :: S.suc)
  | .orL t₁ t₂ A B S =>
      t₁.isValid && t₂.isValid && decide (.or A B ∈ S.ant) &&
      listSubBool t₁.sequent.ant (A :: S.ant) && listSubBool t₁.sequent.suc S.suc &&
      listSubBool t₂.sequent.ant (B :: S.ant) && listSubBool t₂.sequent.suc S.suc
  | .orR t A B S =>
      t.isValid && decide (.or A B ∈ S.suc) &&
      listSubBool t.sequent.ant S.ant && listSubBool t.sequent.suc (A :: B :: S.suc)

/-- Unconditional soundness of `TreeBDKLK`. -/
theorem TreeBDKLK.sound {n : Nat} :
    ∀ t : TreeBDKLK n, t.isValid = true → t.sequent.Valid BDKLKForm.eval
  | .axId p S, hv => BDKSepLKStep.sound (prev := []) (s := .axId p S) hv (fun _ h => nomatch h)
  | .axEM p S, hv => BDKSepLKStep.sound (prev := []) (s := .axEM p S) hv (fun _ h => nomatch h)
  | .axContra p S, hv =>
      BDKSepLKStep.sound (prev := []) (s := .axContra p S) hv (fun _ h => nomatch h)
  | .axFalse S, hv => BDKSepLKStep.sound (prev := []) (s := .axFalse S) hv (fun _ h => nomatch h)
  | .axTrue S, hv => BDKSepLKStep.sound (prev := []) (s := .axTrue S) hv (fun _ h => nomatch h)
  | .struct t S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact fun α => BDKSeq.eval_mono hv.1.2 hv.2 (t.sound hv.1.1 α)
  | .cut t₁ t₂ A S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      exact fun α => BDKSeq.eval_cut hv.1.1.1.2
        (fun Y hY => List.mem_cons.mp (hv.1.1.2 Y hY))
        (fun X hX => List.mem_cons.mp (hv.1.2 X hX)) hv.2
        (t₁.sound hv.1.1.1.1.1 α) (t₂.sound hv.1.1.1.1.2 α)
  | .andL t A B S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hv
      exact BDKSepLKStep.sound (prev := [t.sequent]) (s := .andL 0 A B S)
        (by simp [BDKSepLKStep.isValid, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact t.sound hv.1.1.1)
  | .andR t₁ t₂ A B S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hv
      exact BDKSepLKStep.sound (prev := [t₁.sequent, t₂.sequent]) (s := .andR 0 1 A B S)
        (by simp [BDKSepLKStep.isValid, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact t₁.sound hv.1.1.1.1.1.1
          · obtain rfl := List.mem_singleton.mp hX'; exact t₂.sound hv.1.1.1.1.1.2)
  | .orL t₁ t₂ A B S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hv
      exact BDKSepLKStep.sound (prev := [t₁.sequent, t₂.sequent]) (s := .orL 0 1 A B S)
        (by simp [BDKSepLKStep.isValid, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact t₁.sound hv.1.1.1.1.1.1
          · obtain rfl := List.mem_singleton.mp hX'; exact t₂.sound hv.1.1.1.1.1.2)
  | .orR t A B S, hv => by
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hv
      exact BDKSepLKStep.sound (prev := [t.sequent]) (s := .orR 0 A B S)
        (by simp [BDKSepLKStep.isValid, hv.1.1.2, hv.1.2, hv.2])
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact t.sound hv.1.1.1)

/-- Validity helper for `TreeBDKLK.andL`. -/
theorem TreeBDKLK.isValid_andL {n : Nat} {t : TreeBDKLK n} {A B : BDKLKForm n}
    {S : BDKSeq (BDKLKForm n)} (ht : t.isValid = true) (hm : .and A B ∈ S.ant)
    (ha : ∀ X ∈ t.sequent.ant, X ∈ A :: B :: S.ant) (hs : ∀ Y ∈ t.sequent.suc, Y ∈ S.suc) :
    (TreeBDKLK.andL t A B S).isValid = true := by
  simp only [TreeBDKLK.isValid, ht, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨trivial, hm⟩, ha⟩, hs⟩

/-- Validity helper for `TreeBDKLK.orR`. -/
theorem TreeBDKLK.isValid_orR {n : Nat} {t : TreeBDKLK n} {A B : BDKLKForm n}
    {S : BDKSeq (BDKLKForm n)} (ht : t.isValid = true) (hm : .or A B ∈ S.suc)
    (ha : ∀ X ∈ t.sequent.ant, X ∈ S.ant) (hs : ∀ Y ∈ t.sequent.suc, Y ∈ A :: B :: S.suc) :
    (TreeBDKLK.orR t A B S).isValid = true := by
  simp only [TreeBDKLK.isValid, ht, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
  exact ⟨⟨⟨trivial, hm⟩, ha⟩, hs⟩

/-- Validity helper for `TreeBDKLK.struct`. -/
theorem TreeBDKLK.isValid_struct {n : Nat} {t : TreeBDKLK n} {S : BDKSeq (BDKLKForm n)}
    (ht : t.isValid = true)
    (ha : ∀ X ∈ t.sequent.ant, X ∈ S.ant) (hs : ∀ Y ∈ t.sequent.suc, Y ∈ S.suc) :
    (TreeBDKLK.struct t S).isValid = true := by
  simp only [TreeBDKLK.isValid, ht, Bool.and_eq_true, listSubBool_eq_true_iff]
  exact ⟨⟨trivial, ha⟩, hs⟩

/-- Validity helper for `TreeBDKLK.cut`. -/
theorem TreeBDKLK.isValid_cut {n : Nat} {t₁ t₂ : TreeBDKLK n} {A : BDKLKForm n}
    {S : BDKSeq (BDKLKForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ A :: S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeBDKLK.cut t₁ t₂ A S).isValid = true := by
  simp only [TreeBDKLK.isValid, h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨trivial, trivial⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeBDKLK.andR`. -/
theorem TreeBDKLK.isValid_andR {n : Nat} {t₁ t₂ : TreeBDKLK n} {A B : BDKLKForm n}
    {S : BDKSeq (BDKLKForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .and A B ∈ S.suc)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ A :: S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ B :: S.suc) :
    (TreeBDKLK.andR t₁ t₂ A B S).isValid = true := by
  simp only [TreeBDKLK.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
    listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

/-- Validity helper for `TreeBDKLK.orL`. -/
theorem TreeBDKLK.isValid_orL {n : Nat} {t₁ t₂ : TreeBDKLK n} {A B : BDKLKForm n}
    {S : BDKSeq (BDKLKForm n)} (h1 : t₁.isValid = true) (h2 : t₂.isValid = true)
    (hm : .or A B ∈ S.ant)
    (h1a : ∀ X ∈ t₁.sequent.ant, X ∈ A :: S.ant) (h1s : ∀ Y ∈ t₁.sequent.suc, Y ∈ S.suc)
    (h2a : ∀ X ∈ t₂.sequent.ant, X ∈ B :: S.ant) (h2s : ∀ Y ∈ t₂.sequent.suc, Y ∈ S.suc) :
    (TreeBDKLK.orL t₁ t₂ A B S).isValid = true := by
  simp only [TreeBDKLK.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
    listSubBool_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hm⟩, h1a⟩, h1s⟩, h2a⟩, h2s⟩

local macro "lk_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeBDKLK.sequent] at h ⊢
             first | (simp only [List.mem_cons] at h ⊢; tauto) | tauto))

/-- **Proposition 3.6(a) (Buss–Das–Knop 2020):** For every `DTForm A`, every `C ∈ dtTms A`, and
every `D ∈ dtCls A`, there is a cut-free polynomial-size `Tree-1-LK` proof of `C ⟹ D`. -/
theorem prop3_6_tms_to_cls {n : Nat} :
    ∀ (A : DTForm n) (C D : BDKLKForm n), C ∈ dtTms A → D ∈ dtCls A →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.cutFree = true ∧
        t.allForm BDKLKForm.isDepth1 = true ∧
        t.sequent = ⟨[C], [D]⟩ ∧ t.size ≤ 12 * A.size ^ 2 := by
  intro A
  induction A with
  | const b =>
      intro C D hC hD
      cases b
      · cases hC
      · cases hD
  | atom p =>
      intro C D hC hD
      obtain rfl := List.mem_singleton.mp hC
      obtain rfl := List.mem_singleton.mp hD
      refine ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeBDKLK.isValid], rfl,
        by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth1, BDKLKForm.isClause], rfl,
        by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, DTForm.size]⟩
  | ite A₁ p A₂ ih1 ih2 =>
      intro C D hC hD
      have hCsz := (dtTms_bounds (.ite A₁ p A₂)).2 C hC
      have hDsz := (dtCls_bounds (.ite A₁ p A₂)).2 D hD
      rcases List.mem_append.mp hC with hC1 | hC2 <;>
        rcases List.mem_append.mp hD with hD1 | hD2
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC1
        obtain ⟨D₁, hD₁, rfl⟩ := List.mem_map.mp hD1
        obtain ⟨t, hvt, hcft, hd1t, hseqt, hszt⟩ := ih1 C₁ D₁ hC₁ hD₁
        let t1 := TreeBDKLK.andL t (.atom (negLit p)) C₁ ⟨[.and (.atom (negLit p)) C₁], [D₁]⟩
        let t2 := TreeBDKLK.orR t1 (.atom p) D₁
          ⟨[.and (.atom (negLit p)) C₁], [.or (.atom p) D₁]⟩
        refine ⟨t2, ?_, by simp [t2, t1, TreeBDKLK.cutFree, hcft], ?_, rfl, ?_⟩
        · dsimp only [t2, t1]
          apply TreeBDKLK.isValid_orR
          · apply TreeBDKLK.isValid_andL hvt List.mem_cons_self
            · rw [hseqt]; lk_sub
            · rw [hseqt]; lk_sub
          · exact List.mem_cons_self
          · lk_sub
          · lk_sub
        · have hC1t := dtTms_isTerm A₁ C₁ hC₁
          have hD1c := dtCls_isClause A₁ D₁ hD₁
          simp [t2, t1, TreeBDKLK.allForm, BDKSeq.allForm, hd1t, BDKLKForm.isDepth1,
            BDKLKForm.isClause, BDKLKForm.isTerm, hC1t, hD1c]
        · have hD1sz := (dtCls_bounds A₁).2 D₁ hD₁
          have hA2p := A₂.size_pos
          simp only [t2, t1, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, DTForm.size] at hszt hCsz hDsz hD1sz ⊢
          nlinarith
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC1
        obtain ⟨D₂, hD₂, rfl⟩ := List.mem_map.mp hD2
        let t0 := TreeBDKLK.axId (negLit p) ⟨[.atom (negLit p), C₁], [.atom (negLit p), D₂]⟩
        let t1 := TreeBDKLK.andL t0 (.atom (negLit p)) C₁
          ⟨[.and (.atom (negLit p)) C₁], [.atom (negLit p), D₂]⟩
        let t2 := TreeBDKLK.orR t1 (.atom (negLit p)) D₂
          ⟨[.and (.atom (negLit p)) C₁], [.or (.atom (negLit p)) D₂]⟩
        refine ⟨t2, ?_, rfl, ?_, rfl, ?_⟩
        · dsimp only [t2, t1, t0]
          apply TreeBDKLK.isValid_orR
          · apply TreeBDKLK.isValid_andL (by simp [TreeBDKLK.isValid]) List.mem_cons_self
            · lk_sub
            · lk_sub
          · exact List.mem_cons_self
          · lk_sub
          · lk_sub
        · have hC1t := dtTms_isTerm A₁ C₁ hC₁
          have hD2c := dtCls_isClause A₂ D₂ hD₂
          simp [t2, t1, t0, TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth1,
            BDKLKForm.isClause, BDKLKForm.isTerm, hC1t, hD2c]
        · have hA1p := A₁.size_pos; have hA2p := A₂.size_pos
          simp only [t2, t1, t0, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, BDKLKForm.size, DTForm.size] at hCsz hDsz ⊢
          nlinarith
      · obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp hC2
        obtain ⟨D₁, hD₁, rfl⟩ := List.mem_map.mp hD1
        let t0 := TreeBDKLK.axId p ⟨[.atom p, C₂], [.atom p, D₁]⟩
        let t1 := TreeBDKLK.andL t0 (.atom p) C₂ ⟨[.and (.atom p) C₂], [.atom p, D₁]⟩
        let t2 := TreeBDKLK.orR t1 (.atom p) D₁ ⟨[.and (.atom p) C₂], [.or (.atom p) D₁]⟩
        refine ⟨t2, ?_, rfl, ?_, rfl, ?_⟩
        · dsimp only [t2, t1, t0]
          apply TreeBDKLK.isValid_orR
          · apply TreeBDKLK.isValid_andL (by simp [TreeBDKLK.isValid]) List.mem_cons_self
            · lk_sub
            · lk_sub
          · exact List.mem_cons_self
          · lk_sub
          · lk_sub
        · have hC2t := dtTms_isTerm A₂ C₂ hC₂
          have hD1c := dtCls_isClause A₁ D₁ hD₁
          simp [t2, t1, t0, TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth1,
            BDKLKForm.isClause, BDKLKForm.isTerm, hC2t, hD1c]
        · have hA1p := A₁.size_pos; have hA2p := A₂.size_pos
          simp only [t2, t1, t0, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, BDKLKForm.size, DTForm.size] at hCsz hDsz ⊢
          nlinarith
      · obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp hC2
        obtain ⟨D₂, hD₂, rfl⟩ := List.mem_map.mp hD2
        obtain ⟨t, hvt, hcft, hd1t, hseqt, hszt⟩ := ih2 C₂ D₂ hC₂ hD₂
        let t1 := TreeBDKLK.andL t (.atom p) C₂ ⟨[.and (.atom p) C₂], [D₂]⟩
        let t2 := TreeBDKLK.orR t1 (.atom (negLit p)) D₂
          ⟨[.and (.atom p) C₂], [.or (.atom (negLit p)) D₂]⟩
        refine ⟨t2, ?_, by simp [t2, t1, TreeBDKLK.cutFree, hcft], ?_, rfl, ?_⟩
        · dsimp only [t2, t1]
          apply TreeBDKLK.isValid_orR
          · apply TreeBDKLK.isValid_andL hvt List.mem_cons_self
            · rw [hseqt]; lk_sub
            · rw [hseqt]; lk_sub
          · exact List.mem_cons_self
          · lk_sub
          · lk_sub
        · have hC2t := dtTms_isTerm A₂ C₂ hC₂
          have hD2c := dtCls_isClause A₂ D₂ hD₂
          simp [t2, t1, TreeBDKLK.allForm, BDKSeq.allForm, hd1t, BDKLKForm.isDepth1,
            BDKLKForm.isClause, BDKLKForm.isTerm, hC2t, hD2c]
        · have hD2sz := (dtCls_bounds A₂).2 D₂ hD₂
          have hA1p := A₁.size_pos
          simp only [t2, t1, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, DTForm.size] at hszt hCsz hDsz hD2sz ⊢
          nlinarith

/-! ### Tree-to-DAG Linearizers & Append-Only Sequent Proof Buffers -/

/-- Step-list validity distributes across list concatenation for `LDT`. -/
theorem ldtStepsValid_append {n : Nat} :
    ∀ (prev : List (BDKSeq (DTForm n))) (s₁ s₂ : List (LDTStep n)),
      ldtStepsValid prev (s₁ ++ s₂) =
        (ldtStepsValid prev s₁ && ldtStepsValid (prev ++ s₁.map LDTStep.sequent) s₂)
  | _, [], _ => by simp [ldtStepsValid]
  | prev, s :: s₁, s₂ => by
      simp only [List.cons_append, ldtStepsValid, List.map_cons,
        ldtStepsValid_append (prev ++ [s.sequent]) s₁ s₂, List.append_assoc,
        List.nil_append, Bool.and_assoc]

/-- Step-list validity distributes across list concatenation for `BDKSepLK`. -/
theorem bdkLKStepsValid_append {n : Nat} :
    ∀ (prev : List (BDKSeq (BDKLKForm n))) (s₁ s₂ : List (BDKSepLKStep n)),
      bdkLKStepsValid prev (s₁ ++ s₂) =
        (bdkLKStepsValid prev s₁ && bdkLKStepsValid (prev ++ s₁.map BDKSepLKStep.sequent) s₂)
  | _, [], _ => by simp [bdkLKStepsValid]
  | prev, s :: s₁, s₂ => by
      simp only [List.cons_append, bdkLKStepsValid, List.map_cons,
        bdkLKStepsValid_append (prev ++ [s.sequent]) s₁ s₂, List.append_assoc,
        List.nil_append, Bool.and_assoc]

/-- Appending elements on the right preserves existing `getElem?` lookups. -/
theorem getElem?_append_left_some {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : getElem? (xs ++ ys) i = some x := by
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [List.getElem?_append_left hi, h]

/-- Looking up the last element of an appended non-empty mapped step list yields its root sequent. -/
theorem unary_step_get {α β : Type} (f : β → α) (prev : List α) (l : List β) {x : α}
    (hne : l ≠ []) (hlast : f (l.getLast hne) = x) :
    getElem? (prev ++ l.map f) (prev.length + l.length - 1) = some x := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlt : prev.length + l.length - 1 < (prev ++ l.map f).length := by
    rw [List.length_append, List.length_map]; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_append_right (by omega), List.getElem_map]
  have hidx : prev.length + l.length - 1 - prev.length = l.length - 1 := by omega
  simp only [hidx, ← List.getLast_eq_getElem hne, hlast]

/-- Looking up both premise roots after concatenating two post-order step lists. -/
theorem binary_step_gets {α β : Type} (f : β → α) (prev : List α) (l₁ l₂ : List β)
    {x₁ x₂ : α} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hlast₁ : f (l₁.getLast hne₁) = x₁) (hlast₂ : f (l₂.getLast hne₂) = x₂) :
    getElem? (prev ++ (l₁ ++ l₂).map f) (prev.length + l₁.length - 1) = some x₁ ∧
    getElem? (prev ++ (l₁ ++ l₂).map f) (prev.length + l₁.length + l₂.length - 1) = some x₂ := by
  rw [List.map_append, ← List.append_assoc]
  refine ⟨getElem?_append_left_some (unary_step_get f prev l₁ hne₁ hlast₁), ?_⟩
  have hlen : (prev ++ l₁.map f).length = prev.length + l₁.length := by simp
  rw [← hlen]
  exact unary_step_get f (prev ++ l₁.map f) l₂ hne₂ hlast₂

/-- Post-order linearization of a `TreeLDT` into DAG `LDTStep`s starting at index offset `off`. -/
def TreeLDT.toSteps {n : Nat} (off : Nat) : TreeLDT n → List (LDTStep n)
  | .axId p S => [.axId p S]
  | .axEM p S => [.axEM p S]
  | .axContra p S => [.axContra p S]
  | .axFalse S => [.axFalse S]
  | .axTrue S => [.axTrue S]
  | .struct t S => let l := t.toSteps off; l ++ [.struct (off + l.length - 1) S]
  | .cut t₁ t₂ A S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.cut (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A S]
  | .decL t₁ t₂ A B p S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.decL (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B p S]
  | .decR t₁ t₂ A B p S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.decR (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B p S]

/-- Full specification of `TreeLDT.toSteps`: length, last sequent, validity, and symbol size. -/
theorem TreeLDT.toSteps_spec {n : Nat} :
    ∀ (t : TreeLDT n) (prev : List (BDKSeq (DTForm n))),
      (t.toSteps prev.length).length = t.nodes ∧
      (∃ hne : t.toSteps prev.length ≠ [],
        ((t.toSteps prev.length).getLast hne).sequent = t.sequent) ∧
      (t.isValid = true → ldtStepsValid prev (t.toSteps prev.length) = true) ∧
      ((t.toSteps prev.length).map (fun s => s.sequent.size DTForm.size)).sum = t.size
  | .axId _ _, _ => ⟨rfl, ⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeLDT.toSteps, ldtStepsValid, LDTStep.isValid, TreeLDT.isValid] using hv,
      by simp [TreeLDT.toSteps, TreeLDT.size, LDTStep.sequent]⟩
  | .axEM _ _, _ => ⟨rfl, ⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeLDT.toSteps, ldtStepsValid, LDTStep.isValid, TreeLDT.isValid] using hv,
      by simp [TreeLDT.toSteps, TreeLDT.size, LDTStep.sequent]⟩
  | .axContra _ _, _ => ⟨rfl, ⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeLDT.toSteps, ldtStepsValid, LDTStep.isValid, TreeLDT.isValid] using hv,
      by simp [TreeLDT.toSteps, TreeLDT.size, LDTStep.sequent]⟩
  | .axFalse _, _ => ⟨rfl, ⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeLDT.toSteps, ldtStepsValid, LDTStep.isValid, TreeLDT.isValid] using hv,
      by simp [TreeLDT.toSteps, TreeLDT.size, LDTStep.sequent]⟩
  | .axTrue _, _ => ⟨rfl, ⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeLDT.toSteps, ldtStepsValid, LDTStep.isValid, TreeLDT.isValid] using hv,
      by simp [TreeLDT.toSteps, TreeLDT.size, LDTStep.sequent]⟩
  | .struct t S, prev => by
      obtain ⟨hl, ⟨hne, hlast⟩, hv, hsz⟩ := t.toSteps_spec prev
      refine ⟨by simp [TreeLDT.toSteps, TreeLDT.nodes, hl],
        ⟨by simp [TreeLDT.toSteps], by simp [TreeLDT.toSteps, LDTStep.sequent, TreeLDT.sequent]⟩,
        fun hval => ?_, by
          simp only [TreeLDT.toSteps, TreeLDT.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsz]; rfl⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hval
      rw [TreeLDT.toSteps, ldtStepsValid_append, Bool.and_eq_true]
      have hget := unary_step_get LDTStep.sequent prev (t.toSteps prev.length) hne hlast
      exact ⟨hv hval.1.1, by simp [ldtStepsValid, LDTStep.isValid, hget, hval.1.2, hval.2]⟩
  | .cut t₁ t₂ A S, prev => by
      obtain ⟨hl₁, ⟨hne₁, hlast₁⟩, hv₁, hsz₁⟩ := t₁.toSteps_spec prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hl₂, hex₂, hv₂, hsz₂⟩ := t₂.toSteps_spec prev₁
      rw [hlen₁] at hl₂ hex₂ hv₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨by simp only [TreeLDT.toSteps, TreeLDT.nodes, List.length_append, List.length_cons,
            List.length_nil]; rw [hl₂, hl₁],
        ⟨by simp [TreeLDT.toSteps], by simp [TreeLDT.toSteps, LDTStep.sequent, TreeLDT.sequent]⟩,
        fun hval => ?_, by
          simp only [TreeLDT.toSteps, TreeLDT.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hval
      rw [TreeLDT.toSteps, ldtStepsValid_append, ldtStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1, hv₂ hval.1.1.1.1.2⟩,
        by simp only [ldtStepsValid, LDTStep.isValid, hg₁, hg₂, hval.1.1.1.2, hval.1.1.2, hval.1.2,
          hval.2, Bool.and_true]⟩
  | .decL t₁ t₂ A B p S, prev => by
      obtain ⟨hl₁, ⟨hne₁, hlast₁⟩, hv₁, hsz₁⟩ := t₁.toSteps_spec prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hl₂, hex₂, hv₂, hsz₂⟩ := t₂.toSteps_spec prev₁
      rw [hlen₁] at hl₂ hex₂ hv₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨by simp only [TreeLDT.toSteps, TreeLDT.nodes, List.length_append, List.length_cons,
            List.length_nil]; rw [hl₂, hl₁],
        ⟨by simp [TreeLDT.toSteps], by simp [TreeLDT.toSteps, LDTStep.sequent, TreeLDT.sequent]⟩,
        fun hval => ?_, by
          simp only [TreeLDT.toSteps, TreeLDT.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hval
      rw [TreeLDT.toSteps, ldtStepsValid_append, ldtStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1.1, hv₂ hval.1.1.1.1.1.2⟩,
        by simp only [ldtStepsValid, LDTStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2,
          hval.1.1.2, hval.1.2, hval.2, Bool.and_true]⟩
  | .decR t₁ t₂ A B p S, prev => by
      obtain ⟨hl₁, ⟨hne₁, hlast₁⟩, hv₁, hsz₁⟩ := t₁.toSteps_spec prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map LDTStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hl₂, hex₂, hv₂, hsz₂⟩ := t₂.toSteps_spec prev₁
      rw [hlen₁] at hl₂ hex₂ hv₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨by simp only [TreeLDT.toSteps, TreeLDT.nodes, List.length_append, List.length_cons,
            List.length_nil]; rw [hl₂, hl₁],
        ⟨by simp [TreeLDT.toSteps], by simp [TreeLDT.toSteps, LDTStep.sequent, TreeLDT.sequent]⟩,
        fun hval => ?_, by
          simp only [TreeLDT.toSteps, TreeLDT.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeLDT.isValid, Bool.and_eq_true] at hval
      rw [TreeLDT.toSteps, ldtStepsValid_append, ldtStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets LDTStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1.1, hv₂ hval.1.1.1.1.1.2⟩,
        by simp only [ldtStepsValid, LDTStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2,
          hval.1.1.2, hval.1.2, hval.2, Bool.and_true]⟩

/-- Convert any valid `TreeLDT` into a DAG `LDTProof` of the exact same size. -/
def TreeLDT.toDAG {n : Nat} (t : TreeLDT n) (hv : t.isValid = true) : LDTProof t.sequent :=
  let h := t.toSteps_spec []
  { steps := t.toSteps 0, valid := h.2.2.1 hv, nonempty := h.2.1.1, last_eq := h.2.1.2 }

/-- Exact size preservation of `TreeLDT.toDAG`. -/
theorem TreeLDT.toDAG_size {n : Nat} (t : TreeLDT n) (hv : t.isValid = true) :
    (t.toDAG hv).size = t.size := (t.toSteps_spec []).2.2.2

/-- Post-order linearization of a `TreeBDKLK` into DAG `BDKSepLKStep`s starting at offset `off`. -/
def TreeBDKLK.toSteps {n : Nat} (off : Nat) : TreeBDKLK n → List (BDKSepLKStep n)
  | .axId p S => [.axId p S]
  | .axEM p S => [.axEM p S]
  | .axContra p S => [.axContra p S]
  | .axFalse S => [.axFalse S]
  | .axTrue S => [.axTrue S]
  | .struct t S => let l := t.toSteps off; l ++ [.struct (off + l.length - 1) S]
  | .cut t₁ t₂ A S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.cut (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A S]
  | .andL t A B S => let l := t.toSteps off; l ++ [.andL (off + l.length - 1) A B S]
  | .andR t₁ t₂ A B S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.andR (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B S]
  | .orL t₁ t₂ A B S =>
      let l₁ := t₁.toSteps off; let l₂ := t₂.toSteps (off + l₁.length)
      l₁ ++ l₂ ++ [.orL (off + l₁.length - 1) (off + l₁.length + l₂.length - 1) A B S]
  | .orR t A B S => let l := t.toSteps off; l ++ [.orR (off + l.length - 1) A B S]

/-- Full specification of `TreeBDKLK.toSteps`: non-emptiness, last sequent, validity, formula
predicate preservation, and symbol size. -/
theorem TreeBDKLK.toSteps_spec {n : Nat} (P : BDKLKForm n → Bool) :
    ∀ (t : TreeBDKLK n) (prev : List (BDKSeq (BDKLKForm n))),
      (∃ hne : t.toSteps prev.length ≠ [],
        ((t.toSteps prev.length).getLast hne).sequent = t.sequent) ∧
      (t.isValid = true → bdkLKStepsValid prev (t.toSteps prev.length) = true) ∧
      (t.allForm P = true → (t.toSteps prev.length).all (fun s => s.sequent.allForm P) = true) ∧
      ((t.toSteps prev.length).map (fun s => s.sequent.size BDKLKForm.size)).sum = t.size
  | .axId _ _, _ => ⟨⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeBDKLK.toSteps, bdkLKStepsValid, BDKSepLKStep.isValid,
        TreeBDKLK.isValid] using hv,
      fun ha => by simpa [TreeBDKLK.toSteps, TreeBDKLK.allForm, BDKSepLKStep.sequent] using ha,
      by simp [TreeBDKLK.toSteps, TreeBDKLK.size, BDKSepLKStep.sequent]⟩
  | .axEM _ _, _ => ⟨⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeBDKLK.toSteps, bdkLKStepsValid, BDKSepLKStep.isValid,
        TreeBDKLK.isValid] using hv,
      fun ha => by simpa [TreeBDKLK.toSteps, TreeBDKLK.allForm, BDKSepLKStep.sequent] using ha,
      by simp [TreeBDKLK.toSteps, TreeBDKLK.size, BDKSepLKStep.sequent]⟩
  | .axContra _ _, _ => ⟨⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeBDKLK.toSteps, bdkLKStepsValid, BDKSepLKStep.isValid,
        TreeBDKLK.isValid] using hv,
      fun ha => by simpa [TreeBDKLK.toSteps, TreeBDKLK.allForm, BDKSepLKStep.sequent] using ha,
      by simp [TreeBDKLK.toSteps, TreeBDKLK.size, BDKSepLKStep.sequent]⟩
  | .axFalse _, _ => ⟨⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeBDKLK.toSteps, bdkLKStepsValid, BDKSepLKStep.isValid,
        TreeBDKLK.isValid] using hv,
      fun ha => by simpa [TreeBDKLK.toSteps, TreeBDKLK.allForm, BDKSepLKStep.sequent] using ha,
      by simp [TreeBDKLK.toSteps, TreeBDKLK.size, BDKSepLKStep.sequent]⟩
  | .axTrue _, _ => ⟨⟨List.cons_ne_nil _ _, rfl⟩,
      fun hv => by simpa [TreeBDKLK.toSteps, bdkLKStepsValid, BDKSepLKStep.isValid,
        TreeBDKLK.isValid] using hv,
      fun ha => by simpa [TreeBDKLK.toSteps, TreeBDKLK.allForm, BDKSepLKStep.sequent] using ha,
      by simp [TreeBDKLK.toSteps, TreeBDKLK.size, BDKSepLKStep.sequent]⟩
  | .struct t S, prev => by
      obtain ⟨⟨hne, hlast⟩, hv, ha, hsz⟩ := t.toSteps_spec P prev
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha h.1, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsz]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, Bool.and_eq_true]
      have hg := unary_step_get BDKSepLKStep.sequent prev (t.toSteps prev.length) hne hlast
      exact ⟨hv hval.1.1,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg, hval.1.2, hval.2, Bool.and_true]⟩
  | .cut t₁ t₂ A S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map BDKSepLKStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hex₂, hv₂, ha₂, hsz₂⟩ := t₂.toSteps_spec P prev₁
      rw [hlen₁] at hex₂ hv₂ ha₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha₁ h.1.1, ha₂ h.1.2, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, bdkLKStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets BDKSepLKStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1, hv₂ hval.1.1.1.1.2⟩,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg₁, hg₂, hval.1.1.1.2, hval.1.1.2,
          hval.1.2, hval.2, Bool.and_true]⟩
  | .andL t A B S, prev => by
      obtain ⟨⟨hne, hlast⟩, hv, ha, hsz⟩ := t.toSteps_spec P prev
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha h.1, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsz]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, Bool.and_eq_true]
      have hg := unary_step_get BDKSepLKStep.sequent prev (t.toSteps prev.length) hne hlast
      exact ⟨hv hval.1.1.1,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg, hval.1.1.2, hval.1.2, hval.2,
          Bool.and_true]⟩
  | .andR t₁ t₂ A B S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map BDKSepLKStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hex₂, hv₂, ha₂, hsz₂⟩ := t₂.toSteps_spec P prev₁
      rw [hlen₁] at hex₂ hv₂ ha₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha₁ h.1.1, ha₂ h.1.2, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, bdkLKStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets BDKSepLKStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1.1, hv₂ hval.1.1.1.1.1.2⟩,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2,
          hval.1.1.2, hval.1.2, hval.2, Bool.and_true]⟩
  | .orL t₁ t₂ A B S, prev => by
      obtain ⟨⟨hne₁, hlast₁⟩, hv₁, ha₁, hsz₁⟩ := t₁.toSteps_spec P prev
      let prev₁ := prev ++ (t₁.toSteps prev.length).map BDKSepLKStep.sequent
      have hlen₁ : prev₁.length = prev.length + (t₁.toSteps prev.length).length := by simp [prev₁]
      obtain ⟨hex₂, hv₂, ha₂, hsz₂⟩ := t₂.toSteps_spec P prev₁
      rw [hlen₁] at hex₂ hv₂ ha₂ hsz₂; obtain ⟨hne₂, hlast₂⟩ := hex₂
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha₁ h.1.1, ha₂ h.1.2, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [hsz₂, hsz₁]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, bdkLKStepsValid_append, Bool.and_eq_true,
        Bool.and_eq_true]
      obtain ⟨hg₁, hg₂⟩ := binary_step_gets BDKSepLKStep.sequent prev _ _ hne₁ hne₂ hlast₁ hlast₂
      exact ⟨⟨hv₁ hval.1.1.1.1.1.1, hv₂ hval.1.1.1.1.1.2⟩,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg₁, hg₂, hval.1.1.1.1.2, hval.1.1.1.2,
          hval.1.1.2, hval.1.2, hval.2, Bool.and_true]⟩
  | .orR t A B S, prev => by
      obtain ⟨⟨hne, hlast⟩, hv, ha, hsz⟩ := t.toSteps_spec P prev
      refine ⟨⟨by simp [TreeBDKLK.toSteps], by simp [TreeBDKLK.toSteps, BDKSepLKStep.sequent,
          TreeBDKLK.sequent]⟩, fun hval => ?_,
        fun h => by simp only [TreeBDKLK.allForm, Bool.and_eq_true] at h
                    simp only [TreeBDKLK.toSteps, List.all_append, List.all_cons, List.all_nil,
                      ha h.1, Bool.and_true, Bool.true_and]; exact h.2,
        by simp only [TreeBDKLK.toSteps, TreeBDKLK.size, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsz]; rfl⟩
      simp only [TreeBDKLK.isValid, Bool.and_eq_true] at hval
      rw [TreeBDKLK.toSteps, bdkLKStepsValid_append, Bool.and_eq_true]
      have hg := unary_step_get BDKSepLKStep.sequent prev (t.toSteps prev.length) hne hlast
      exact ⟨hv hval.1.1.1,
        by simp only [bdkLKStepsValid, BDKSepLKStep.isValid, hg, hval.1.1.2, hval.1.2, hval.2,
          Bool.and_true]⟩

/-- Convert any valid `TreeBDKLK` into a DAG `BDKSepLKProof` of the exact same size. -/
def TreeBDKLK.toDAG {n : Nat} (t : TreeBDKLK n) (hv : t.isValid = true) :
    BDKSepLKProof t.sequent :=
  let h := t.toSteps_spec (fun _ => true) []
  { steps := t.toSteps 0, valid := h.2.1 hv, nonempty := h.1.1, last_eq := h.1.2 }

/-- Append-only valid DAG `LDT` proof buffer for modular simulation compilers. -/
structure LDTBuf (n : Nat) where
  steps : List (LDTStep n)
  valid : ldtStepsValid [] steps = true

/-- Derived sequent at line `i` in an `LDTBuf`. -/
def LDTBuf.seqAt {n : Nat} (b : LDTBuf n) (i : Nat) : Option (BDKSeq (DTForm n)) :=
  getElem? (b.steps.map LDTStep.sequent) i

/-- Total symbol size of an `LDTBuf`. -/
def LDTBuf.size {n : Nat} (b : LDTBuf n) : Nat :=
  (b.steps.map (fun s => s.sequent.size DTForm.size)).sum

/-- Append one valid `LDTStep` to an `LDTBuf`. -/
def LDTBuf.push {n : Nat} (b : LDTBuf n) (s : LDTStep n)
    (hs : s.isValid (b.steps.map LDTStep.sequent) = true) : LDTBuf n :=
  { steps := b.steps ++ [s]
    valid := by rw [ldtStepsValid_append]; simp [b.valid, ldtStepsValid, hs] }

/-- Previously derived lines persist across `LDTBuf.push`. -/
theorem LDTBuf.push_old {n : Nat} (b : LDTBuf n) (s : LDTStep n) (hs) {i : Nat} {S}
    (hi : b.seqAt i = some S) : (b.push s hs).seqAt i = some S := by
  dsimp only [LDTBuf.seqAt, LDTBuf.push]; rw [List.map_append]
  exact getElem?_append_left_some hi

/-- The newly pushed line sits at index `b.steps.length`. -/
theorem LDTBuf.push_new {n : Nat} (b : LDTBuf n) (s : LDTStep n) (hs) :
    (b.push s hs).seqAt b.steps.length = some s.sequent := by
  dsimp only [LDTBuf.seqAt, LDTBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map LDTStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `LDTBuf.push`. -/
theorem LDTBuf.push_size {n : Nat} (b : LDTBuf n) (s : LDTStep n) (hs) :
    (b.push s hs).size = b.size + s.sequent.size DTForm.size := by
  simp [LDTBuf.size, LDTBuf.push]

/-- Append a valid `TreeLDT` derivation to an `LDTBuf`. -/
def LDTBuf.pushTree {n : Nat} (b : LDTBuf n) (t : TreeLDT n) (ht : t.isValid = true) : LDTBuf n :=
  let h := t.toSteps_spec (b.steps.map LDTStep.sequent)
  { steps := b.steps ++ t.toSteps b.steps.length
    valid := by
      rw [ldtStepsValid_append, Bool.and_eq_true]
      refine ⟨b.valid, ?_⟩
      simpa [List.length_map] using h.2.2.1 ht }

/-- Previously derived lines persist across `LDTBuf.pushTree`. -/
theorem LDTBuf.pushTree_old {n : Nat} (b : LDTBuf n) (t : TreeLDT n) (ht) {i : Nat} {S}
    (hi : b.seqAt i = some S) : (b.pushTree t ht).seqAt i = some S := by
  dsimp only [LDTBuf.seqAt, LDTBuf.pushTree]; rw [List.map_append]
  exact getElem?_append_left_some hi

/-- The root of `t` sits at index `(b.pushTree t ht).steps.length - 1`. -/
theorem LDTBuf.pushTree_new {n : Nat} (b : LDTBuf n) (t : TreeLDT n) (ht) :
    (b.pushTree t ht).seqAt ((b.pushTree t ht).steps.length - 1) = some t.sequent := by
  obtain ⟨_, ⟨hne, hlast⟩, _, _⟩ := t.toSteps_spec (b.steps.map LDTStep.sequent)
  have hget := unary_step_get LDTStep.sequent (b.steps.map LDTStep.sequent)
    (t.toSteps (b.steps.map LDTStep.sequent).length) hne hlast
  simpa [LDTBuf.seqAt, LDTBuf.pushTree, List.length_append, List.map_append] using hget

/-- Symbol size update for `LDTBuf.pushTree`. -/
theorem LDTBuf.pushTree_size {n : Nat} (b : LDTBuf n) (t : TreeLDT n) (ht) :
    (b.pushTree t ht).size = b.size + t.size := by
  obtain ⟨_, _, _, hsz⟩ := t.toSteps_spec (b.steps.map LDTStep.sequent)
  simp only [LDTBuf.size, LDTBuf.pushTree, List.map_append, List.sum_append]
  rw [List.length_map] at hsz; rw [hsz]

/-- Append-only valid DAG `BDKSepLK` proof buffer preserving a formula class `P`. -/
structure LKBuf (n : Nat) (P : BDKLKForm n → Bool) where
  steps : List (BDKSepLKStep n)
  valid : bdkLKStepsValid [] steps = true
  allP : steps.all (fun s => s.sequent.allForm P) = true

/-- Derived sequent at line `i` in an `LKBuf`. -/
def LKBuf.seqAt {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (i : Nat) :
    Option (BDKSeq (BDKLKForm n)) :=
  getElem? (b.steps.map BDKSepLKStep.sequent) i

/-- Total symbol size of an `LKBuf`. -/
def LKBuf.size {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) : Nat :=
  (b.steps.map (fun s => s.sequent.size BDKLKForm.size)).sum

/-- Append one valid `BDKSepLKStep` preserving `P` to an `LKBuf`. -/
def LKBuf.push {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (s : BDKSepLKStep n)
    (hs : s.isValid (b.steps.map BDKSepLKStep.sequent) = true)
    (hp : s.sequent.allForm P = true) : LKBuf n P :=
  { steps := b.steps ++ [s]
    valid := by rw [bdkLKStepsValid_append]; simp [b.valid, bdkLKStepsValid, hs]
    allP := by simp [b.allP, hp] }

/-- Previously derived lines persist across `LKBuf.push`. -/
theorem LKBuf.push_old {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (s) (hs) (hp)
    {i : Nat} {S} (hi : b.seqAt i = some S) : (b.push s hs hp).seqAt i = some S := by
  dsimp only [LKBuf.seqAt, LKBuf.push]; rw [List.map_append]; exact getElem?_append_left_some hi

/-- The newly pushed line sits at index `b.steps.length`. -/
theorem LKBuf.push_new {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (s) (hs) (hp) :
    (b.push s hs hp).seqAt b.steps.length = some s.sequent := by
  dsimp only [LKBuf.seqAt, LKBuf.push]; rw [List.map_append]
  have hlen : (b.steps.map BDKSepLKStep.sequent).length = b.steps.length := List.length_map _
  rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Symbol size update for `LKBuf.push`. -/
theorem LKBuf.push_size {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (s) (hs) (hp) :
    (b.push s hs hp).size = b.size + s.sequent.size BDKLKForm.size := by
  simp [LKBuf.size, LKBuf.push]

/-- Append a valid `TreeBDKLK` derivation preserving `P` to an `LKBuf`. -/
def LKBuf.pushTree {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (t : TreeBDKLK n)
    (ht : t.isValid = true) (hp : t.allForm P = true) : LKBuf n P :=
  let h := t.toSteps_spec P (b.steps.map BDKSepLKStep.sequent)
  { steps := b.steps ++ t.toSteps b.steps.length
    valid := by
      rw [bdkLKStepsValid_append, Bool.and_eq_true]
      exact ⟨b.valid, by simpa [List.length_map] using h.2.1 ht⟩
    allP := by
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨b.allP, by simpa [List.length_map] using h.2.2.1 hp⟩ }

/-- Previously derived lines persist across `LKBuf.pushTree`. -/
theorem LKBuf.pushTree_old {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (t) (ht) (hp)
    {i : Nat} {S} (hi : b.seqAt i = some S) : (b.pushTree t ht hp).seqAt i = some S := by
  dsimp only [LKBuf.seqAt, LKBuf.pushTree]; rw [List.map_append]
  exact getElem?_append_left_some hi

/-- The root of `t` sits at index `(b.pushTree t ht hp).steps.length - 1`. -/
theorem LKBuf.pushTree_new {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (t) (ht) (hp) :
    (b.pushTree t ht hp).seqAt ((b.pushTree t ht hp).steps.length - 1) = some t.sequent := by
  obtain ⟨⟨hne, hlast⟩, _, _, _⟩ := t.toSteps_spec P (b.steps.map BDKSepLKStep.sequent)
  have hget := unary_step_get BDKSepLKStep.sequent (b.steps.map BDKSepLKStep.sequent)
    (t.toSteps (b.steps.map BDKSepLKStep.sequent).length) hne hlast
  simpa [LKBuf.seqAt, LKBuf.pushTree, List.length_append, List.map_append] using hget

/-- Symbol size update for `LKBuf.pushTree`. -/
theorem LKBuf.pushTree_size {n : Nat} {P : BDKLKForm n → Bool} (b : LKBuf n P) (t) (ht) (hp) :
    (b.pushTree t ht hp).size = b.size + t.size := by
  obtain ⟨_, _, _, hsz⟩ := t.toSteps_spec P (b.steps.map BDKSepLKStep.sequent)
  simp only [LKBuf.size, LKBuf.pushTree, List.map_append, List.sum_append]
  rw [List.length_map] at hsz; rw [hsz]


end PNP.BDK20DecisionTreeSequentCore
