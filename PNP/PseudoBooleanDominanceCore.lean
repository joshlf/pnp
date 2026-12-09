/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.ExtendedResAndPRCore
import PNP.PudlakRealMonotoneCore
import PNP.T12PLSCore

/-!
# Pseudo-Boolean Dominance Proof Systems Core (`Dom`, `LinDom`, `WeakLinDom`, `Q`)

This module formalizes the syntax, substitution calculus, derivational Cutting Planes (`CP`),
configuration validity, and unconditional soundness of the dominance-based pseudo-Boolean proof
systems studied by Bogaerts, Gocht, McCreesh, and Nordström (*AAAI '22*,
`doi:10.1609/aaai.v36i4.20283`; *JAIR '23*, `doi:10.1613/jair.1.14296`) and Kołodziejczyk and
Thapen (*SAT '24*, `doi:10.4230/LIPIcs.SAT.2024.20`).

## Main Components

1. **Substitutions & Exact CNF-to-PB Translation (`KT '24 §1, §2.2`):**
   - `SubstTarget n` (`Lit ∪ {0, 1}`) and `PBSubst n` (negation-respecting substitutions fixing
     constants), composition `PBSubst.comp`, assignment pull-back `PBSubst.applyAssign`, clause/CNF
     substitution (`applyClause`, `applyCNF`), and pseudo-Boolean constraint substitution
     (`applyCPLineq`, `applyPB`) with exact evaluation commutation laws.
   - `CPLineq.neg` (`A x ≤ b - 1`, written `-A x ≥ 1 - b`) and `cnfToPB` (`Γ^*`) with exact
     two-way semantic equivalence `clauseToCPLineq_eval_iff` and `cnfToPB_eval_iff`.
2. **Derivational Cutting Planes (`PBCPStep`, `CPDeriv`):**
   - Generalizes `CPStep` to derive a target PB formula `G` from any premise PB formula `F`
     (`F ⊢_CP G`), with unconditional soundness `CPDeriv.sound`, weakening, subset lifting,
     transitivity, and embedding from `CPProof`.
3. **Preorder Encodings & Linear Orders (`KT '24 §3.1–3.2`, `BGMN '23 §3.7`):**
   - `PBPreorder` with CP-provable reflexivity and transitivity (`CPPreorderProof`), and
     multilinear `LinearOrderSpec` (`f(x) = ∑ b_i x_i`), including MSB-first and reverse
     lexicographic orders (`lexOrderSpec`, `revLexOrderSpec`) with automatic CP preorder proofs.
4. **Dominance Configurations, Rules, & Unconditional Soundness (`BGMN '23 Def 13, Prop 14, Ex 15`;
   `KT '24 §3.1–3.2, §7 Def 19, §8.1`):**
   - `DomConfig` (`(C, D, O_⪯, z)`), `DomConfig.Valid` (`Def 19`), all six transition rules
     (`implicational`, `redundance`, `deletion`, `transfer`, `dominance`, `orderChange`), and
     refutation systems `DomRefutation`, `LinDomRefutation`, and `WeakLinDomRefutation` (`D = ∅`
     on dominance steps), packaged as `CNFProofSystem`s (`domSystem`, `linDomSystem`,
     `weakLinDomSystem`) with unconditional soundness.
   - Constructive `BGMN '23 Example 15` (`uncheckedDeletion_unsound_example`) showing that
     unchecked deletion from core constraints `C` when `D ≠ ∅` derives `0 ≥ 1` from `{p ≥ 1}`.
5. **Static Symmetry-Breaking Proof Systems (`Q`, `Q_k`, `Q_1`, `Q_2`; `KT '24 §1, §8.2`):**
   - `IsSymmetry`, `QRefutation`, and sound `CNFProofSystem` instances `qSystem`, `q1System`,
     `q2System` (`Prop 2` / `Prop 22`).

## Relation to Other Formalizations

The `PseudoBoolean` modules (`VeriPB`, `Redundance`, `Symmetry`, `PigeonholeSeparation`) in
`cslib-frontier` (commit `c9ebd6c91d`) formalize single-proof kernel checker soundness and static
lex-leader soundness only; they do not formalize `ER-PLS`, `LinDom ≡_p ER-PLS ≡_p G₁`,
`WeakLinDom ≤_p ER`, `Q₁ ≤_p ER`/`DRAT`, or the `Q` versus `G₁` conditional separation developed
in this module suite.

## References

- L. A. Kołodziejczyk & N. Thapen (2024), *The Strength of the Dominance Rule*, *SAT '24*,
  LIPIcs Vol. 305, pp. 20:1–20:22 (`doi:10.4230/LIPIcs.SAT.2024.20`).
- B. Bogaerts, S. Gocht, C. McCreesh, & J. Nordström (2022/2023), *Certified Dominance and
  Symmetry Breaking for Combinatorial Optimisation*, *AAAI '22* (`doi:10.1609/aaai.v36i4.20283`)
  and *J. Artif. Intell. Res.* 77:1539–1589 (`doi:10.1613/jair.1.14296`).
-/

set_option autoImplicit false

namespace PNP.PseudoBooleanDominanceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)
open PNP.ExtendedResAndPR

private theorem intSum_zero_of_forall {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [intSum_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl

private theorem intSum_single_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → Int} (hzero : ∀ x ∈ xs, x ≠ a → f x = 0) :
    intSum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      rw [intSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hr : intSum rest f = 0 :=
          intSum_zero_of_forall fun y hy => hzero y (List.mem_cons_of_mem _ hy)
            (fun h => hnd.1 (h ▸ hy))
        rw [hr, Int.add_zero]
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem)
        rw [hzero x List.mem_cons_self hne, Int.zero_add]
        exact ih hnd.2 hmem (fun y hy hne' => hzero y (List.mem_cons_of_mem _ hy) hne')

/-! ## Section 1: Substitutions, Pseudo-Boolean Formulas, and Exact CNF Translation -/

/-- Image of a propositional variable under a substitution `ω : Lit ∪ {0, 1} → Lit ∪ {0, 1}`:
either a literal `ofLit l` or a Boolean constant `ofBool b`. -/
inductive SubstTarget (n : Nat) where
  | ofLit (l : Lit n)
  | ofBool (b : Bool)
  deriving DecidableEq, Repr

/-- Negate a `SubstTarget`, flipping literal polarity or Boolean constant value. -/
def SubstTarget.neg {n : Nat} : SubstTarget n → SubstTarget n
  | .ofLit l => .ofLit l.neg
  | .ofBool b => .ofBool (!b)

/-- Evaluate a `SubstTarget` under Boolean assignment `a`. -/
def SubstTarget.eval {n : Nat} (a : Assignment n) : SubstTarget n → Bool
  | .ofLit l => l.eval a
  | .ofBool b => b

/-- Double negation of a `SubstTarget` is the identity. -/
@[simp] theorem SubstTarget.neg_neg {n : Nat} (t : SubstTarget n) : t.neg.neg = t := by
  cases t with
  | ofLit l => simp [SubstTarget.neg]
  | ofBool b => cases b <;> rfl

/-- Evaluating `t.neg` negates `t.eval a`. -/
@[simp] theorem SubstTarget.eval_neg {n : Nat} (a : Assignment n) (t : SubstTarget n) :
    t.neg.eval a = !(t.eval a) := by
  cases t with
  | ofLit l => simp [SubstTarget.neg, SubstTarget.eval]
  | ofBool b => rfl

/-- A negation-respecting substitution `ω : Fin n → Lit n ∪ {0, 1}`. -/
abbrev PBSubst (n : Nat) := Fin n → SubstTarget n

/-- Identity substitution mapping each variable `v` to the positive literal `+v`. -/
def PBSubst.id (n : Nat) : PBSubst n :=
  fun v => .ofLit ⟨v, true⟩

/-- Apply substitution `ω` to a literal `l`, respecting negation. -/
def PBSubst.applyLit {n : Nat} (ω : PBSubst n) (l : Lit n) : SubstTarget n :=
  if l.sign then ω l.var else (ω l.var).neg

/-- Apply substitution `ω` to a `SubstTarget`, fixing Boolean constants. -/
def PBSubst.applyTarget {n : Nat} (ω : PBSubst n) : SubstTarget n → SubstTarget n
  | .ofLit l => ω.applyLit l
  | .ofBool b => .ofBool b

/-- Composition `(τ ◦ ω)(v) = τ(ω(v))` following Kołodziejczyk–Thapen (§1). -/
def PBSubst.comp {n : Nat} (τ ω : PBSubst n) : PBSubst n :=
  fun v => τ.applyTarget (ω v)

/-- Pull back Boolean assignment `a` along substitution `ω`: `(a ◦ ω)(v) = (ω v).eval a`. -/
def PBSubst.applyAssign {n : Nat} (ω : PBSubst n) (a : Assignment n) : Assignment n :=
  fun v => (ω v).eval a

/-- `applyLit` commutes with literal negation. -/
theorem PBSubst.applyLit_neg {n : Nat} (ω : PBSubst n) (l : Lit n) :
    ω.applyLit l.neg = (ω.applyLit l).neg := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [PBSubst.applyLit, Lit.neg]

/-- `applyTarget` commutes with target negation. -/
theorem PBSubst.applyTarget_neg {n : Nat} (ω : PBSubst n) (t : SubstTarget n) :
    ω.applyTarget t.neg = (ω.applyTarget t).neg := by
  cases t with
  | ofLit l => exact ω.applyLit_neg l
  | ofBool b => rfl

/-- Evaluating `ω.applyLit l` under `a` equals evaluating `l` under `ω.applyAssign a`. -/
theorem PBSubst.eval_applyLit {n : Nat} (ω : PBSubst n) (l : Lit n) (a : Assignment n) :
    (ω.applyLit l).eval a = l.eval (ω.applyAssign a) := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [PBSubst.applyLit, PBSubst.applyAssign, Lit.eval]

/-- Evaluating `ω.applyTarget t` under `a` equals evaluating `t` under `ω.applyAssign a`. -/
theorem PBSubst.eval_applyTarget {n : Nat} (ω : PBSubst n) (t : SubstTarget n) (a : Assignment n) :
    (ω.applyTarget t).eval a = t.eval (ω.applyAssign a) := by
  cases t with
  | ofLit l => exact ω.eval_applyLit l a
  | ofBool b => rfl

/-- Pull-back along identity substitution is the identity assignment. -/
@[simp] theorem PBSubst.applyAssign_id {n : Nat} (a : Assignment n) :
    (PBSubst.id n).applyAssign a = a := by
  funext v; simp [PBSubst.id, PBSubst.applyAssign, SubstTarget.eval, Lit.eval]

/-- Composition law for assignment pull-back: `a ◦ (τ ◦ ω) = (a ◦ τ) ◦ ω`. -/
theorem PBSubst.comp_applyAssign {n : Nat} (τ ω : PBSubst n) (a : Assignment n) :
    (τ.comp ω).applyAssign a = ω.applyAssign (τ.applyAssign a) := by
  funext v
  exact τ.eval_applyTarget (ω v) a

/-- Left identity of `PBSubst.comp`. -/
@[simp] theorem PBSubst.id_comp {n : Nat} (ω : PBSubst n) :
    (PBSubst.id n).comp ω = ω := by
  funext v
  dsimp only [PBSubst.comp]
  cases h : ω v with
  | ofLit l =>
      rcases l with ⟨u, (_ | _)⟩ <;>
        simp [PBSubst.applyTarget, PBSubst.applyLit, PBSubst.id, SubstTarget.neg, Lit.neg]
  | ofBool b => rfl

/-- Right identity of `PBSubst.comp`. -/
@[simp] theorem PBSubst.comp_id {n : Nat} (ω : PBSubst n) :
    ω.comp (PBSubst.id n) = ω := by
  funext v; simp [PBSubst.comp, PBSubst.applyTarget, PBSubst.applyLit, PBSubst.id]

/-- Associativity of `PBSubst.comp`. -/
theorem PBSubst.comp_assoc {n : Nat} (σ τ ω : PBSubst n) :
    (σ.comp τ).comp ω = σ.comp (τ.comp ω) := by
  funext v
  dsimp only [PBSubst.comp]
  cases h : ω v with
  | ofBool b => rfl
  | ofLit l =>
      rcases l with ⟨u, (_ | _)⟩
      · simp only [PBSubst.applyTarget, PBSubst.applyLit, Bool.false_eq_true, ↓reduceIte]
        exact (σ.applyTarget_neg (τ u)).symm
      · simp only [PBSubst.applyTarget, PBSubst.applyLit, ↓reduceIte]
        rfl

/-- Apply substitution `ω` to a clause `c`: returns `none` if tautologous (`1` introduced),
or `some c'` with constants `0` dropped and literals mapped. -/
def PBSubst.applyClauseOpt {n : Nat} (ω : PBSubst n) : Clause n → Option (Clause n)
  | [] => some []
  | l :: ls =>
      match ω.applyLit l, ω.applyClauseOpt ls with
      | .ofBool true, _ => none
      | _, none => none
      | .ofBool false, some rest => some rest
      | .ofLit l', some rest => some (l' :: rest)

/-- Apply substitution `ω` to a CNF `Γ`, dropping clauses reduced to tautologies. -/
def PBSubst.applyCNF {n : Nat} (ω : PBSubst n) : CNF n → CNF n
  | [] => []
  | c :: cs =>
      match ω.applyClauseOpt c with
      | none => ω.applyCNF cs
      | some c' => c' :: ω.applyCNF cs

/-- Semantic commutation of `PBSubst.applyClauseOpt`. -/
theorem PBSubst.eval_applyClauseOpt {n : Nat} (ω : PBSubst n) (c : Clause n) (a : Assignment n) :
    (match ω.applyClauseOpt c with | none => true | some c' => c'.eval a) =
      c.eval (ω.applyAssign a) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [Clause.eval_cons, ← ω.eval_applyLit l a]
      dsimp only [PBSubst.applyClauseOpt]
      cases hl : ω.applyLit l with
      | ofBool b =>
          cases b
          · cases hls : ω.applyClauseOpt ls with
            | none =>
                rw [hls] at ih
                simpa [SubstTarget.eval] using ih
            | some rest =>
                rw [hls] at ih
                simpa [SubstTarget.eval] using ih
          · simp [SubstTarget.eval]
      | ofLit l' =>
          cases hls : ω.applyClauseOpt ls with
          | none =>
              rw [hls] at ih
              simp only [SubstTarget.eval]
              rw [← ih]; simp
          | some rest =>
              rw [hls] at ih
              simp only [Clause.eval_cons, SubstTarget.eval, ih]

/-- Semantic commutation of `PBSubst.applyCNF`: `(Γ↾ω).eval a = Γ.eval (a ◦ ω)`. -/
theorem PBSubst.eval_applyCNF {n : Nat} (ω : PBSubst n) (Γ : CNF n) (a : Assignment n) :
    (ω.applyCNF Γ).eval a = Γ.eval (ω.applyAssign a) := by
  induction Γ with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [PBSubst.applyCNF]
      have hc := ω.eval_applyClauseOpt c a
      cases hopt : ω.applyClauseOpt c with
      | none =>
          rw [hopt] at hc
          simp only [CNF.eval, List.all_cons] at ih ⊢
          rw [← hc, Bool.true_and]
          exact ih
      | some c' =>
          rw [hopt] at hc
          dsimp only at hc
          simp only [CNF.eval, List.all_cons] at ih ⊢
          rw [hc, ih]

/-- A pseudo-Boolean formula is a finite conjunction (list) of integer linear inequalities
`CPLineq n`. -/
abbrev PBFormula (n : Nat) := List (CPLineq n)

/-- Evaluate a `PBFormula` under Boolean assignment `a`. -/
def pbEval {n : Nat} (F : PBFormula n) (a : Assignment n) : Bool :=
  F.all (fun C => C.eval a)

/-- `pbEval F a = true` iff every constraint `C ∈ F` evaluates to `true` under `a`. -/
theorem pbEval_eq_true_iff {n : Nat} (F : PBFormula n) (a : Assignment n) :
    pbEval F a = true ↔ ∀ C ∈ F, C.eval a = true := by
  simp [pbEval]

/-- `pbEval` distributes over list append. -/
@[simp] theorem pbEval_append {n : Nat} (F G : PBFormula n) (a : Assignment n) :
    pbEval (F ++ G) a = (pbEval F a && pbEval G a) := by
  simp [pbEval, List.all_append]

/-- `pbEval` on `cons`. -/
@[simp] theorem pbEval_cons {n : Nat} (C : CPLineq n) (F : PBFormula n) (a : Assignment n) :
    pbEval (C :: F) a = (C.eval a && pbEval F a) := by
  simp [pbEval]

/-- `pbEval` on empty formula `⊤`. -/
@[simp] theorem pbEval_nil {n : Nat} (a : Assignment n) :
    pbEval ([] : PBFormula n) a = true := rfl

/-- Satisfiability of a `PBFormula`. -/
def PBSatisfiable {n : Nat} (F : PBFormula n) : Prop :=
  ∃ a : Assignment n, pbEval F a = true

/-- Unsatisfiability of a `PBFormula`. -/
def PBUnsatisfiable {n : Nat} (F : PBFormula n) : Prop :=
  ∀ a : Assignment n, pbEval F a = false

/-- Canonical contradiction constraint `0 ≥ 1` (`⊥`). -/
def cpContra (n : Nat) : CPLineq n :=
  ⟨fun _ => 0, 1⟩

/-- `cpContra n` is a syntactic contradiction. -/
theorem cpContra_isContradiction (n : Nat) : (cpContra n).isContradiction = true := by
  simp [cpContra, CPLineq.isContradiction]

/-- `cpContra n` evaluates to `false` on every assignment. -/
@[simp] theorem cpContra_eval {n : Nat} (a : Assignment n) :
    (cpContra n).eval a = false :=
  CPLineq.isContradiction_unsat (cpContra_isContradiction n) a

/-- Syntactic negation `¬C` of a PB constraint `A x ≥ b`, defined as `-A x ≥ 1 - b`
(equivalent to `A x ≤ b - 1`). -/
def cpNeg {n : Nat} (C : CPLineq n) : CPLineq n :=
  ⟨fun v => -C.coeffs v, 1 - C.rhs⟩

/-- `(cpNeg C).lhs a = -(C.lhs a)`. -/
theorem cpNeg_lhs {n : Nat} (C : CPLineq n) (a : Assignment n) :
    (cpNeg C).lhs a = -(C.lhs a) := by
  dsimp only [CPLineq.lhs, cpNeg]
  rw [← intSum_neg]
  refine intSum_congr fun i _ => ?_
  cases a i <;> simp

/-- Exact Boolean negation semantics: `(cpNeg C).eval a = !(C.eval a)`. -/
@[simp] theorem cpNeg_eval {n : Nat} (C : CPLineq n) (a : Assignment n) :
    (cpNeg C).eval a = !(C.eval a) := by
  dsimp only [CPLineq.eval]
  rw [cpNeg_lhs]
  dsimp only [cpNeg]
  by_cases h : C.rhs ≤ C.lhs a
  · have h1 : ¬(1 - C.rhs ≤ -(C.lhs a)) := by omega
    simp [h, h1]
  · have h1 : 1 - C.rhs ≤ -(C.lhs a) := by omega
    simp [h, h1]

/-- Apply substitution `ω` to a PB constraint `C = (∑ c_i x_i ≥ b)` by replacing each
`x_i` with `x_j` (for `ofLit +j`), `1 - x_j` (for `ofLit ¬j`), `1` (for `ofBool true`), or `0`
(for `ofBool false`), collecting like terms on `Fin n` and adjusting `rhs`. -/
def PBSubst.applyCPLineq {n : Nat} (ω : PBSubst n) (C : CPLineq n) : CPLineq n :=
  { coeffs := fun u =>
      intSum (List.finRange n) fun i =>
        match ω i with
        | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
        | .ofBool _ => 0
    rhs := C.rhs - intSum (List.finRange n) fun i =>
      match ω i with
      | .ofLit l => if l.sign then 0 else C.coeffs i
      | .ofBool true => C.coeffs i
      | .ofBool false => 0 }

/-- Apply substitution `ω` to a PB formula `F` (`F↾ω`). -/
def PBSubst.applyPB {n : Nat} (ω : PBSubst n) (F : PBFormula n) : PBFormula n :=
  F.map ω.applyCPLineq

/-- Exact algebraic identity relating `(ω.applyCPLineq C).lhs a` and `C.lhs (ω.applyAssign a)`. -/
theorem PBSubst.applyCPLineq_lhs {n : Nat} (ω : PBSubst n) (C : CPLineq n) (a : Assignment n) :
    (ω.applyCPLineq C).lhs a +
      intSum (List.finRange n) (fun i =>
        match ω i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) =
      C.lhs (ω.applyAssign a) := by
  have hL : (ω.applyCPLineq C).lhs a =
      intSum (List.finRange n) (fun i =>
        match ω i with
        | .ofLit l => if a l.var then (if l.sign then C.coeffs i else -C.coeffs i) else 0
        | .ofBool _ => 0) := by
    dsimp only [CPLineq.lhs, PBSubst.applyCPLineq]
    have hsplit : intSum (List.finRange n) (fun u =>
        if a u then intSum (List.finRange n) (fun i =>
          match ω i with
          | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
          | .ofBool _ => 0) else 0) =
      intSum (List.finRange n) (fun u =>
        intSum (List.finRange n) (fun i =>
          if a u then
            match ω i with
            | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
            | .ofBool _ => 0
          else 0)) := by
      refine intSum_congr fun u _ => ?_
      cases a u
      · exact (intSum_zero_of_forall fun _ _ => rfl).symm
      · rfl
    rw [hsplit, intSum_comm]
    refine intSum_congr fun i _ => ?_
    cases hω : ω i with
    | ofBool b =>
        exact intSum_zero_of_forall fun u _ => by cases a u <;> rfl
    | ofLit l =>
        have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
          (f := fun u => if a u then
            (if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0) else 0)
          fun w _ hne => by
            have hbf : (l.var == w) = false := decide_eq_false (fun h => hne h.symm)
            cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
        rw [hsingle]
        have hbself : (l.var == l.var) = true := decide_eq_true rfl
        simp only [hbself, ↓reduceIte]
  rw [hL, ← intSum_add]
  dsimp only [CPLineq.lhs, PBSubst.applyAssign]
  refine intSum_congr fun i _ => ?_
  have hpoint : ∀ t : SubstTarget n,
      (match t with
        | .ofLit l => if a l.var then (if l.sign then C.coeffs i else -C.coeffs i) else 0
        | .ofBool _ => 0) +
      (match t with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) =
      if t.eval a then C.coeffs i else 0 := by
    intro t
    cases t with
    | ofLit l =>
        rcases l with ⟨v, (_ | _)⟩ <;> cases hv : a v <;>
          simp [SubstTarget.eval, Lit.eval, hv]
    | ofBool b =>
        cases b <;> simp [SubstTarget.eval]
  exact hpoint (ω i)

/-- Exact semantic commutation of `PBSubst.applyCPLineq`: `(C↾ω).eval a = C.eval (a ◦ ω)`. -/
@[simp] theorem PBSubst.applyCPLineq_eval {n : Nat} (ω : PBSubst n) (C : CPLineq n)
    (a : Assignment n) : (ω.applyCPLineq C).eval a = C.eval (ω.applyAssign a) := by
  dsimp only [CPLineq.eval]
  have h := ω.applyCPLineq_lhs C a
  have hrhs : (ω.applyCPLineq C).rhs = C.rhs - intSum (List.finRange n) (fun i =>
      match ω i with
      | .ofLit l => if l.sign then 0 else C.coeffs i
      | .ofBool true => C.coeffs i
      | .ofBool false => 0) := rfl
  rw [hrhs]
  by_cases h1 : C.rhs ≤ C.lhs (ω.applyAssign a)
  · have h2 : C.rhs - intSum (List.finRange n) (fun i =>
        match ω i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) ≤ (ω.applyCPLineq C).lhs a := by omega
    rw [decide_eq_true h2, decide_eq_true h1]
  · have h2 : ¬(C.rhs - intSum (List.finRange n) (fun i =>
        match ω i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) ≤ (ω.applyCPLineq C).lhs a) := by omega
    rw [decide_eq_false h2, decide_eq_false h1]

/-- Exact semantic commutation of `PBSubst.applyPB`: `pbEval (F↾ω) a = pbEval F (a ◦ ω)`. -/
@[simp] theorem PBSubst.applyPB_eval {n : Nat} (ω : PBSubst n) (F : PBFormula n)
    (a : Assignment n) : pbEval (ω.applyPB F) a = pbEval F (ω.applyAssign a) := by
  induction F with
  | nil => rfl
  | cons C rest ih =>
      simp only [PBSubst.applyPB, List.map_cons, pbEval_cons, ω.applyCPLineq_eval]
      exact congrArg (C.eval (ω.applyAssign a) && ·) ih

/-- Translate a CNF `Γ` into its pseudo-Boolean formula `Γ^*`. -/
def cnfToPB {n : Nat} (Γ : CNF n) : PBFormula n :=
  Γ.map clauseToCPLineq

private theorem intSum_litEval_zero_of_clause_false {n : Nat} (c : Clause n) (a : Assignment n)
    (hc : c.eval a = false) : intSum c (fun l => if l.eval a then (1 : Int) else 0) = 0 := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      rw [Clause.eval_cons, Bool.or_eq_false_iff] at hc
      rw [intSum_cons, hc.1, ih hc.2]
      rfl

/-- Exact two-way semantic equivalence between a clause `c` and its PB encoding `clauseToCPLineq c`. -/
theorem clauseToCPLineq_eval_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToCPLineq c).eval a = true ↔ c.eval a = true := by
  constructor
  · intro h
    cases hc : c.eval a with
    | true => rfl
    | false =>
        exfalso
        rw [CPLineq.eval_eq_true_iff] at h
        have heq : (clauseToCPLineq c).lhs a =
            intSum c (fun l => if a l.var then (if l.sign then 1 else -1) else 0) := by
          dsimp only [CPLineq.lhs, clauseToCPLineq]
          have hsplit : intSum (List.finRange n)
              (fun i => if a i then intSum c (fun l =>
                if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
              intSum (List.finRange n) (fun i =>
                intSum c (fun l => if a i then
                  (if l.var == i then (if l.sign then 1 else -1) else 0) else 0)) := by
            refine intSum_congr fun i _ => ?_
            cases a i
            · exact (intSum_zero_of_forall fun _ _ => rfl).symm
            · rfl
          rw [hsplit, intSum_comm]
          refine intSum_congr fun l _ => ?_
          have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
            (f := fun i => if a i then
              (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)
            fun w _ hne => by
              have hbf : (l.var == w) = false := decide_eq_false (fun e => hne e.symm)
              cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
          rw [hsingle]
          have hbself : (l.var == l.var) = true := decide_eq_true rfl
          simp only [hbself, ↓reduceIte]
        have hsum : (clauseToCPLineq c).lhs a + intSum c (fun l => if l.sign then 0 else 1) =
            intSum c (fun l => if l.eval a then 1 else 0) := by
          rw [heq, ← intSum_add]
          refine intSum_congr fun l _ => ?_
          rcases hv : a l.var with _ | _ <;> rcases hs : l.sign with _ | _ <;>
            simp only [Lit.eval, hv, hs, ↓reduceIte, Bool.false_eq_true] <;> rfl
        have hzero := intSum_litEval_zero_of_clause_false c a hc
        dsimp only [clauseToCPLineq] at h hsum
        omega
  · exact clauseToCPLineq_sound c a

/-- Exact Boolean evaluation equality `(clauseToCPLineq c).eval a = c.eval a`. -/
@[simp] theorem clauseToCPLineq_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToCPLineq c).eval a = c.eval a := by
  cases hc : c.eval a with
  | true => exact (clauseToCPLineq_eval_iff c a).mpr hc
  | false =>
      cases h : (clauseToCPLineq c).eval a with
      | false => rfl
      | true => exact absurd ((clauseToCPLineq_eval_iff c a).mp h) (by rw [hc]; decide)

/-- Exact Boolean evaluation equality `pbEval (cnfToPB Γ) a = Γ.eval a`. -/
@[simp] theorem cnfToPB_eval {n : Nat} (Γ : CNF n) (a : Assignment n) :
    pbEval (cnfToPB Γ) a = Γ.eval a := by
  induction Γ with
  | nil => rfl
  | cons c cs ih =>
      simp only [cnfToPB, List.map_cons, pbEval_cons, clauseToCPLineq_eval,
        CNF.eval, List.all_cons] at ih ⊢
      exact congrArg (c.eval a && ·) ih

/-- Exact equisatisfiability of `Γ` and `cnfToPB Γ`. -/
theorem cnfToPB_unsat_iff {n : Nat} (Γ : CNF n) :
    PBUnsatisfiable (cnfToPB Γ) ↔ Γ.Unsatisfiable := by
  constructor
  · intro h a; rw [← cnfToPB_eval]; exact h a
  · intro h a; rw [cnfToPB_eval]; exact h a

/-! ## Section 2: Derivational Cutting Planes (`F ⊢_CP G`) -/

/-- Cutting Planes derivation step relative to an arbitrary premise PB formula `F`. -/
inductive PBCPStep (n : Nat) where
  | axiomZero
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomPremise (idx : Nat)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  deriving DecidableEq, Repr

/-- Compute the `CPLineq` produced by a single `PBCPStep` given premises `F` and prior lines `prev`. -/
def PBCPStep.ineq {n : Nat} (F : PBFormula n) (prev : List (CPLineq n)) :
    PBCPStep n → CPLineq n
  | .axiomZero => .zero n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomPremise idx => F.getD idx (.zero n)
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .div d i => (prev.getD i (.zero n)).div d

/-- Decidable validity check for a single `PBCPStep`. -/
def PBCPStep.isValid {n : Nat} (F : PBFormula n) (prev : List (CPLineq n)) :
    PBCPStep n → Bool
  | .axiomZero => true
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomPremise idx => decide (idx < F.length)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .div d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (d : Int) == 0)

/-- Execute a list of `PBCPStep`s, appending each derived inequality to `prev`. -/
def pbCPRun {n : Nat} (F : PBFormula n) (prev : List (CPLineq n)) :
    List (PBCPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => pbCPRun F (prev ++ [s.ineq F prev]) ss

/-- Check sequential validity of a list of `PBCPStep`s from premise formula `F`. -/
def pbCPStepsValid {n : Nat} (F : PBFormula n) (prev : List (CPLineq n)) :
    List (PBCPStep n) → Bool
  | [] => true
  | s :: ss => s.isValid F prev && pbCPStepsValid F (prev ++ [s.ineq F prev]) ss

/-- Length of `pbCPRun F prev ss` equals `prev.length + ss.length`. -/
theorem pbCPRun_length {n : Nat} (F : PBFormula n) (prev : List (CPLineq n))
    (ss : List (PBCPStep n)) : (pbCPRun F prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [pbCPRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `pbCPRun` distributes over step list append. -/
theorem pbCPRun_append {n : Nat} (F : PBFormula n) (prev : List (CPLineq n))
    (s₁ s₂ : List (PBCPStep n)) :
    pbCPRun F prev (s₁ ++ s₂) = pbCPRun F (pbCPRun F prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, pbCPRun, ih]

/-- `pbCPStepsValid` splits across step list append. -/
theorem pbCPStepsValid_append {n : Nat} (F : PBFormula n) (prev : List (CPLineq n))
    (s₁ s₂ : List (PBCPStep n)) :
    pbCPStepsValid F prev (s₁ ++ s₂) =
      (pbCPStepsValid F prev s₁ && pbCPStepsValid F (pbCPRun F prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.cons_append, pbCPStepsValid, pbCPRun, ih, Bool.and_assoc]

/-- Earlier derived inequalities (`i < prev.length`) are preserved by `pbCPRun`. -/
theorem pbCPRun_prefix_getD {n : Nat} (F : PBFormula n) (prev : List (CPLineq n))
    (ss : List (PBCPStep n)) {i : Nat} (hi : i < prev.length) :
    (pbCPRun F prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq F prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [pbCPRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Soundness of a single `PBCPStep` under any assignment `a` satisfying `F` and `prev`. -/
theorem PBCPStep.sound {n : Nat} {F : PBFormula n} {prev : List (CPLineq n)} {s : PBCPStep n}
    {a : Assignment n} (hs : s.isValid F prev = true) (hF : pbEval F a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) :
    (s.ineq F prev).eval a = true := by
  cases s with
  | axiomZero =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [PBCPStep.ineq, CPLineq.lhs, CPLineq.zero]
      have hz : intSum (List.finRange n) (fun i => if a i then (0 : Int) else 0) = 0 :=
        intSum_zero_of_forall fun _ _ => by cases a _ <;> rfl
      rw [hz]
  | axiomNonneg v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [PBCPStep.ineq, CPLineq.lhs]
      have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun i => if a i then (if i == v then (1 : Int) else 0) else 0)
        fun w _ hne => by
          have hbf : (w == v) = false := decide_eq_false hne
          cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
      rw [hsingle]
      cases a v <;> simp
  | axiomUpper v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [PBCPStep.ineq, CPLineq.lhs]
      have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun i => if a i then (if i == v then (-1 : Int) else 0) else 0)
        fun w _ hne => by
          have hbf : (w == v) = false := decide_eq_false hne
          cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
      rw [hsingle]
      cases a v <;> simp
  | axiomPremise idx =>
      have hidx : idx < F.length := of_decide_eq_true hs
      have hmem : F.getD idx (.zero n) ∈ F := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        exact List.getElem_mem hidx
      exact (pbEval_eq_true_iff F a).mp hF _ hmem
  | add i j =>
      simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact CPLineq.add_sound (hprev i hs.1) (hprev j hs.2)
  | scale k i =>
      exact CPLineq.scale_sound k (hprev i (of_decide_eq_true hs))
  | div d i =>
      simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      exact CPLineq.div_sound hs.1.2 hs.2 (hprev i hs.1.1)

private theorem pbCPSteps_sound_inv {n : Nat} (F : PBFormula n) (steps : List (PBCPStep n)) :
    ∀ (prev : List (CPLineq n)) (a : Assignment n),
      pbEval F a = true →
      pbCPStepsValid F prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) →
      ∀ i < (pbCPRun F prev steps).length,
        ((pbCPRun F prev steps).getD i (.zero n)).eval a = true := by
  induction steps with
  | nil => intro prev a _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a hF hval hprev i hi
      simp only [pbCPStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.ineq F prev]) a hF hval.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact PBCPStep.sound hval.1 hF hprev
      · exact hi

/-- **Derivational Cutting Planes (`F ⊢_CP G`):** a valid sequence of `PBCPStep`s from premises
`F` together with an index witness for every target constraint in `G` (pointwise equality on
`coeffs` and `rhs`). -/
structure CPDeriv {n : Nat} (F G : PBFormula n) : Type where
  steps : List (PBCPStep n)
  valid : pbCPStepsValid F [] steps = true
  targets : List Nat
  targets_len : targets.length = G.length
  targets_ok : ∀ (k : Nat) (hk : k < G.length),
    let idx := targets.getD k 0
    idx < steps.length ∧
    (pbCPRun F [] steps).getD idx (.zero n) = G[k]

/-- Step count (size) of a `CPDeriv`. -/
def CPDeriv.size {n : Nat} {F G : PBFormula n} (π : CPDeriv F G) : Nat :=
  π.steps.length + 1

/-- **Unconditional Soundness of Derivational Cutting Planes (`CPDeriv.sound`):**
if `F ⊢_CP G` and `a` satisfies `F`, then `a` satisfies `G`. -/
theorem CPDeriv.sound {n : Nat} {F G : PBFormula n} (π : CPDeriv F G)
    {a : Assignment n} (hF : pbEval F a = true) : pbEval G a = true := by
  have hall := pbCPSteps_sound_inv F π.steps [] a hF π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  rw [pbEval_eq_true_iff]
  intro C hC
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
  have htk := π.targets_ok k hk
  have hlt : π.targets.getD k 0 < (pbCPRun F [] π.steps).length := by
    rw [pbCPRun_length, List.length_nil, Nat.zero_add]; exact htk.1
  have hev := hall (π.targets.getD k 0) hlt
  rwa [htk.2] at hev

/-- Refutation soundness: `F ⊢_CP [0 ≥ 1]` certifies `PBUnsatisfiable F`. -/
theorem CPDeriv.sound_unsat {n : Nat} {F : PBFormula n} (π : CPDeriv F [cpContra n]) :
    PBUnsatisfiable F := by
  intro a
  cases hF : pbEval F a with
  | false => rfl
  | true =>
      have hG := π.sound hF
      simp [pbEval_cons, cpContra_eval] at hG

/-- Shift line indices inside a `PBCPStep` by an offset `off` and remap premise indices by `pmap`. -/
def PBCPStep.shift {n : Nat} (pmap : Nat → Nat) (off : Nat) : PBCPStep n → PBCPStep n
  | .axiomZero => .axiomZero
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomPremise idx => .axiomPremise (pmap idx)
  | .add i j => .add (i + off) (j + off)
  | .scale k i => .scale k (i + off)
  | .div d i => .div d (i + off)

/-- Empty CP derivation `F ⊢_CP ∅`. -/
def CPDeriv.empty {n : Nat} (F : PBFormula n) : CPDeriv F [] where
  steps := []
  valid := rfl
  targets := []
  targets_len := rfl
  targets_ok := fun _ hk => False.elim (Nat.not_lt_zero _ hk)

/-- Premise projection: derive `[F[idx]]` in a single `.axiomPremise idx` step. -/
def CPDeriv.ofPremise {n : Nat} (F : PBFormula n) (idx : Nat) (hidx : idx < F.length) :
    CPDeriv F [F[idx]] where
  steps := [.axiomPremise idx]
  valid := by simp [pbCPStepsValid, PBCPStep.isValid, hidx]
  targets := [0]
  targets_len := rfl
  targets_ok := fun k hk => by
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hk0
    refine ⟨by simp, ?_⟩
    simp [pbCPRun, PBCPStep.ineq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]

private theorem pbCPRun_shift_eq {n : Nat} (F₁ F₂ : PBFormula n) (pmap : Nat → Nat)
    (hpmap : ∀ idx < F₁.length, pmap idx < F₂.length ∧ F₂.getD (pmap idx) (.zero n) = F₁.getD idx (.zero n))
    (ss : List (PBCPStep n)) :
    ∀ (base prev : List (CPLineq n)),
      pbCPStepsValid F₁ prev ss = true →
      pbCPStepsValid F₂ (base ++ prev) (ss.map (PBCPStep.shift pmap base.length)) = true ∧
      pbCPRun F₂ (base ++ prev) (ss.map (PBCPStep.shift pmap base.length)) =
        base ++ pbCPRun F₁ prev ss := by
  induction ss with
  | nil =>
      intro base prev _
      exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro base prev hval
      simp only [pbCPStepsValid, Bool.and_eq_true] at hval
      have hget : ∀ i < prev.length,
          (base ++ prev).getD (i + base.length) (.zero n) = prev.getD i (.zero n) := by
        intro i hi
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_left base.length i), Nat.add_sub_cancel]
      have hs_eq : (s.shift pmap base.length).isValid F₂ (base ++ prev) = true ∧
          (s.shift pmap base.length).ineq F₂ (base ++ prev) = s.ineq F₁ prev := by
        cases s with
        | axiomZero => exact ⟨rfl, rfl⟩
        | axiomNonneg v => exact ⟨rfl, rfl⟩
        | axiomUpper v => exact ⟨rfl, rfl⟩
        | axiomPremise idx =>
            have hidx : idx < F₁.length := of_decide_eq_true hval.1
            have hp := hpmap idx hidx
            exact ⟨decide_eq_true hp.1, hp.2⟩
        | add i j =>
            simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
            have hi := hval.1.1; have hj := hval.1.2
            refine ⟨?_, ?_⟩
            · simp only [PBCPStep.shift, PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.length_append]
              omega
            · dsimp only [PBCPStep.shift, PBCPStep.ineq]
              rw [hget i hi, hget j hj]
        | scale k i =>
            have hi : i < prev.length := of_decide_eq_true hval.1
            refine ⟨?_, ?_⟩
            · simp only [PBCPStep.shift, PBCPStep.isValid, decide_eq_true_eq, List.length_append]
              omega
            · dsimp only [PBCPStep.shift, PBCPStep.ineq]; rw [hget i hi]
        | div d i =>
            simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hval
            have hi := hval.1.1.1
            refine ⟨?_, ?_⟩
            · simp only [PBCPStep.shift, PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, beq_iff_eq, List.length_append]
              refine ⟨⟨by omega, hval.1.1.2⟩, fun v hv => ?_⟩
              rw [hget i hi]; exact hval.1.2 v hv
            · dsimp only [PBCPStep.shift, PBCPStep.ineq]; rw [hget i hi]
      have hnext := ih base (prev ++ [s.ineq F₁ prev]) hval.2
      simp only [List.map_cons, pbCPStepsValid, pbCPRun, Bool.and_eq_true, hs_eq.1, hs_eq.2,
        List.append_assoc]
      exact ⟨⟨trivial, hnext.1⟩, hnext.2⟩

/-- Premise weakening/remapping for `CPDeriv`: if every premise in `F₁` maps to an equal premise
in `F₂`, then `F₁ ⊢_CP G` lifts to `F₂ ⊢_CP G` with identical step count. -/
def CPDeriv.remap {n : Nat} {F₁ F₂ G : PBFormula n} (pmap : Nat → Nat)
    (hpmap : ∀ idx < F₁.length, pmap idx < F₂.length ∧
      F₂.getD (pmap idx) (.zero n) = F₁.getD idx (.zero n))
    (π : CPDeriv F₁ G) : CPDeriv F₂ G where
  steps := π.steps.map (PBCPStep.shift pmap 0)
  valid := by
    have h := (pbCPRun_shift_eq F₁ F₂ pmap hpmap π.steps [] [] π.valid).1
    simpa using h
  targets := π.targets
  targets_len := π.targets_len
  targets_ok := fun k hk => by
    have hrun := (pbCPRun_shift_eq F₁ F₂ pmap hpmap π.steps [] [] π.valid).2
    have htk := π.targets_ok k hk
    refine ⟨by simpa using htk.1, ?_⟩
    simpa using (congrArg (fun l => l.getD (π.targets.getD k 0) (.zero n)) hrun).trans htk.2

/-- Conjoin two CP derivations `F ⊢_CP G₁` and `F ⊢_CP G₂` into `F ⊢_CP (G₁ ++ G₂)`. -/
def CPDeriv.combine {n : Nat} {F G₁ G₂ : PBFormula n}
    (p₁ : CPDeriv F G₁) (p₂ : CPDeriv F G₂) : CPDeriv F (G₁ ++ G₂) where
  steps := p₁.steps ++ p₂.steps.map (PBCPStep.shift id p₁.steps.length)
  valid := by
    have hsh := pbCPRun_shift_eq F F id (fun idx hi => ⟨hi, rfl⟩) p₂.steps
      (pbCPRun F [] p₁.steps) [] p₂.valid
    have hlen : (pbCPRun F [] p₁.steps).length = p₁.steps.length := by
      rw [pbCPRun_length, List.length_nil, Nat.zero_add]
    rw [pbCPStepsValid_append, p₁.valid, Bool.true_and]
    rw [← hlen]
    simpa [List.append_nil] using hsh.1
  targets := p₁.targets ++ p₂.targets.map (· + p₁.steps.length)
  targets_len := by simp [p₁.targets_len, p₂.targets_len]
  targets_ok := fun k hk => by
    have hsh := pbCPRun_shift_eq F F id (fun idx hi => ⟨hi, rfl⟩) p₂.steps
      (pbCPRun F [] p₁.steps) [] p₂.valid
    have hlen : (pbCPRun F [] p₁.steps).length = p₁.steps.length := by
      rw [pbCPRun_length, List.length_nil, Nat.zero_add]
    have hrun : pbCPRun F [] (p₁.steps ++ p₂.steps.map (PBCPStep.shift id p₁.steps.length)) =
        pbCPRun F [] p₁.steps ++ pbCPRun F [] p₂.steps := by
      rw [pbCPRun_append, ← hlen]
      simpa [List.append_nil] using hsh.2
    by_cases h1 : k < G₁.length
    · have ht1 := p₁.targets_ok k h1
      have hk_t : k < p₁.targets.length := by rw [p₁.targets_len]; exact h1
      have hidx : (p₁.targets ++ p₂.targets.map (· + p₁.steps.length)).getD k 0 =
          p₁.targets.getD k 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_t]
      dsimp only
      rw [hidx, hrun, List.getElem_append_left h1]
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      have hlt : p₁.targets.getD k 0 < (pbCPRun F [] p₁.steps).length := by rw [hlen]; exact ht1.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ht1.2
    · have h2 : k - G₁.length < G₂.length := by rw [List.length_append] at hk; omega
      have ht2 := p₂.targets_ok (k - G₁.length) h2
      have hk_ge : p₁.targets.length ≤ k := by rw [p₁.targets_len]; omega
      have hidx : (p₁.targets ++ p₂.targets.map (· + p₁.steps.length)).getD k 0 =
          p₂.targets.getD (k - G₁.length) 0 + p₁.steps.length := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hk_ge,
          List.getElem?_map, p₁.targets_len, List.getElem?_eq_getElem (by rw [p₂.targets_len]; exact h2),
          Option.map_some, Option.getD_some]
      dsimp only
      rw [hidx, hrun, List.getElem_append_right (Nat.le_of_not_lt h1)]
      refine ⟨by rw [List.length_append, List.length_map]; omega, ?_⟩
      have hge : (pbCPRun F [] p₁.steps).length ≤ p₂.targets.getD (k - G₁.length) 0 + p₁.steps.length := by
        rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen, Nat.add_sub_cancel,
        ← List.getD_eq_getElem?_getD]
      exact ht2.2

/-- Weakening to a prefix: `F ⊢_CP G` lifts to `(F ++ F') ⊢_CP G`. -/
def CPDeriv.weakenRight {n : Nat} {F G : PBFormula n} (F' : PBFormula n) (π : CPDeriv F G) :
    CPDeriv (F ++ F') G :=
  π.remap id fun idx hi =>
    ⟨by dsimp only [id]; rw [List.length_append]; omega,
     by simp only [id, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]⟩

/-- Weakening to a suffix: `F ⊢_CP G` lifts to `(F' ++ F) ⊢_CP G`. -/
def CPDeriv.weakenLeft {n : Nat} {F G : PBFormula n} (F' : PBFormula n) (π : CPDeriv F G) :
    CPDeriv (F' ++ F) G :=
  π.remap (· + F'.length) fun idx hi =>
    ⟨by rw [List.length_append]; omega,
     by simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_left F'.length idx), Nat.add_sub_cancel]⟩

/-- Size bound of `CPDeriv.combine`: `(p₁.combine p₂).steps.length = p₁.steps.length + p₂.steps.length`. -/
theorem CPDeriv.combine_steps_length {n : Nat} {F G₁ G₂ : PBFormula n}
    (p₁ : CPDeriv F G₁) (p₂ : CPDeriv F G₂) :
    (p₁.combine p₂).steps.length = p₁.steps.length + p₂.steps.length := by
  simp [CPDeriv.combine]

/-! ## Section 3: Preorder Encodings & Multilinear Linear Orders (`KT '24 §3.1–3.2`) -/

/-- A preorder encoding `O_⪯(u, v)` over `k` variable positions: a PB formula over `k + k`
placeholder variables (`0..k-1` for `u`, `k..2k-1` for `v`), instantiated at any two
`k`-tuples of `SubstTarget n` by substituting `u_i ↦ lhs_i` and `v_i ↦ rhs_i`. -/
structure PBPreorder (k : Nat) where
  formula : PBFormula (k + k)

/-- Instantiate a placeholder constraint `C : CPLineq (k + k)` onto variables `Fin n` via
`lhs, rhs : Fin k → SubstTarget n`. -/
def instantiateLineq {n k : Nat} (lhs rhs : Fin k → SubstTarget n) (C : CPLineq (k + k)) :
    CPLineq n :=
  let targetOf : Fin (k + k) → SubstTarget n := fun i =>
    if h : i.val < k then lhs ⟨i.val, h⟩ else rhs ⟨i.val - k, by omega⟩
  { coeffs := fun u =>
      intSum (List.finRange (k + k)) fun i =>
        match targetOf i with
        | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
        | .ofBool _ => 0
    rhs := C.rhs - intSum (List.finRange (k + k)) fun i =>
      match targetOf i with
      | .ofLit l => if l.sign then 0 else C.coeffs i
      | .ofBool true => C.coeffs i
      | .ofBool false => 0 }

/-- Instantiate a preorder formula `O_⪯` on `lhs, rhs : Fin k → SubstTarget n`. -/
def PBPreorder.instantiate {n k : Nat} (O : PBPreorder k)
    (lhs rhs : Fin k → SubstTarget n) : PBFormula n :=
  O.formula.map (instantiateLineq lhs rhs)

/-- Pack two `k`-bit assignments `(α, β)` into a single `Assignment (k + k)`. -/
def pairAssign {k : Nat} (α β : Assignment k) : Assignment (k + k) :=
  fun i => if h : i.val < k then α ⟨i.val, h⟩ else β ⟨i.val - k, by omega⟩

/-- Exact evaluation law for `instantiateLineq`. -/
theorem instantiateLineq_eval {n k : Nat} (lhs rhs : Fin k → SubstTarget n)
    (C : CPLineq (k + k)) (a : Assignment n) :
    (instantiateLineq lhs rhs C).eval a =
      C.eval (pairAssign (fun i => (lhs i).eval a) (fun i => (rhs i).eval a)) := by
  let targetOf : Fin (k + k) → SubstTarget n := fun i =>
    if h : i.val < k then lhs ⟨i.val, h⟩ else rhs ⟨i.val - k, by omega⟩
  have hL : (instantiateLineq lhs rhs C).lhs a =
      intSum (List.finRange (k + k)) (fun i =>
        match targetOf i with
        | .ofLit l => if a l.var then (if l.sign then C.coeffs i else -C.coeffs i) else 0
        | .ofBool _ => 0) := by
    dsimp only [CPLineq.lhs, instantiateLineq]
    have hsplit : intSum (List.finRange n) (fun u =>
        if a u then intSum (List.finRange (k + k)) (fun i =>
          match targetOf i with
          | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
          | .ofBool _ => 0) else 0) =
      intSum (List.finRange n) (fun u =>
        intSum (List.finRange (k + k)) (fun i =>
          if a u then
            match targetOf i with
            | .ofLit l => if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0
            | .ofBool _ => 0
          else 0)) := by
      refine intSum_congr fun u _ => ?_
      cases a u
      · exact (intSum_zero_of_forall fun _ _ => rfl).symm
      · rfl
    rw [hsplit, intSum_comm]
    refine intSum_congr fun i _ => ?_
    cases ht : targetOf i with
    | ofBool b => exact intSum_zero_of_forall fun u _ => by cases a u <;> rfl
    | ofLit l =>
        have hsingle := intSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
          (f := fun u => if a u then
            (if l.var == u then (if l.sign then C.coeffs i else -C.coeffs i) else 0) else 0)
          fun w _ hne => by
            have hbf : (l.var == w) = false := decide_eq_false (fun e => hne e.symm)
            cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
        rw [hsingle]
        have hbself : (l.var == l.var) = true := decide_eq_true rfl
        simp only [hbself, ↓reduceIte]
  have hsum : (instantiateLineq lhs rhs C).lhs a +
      intSum (List.finRange (k + k)) (fun i =>
        match targetOf i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) =
      C.lhs (pairAssign (fun i => (lhs i).eval a) (fun i => (rhs i).eval a)) := by
    rw [hL, ← intSum_add]
    dsimp only [CPLineq.lhs]
    refine intSum_congr fun i _ => ?_
    have hpt : ∀ t : SubstTarget n,
        (match t with
          | .ofLit l => if a l.var then (if l.sign then C.coeffs i else -C.coeffs i) else 0
          | .ofBool _ => 0) +
        (match t with
          | .ofLit l => if l.sign then 0 else C.coeffs i
          | .ofBool true => C.coeffs i
          | .ofBool false => 0) =
        if t.eval a then C.coeffs i else 0 := by
      intro t; cases t with
      | ofLit l =>
          rcases l with ⟨v, (_ | _)⟩ <;> cases hv : a v <;>
            simp [SubstTarget.eval, Lit.eval, hv]
      | ofBool b => cases b <;> simp [SubstTarget.eval]
    rw [hpt (targetOf i)]
    dsimp only [targetOf, pairAssign]
    split <;> rfl
  dsimp only [CPLineq.eval]
  have hrhs : (instantiateLineq lhs rhs C).rhs =
      C.rhs - intSum (List.finRange (k + k)) (fun i =>
        match targetOf i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) := rfl
  rw [hrhs]
  by_cases h1 : C.rhs ≤ C.lhs (pairAssign (fun i => (lhs i).eval a) (fun i => (rhs i).eval a))
  · have h2 : C.rhs - intSum (List.finRange (k + k)) (fun i =>
        match targetOf i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) ≤ (instantiateLineq lhs rhs C).lhs a := by omega
    rw [decide_eq_true h2, decide_eq_true h1]
  · have h2 : ¬(C.rhs - intSum (List.finRange (k + k)) (fun i =>
        match targetOf i with
        | .ofLit l => if l.sign then 0 else C.coeffs i
        | .ofBool true => C.coeffs i
        | .ofBool false => 0) ≤ (instantiateLineq lhs rhs C).lhs a) := by omega
    rw [decide_eq_false h2, decide_eq_false h1]

/-- Exact evaluation law for `PBPreorder.instantiate`. -/
@[simp] theorem PBPreorder.instantiate_eval {n k : Nat} (O : PBPreorder k)
    (lhs rhs : Fin k → SubstTarget n) (a : Assignment n) :
    pbEval (O.instantiate lhs rhs) a =
      pbEval O.formula (pairAssign (fun i => (lhs i).eval a) (fun i => (rhs i).eval a)) := by
  dsimp only [PBPreorder.instantiate]
  induction O.formula with
  | nil => rfl
  | cons C rest ih =>
      simp only [List.map_cons, pbEval_cons, instantiateLineq_eval]
      exact congrArg (C.eval _ && ·) ih

/-- Semantic preorder relation `α ⪯ β` induced by `O : PBPreorder k` on variable tuple `z`. -/
def PBPreorder.rel {n k : Nat} (O : PBPreorder k) (z : Fin k → Fin n)
    (α β : Assignment n) : Prop :=
  pbEval O.formula (pairAssign (fun i => α (z i)) (fun i => β (z i))) = true

/-- CP-certified preorder witness (`KT '24 §3.1`, `BGMN '23 §3.7`): CP derivations of
reflexivity `∅ ⊢_CP O_⪯(u, u)` and transitivity `O_⪯(u, v) ∪ O_⪯(v, w) ⊢_CP O_⪯(u, w)`. -/
structure CPPreorderProof {k : Nat} (O : PBPreorder k) : Type where
  reflProof : CPDeriv ([] : PBFormula k)
    (O.instantiate (n := k) (fun i => .ofLit ⟨i, true⟩) (fun i => .ofLit ⟨i, true⟩))
  transProof : CPDeriv
    (O.instantiate (n := k + k + k)
                   (fun i => .ofLit ⟨⟨i.val, by omega⟩, true⟩)
                   (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩) ++
     O.instantiate (n := k + k + k)
                   (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩)
                   (fun i => .ofLit ⟨⟨k + k + i.val, by omega⟩, true⟩))
    (O.instantiate (n := k + k + k)
                   (fun i => .ofLit ⟨⟨i.val, by omega⟩, true⟩)
                   (fun i => .ofLit ⟨⟨k + k + i.val, by omega⟩, true⟩))

/-- Semantic reflexivity extracted from `CPPreorderProof`. -/
theorem CPPreorderProof.refl {n k : Nat} {O : PBPreorder k} (hO : CPPreorderProof O)
    (z : Fin k → Fin n) (α : Assignment n) : O.rel z α α := by
  have h := hO.reflProof.sound (a := fun i => α (z i)) rfl
  simpa [PBPreorder.rel, SubstTarget.eval, Lit.eval] using h

/-- Semantic transitivity extracted from `CPPreorderProof`. -/
theorem CPPreorderProof.trans {n k : Nat} {O : PBPreorder k} (hO : CPPreorderProof O)
    (z : Fin k → Fin n) {α β γ : Assignment n}
    (h1 : O.rel z α β) (h2 : O.rel z β γ) : O.rel z α γ := by
  let a3 : Assignment (k + k + k) := fun i =>
    if h1i : i.val < k then α (z ⟨i.val, h1i⟩)
    else if h2i : i.val < k + k then β (z ⟨i.val - k, by omega⟩)
    else γ (z ⟨i.val - (k + k), by omega⟩)
  have hprem : pbEval
      (O.instantiate (n := k + k + k)
                     (fun i => .ofLit ⟨⟨i.val, by omega⟩, true⟩)
                     (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩) ++
       O.instantiate (n := k + k + k)
                     (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩)
                     (fun i => .ofLit ⟨⟨k + k + i.val, by omega⟩, true⟩)) a3 = true := by
    rw [pbEval_append, Bool.and_eq_true]
    constructor
    · rw [PBPreorder.instantiate_eval]
      have ha : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨i.val, by omega⟩, true⟩).eval a3) =
          fun i => α (z i) := by
        funext i; simp [SubstTarget.eval, Lit.eval, a3, i.isLt]
      have hb : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨k + i.val, by omega⟩, true⟩).eval a3) =
          fun i => β (z i) := by
        funext i
        have h1f : ¬(k + i.val < k) := by omega
        have h2t : k + i.val < k + k := by omega
        simp [SubstTarget.eval, Lit.eval, a3, h1f, h2t]
      rw [ha, hb]; exact h1
    · rw [PBPreorder.instantiate_eval]
      have hb : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨k + i.val, by omega⟩, true⟩).eval a3) =
          fun i => β (z i) := by
        funext i
        have h1f : ¬(k + i.val < k) := by omega
        have h2t : k + i.val < k + k := by omega
        simp [SubstTarget.eval, Lit.eval, a3, h1f, h2t]
      have hc : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨k + k + i.val, by omega⟩, true⟩).eval a3) =
          fun i => γ (z i) := by
        funext i
        have h1f : ¬(k + k + i.val < k) := by omega
        have h2f : ¬(k + k + i.val < k + k) := by omega
        simp [SubstTarget.eval, Lit.eval, a3, h1f, h2f]
      rw [hb, hc]; exact h2
  have hconcl := hO.transProof.sound hprem
  rw [PBPreorder.instantiate_eval] at hconcl
  have ha : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨i.val, by omega⟩, true⟩).eval a3) =
      fun i => α (z i) := by
    funext i; simp [SubstTarget.eval, Lit.eval, a3, i.isLt]
  have hc : (fun i : Fin k => (SubstTarget.ofLit (n := k + k + k) ⟨⟨k + k + i.val, by omega⟩, true⟩).eval a3) =
      fun i => γ (z i) := by
    funext i
    have h1f : ¬(k + k + i.val < k) := by omega
    have h2f : ¬(k + k + i.val < k + k) := by omega
    simp [SubstTarget.eval, Lit.eval, a3, h1f, h2f]
  rw [ha, hc] at hconcl
  exact hconcl

/-- Trivial preorder `⊤` (`[]`) over `0` variables. -/
def trivialPreorder : PBPreorder 0 := ⟨[]⟩

/-- `trivialPreorder` has an immediate empty `CPPreorderProof`. -/
def trivialPreorderProof : CPPreorderProof trivialPreorder where
  reflProof := CPDeriv.empty []
  transProof := CPDeriv.empty []

/-- A multilinear linear objective `f(x) = ∑_i b_i x_i` (`KT '24 §3.2`). -/
structure LinearOrderSpec (k : Nat) where
  weights : Fin k → Int

/-- Evaluate a `LinearOrderSpec` on a `k`-bit assignment `a`. -/
def LinearOrderSpec.eval {k : Nat} (f : LinearOrderSpec k) (a : Assignment k) : Int :=
  intSum (List.finRange k) fun i => if a i then f.weights i else 0

/-- Single PB constraint `f(u) ≤ f(v)`, i.e. `∑ b_i v_i - ∑ b_i u_i ≥ 0`. -/
def LinearOrderSpec.leLineq {k : Nat} (f : LinearOrderSpec k) : CPLineq (k + k) :=
  { coeffs := fun i =>
      if h : i.val < k then -(f.weights ⟨i.val, h⟩) else f.weights ⟨i.val - k, by omega⟩
    rhs := 0 }

/-- Convert a `LinearOrderSpec` into its single-constraint `PBPreorder`. -/
def LinearOrderSpec.toPreorder {k : Nat} (f : LinearOrderSpec k) : PBPreorder k :=
  ⟨[f.leLineq]⟩

private theorem finRange_split (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < a
    · have hlen : i < ((List.finRange a).map (Fin.castAdd b)).length := by simp [hi]
      rw [List.getElem_append_left hlen]
      simp
    · have hlen : ((List.finRange a).map (Fin.castAdd b)).length ≤ i := by simp; omega
      rw [List.getElem_append_right hlen]
      apply Fin.ext
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
        Fin.val_natAdd, Fin.val_cast]
      omega

private theorem intSum_append {α : Type} (xs ys : List α) (g : α → Int) :
    intSum (xs ++ ys) g = intSum xs g + intSum ys g := by
  induction xs with
  | nil => simp [intSum]
  | cons x rest ih => rw [List.cons_append, intSum_cons, intSum_cons, ih, Int.add_assoc]

private theorem intSum_map {α β : Type} (xs : List α) (e : α → β) (g : β → Int) :
    intSum (xs.map e) g = intSum xs (fun a => g (e a)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [List.map_cons, intSum_cons, intSum_cons, ih]

/-- Exact evaluation of `LinearOrderSpec.leLineq` on `pairAssign α β`. -/
theorem LinearOrderSpec.leLineq_lhs {k : Nat} (f : LinearOrderSpec k) (α β : Assignment k) :
    f.leLineq.lhs (pairAssign α β) = f.eval β - f.eval α := by
  dsimp only [CPLineq.lhs, LinearOrderSpec.leLineq, LinearOrderSpec.eval]
  rw [finRange_split, intSum_append, intSum_map, intSum_map]
  have hfirst : intSum (List.finRange k) (fun a =>
      if pairAssign α β (Fin.castAdd k a)
      then (if h : (Fin.castAdd k a).val < k then -f.weights ⟨(Fin.castAdd k a).val, h⟩
          else f.weights ⟨(Fin.castAdd k a).val - k, by omega⟩)
      else 0) = -(intSum (List.finRange k) fun i => if α i then f.weights i else 0) := by
    rw [← intSum_neg]
    refine intSum_congr fun a _ => ?_
    simp only [pairAssign, Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta]
    cases α a <;> simp
  have hsecond : intSum (List.finRange k) (fun a =>
      if pairAssign α β (Fin.natAdd k a)
      then (if h : (Fin.natAdd k a).val < k then -f.weights ⟨(Fin.natAdd k a).val, h⟩
          else f.weights ⟨(Fin.natAdd k a).val - k, by omega⟩)
      else 0) = intSum (List.finRange k) fun i => if β i then f.weights i else 0 := by
    refine intSum_congr fun a _ => ?_
    have hnf : ¬(k + a.val < k) := by omega
    simp only [pairAssign, Fin.val_natAdd, hnf, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [hfirst, hsecond]
  omega

/-- Semantic characterization of `LinearOrderSpec.toPreorder`: `α ⪯ β ↔ f(α) ≤ f(β)`. -/
theorem LinearOrderSpec.toPreorder_rel_iff {n k : Nat} (f : LinearOrderSpec k)
    (z : Fin k → Fin n) (α β : Assignment n) :
    f.toPreorder.rel z α β ↔ f.eval (fun i => α (z i)) ≤ f.eval (fun i => β (z i)) := by
  dsimp only [PBPreorder.rel, LinearOrderSpec.toPreorder]
  simp only [pbEval_cons, pbEval_nil, Bool.and_true, CPLineq.eval_eq_true_iff,
    LinearOrderSpec.leLineq_lhs]
  dsimp only [LinearOrderSpec.leLineq]
  omega

private theorem instantiate_leLineq_pos_rhs {n k : Nat} (f : LinearOrderSpec k)
    (lhs rhs : Fin k → Fin n) :
    (instantiateLineq (fun i => .ofLit ⟨lhs i, true⟩) (fun i => .ofLit ⟨rhs i, true⟩)
      f.leLineq).rhs = 0 := by
  dsimp only [instantiateLineq, LinearOrderSpec.leLineq]
  have hz : intSum (List.finRange (k + k)) (fun i =>
      match (if h : i.val < k then SubstTarget.ofLit (n := n) ⟨lhs ⟨i.val, h⟩, true⟩
             else SubstTarget.ofLit (n := n) ⟨rhs ⟨i.val - k, by omega⟩, true⟩) with
      | .ofLit l => if l.sign then 0 else
          (if h : i.val < k then -f.weights ⟨i.val, h⟩ else f.weights ⟨i.val - k, by omega⟩)
      | .ofBool true => if h : i.val < k then -f.weights ⟨i.val, h⟩ else f.weights ⟨i.val - k, by omega⟩
      | .ofBool false => 0) = 0 :=
    intSum_zero_of_forall fun i _ => by by_cases hi : i.val < k <;> simp [hi]
  rw [hz]; rfl

private theorem instantiate_leLineq_pos_coeffs {n k : Nat} (f : LinearOrderSpec k)
    (lhs rhs : Fin k → Fin n) (u : Fin n) :
    (instantiateLineq (fun i => .ofLit ⟨lhs i, true⟩) (fun i => .ofLit ⟨rhs i, true⟩)
      f.leLineq).coeffs u =
      intSum (List.finRange k) (fun a => if lhs a == u then -f.weights a else 0) +
      intSum (List.finRange k) (fun a => if rhs a == u then f.weights a else 0) := by
  dsimp only [instantiateLineq, LinearOrderSpec.leLineq]
  rw [finRange_split, intSum_append, intSum_map, intSum_map]
  congr 1
  · refine intSum_congr fun a _ => ?_
    simp only [Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta]
    rfl
  · refine intSum_congr fun a _ => ?_
    have hnf : ¬(k + a.val < k) := by omega
    simp only [Fin.val_natAdd, hnf, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rfl

private theorem instantiate_leLineq_self {k : Nat} (f : LinearOrderSpec k) :
    instantiateLineq (n := k) (fun i => .ofLit ⟨i, true⟩) (fun i => .ofLit ⟨i, true⟩) f.leLineq =
      CPLineq.zero k := by
  have h1 := instantiate_leLineq_pos_coeffs f (fun i => i) (fun i => i)
  have h2 := instantiate_leLineq_pos_rhs f (fun i => i) (fun i => i)
  cases h : instantiateLineq (n := k) (fun i => .ofLit ⟨i, true⟩) (fun i => .ofLit ⟨i, true⟩) f.leLineq with
  | mk cs r =>
      dsimp only [CPLineq.zero]
      congr 1
      · funext u
        have hu := h1 u
        rw [h] at hu
        dsimp only at hu
        rw [hu, ← intSum_add]
        exact intSum_zero_of_forall fun a _ => by split <;> omega
      · rw [h] at h2; exact h2

private theorem instantiate_leLineq_trans {k : Nat} (f : LinearOrderSpec k) :
    (instantiateLineq (n := k + k + k)
      (fun i => .ofLit ⟨⟨i.val, by omega⟩, true⟩)
      (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩) f.leLineq).add
    (instantiateLineq (n := k + k + k)
      (fun i => .ofLit ⟨⟨k + i.val, by omega⟩, true⟩)
      (fun i => .ofLit ⟨⟨k + k + i.val, by omega⟩, true⟩) f.leLineq) =
    instantiateLineq (n := k + k + k)
      (fun i => .ofLit ⟨⟨i.val, by omega⟩, true⟩)
      (fun i => .ofLit ⟨⟨k + k + i.val, by omega⟩, true⟩) f.leLineq := by
  let l1 : Fin k → Fin (k + k + k) := fun i => ⟨i.val, by omega⟩
  let l2 : Fin k → Fin (k + k + k) := fun i => ⟨k + i.val, by omega⟩
  let l3 : Fin k → Fin (k + k + k) := fun i => ⟨k + k + i.val, by omega⟩
  have hL12 := instantiate_leLineq_pos_coeffs f l1 l2
  have hL23 := instantiate_leLineq_pos_coeffs f l2 l3
  have hL13 := instantiate_leLineq_pos_coeffs f l1 l3
  have hR12 := instantiate_leLineq_pos_rhs f l1 l2
  have hR23 := instantiate_leLineq_pos_rhs f l2 l3
  have hR13 := instantiate_leLineq_pos_rhs f l1 l3
  change (instantiateLineq (fun i => .ofLit ⟨l1 i, true⟩) (fun i => .ofLit ⟨l2 i, true⟩) f.leLineq).add
         (instantiateLineq (fun i => .ofLit ⟨l2 i, true⟩) (fun i => .ofLit ⟨l3 i, true⟩) f.leLineq) =
          instantiateLineq (fun i => .ofLit ⟨l1 i, true⟩) (fun i => .ofLit ⟨l3 i, true⟩) f.leLineq
  dsimp only [CPLineq.add]
  cases h13 : instantiateLineq (fun i => .ofLit ⟨l1 i, true⟩) (fun i => .ofLit ⟨l3 i, true⟩) f.leLineq with
  | mk cs r =>
      congr 1
      · funext u
        have hu13 := hL13 u; rw [h13] at hu13; dsimp only at hu13
        rw [hL12 u, hL23 u, hu13]
        have hcancel :
            intSum (List.finRange k) (fun a => if l2 a == u then f.weights a else 0) +
            intSum (List.finRange k) (fun a => if l2 a == u then -f.weights a else 0) = 0 := by
          rw [← intSum_add]
          exact intSum_zero_of_forall fun a _ => by split <;> omega
        omega
      · rw [h13] at hR13; dsimp only at hR13; rw [hR12, hR23, hR13]; rfl

/-- Every `LinearOrderSpec` has an automatic `1`-step CP reflexivity proof (`0 ≥ 0`) and
`3`-step CP transitivity proof (`f(v) - f(u) ≥ 0` + `f(w) - f(v) ≥ 0` = `f(w) - f(u) ≥ 0`). -/
def LinearOrderSpec.cpPreorderProof {k : Nat} (f : LinearOrderSpec k) :
    CPPreorderProof f.toPreorder where
  reflProof :=
    { steps := [.axiomZero]
      valid := rfl
      targets := [0]
      targets_len := rfl
      targets_ok := fun j hj => by
        have hj0 : j = 0 := by simp [LinearOrderSpec.toPreorder, PBPreorder.instantiate] at hj; exact hj
        subst hj0
        refine ⟨by simp, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          pbCPRun, List.nil_append, PBCPStep.ineq, LinearOrderSpec.toPreorder,
          PBPreorder.instantiate, List.map_cons, List.map_nil, List.getElem_cons_zero]
        exact (instantiate_leLineq_self f).symm }
  transProof :=
    { steps := [.axiomPremise 0, .axiomPremise 1, .add 0 1]
      valid := by
        simp [pbCPStepsValid, PBCPStep.isValid, LinearOrderSpec.toPreorder,
          PBPreorder.instantiate]
      targets := [2]
      targets_len := rfl
      targets_ok := fun j hj => by
        have hj0 : j = 0 := by simp [LinearOrderSpec.toPreorder, PBPreorder.instantiate] at hj; exact hj
        subst hj0
        refine ⟨by simp, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          pbCPRun, List.nil_append, List.cons_append, PBCPStep.ineq,
          LinearOrderSpec.toPreorder, PBPreorder.instantiate, List.map_cons, List.map_nil,
          List.getElem?_cons_succ, List.getElem_cons_zero]
        exact instantiate_leLineq_trans f }

/-- MSB-first lexicographic `LinearOrderSpec` (`f(x) = ∑_{i=0}^{k-1} 2^{k-1-i} x_i`). -/
def lexOrderSpec (k : Nat) : LinearOrderSpec k :=
  ⟨fun i => (2 ^ (k - 1 - i.val) : Nat)⟩

/-- LSB-first (reverse) lexicographic `LinearOrderSpec` (`f(x) = ∑_{i=0}^{k-1} 2^i x_i`). -/
def revLexOrderSpec (k : Nat) : LinearOrderSpec k :=
  ⟨fun i => (2 ^ i.val : Nat)⟩


/-! ## Section 4: Dominance Configurations, Rules, Soundness (`Prop 14`), & `Example 15` -/

/-- A dominance-based proof configuration `(C, D, O_⪯, z)` over `n` variables (`KT '24 §3.1`,
`BGMN '23 §3.6`), bundling core constraints `core`, derived constraints `derived`, a CP-certified
preorder `order` on `orderArity` variables, and the variable tuple `orderVars`. -/
structure DomConfig (n : Nat) : Type where
  core : PBFormula n
  derived : PBFormula n
  orderArity : Nat
  order : PBPreorder orderArity
  orderProof : CPPreorderProof order
  orderVars : Fin orderArity → Fin n

/-- Preorder relation `α ⪯ β` induced by a `DomConfig`. -/
def DomConfig.rel {n : Nat} (cfg : DomConfig n) (α β : Assignment n) : Prop :=
  cfg.order.rel cfg.orderVars α β

/-- Strict part `α ≺ β` of a `DomConfig` preorder: `α ⪯ β ∧ ¬(β ⪯ α)`. -/
def DomConfig.strictRel {n : Nat} (cfg : DomConfig n) (α β : Assignment n) : Prop :=
  cfg.rel α β ∧ ¬cfg.rel β α

/-- **Configuration Validity (`KT '24 Definition 19`, `BGMN '23 Definition 1`):**
`(C, D, O_⪯, z)` is valid iff `C` is satisfiable and every `α ⊨ C` is dominated by some
`β ⪯ α` satisfying `C ∪ D`. -/
def DomConfig.Valid {n : Nat} (cfg : DomConfig n) : Prop :=
  PBSatisfiable cfg.core ∧
  ∀ α : Assignment n, pbEval cfg.core α = true →
    ∃ β : Assignment n, cfg.rel β α ∧ pbEval (cfg.core ++ cfg.derived) β = true

/-- Initial configuration `(F, ∅, ⊤, ∅)` of a dominance refutation of `F`. -/
def DomConfig.init {n : Nat} (F : PBFormula n) : DomConfig n where
  core := F
  derived := []
  orderArity := 0
  order := trivialPreorder
  orderProof := trivialPreorderProof
  orderVars := fun i => Fin.elim0 i

/-- Any satisfiable `F` makes `DomConfig.init F` valid. -/
theorem DomConfig.init_valid {n : Nat} {F : PBFormula n} (hF : PBSatisfiable F) :
    (DomConfig.init F).Valid := by
  refine ⟨hF, fun α hα => ⟨α, rfl, ?_⟩⟩
  simpa [DomConfig.init] using hα

/-- A configuration containing the contradiction `0 ≥ 1` in `core` or `derived` cannot be valid. -/
theorem DomConfig.not_valid_of_contra {n : Nat} {cfg : DomConfig n}
    (hC : cpContra n ∈ cfg.core ∨ cpContra n ∈ cfg.derived) : ¬cfg.Valid := by
  intro ⟨⟨α, hα⟩, hdom⟩
  obtain ⟨β, _, hβ⟩ := hdom α hα
  have hmem : cpContra n ∈ cfg.core ++ cfg.derived := List.mem_append.mpr hC
  have hf := (pbEval_eq_true_iff _ β).mp hβ (cpContra n) hmem
  rw [cpContra_eval] at hf
  exact Bool.noConfusion hf

/-- Instantiate `cfg.order` at `(z↾ω, z)` (`O_⪯(z↾ω, z)`). -/
def DomConfig.orderPullback {n : Nat} (cfg : DomConfig n) (ω : PBSubst n) : PBFormula n :=
  cfg.order.instantiate (fun i => ω (cfg.orderVars i)) (fun i => .ofLit ⟨cfg.orderVars i, true⟩)

/-- Instantiate `cfg.order` at `(z, z↾ω)` (`O_⪯(z, z↾ω)`). -/
def DomConfig.orderPushforward {n : Nat} (cfg : DomConfig n) (ω : PBSubst n) : PBFormula n :=
  cfg.order.instantiate (fun i => .ofLit ⟨cfg.orderVars i, true⟩) (fun i => ω (cfg.orderVars i))

/-- Evaluation of `cfg.orderPullback ω` equals `cfg.rel (ω.applyAssign a) a`. -/
theorem DomConfig.orderPullback_eval {n : Nat} (cfg : DomConfig n) (ω : PBSubst n)
    (a : Assignment n) : pbEval (cfg.orderPullback ω) a = true ↔ cfg.rel (ω.applyAssign a) a := by
  dsimp only [DomConfig.orderPullback, DomConfig.rel, PBPreorder.rel]
  rw [PBPreorder.instantiate_eval]
  have h1 : (fun i : Fin cfg.orderArity => (ω (cfg.orderVars i)).eval a) =
      fun i => ω.applyAssign a (cfg.orderVars i) := rfl
  have h2 : (fun i : Fin cfg.orderArity =>
      (SubstTarget.ofLit ⟨cfg.orderVars i, true⟩).eval a) = fun i => a (cfg.orderVars i) := by
    funext i; simp [SubstTarget.eval, Lit.eval]
  rw [h1, h2]

/-- Evaluation of `cfg.orderPushforward ω` equals `cfg.rel a (ω.applyAssign a)`. -/
theorem DomConfig.orderPushforward_eval {n : Nat} (cfg : DomConfig n) (ω : PBSubst n)
    (a : Assignment n) : pbEval (cfg.orderPushforward ω) a = true ↔ cfg.rel a (ω.applyAssign a) := by
  dsimp only [DomConfig.orderPushforward, DomConfig.rel, PBPreorder.rel]
  rw [PBPreorder.instantiate_eval]
  have h1 : (fun i : Fin cfg.orderArity =>
      (SubstTarget.ofLit ⟨cfg.orderVars i, true⟩).eval a) = fun i => a (cfg.orderVars i) := by
    funext i; simp [SubstTarget.eval, Lit.eval]
  have h2 : (fun i : Fin cfg.orderArity => (ω (cfg.orderVars i)).eval a) =
      fun i => ω.applyAssign a (cfg.orderVars i) := rfl
  rw [h1, h2]

/-- All six transition rules of the dominance proof system (`KT '24 §3.1`, `BGMN '23 §3.6`):
1. `implicational`: `C ∪ D ⊢_CP C_new`, adding `C_new` to `D`.
2. `redundance`: `C ∪ D ∪ {¬C_new} ⊢_CP (C ∪ D ∪ {C_new})↾ω ∪ O_⪯(z↾ω, z)`, adding `C_new` to `D`.
3. `deletion`: shrink `D' ⊆ D`, and either keep `C' = C` or drop one constraint `C_del` from `C`
   certified redundant over `(C', ∅, O_⪯, z)`.
4. `transfer`: copy constraints from `D` into `C` (`C ⊆ C' ⊆ C ∪ D`).
5. `dominance`: `C ∪ D ∪ {¬C_new} ⊢_CP C↾ω ∪ O_⪯(z↾ω, z)` and
   `C ∪ D ∪ {¬C_new} ∪ O_⪯(z, z↾ω) ⊢_CP ⊥`, adding `C_new` to `D`.
6. `orderChange`: when `D = ∅`, switch to any CP-certified preorder `(O'_⪯, z')`. -/
inductive DomStep {n : Nat} : DomConfig n → DomConfig n → Type where
  | implicational (cfg : DomConfig n) (C : CPLineq n)
      (deriv : CPDeriv (cfg.core ++ cfg.derived) [C]) :
      DomStep cfg { cfg with derived := C :: cfg.derived }
  | redundance (cfg : DomConfig n) (C : CPLineq n) (ω : PBSubst n)
      (deriv : CPDeriv (cfg.core ++ cfg.derived ++ [cpNeg C])
        (ω.applyPB (cfg.core ++ cfg.derived ++ [C]) ++ cfg.orderPullback ω)) :
      DomStep cfg { cfg with derived := C :: cfg.derived }
  | deletionDerived (cfg : DomConfig n) (D' : PBFormula n)
      (hsub : ∀ c ∈ D', c ∈ cfg.derived) :
      DomStep cfg { cfg with derived := D' }
  | deletionCore (cfg : DomConfig n) (C_del : CPLineq n) (C' D' : PBFormula n) (ω : PBSubst n)
      (hD : ∀ c ∈ D', c ∈ cfg.derived)
      (hC_sub : ∀ c ∈ cfg.core, c = C_del ∨ c ∈ C')
      (hC'_sub : ∀ c ∈ C', c ∈ cfg.core)
      (deriv : CPDeriv (C' ++ [cpNeg C_del])
        (ω.applyPB (C' ++ [C_del]) ++ cfg.orderPullback ω)) :
      DomStep cfg { cfg with core := C', derived := D' }
  | transfer (cfg : DomConfig n) (C' : PBFormula n)
      (hsub1 : ∀ c ∈ cfg.core, c ∈ C')
      (hsub2 : ∀ c ∈ C', c ∈ cfg.core ++ cfg.derived) :
      DomStep cfg { cfg with core := C' }
  | dominance (cfg : DomConfig n) (C : CPLineq n) (ω : PBSubst n)
      (derivDom : CPDeriv (cfg.core ++ cfg.derived ++ [cpNeg C])
        (ω.applyPB cfg.core ++ cfg.orderPullback ω))
      (derivStrict : CPDeriv (cfg.core ++ cfg.derived ++ [cpNeg C] ++ cfg.orderPushforward ω)
        [cpContra n]) :
      DomStep cfg { cfg with derived := C :: cfg.derived }
  | orderChange (cfg : DomConfig n) (hD : cfg.derived = [])
      (k' : Nat) (O' : PBPreorder k') (hO' : CPPreorderProof O') (z' : Fin k' → Fin n) :
      DomStep cfg ⟨cfg.core, [], k', O', hO', z'⟩

/-- Syntactic size of a single `DomStep` (counting all embedded CP derivations). -/
def DomStep.size {n : Nat} {c₁ c₂ : DomConfig n} : DomStep c₁ c₂ → Nat
  | .implicational _ _ d => d.size + 1
  | .redundance _ _ _ d => d.size + 1
  | .deletionDerived _ _ _ => 1
  | .deletionCore _ _ _ _ _ _ _ _ d => d.size + 1
  | .transfer _ _ _ _ => 1
  | .dominance _ _ _ d1 d2 => d1.size + d2.size + 1
  | .orderChange _ _ _ _ hO' _ => hO'.reflProof.size + hO'.transProof.size + 1

private theorem exists_minimal_in_fin_preorder {α : Type} [Fintype α]
    (R : α → α → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (S : α → Prop) (hne : ∃ a, S a) :
    ∃ m, S m ∧ ∀ x, S x → R x m → R m x := by
  classical
  let countBelow (a : α) : Nat := (Finset.univ.filter fun x => S x ∧ R x a ∧ ¬R a x).card
  obtain ⟨a₀, ha₀⟩ := hne
  suffices h : ∀ k a, S a → countBelow a ≤ k → ∃ m, S m ∧ ∀ x, S x → R x m → R m x by
    exact h (countBelow a₀) a₀ ha₀ (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
      intro a ha h0
      refine ⟨a, ha, fun x hx hxa => ?_⟩
      by_contra hnot
      have hmem : x ∈ Finset.univ.filter fun y => S y ∧ R y a ∧ ¬R a y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxa, hnot⟩
      have hpos : 0 < countBelow a := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
  | succ k ih =>
      intro a ha hle
      by_cases hmin : ∀ x, S x → R x a → R a x
      · exact ⟨a, ha, hmin⟩
      · push Not at hmin
        obtain ⟨b, hb, hba, hnab⟩ := hmin
        have hsub : (Finset.univ.filter fun y => S y ∧ R y b ∧ ¬R b y) ⊂
            (Finset.univ.filter fun y => S y ∧ R y a ∧ ¬R a y) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            refine ⟨Finset.mem_univ y, hy.2.1, htrans y b a hy.2.2.1 hba, ?_⟩
            intro hay
            exact hy.2.2.2 (htrans b a y hba hay)
          · intro heq
            have hbm : b ∈ Finset.univ.filter fun y => S y ∧ R y a ∧ ¬R a y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, hba, hnab⟩
            rw [← heq, Finset.mem_filter] at hbm
            exact hbm.2.2.2 (htrans b a b hba (by exact absurd hbm.2.2.1 (fun _ => hbm.2.2.2 hbm.2.2.1)))
        have hlt : countBelow b < countBelow a := Finset.card_lt_card hsub
        exact ih b hb (by omega)

/-- **Soundness of Dominance Rules (`BGMN '23 Proposition 14`, `KT '24 §7`):**
every transition `DomStep cfg₁ cfg₂` preserves configuration validity `DomConfig.Valid`. -/
theorem DomStep.preserves_valid {n : Nat} {cfg₁ cfg₂ : DomConfig n}
    (step : DomStep cfg₁ cfg₂) (hval : cfg₁.Valid) : cfg₂.Valid := by
  cases step with
  | implicational C deriv =>
      refine ⟨hval.1, fun α hα => ?_⟩
      obtain ⟨β, hβα, hβCD⟩ := hval.2 α hα
      have hC := deriv.sound hβCD
      simp only [pbEval_cons, pbEval_nil, Bool.and_true] at hC
      refine ⟨β, hβα, ?_⟩
      rw [pbEval_append, Bool.and_eq_true] at hβCD ⊢
      exact ⟨hβCD.1, by rw [pbEval_cons, hC, hβCD.2]; rfl⟩
  | redundance C ω deriv =>
      refine ⟨hval.1, fun α hα => ?_⟩
      obtain ⟨β, hβα, hβCD⟩ := hval.2 α hα
      cases hC : C.eval β with
      | true =>
          refine ⟨β, hβα, ?_⟩
          rw [pbEval_append, Bool.and_eq_true] at hβCD ⊢
          exact ⟨hβCD.1, by rw [pbEval_cons, hC, hβCD.2]; rfl⟩
      | false =>
          have hprem : pbEval (cfg₁.core ++ cfg₁.derived ++ [cpNeg C]) β = true := by
            rw [pbEval_append, hβCD, pbEval_cons, pbEval_nil, cpNeg_eval, hC]; rfl
          have hres := deriv.sound hprem
          rw [pbEval_append, Bool.and_eq_true, PBSubst.applyPB_eval,
            cfg₁.orderPullback_eval] at hres
          refine ⟨ω.applyAssign β, cfg₁.orderProof.trans cfg₁.orderVars hres.2 hβα, ?_⟩
          have h1 := hres.1
          rw [pbEval_append, Bool.and_eq_true, pbEval_cons, pbEval_nil, Bool.and_true] at h1
          rw [pbEval_append, Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1.1, by rw [pbEval_cons, h1.2, h1.1.2]; rfl⟩
  | deletionDerived D' hsub =>
      refine ⟨hval.1, fun α hα => ?_⟩
      obtain ⟨β, hβα, hβCD⟩ := hval.2 α hα
      rw [pbEval_append, Bool.and_eq_true] at hβCD
      refine ⟨β, hβα, ?_⟩
      rw [pbEval_append, Bool.and_eq_true]
      refine ⟨hβCD.1, (pbEval_eq_true_iff D' β).mpr fun c hc =>
        (pbEval_eq_true_iff cfg₁.derived β).mp hβCD.2 c (hsub c hc)⟩
  | deletionCore C_del C' D' ω hD hC_sub hC'_sub deriv =>
      have hC'_sat : PBSatisfiable C' := by
        obtain ⟨α, hα⟩ := hval.1
        exact ⟨α, (pbEval_eq_true_iff C' α).mpr fun c hc =>
          (pbEval_eq_true_iff cfg₁.core α).mp hα c (hC'_sub c hc)⟩
      refine ⟨hC'_sat, fun α hα => ?_⟩
      have hα_to_core : ∃ α', cfg₁.rel α' α ∧ pbEval cfg₁.core α' = true := by
        cases hCdel : C_del.eval α with
        | true =>
            refine ⟨α, cfg₁.orderProof.refl cfg₁.orderVars α,
              (pbEval_eq_true_iff cfg₁.core α).mpr fun c hc => ?_⟩
            rcases hC_sub c hc with rfl | hc'
            · exact hCdel
            · exact (pbEval_eq_true_iff C' α).mp hα c hc'
        | false =>
            have hprem : pbEval (C' ++ [cpNeg C_del]) α = true := by
              rw [pbEval_append, hα, pbEval_cons, pbEval_nil, cpNeg_eval, hCdel]; rfl
            have hres := deriv.sound hprem
            rw [pbEval_append, Bool.and_eq_true, PBSubst.applyPB_eval,
              cfg₁.orderPullback_eval] at hres
            have h1 := hres.1
            rw [pbEval_append, Bool.and_eq_true, pbEval_cons, pbEval_nil, Bool.and_true] at h1
            refine ⟨ω.applyAssign α, hres.2, (pbEval_eq_true_iff cfg₁.core _).mpr fun c hc => ?_⟩
            rcases hC_sub c hc with rfl | hc'
            · exact h1.2
            · exact (pbEval_eq_true_iff C' _).mp h1.1 c hc'
      obtain ⟨α', hα'α, hα'core⟩ := hα_to_core
      obtain ⟨β, hβα', hβCD⟩ := hval.2 α' hα'core
      rw [pbEval_append, Bool.and_eq_true] at hβCD
      refine ⟨β, cfg₁.orderProof.trans cfg₁.orderVars hβα' hα'α, ?_⟩
      rw [pbEval_append, Bool.and_eq_true]
      exact ⟨(pbEval_eq_true_iff C' β).mpr fun c hc =>
               (pbEval_eq_true_iff cfg₁.core β).mp hβCD.1 c (hC'_sub c hc),
             (pbEval_eq_true_iff D' β).mpr fun c hc =>
               (pbEval_eq_true_iff cfg₁.derived β).mp hβCD.2 c (hD c hc)⟩
  | transfer C' hsub1 hsub2 =>
      have hC'_sat : PBSatisfiable C' := by
        obtain ⟨α, hα⟩ := hval.1
        obtain ⟨β, _, hβCD⟩ := hval.2 α hα
        exact ⟨β, (pbEval_eq_true_iff C' β).mpr fun c hc =>
          (pbEval_eq_true_iff (cfg₁.core ++ cfg₁.derived) β).mp hβCD c (hsub2 c hc)⟩
      refine ⟨hC'_sat, fun α hα => ?_⟩
      have hα_core : pbEval cfg₁.core α = true :=
        (pbEval_eq_true_iff cfg₁.core α).mpr fun c hc =>
          (pbEval_eq_true_iff C' α).mp hα c (hsub1 c hc)
      obtain ⟨β, hβα, hβCD⟩ := hval.2 α hα_core
      refine ⟨β, hβα, ?_⟩
      rw [pbEval_append, Bool.and_eq_true] at hβCD ⊢
      exact ⟨(pbEval_eq_true_iff C' β).mpr fun c hc =>
        (pbEval_eq_true_iff (cfg₁.core ++ cfg₁.derived) β).mp
          (by rw [pbEval_append, hβCD.1, hβCD.2]; rfl) c (hsub2 c hc), hβCD.2⟩
  | dominance C ω derivDom derivStrict =>
      refine ⟨hval.1, fun α hα => ?_⟩
      by_contra hno
      let S : Assignment n → Prop := fun a =>
        pbEval cfg₁.core a = true ∧
        ¬∃ β : Assignment n, cfg₁.rel β a ∧ pbEval (cfg₁.core ++ (C :: cfg₁.derived)) β = true
      have hαS : S α := ⟨hα, hno⟩
      obtain ⟨m, hmS, hmin⟩ := exists_minimal_in_fin_preorder cfg₁.rel
        (fun a b c h1 h2 => cfg₁.orderProof.trans cfg₁.orderVars h1 h2) S ⟨α, hαS⟩
      obtain ⟨β₁, hβ₁m, hβ₁CD⟩ := hval.2 m hmS.1
      have hC_false : C.eval β₁ = false := by
        cases hC : C.eval β₁ with
        | false => rfl
        | true =>
            exfalso
            apply hmS.2
            refine ⟨β₁, hβ₁m, ?_⟩
            rw [pbEval_append, Bool.and_eq_true] at hβ₁CD ⊢
            exact ⟨hβ₁CD.1, by rw [pbEval_cons, hC, hβ₁CD.2]; rfl⟩
      have hprem1 : pbEval (cfg₁.core ++ cfg₁.derived ++ [cpNeg C]) β₁ = true := by
        rw [pbEval_append, hβ₁CD, pbEval_cons, pbEval_nil, cpNeg_eval, hC_false]; rfl
      have hres1 := derivDom.sound hprem1
      rw [pbEval_append, Bool.and_eq_true, PBSubst.applyPB_eval,
        cfg₁.orderPullback_eval] at hres1
      let β₂ := ω.applyAssign β₁
      have hβ₂_le_β₁ : cfg₁.rel β₂ β₁ := hres1.2
      have hβ₁_nle_β₂ : ¬cfg₁.rel β₁ β₂ := by
        intro hle
        have hprem2 : pbEval (cfg₁.core ++ cfg₁.derived ++ [cpNeg C] ++ cfg₁.orderPushforward ω) β₁ = true := by
          rw [pbEval_append, hprem1, (cfg₁.orderPushforward_eval ω β₁).mpr hle]; rfl
        have hcontra := derivStrict.sound hprem2
        simp [cpContra_eval] at hcontra
      have hβ₂_le_m : cfg₁.rel β₂ m := cfg₁.orderProof.trans cfg₁.orderVars hβ₂_le_β₁ hβ₁m
      have hm_nle_β₂ : ¬cfg₁.rel m β₂ := fun hmb =>
        hβ₁_nle_β₂ (cfg₁.orderProof.trans cfg₁.orderVars hβ₁m hmb)
      have hβ₂_notS : ¬S β₂ := fun hS => hm_nle_β₂ (hmin β₂ hS hβ₂_le_m)
      have hβ₂_dom : ∃ γ : Assignment n, cfg₁.rel γ β₂ ∧
          pbEval (cfg₁.core ++ (C :: cfg₁.derived)) γ = true := by
        by_contra hnone
        exact hβ₂_notS ⟨hres1.1, hnone⟩
      obtain ⟨γ, hγβ₂, hγCDC⟩ := hβ₂_dom
      exact hmS.2 ⟨γ, cfg₁.orderProof.trans cfg₁.orderVars hγβ₂ hβ₂_le_m, hγCDC⟩
  | orderChange hD k' O' hO' z' =>
      refine ⟨hval.1, fun α hα => ⟨α, hO'.refl z' α, ?_⟩⟩
      simpa using hα

/-- Multi-step dominance derivation chain from configuration `cfg₁` to `cfg₂`. -/
inductive DomChain {n : Nat} : DomConfig n → DomConfig n → Type where
  | nil (cfg : DomConfig n) : DomChain cfg cfg
  | cons {c₁ c₂ c₃ : DomConfig n} (step : DomStep c₁ c₂) (rest : DomChain c₂ c₃) :
      DomChain c₁ c₃

/-- Total size of a `DomChain`. -/
def DomChain.size {n : Nat} {c₁ c₂ : DomConfig n} : DomChain c₁ c₂ → Nat
  | .nil _ => 1
  | .cons step rest => step.size + rest.size

/-- Append two dominance derivation chains. -/
def DomChain.append {n : Nat} {c₁ c₂ c₃ : DomConfig n} :
    DomChain c₁ c₂ → DomChain c₂ c₃ → DomChain c₁ c₃
  | .nil _, ch₂ => ch₂
  | .cons step rest, ch₂ => .cons step (rest.append ch₂)

/-- Size of `DomChain.append`. -/
theorem DomChain.append_size {n : Nat} {c₁ c₂ c₃ : DomConfig n}
    (ch₁ : DomChain c₁ c₂) (ch₂ : DomChain c₂ c₃) :
    (ch₁.append ch₂).size ≤ ch₁.size + ch₂.size := by
  induction ch₁ with
  | nil _ => dsimp only [DomChain.append, DomChain.size]; omega
  | cons step rest ih =>
      dsimp only [DomChain.append, DomChain.size]
      have h := ih ch₂
      omega

/-- Validity preservation along any `DomChain`. -/
theorem DomChain.preserves_valid {n : Nat} {c₁ c₂ : DomConfig n}
    (ch : DomChain c₁ c₂) (hval : c₁.Valid) : c₂.Valid := by
  induction ch with
  | nil _ => exact hval
  | cons step _ ih => exact ih (step.preserves_valid hval)

/-- Predicate stating that every configuration along a `DomChain` uses either the trivial order
or a multilinear `LinearOrderSpec` (`KT '24 §3.2`). -/
def DomStep.IsLinear {n : Nat} {c₁ c₂ : DomConfig n} : DomStep c₁ c₂ → Prop
  | .orderChange _ _ k' O' _ _ =>
      (∃ h : k' = 0, O' = h ▸ trivialPreorder) ∨ (∃ f : LinearOrderSpec k', O' = f.toPreorder)
  | _ => True

/-- Every step in a `DomChain` is linear (`LinDom` restriction). -/
def DomChain.IsLinear {n : Nat} {c₁ c₂ : DomConfig n} : DomChain c₁ c₂ → Prop
  | .nil _ => True
  | .cons step rest => step.IsLinear ∧ rest.IsLinear

/-- Weak Linear Dominance restriction (`KT '24 §8.1`): `IsLinear` AND every dominance step has
`c₁.derived = []` (derived set empty). -/
def DomStep.IsWeakLinear {n : Nat} {c₁ c₂ : DomConfig n} : DomStep c₁ c₂ → Prop
  | .dominance _ _ _ _ _ => c₁.derived = []
  | .orderChange _ _ k' O' _ _ =>
      (∃ h : k' = 0, O' = h ▸ trivialPreorder) ∨ (∃ f : LinearOrderSpec k', O' = f.toPreorder)
  | _ => True

/-- Every step in a `DomChain` obeys `WeakLinDom`. -/
def DomChain.IsWeakLinear {n : Nat} {c₁ c₂ : DomConfig n} : DomChain c₁ c₂ → Prop
  | .nil _ => True
  | .cons step rest => step.IsWeakLinear ∧ rest.IsWeakLinear

/-- Lift a pseudo-Boolean inequality `C` on `n` variables into `n + k` variables with zero
coefficients on the `k` fresh variables. -/
def liftCPLineq {n : Nat} (k : Nat) (C : CPLineq n) : CPLineq (n + k) :=
  ⟨fun v => if h : v.val < n then C.coeffs ⟨v.val, h⟩ else 0, C.rhs⟩

/-- Lift a pseudo-Boolean formula `F` on `n` variables into `n + k` variables. -/
def liftPB {n : Nat} (k : Nat) (F : PBFormula n) : PBFormula (n + k) :=
  F.map (liftCPLineq k)

/-- Lifting a `CPLineq` preserves its linear LHS on the base `n` variables. -/
theorem liftCPLineq_lhs {n : Nat} (k : Nat) (C : CPLineq n) (a : Assignment (n + k)) :
    (liftCPLineq k C).lhs a = C.lhs (fun i => a (Fin.castAdd k i)) := by
  dsimp only [CPLineq.lhs, liftCPLineq]
  rw [finRange_split n k, intSum_append]
  have h1 : intSum ((List.finRange n).map (Fin.castAdd k))
      (fun i => if a i then (if h : i.val < n then C.coeffs ⟨i.val, h⟩ else 0) else 0) =
      intSum (List.finRange n) (fun i => if a (Fin.castAdd k i) then C.coeffs i else 0) := by
    rw [intSum_map]
    refine intSum_congr fun i _ => ?_
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
  have h2 : intSum ((List.finRange k).map (Fin.natAdd n))
      (fun i => if a i then (if h : i.val < n then C.coeffs ⟨i.val, h⟩ else 0) else 0) = 0 := by
    rw [intSum_map]
    exact intSum_zero_of_forall fun j _ => by
      simp
  rw [h1, h2, Int.add_zero]

/-- Lifting a `PBFormula` preserves evaluation on the base `n` variables. -/
theorem liftPB_eval {n : Nat} (k : Nat) (F : PBFormula n) (a : Assignment (n + k)) :
    pbEval (liftPB k F) a = pbEval F (fun i => a (Fin.castAdd k i)) := by
  induction F with
  | nil => rfl
  | cons C rest ih =>
      simp only [liftPB, List.map_cons, pbEval, List.all_cons, CPLineq.eval, liftCPLineq_lhs]
        at ih ⊢
      have hrhs : (liftCPLineq k C).rhs = C.rhs := rfl
      rw [hrhs]
      exact congrArg (decide (C.rhs ≤ C.lhs (fun i => a (Fin.castAdd k i))) && ·) ih

/-- `liftPB k` commutes with `cnfToPB` and `liftCNF k`. -/
theorem liftPB_cnfToPB {n : Nat} (k : Nat) (F : CNF n) :
    liftPB k (cnfToPB F) = cnfToPB (liftCNF k F) := by
  induction F with
  | nil => rfl
  | cons c rest ih =>
      simp only [liftPB, cnfToPB, liftCNF, List.map_cons] at ih ⊢
      refine congrArg₂ List.cons ?_ ih
      dsimp only [liftCPLineq, clauseToCPLineq, liftClause]
      congr 1
      · funext v
        by_cases hv : v.val < n
        · simp only [hv, ↓reduceDIte]
          induction c with
          | nil => rfl
          | cons l ls ihl =>
              simp only [List.map_cons, intSum_cons, liftLit] at ihl ⊢
              rw [ihl]; congr 1
              have h1 : (Fin.castAdd k l.var == v) = (l.var == ⟨v.val, hv⟩) := by
                cases h : (l.var == ⟨v.val, hv⟩) with
                | true =>
                    have heq : l.var = ⟨v.val, hv⟩ := eq_of_beq h
                    have h2 : Fin.castAdd k l.var = v := Fin.ext (by simp [heq])
                    exact beq_iff_eq.mpr h2
                | false =>
                    apply Bool.eq_false_iff.mpr; intro h2
                    have heq : Fin.castAdd k l.var = v := eq_of_beq h2
                    have h3 : l.var = ⟨v.val, hv⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
                    rw [beq_iff_eq.mpr h3] at h; cases h
              rw [h1]
        · simp only [hv, ↓reduceDIte]
          symm
          induction c with
          | nil => rfl
          | cons l ls ihl =>
              simp only [List.map_cons, intSum_cons, liftLit, ihl, Int.add_zero]
              have hne : (Fin.castAdd k l.var == v) = false := by
                apply Bool.eq_false_iff.mpr; intro h2
                have heq : Fin.castAdd k l.var = v := eq_of_beq h2
                have : l.var.val = v.val := by simpa using congrArg Fin.val heq
                omega
              simp [hne]
      · congr 1
        induction c with
        | nil => rfl
        | cons l ls ihl => simp only [List.map_cons, intSum_cons, liftLit, ihl]

/-- Full **Dominance (`Dom`)** refutation of a PB formula `F` (`KT '24 §3.1`, `BGMN '23`),
allowing `extVars` fresh auxiliary variables (`liftPB extVars F`). -/
structure DomRefutation {n : Nat} (F : PBFormula n) : Type where
  extVars : Nat
  finalCfg : DomConfig (n + extVars)
  chain : DomChain (DomConfig.init (liftPB extVars F)) finalCfg
  hasContra : cpContra (n + extVars) ∈ finalCfg.core ∨ cpContra (n + extVars) ∈ finalCfg.derived

/-- Total size of a `DomRefutation` (`extVars + chain.size`). -/
def DomRefutation.size {n : Nat} {F : PBFormula n} (π : DomRefutation F) : Nat :=
  π.extVars + π.chain.size

/-- **Linear Dominance (`LinDom`)** refutation of a PB formula `F` (`KT '24 §3.2`). -/
structure LinDomRefutation {n : Nat} (F : PBFormula n) : Type where
  ref : DomRefutation F
  isLinear : ref.chain.IsLinear

/-- **Weak Linear Dominance (`WeakLinDom`)** refutation of a PB formula `F` (`KT '24 §8.1`). -/
structure WeakLinDomRefutation {n : Nat} (F : PBFormula n) : Type where
  ref : DomRefutation F
  isWeakLinear : ref.chain.IsWeakLinear

/-- Unconditional soundness of `DomRefutation`. -/
theorem domRefutation_sound {n : Nat} {F : PBFormula n} (π : DomRefutation F) :
    PBUnsatisfiable F := by
  intro a
  cases hF : pbEval F a with
  | false => rfl
  | true =>
      exfalso
      let a' : Assignment (n + π.extVars) := fun v => if h : v.val < n then a ⟨v.val, h⟩ else false
      have hF' : pbEval (liftPB π.extVars F) a' = true := by
        rw [liftPB_eval]
        have hbase : (fun i : Fin n => a' (Fin.castAdd π.extVars i)) = a := by
          funext i; dsimp only [a', Fin.val_castAdd]; rw [dite_eq_left i.isLt]
        rw [hbase]; exact hF
      have hv := π.chain.preserves_valid (DomConfig.init_valid ⟨a', hF'⟩)
      exact DomConfig.not_valid_of_contra π.hasContra hv

/-- Unconditional soundness of `LinDomRefutation`. -/
theorem linDomRefutation_sound {n : Nat} {F : PBFormula n} (π : LinDomRefutation F) :
    PBUnsatisfiable F :=
  domRefutation_sound π.ref

/-- Unconditional soundness of `WeakLinDomRefutation`. -/
theorem weakLinDomRefutation_sound {n : Nat} {F : PBFormula n} (π : WeakLinDomRefutation F) :
    PBUnsatisfiable F :=
  domRefutation_sound π.ref

/-- Full Dominance proof system packaged as a `CNFProofSystem` over `cnfToPB`. -/
def domSystem : CNFProofSystem where
  Proof := fun cnf => DomRefutation (cnfToPB cnf)
  size := fun π => π.size
  sound := fun π => (cnfToPB_unsat_iff _).mp (domRefutation_sound π)

/-- Linear Dominance proof system (`LinDom`) packaged as a `CNFProofSystem`. -/
def linDomSystem : CNFProofSystem where
  Proof := fun cnf => LinDomRefutation (cnfToPB cnf)
  size := fun π => π.ref.size
  sound := fun π => (cnfToPB_unsat_iff _).mp (linDomRefutation_sound π)

/-- Weak Linear Dominance proof system (`WeakLinDom`) packaged as a `CNFProofSystem`. -/
def weakLinDomSystem : CNFProofSystem where
  Proof := fun cnf => WeakLinDomRefutation (cnfToPB cnf)
  size := fun π => π.ref.size
  sound := fun π => (cnfToPB_unsat_iff _).mp (weakLinDomRefutation_sound π)

/-- **`BGMN '23 Example 15` (Necessity of Guarded Core Deletion):**
For the satisfiable 1-variable formula `F = {p ≥ 1}` with linear order `f(p) = p` (`0 ≺ 1`),
if one deletes `p ≥ 1` unchecked from `C₁ = {p ≥ 1}` while retaining `D₁ = {p ≥ 1}`, then the
resulting invalid configuration `(∅, {p ≥ 1}, f, (p))` satisfies BOTH dominance premises for
deriving `¬(p ≥ 1)` (`-p ≥ 0`) with witness `ω = {p ↦ 0}`, yielding `0 ≥ 1` from a satisfiable
formula. This constructively demonstrates why `DomStep.deletionCore` requires a redundance check
and `DomStep.orderChange` requires `D = ∅`. -/
theorem uncheckedDeletion_unsound_example :
    let pPos : CPLineq 1 := ⟨fun _ => 1, 1⟩
    let pNeg : CPLineq 1 := cpNeg pPos
    let f : LinearOrderSpec 1 := ⟨fun _ => 1⟩
    let badCfg : DomConfig 1 := ⟨[], [pPos], 1, f.toPreorder, f.cpPreorderProof, fun i => i⟩
    let ω : PBSubst 1 := fun _ => .ofBool false
    PBSatisfiable [pPos] ∧
    ¬badCfg.Valid ∧
    (∀ a : Assignment 1, pbEval (badCfg.core ++ badCfg.derived ++ [cpNeg pNeg]) a = true →
      pbEval (ω.applyPB badCfg.core ++ badCfg.orderPullback ω) a = true) ∧
    (∀ a : Assignment 1,
      pbEval (badCfg.core ++ badCfg.derived ++ [cpNeg pNeg] ++ badCfg.orderPushforward ω) a = true →
      (cpContra 1).eval a = true) ∧
    PBUnsatisfiable (pNeg :: badCfg.derived) := by
  dsimp only
  let pPos : CPLineq 1 := ⟨fun _ => 1, 1⟩
  let pNeg : CPLineq 1 := cpNeg pPos
  let f : LinearOrderSpec 1 := ⟨fun _ => 1⟩
  let badCfg : DomConfig 1 := ⟨[], [pPos], 1, f.toPreorder, f.cpPreorderProof, fun i => i⟩
  let ω : PBSubst 1 := fun _ => .ofBool false
  have hpPos_eval : ∀ a : Assignment 1, pPos.eval a = a 0 := by
    intro a; dsimp only [pPos, CPLineq.eval, CPLineq.lhs]
    cases h : a 0 <;> simp [List.finRange_succ, intSum, h]
  refine ⟨⟨fun _ => true, by rw [pbEval_cons, pbEval_nil, hpPos_eval]; rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, hdom⟩
    obtain ⟨β, hβ0, hβD⟩ := hdom (fun _ => false) rfl
    have hle := (f.toPreorder_rel_iff (fun i => i) β (fun _ => false)).mp hβ0
    have hD : pPos.eval β = true := by
      dsimp only [badCfg] at hβD
      simpa [pbEval] using hβD
    rw [hpPos_eval] at hD
    have hev1 : f.eval (fun i => β i) = 1 := by
      dsimp only [f, LinearOrderSpec.eval]
      simp [List.finRange_succ, intSum, hD]
    have hev0 : f.eval (fun _ => false) = 0 := by
      dsimp only [f, LinearOrderSpec.eval]
      simp [List.finRange_succ, intSum]
    omega
  · intro a ha
    have h1 : pPos.eval a = true := by
      rw [pbEval_append, pbEval_append, pbEval_nil, Bool.true_and, pbEval_cons, pbEval_nil,
        Bool.and_true, Bool.and_eq_true] at ha
      exact ha.1
    rw [hpPos_eval] at h1
    rw [pbEval_append, Bool.and_eq_true]
    refine ⟨rfl, (badCfg.orderPullback_eval ω a).mpr ?_⟩
    rw [show badCfg.rel (ω.applyAssign a) a ↔ f.eval (fun i => ω.applyAssign a i) ≤ f.eval (fun i => a i)
      from f.toPreorder_rel_iff (fun i => i) (ω.applyAssign a) a]
    have hL : f.eval (fun i => ω.applyAssign a i) = 0 := by
      dsimp only [f, LinearOrderSpec.eval, PBSubst.applyAssign, ω, SubstTarget.eval]
      simp [List.finRange_succ, intSum]
    have hR : f.eval (fun i => a i) = 1 := by
      dsimp only [f, LinearOrderSpec.eval]
      simp [List.finRange_succ, intSum, h1]
    omega
  · intro a ha
    exfalso
    rw [pbEval_append, Bool.and_eq_true] at ha
    have h1 : pPos.eval a = true := by
      have ha1 := ha.1
      rw [pbEval_append, pbEval_append, pbEval_nil, Bool.true_and, pbEval_cons, pbEval_nil,
        Bool.and_true, Bool.and_eq_true] at ha1
      exact ha1.1
    rw [hpPos_eval] at h1
    have hle := (f.toPreorder_rel_iff (fun i => i) a (ω.applyAssign a)).mp
      ((badCfg.orderPushforward_eval ω a).mp ha.2)
    have hL : f.eval (fun i => a i) = 1 := by
      dsimp only [f, LinearOrderSpec.eval]
      simp [List.finRange_succ, intSum, h1]
    have hR : f.eval (fun i => ω.applyAssign a i) = 0 := by
      dsimp only [f, LinearOrderSpec.eval, PBSubst.applyAssign, ω, SubstTarget.eval]
      simp [List.finRange_succ, intSum]
    omega
  · intro a
    rw [pbEval_cons, pbEval_cons, pbEval_nil, Bool.and_true, cpNeg_eval]
    cases pPos.eval a <;> rfl

/-! ## Section 5: Static Symmetry-Breaking Systems (`Q`, `Q_k`, `Q_1`, `Q_2`; `KT '24 §1, §8.2`) -/

/-- A substitution `ω` is a symmetry of CNF `Γ` (`KT '24 Definition 1`) iff `Γ↾ω` and `Γ` have
the exact same set of clauses (`∀ c, c ∈ ω.applyCNF Γ ↔ c ∈ Γ`). -/
def IsSymmetry {n : Nat} (Γ : CNF n) (ω : PBSubst n) : Prop :=
  ∀ c : Clause n, c ∈ ω.applyCNF Γ ↔ c ∈ Γ

/-- Every symmetry `ω` of `Γ` preserves satisfaction: `Γ.eval (a ◦ ω) = Γ.eval a`. -/
theorem IsSymmetry.eval_applyAssign {n : Nat} {Γ : CNF n} {ω : PBSubst n}
    (hsym : IsSymmetry Γ ω) (a : Assignment n) :
    Γ.eval (ω.applyAssign a) = Γ.eval a := by
  rw [← ω.eval_applyCNF]
  cases h : Γ.eval a with
  | true =>
      rw [CNF.eval_eq_true_iff] at h ⊢
      intro c hc; exact h c ((hsym c).mp hc)
  | false =>
      cases h2 : (ω.applyCNF Γ).eval a with
      | false => rfl
      | true =>
          exfalso
          have htrue : Γ.eval a = true :=
            (CNF.eval_eq_true_iff Γ a).mpr fun c hc =>
              (CNF.eval_eq_true_iff (ω.applyCNF Γ) a).mp h2 c ((hsym c).mpr hc)
          rw [htrue] at h; cases h

/-- Natural-number value of a Boolean assignment `a : Assignment n` in MSB-first lexicographic
order: `lexVal a = ∑_{i=0}^{n-1} 2^{n-1-i} · [a i]`. -/
def lexVal {n : Nat} (a : Assignment n) : Nat :=
  ((List.finRange n).map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum

/-- `lexOrderSpec n` evaluates to `(lexVal a : Int)`. -/
theorem lexOrderSpec_eval_eq_lexVal {n : Nat} (a : Assignment n) :
    (lexOrderSpec n).eval a = (lexVal a : Int) := by
  dsimp only [lexOrderSpec, LinearOrderSpec.eval, lexVal]
  induction (List.finRange n) with
  | nil => rfl
  | cons i rest ih =>
      rw [intSum_cons, List.map_cons, List.sum_cons, Int.natCast_add, ih]
      cases a i <;> simp

/-- Every `n`-bit assignment satisfies `lexVal a < 2^n`. -/
theorem lexVal_lt_two_pow {n : Nat} (a : Assignment n) : lexVal a < 2 ^ n := by
  have hbound : ∀ (xs : List (Fin n)) (k : Nat),
      xs.Nodup → (∀ i ∈ xs, n - 1 - i.val < k) →
      (xs.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum < 2 ^ k := by
    intro xs k
    induction k generalizing xs with
    | zero =>
        intro _ hall
        cases xs with
        | nil => simp
        | cons x _ => exact False.elim (Nat.not_lt_zero _ (hall x List.mem_cons_self))
    | succ k ih =>
        intro hnd hall
        let top := xs.filter fun i => decide (n - 1 - i.val = k)
        let low := xs.filter fun i => decide (n - 1 - i.val < k)
        have hpart : (xs.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum =
            (top.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum +
            (low.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum := by
          clear ih
          induction xs with
          | nil => rfl
          | cons x rest ihr =>
              have hx := hall x List.mem_cons_self
              have hrest : ∀ i ∈ rest, n - 1 - i.val < k + 1 :=
                fun i hi => hall i (List.mem_cons_of_mem _ hi)
              have hih := ihr (List.nodup_cons.mp hnd).2 hrest
              dsimp only [top, low] at hih ⊢
              by_cases heq : n - 1 - x.val = k
              · simp [heq, hih]; omega
              · have hlt : n - 1 - x.val < k := by omega
                simp [heq, hlt, hih]; omega
        have htop_len : top.length ≤ 1 := by
          have hnd_top : top.Nodup := hnd.filter _
          cases htop : top with
          | nil => simp
          | cons u rest =>
              cases rest with
              | nil => simp
              | cons v _ =>
                  exfalso
                  rw [htop, List.nodup_cons] at hnd_top
                  have hmu : u ∈ top := by rw [htop]; exact List.mem_cons_self
                  have hmv : v ∈ top := by rw [htop]; exact List.mem_cons_of_mem _ List.mem_cons_self
                  have hu : n - 1 - u.val = k := of_decide_eq_true (List.mem_filter.mp hmu).2
                  have hv : n - 1 - v.val = k := of_decide_eq_true (List.mem_filter.mp hmv).2
                  have huv : u = v := Fin.ext (by omega)
                  exact hnd_top.1 (huv ▸ List.mem_cons_self)
        have htop_sum : (top.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum ≤ 2 ^ k := by
          cases htop : top with
          | nil => simp
          | cons u rest =>
              cases rest with
              | nil =>
                  have hmu : u ∈ top := by rw [htop]; exact List.mem_cons_self
                  have hu : n - 1 - u.val = k := of_decide_eq_true (List.mem_filter.mp hmu).2
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    Nat.add_zero, hu]
                  cases a u <;> simp
              | cons _ _ => rw [htop] at htop_len; simp at htop_len
        have hlow_sum : (low.map fun i => if a i then 2 ^ (n - 1 - i.val) else 0).sum < 2 ^ k :=
          ih low (hnd.filter _) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
        rw [hpart, Nat.pow_succ]
        omega
  exact hbound (List.finRange n) n (List.nodup_finRange n) fun i _ => by omega

/-- **Proposition 2 (`KT '24 §1`):** Every satisfiable CNF `Γ` has a lexicographically minimal
satisfying assignment `α`, which simultaneously satisfies `lexVal α ≤ lexVal (α ◦ ω)` for EVERY
symmetry `ω` of `Γ`. -/
theorem exists_lex_minimal_sat {n : Nat} {Γ : CNF n} (hsat : ∃ a : Assignment n, Γ.eval a = true) :
    ∃ α : Assignment n, Γ.eval α = true ∧
      ∀ ω : PBSubst n, IsSymmetry Γ ω → lexVal α ≤ lexVal (ω.applyAssign α) := by
  classical
  let f := lexOrderSpec n
  obtain ⟨α, hα, hmin⟩ := exists_minimal_in_fin_preorder (fun a b => lexVal a ≤ lexVal b)
    (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) (fun a => Γ.eval a = true) hsat
  refine ⟨α, hα, fun ω hsym => ?_⟩
  have hω : Γ.eval (ω.applyAssign α) = true := by rw [hsym.eval_applyAssign, hα]
  by_cases hle : lexVal (ω.applyAssign α) ≤ lexVal α
  · exact hmin (ω.applyAssign α) hω hle
  · omega

/-- A lex-leader CNF constraint gadget `[z ≤_lex z↾ω]` over `n` base variables and `aux` fresh
auxiliary variables: any base assignment `α` extends to satisfy the gadget iff
`lexVal α ≤ lexVal (α ◦ ω)`. -/
structure LexLeaderGadget (n : Nat) (ω : PBSubst n) : Type where
  auxVars : Nat
  clauses : CNF (n + auxVars)
  sound_complete : ∀ α : Assignment n,
    (∃ β : Assignment (n + auxVars),
      (∀ i : Fin n, β (Fin.castAdd auxVars i) = α i) ∧ clauses.eval β = true) ↔
    lexVal α ≤ lexVal (ω.applyAssign α)

/-- Lift a `LexLeaderGadget`'s clauses into a larger variable space `n + totalAux` at offset `off`. -/
def liftGadgetClauses {n aux totalAux : Nat} (off : Nat) (h : off + aux ≤ totalAux)
    (cs : CNF (n + aux)) : CNF (n + totalAux) :=
  cs.map fun c => c.map fun l =>
    if hl : l.var.val < n then ⟨⟨l.var.val, by omega⟩, l.sign⟩
    else ⟨⟨n + off + (l.var.val - n), by omega⟩, l.sign⟩

/-- Combine `Γ` with a list of lex-leader gadgets using disjoint auxiliary variable blocks. -/
def combineSymGadgets {n : Nat} (Γ : CNF n) :
    (gs : List (Σ ω : PBSubst n, LexLeaderGadget n ω)) →
    Σ totalAux : Nat, CNF (n + totalAux)
  | [] => ⟨0, liftCNF 0 Γ⟩
  | ⟨_, g⟩ :: rest =>
      let ⟨restAux, restCNF⟩ := combineSymGadgets Γ rest
      ⟨g.auxVars + restAux,
        liftGadgetClauses (totalAux := g.auxVars + restAux) 0
          (by omega) g.clauses ++
        (restCNF.map fun c => c.map fun l =>
          if hl : l.var.val < n then
            Lit.mk (n := n + (g.auxVars + restAux)) ⟨l.var.val, by omega⟩ l.sign
          else
            Lit.mk (n := n + (g.auxVars + restAux))
              ⟨n + g.auxVars + (l.var.val - n), by have := l.var.isLt; omega⟩ l.sign)⟩

/-- Static symmetry-breaking proof system **`Q`** (`KT '24 §8.2`), parameterized by an optional
cap `maxSyms : Option Nat` on the number of symmetries (`none` = full `Q`, `some 1` = `Q_1`,
`some 2` = `Q_2`). -/
structure QRefutation (maxSyms : Option Nat) {n : Nat} (Γ : CNF n) : Type where
  gadgets : List (Σ ω : PBSubst n, LexLeaderGadget n ω)
  allSym : ∀ p ∈ gadgets, IsSymmetry Γ p.1
  cardBound : match maxSyms with | none => True | some k => gadgets.length ≤ k
  erRef : ERProof (combineSymGadgets Γ gadgets).2

private theorem liftGadgetClauses_eval {n aux totalAux : Nat} (off : Nat) (h : off + aux ≤ totalAux)
    (cs : CNF (n + aux)) (a : Assignment (n + totalAux)) :
    (liftGadgetClauses off h cs).eval a =
      cs.eval (fun v => if hv : v.val < n then a ⟨v.val, by omega⟩
                        else a ⟨n + off + (v.val - n), by omega⟩) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [liftGadgetClauses, List.map_cons, CNF.eval, List.all_cons] at ih ⊢
      refine congrArg₂ (· && ·) ?_ ih
      induction c with
      | nil => rfl
      | cons l ls ihl =>
          simp only [List.map_cons, Clause.eval_cons]
          refine congrArg₂ (· || ·) ?_ ihl
          by_cases hl : l.var.val < n
          · simp [hl, Lit.eval]
          · simp [hl, Lit.eval]

private theorem cnf_eval_append {n : Nat} (F G : CNF n) (a : Assignment n) :
    (F ++ G).eval a = (F.eval a && G.eval a) := by
  simp [CNF.eval, List.all_append]

private theorem combineSymGadgets_sat {n : Nat} {Γ : CNF n} {α : Assignment n}
    (hΓ : Γ.eval α = true)
    (gs : List (Σ ω : PBSubst n, LexLeaderGadget n ω))
    (hle : ∀ p ∈ gs, lexVal α ≤ lexVal (p.1.applyAssign α)) :
    ∃ β : Assignment (n + (combineSymGadgets Γ gs).1),
      (∀ i : Fin n, β (Fin.castAdd _ i) = α i) ∧
      (combineSymGadgets Γ gs).2.eval β = true := by
  induction gs with
  | nil =>
      dsimp only [combineSymGadgets]
      refine ⟨fun i => α ⟨i.val, by omega⟩, fun i => rfl, ?_⟩
      have hl := liftCNF_eval (k := 0) Γ (fun i : Fin (n + 0) => α ⟨i.val, by omega⟩)
      rw [hl]
      have hres : (fun i : Fin n => α ⟨(Fin.castAdd 0 i).val, by omega⟩) = α := by
        funext i; rfl
      simpa [hres] using hΓ
  | cons hd rest ih =>
      rcases hd with ⟨ω, g⟩
      obtain ⟨β_r, hβ_r_base, hβ_r_sat⟩ := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
      obtain ⟨β_g, hβ_g_base, hβ_g_sat⟩ :=
        (g.sound_complete α).mpr (hle ⟨ω, g⟩ List.mem_cons_self)
      dsimp only [combineSymGadgets]
      let β : Assignment (n + (g.auxVars + (combineSymGadgets Γ rest).1)) := fun v =>
        if h1 : v.val < n then α ⟨v.val, h1⟩
        else if h2 : v.val < n + g.auxVars then β_g ⟨v.val, h2⟩
        else β_r ⟨n + (v.val - (n + g.auxVars)), by omega⟩
      refine ⟨β, fun i => by simp [β, i.isLt], ?_⟩
      rw [cnf_eval_append, Bool.and_eq_true]
      constructor
      · rw [liftGadgetClauses_eval]
        have heq : (fun v : Fin (n + g.auxVars) =>
            if hv : v.val < n then β ⟨v.val, by omega⟩
            else β ⟨n + 0 + (v.val - n), by omega⟩) = β_g := by
          funext v
          by_cases hv : v.val < n
          · simp only [hv, ↓reduceDIte, β]
            exact (hβ_g_base ⟨v.val, hv⟩).symm
          · have h2 : n + 0 + (v.val - n) < n + g.auxVars := by omega
            have h1 : ¬(n + 0 + (v.val - n) < n) := by omega
            simp only [hv, ↓reduceDIte, β, h1, h2]
            congr 1; apply Fin.ext; dsimp only; omega
        rw [heq]; exact hβ_g_sat
      · have hmap_eval : ∀ (cs : CNF (n + (combineSymGadgets Γ rest).1)),
            CNF.eval (n := n + (g.auxVars + (combineSymGadgets Γ rest).1))
              (cs.map fun c => c.map fun l =>
                if hl : l.var.val < n then
                  Lit.mk (n := n + (g.auxVars + (combineSymGadgets Γ rest).1))
                    ⟨l.var.val, by omega⟩ l.sign
                else
                  Lit.mk (n := n + (g.auxVars + (combineSymGadgets Γ rest).1))
                    ⟨n + g.auxVars + (l.var.val - n), by have := l.var.isLt; omega⟩ l.sign) β =
            cs.eval β_r := by
          intro cs
          induction cs with
          | nil => rfl
          | cons c restc ihc =>
              simp only [List.map_cons, CNF.eval, List.all_cons] at ihc ⊢
              refine congrArg₂ (· && ·) ?_ ihc
              induction c with
              | nil => rfl
              | cons l ls ihl =>
                  simp only [List.map_cons, Clause.eval_cons]
                  refine congrArg₂ (· || ·) ?_ ihl
                  by_cases hl : l.var.val < n
                  · simp only [hl, ↓reduceDIte, Lit.eval, β]
                    have hvar : Fin.castAdd (combineSymGadgets Γ rest).fst ⟨l.var.val, hl⟩ = l.var :=
                      Fin.ext rfl
                    rw [← hβ_r_base ⟨l.var.val, hl⟩, hvar]
                  · have h1 : ¬(n + g.auxVars + (l.var.val - n) < n) := by omega
                    have h2 : ¬(n + g.auxVars + (l.var.val - n) < n + g.auxVars) := by omega
                    simp only [hl, ↓reduceDIte, Lit.eval, β, h1, h2]
                    have hidx : (⟨n + (n + g.auxVars + (l.var.val - n) - (n + g.auxVars)), by
                        have := l.var.isLt; omega⟩ :
                        Fin (n + (combineSymGadgets Γ rest).1)) = l.var := by
                      apply Fin.ext; dsimp only; omega
                    rw [hidx]
        rw [hmap_eval]; exact hβ_r_sat

/-- **Soundness of `Q`, `Q_k`, and `Q_1` (`KT '24 Propositions 2 & 22`):**
any `QRefutation maxSyms Γ` certifies `Γ.Unsatisfiable`. -/
theorem qRefutation_sound {maxSyms : Option Nat} {n : Nat} {Γ : CNF n}
    (π : QRefutation maxSyms Γ) : Γ.Unsatisfiable := by
  intro a
  cases hΓ : Γ.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨α, hα, hmin⟩ := exists_lex_minimal_sat ⟨a, hΓ⟩
      obtain ⟨β, _, hβ⟩ := combineSymGadgets_sat hα π.gadgets
        (fun p hp => hmin p.1 (π.allSym p hp))
      have hunsat := er_sound π.erRef β
      rw [hβ] at hunsat
      cases hunsat

/-- Full static symmetry-breaking proof system `Q` packaged as a `CNFProofSystem`. -/
def qSystem : CNFProofSystem where
  Proof := fun cnf => QRefutation none cnf
  size := fun π => π.erRef.size + π.gadgets.length + 1
  sound := fun π => qRefutation_sound π

/-- Single-symmetry static symmetry-breaking proof system `Q_1` packaged as a `CNFProofSystem`. -/
def q1System : CNFProofSystem where
  Proof := fun cnf => QRefutation (some 1) cnf
  size := fun π => π.erRef.size + π.gadgets.length + 1
  sound := fun π => qRefutation_sound π

/-- Two-symmetry static symmetry-breaking proof system `Q_2` packaged as a `CNFProofSystem`. -/
def q2System : CNFProofSystem where
  Proof := fun cnf => QRefutation (some 2) cnf
  size := fun π => π.erRef.size + π.gadgets.length + 1
  sound := fun π => qRefutation_sound π


/-- Rename variables in a clause via `f : Fin m → Fin n`. -/
def mapClause {m n : Nat} (f : Fin m → Fin n) (c : Clause m) : Clause n :=
  c.map fun l => ⟨f l.var, l.sign⟩

/-- Rename variables in a CNF via `f : Fin m → Fin n`. -/
def mapCNF {m n : Nat} (f : Fin m → Fin n) (F : CNF m) : CNF n :=
  F.map (mapClause f)

/-- Exact evaluation law for `mapClause`. -/
theorem mapClause_eval {m n : Nat} (f : Fin m → Fin n) (c : Clause m) (a : Assignment n) :
    (mapClause f c).eval a = c.eval (fun v => a (f v)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [mapClause, List.map_cons, Clause.eval_cons, Lit.eval] at ih ⊢
      exact congrArg ((a (f l.var) == l.sign) || ·) ih

/-- Exact evaluation law for `mapCNF`. -/
theorem mapCNF_eval {m n : Nat} (f : Fin m → Fin n) (F : CNF m) (a : Assignment n) :
    (mapCNF f F).eval a = F.eval (fun v => a (f v)) := by
  induction F with
  | nil => rfl
  | cons c rest ih =>
      simp only [mapCNF, List.map_cons, CNF.eval, List.all_cons, mapClause_eval] at ih ⊢
      exact congrArg (c.eval (fun v => a (f v)) && ·) ih


/-! ## Section 6: Bit-Adder Lexicographic CNF (`KT '24 App A.1`) & Diagonal Guard -/

/-- LSB-first natural-number value of a `k`-bit vector `a : Assignment k`:
`revLexVal a = ∑_{i=0}^{k-1} 2^i · [a i]`. -/
def revLexVal {k : Nat} (a : Assignment k) : Nat :=
  ((List.finRange k).map fun i => if a i then 2 ^ i.val else 0).sum

/-- Prefix sum `∑_{i < j} 2^i · [f i]` for `j ≤ k`. -/
def bitPrefixSum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => bitPrefixSum f j + if f j then 2 ^ j else 0

/-- `bitPrefixSum` strictly below `2^j`. -/
theorem bitPrefixSum_lt (f : Nat → Bool) (j : Nat) : bitPrefixSum f j < 2 ^ j := by
  induction j with
  | zero => simp [bitPrefixSum]
  | succ j ih =>
      simp only [bitPrefixSum, Nat.pow_succ]
      cases f j <;> simp <;> omega

/-- `bitPrefixSum` equals `revLexVal` at full width `k`. -/
theorem bitPrefixSum_eq_revLexVal {k : Nat} (a : Assignment k) :
    bitPrefixSum (fun i => if h : i < k then a ⟨i, h⟩ else false) k = revLexVal a := by
  suffices h : ∀ m (hm : m ≤ k),
      bitPrefixSum (fun i => if h : i < k then a ⟨i, h⟩ else false) m =
        ((List.finRange m).map fun i => if a ⟨i.val, by omega⟩ then 2 ^ i.val else 0).sum by
    simpa [revLexVal] using h k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hfin : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castAdd 1) ++ [⟨m, Nat.lt_succ_self m⟩] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi_lt : i < m + 1 := by simpa using h1
          simp only [List.getElem_finRange]
          by_cases hi : i < m
          · have hlt : i < ((List.finRange m).map (Fin.castAdd 1)).length := by simp [hi]
            rw [List.getElem_append_left hlt]; simp
          · have hge : ((List.finRange m).map (Fin.castAdd 1)).length ≤ i := by simp; omega
            rw [List.getElem_append_right hge]
            have heq : i - ((List.finRange m).map (Fin.castAdd 1)).length = 0 := by simp; omega
            apply Fin.ext
            simp only [heq, List.getElem_cons_zero, Fin.val_cast]
            omega
      rw [bitPrefixSum, ih (by omega), hfin, List.map_append, List.sum_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        show m < k by omega, ↓reduceDIte]
      rfl

/-- Reversing an `r`-bit assignment converts `revLexVal` into MSB-first `lexVal`. -/
theorem revLexVal_reverse_eq_lexVal {r : Nat} (a : Assignment r) :
    revLexVal (fun i : Fin r => a ⟨r - 1 - i.val, by omega⟩) = lexVal a := by
  dsimp only [revLexVal, lexVal]
  have hrev : (List.finRange r).reverse =
      (List.finRange r).map fun i => (⟨r - 1 - i.val, by omega⟩ : Fin r) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < r := by simpa using h1
      rw [List.getElem_reverse]
      simp only [List.length_finRange, List.getElem_finRange, List.getElem_map]
      apply Fin.ext; simp only [Fin.val_cast]
  have hsum_rev : ∀ xs : List Nat, xs.reverse.sum = xs.sum := List.sum_reverse
  rw [← hsum_rev, ← List.map_reverse, hrev, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  dsimp only [Function.comp_def]
  have heq : (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
  exact congrArg (fun b => if b then 2 ^ (r - 1 - i.val) else 0) (congrArg a heq)

/-- Variable index layout for the `r`-bit adder CNF `pLtCNF r` (`4 * r + 1` variables):
- `adderX r i = i` (`0 ≤ i < r`)
- `adderY r i = r + i` (`0 ≤ i < r`)
- `adderZ r i = 2 * r + i` (`0 ≤ i ≤ r`, where `z_r` is the MSB carry-out bit `z_{r+1}`)
- `adderC r i = 3 * r + 1 + i` (`0 ≤ i < r`, representing `c_{i+1}`, with boundary `c_0 = 0`). -/
def adderX (r : Nat) (i : Fin r) : Fin (4 * r + 1) := ⟨i.val, by omega⟩
/-- `y_i` variable in the `r`-bit adder layout. -/
def adderY (r : Nat) (i : Fin r) : Fin (4 * r + 1) := ⟨r + i.val, by omega⟩
/-- `z_i` variable (`0 ≤ i ≤ r`) in the `r`-bit adder layout. -/
def adderZ (r : Nat) (i : Fin (r + 1)) : Fin (4 * r + 1) := ⟨2 * r + i.val, by omega⟩
/-- Carry variable `c_{i+1}` (`0 ≤ i < r`) in the `r`-bit adder layout. -/
def adderC (r : Nat) (i : Fin r) : Fin (4 * r + 1) := ⟨3 * r + 1 + i.val, by omega⟩

/-- Exact compact CNF clauses for a single bit equation `x + z + c_in = y + 2 * c_out`
(`c_in` optional: `none` means `c_in = 0` at `i = 0`, using 7 clauses for `y = x ⊕ z` and
`c_out = x ∧ z`; `some vc` uses 10 clauses for `y = x ⊕ z ⊕ c_in` and `c_out = maj(x, z, c_in)`). -/
def bitEqClauses {N : Nat} (vx vy vz vco : Fin N) (vci : Option (Fin N)) : CNF N :=
  match vci with
  | none =>
      [[⟨vx, true⟩, ⟨vz, true⟩, ⟨vy, false⟩],
       [⟨vx, false⟩, ⟨vz, false⟩, ⟨vy, false⟩],
       [⟨vx, false⟩, ⟨vz, true⟩, ⟨vy, true⟩],
       [⟨vx, true⟩, ⟨vz, false⟩, ⟨vy, true⟩],
       [⟨vx, false⟩, ⟨vz, false⟩, ⟨vco, true⟩],
       [⟨vco, false⟩, ⟨vx, true⟩],
       [⟨vco, false⟩, ⟨vz, true⟩]]
  | some vc =>
      [[⟨vx, true⟩, ⟨vz, true⟩, ⟨vc, true⟩, ⟨vy, false⟩],
       [⟨vx, false⟩, ⟨vz, false⟩, ⟨vc, true⟩, ⟨vy, false⟩],
       [⟨vx, false⟩, ⟨vz, true⟩, ⟨vc, false⟩, ⟨vy, false⟩],
       [⟨vx, true⟩, ⟨vz, false⟩, ⟨vc, false⟩, ⟨vy, false⟩],
       [⟨vx, false⟩, ⟨vz, true⟩, ⟨vc, true⟩, ⟨vy, true⟩],
       [⟨vx, true⟩, ⟨vz, false⟩, ⟨vc, true⟩, ⟨vy, true⟩],
       [⟨vx, true⟩, ⟨vz, true⟩, ⟨vc, false⟩, ⟨vy, true⟩],
       [⟨vx, false⟩, ⟨vz, false⟩, ⟨vc, false⟩, ⟨vy, true⟩],
       [⟨vx, false⟩, ⟨vz, false⟩, ⟨vco, true⟩],
       [⟨vx, false⟩, ⟨vc, false⟩, ⟨vco, true⟩],
       [⟨vz, false⟩, ⟨vc, false⟩, ⟨vco, true⟩],
       [⟨vx, true⟩, ⟨vz, true⟩, ⟨vco, false⟩],
       [⟨vx, true⟩, ⟨vc, true⟩, ⟨vco, false⟩],
       [⟨vz, true⟩, ⟨vc, true⟩, ⟨vco, false⟩]]

/-- Exact arithmetic specification of `bitEqClauses` when `vci = none` (`c_in = 0`). -/
theorem bitEqClauses_none_eval_iff {N : Nat} (vx vy vz vco : Fin N) (a : Assignment N) :
    (bitEqClauses vx vy vz vco none).eval a = true ↔
      (if a vx then 1 else 0) + (if a vz then 1 else 0) =
      (if a vy then 1 else 0) + 2 * (if a vco then 1 else 0) := by
  dsimp only [bitEqClauses, CNF.eval, List.all_cons, List.all_nil, Clause.eval,
    List.any_cons, List.any_nil, Lit.eval]
  cases a vx <;> cases a vy <;> cases a vz <;> cases a vco <;> decide

/-- Exact arithmetic specification of `bitEqClauses` when `vci = some vc`. -/
theorem bitEqClauses_some_eval_iff {N : Nat} (vx vy vz vco vc : Fin N) (a : Assignment N) :
    (bitEqClauses vx vy vz vco (some vc)).eval a = true ↔
      (if a vx then 1 else 0) + (if a vz then 1 else 0) + (if a vc then 1 else 0) =
      (if a vy then 1 else 0) + 2 * (if a vco then 1 else 0) := by
  dsimp only [bitEqClauses, CNF.eval, List.all_cons, List.all_nil, Clause.eval,
    List.any_cons, List.any_nil, Lit.eval]
  cases a vx <;> cases a vy <;> cases a vz <;> cases a vc <;> cases a vco <;> decide

/-- Top-bit clauses encoding `z_r + c_r = 1` (for `r > 0`) or `z_0 = 1` (for `r = 0`). -/
def adderTopClauses (r : Nat) : CNF (4 * r + 1) :=
  match r with
  | 0 => [[⟨adderZ 0 ⟨0, by omega⟩, true⟩]]
  | r' + 1 =>
      let zr := adderZ (r' + 1) ⟨r' + 1, by omega⟩
      let cr := adderC (r' + 1) ⟨r', by omega⟩
      [[⟨zr, true⟩, ⟨cr, true⟩], [⟨zr, false⟩, ⟨cr, false⟩]]

/-- Complete bit-adder CNF `Δ` encoding `x + z = y + 2^r` (`KT '24 Appendix A.1 Eq. (4)`). -/
def adderDeltaCNF (r : Nat) : CNF (4 * r + 1) :=
  ((List.finRange r).flatMap fun i =>
    let vci := if h : i.val = 0 then none else some (adderC r ⟨i.val - 1, by omega⟩)
    bitEqClauses (adderX r i) (adderY r i) (adderZ r ⟨i.val, by omega⟩) (adderC r i) vci) ++
  adderTopClauses r

/-- Strict disjunction clause `⋁_{i=0}^{r-1} z_i` guarding against the `x = y` diagonal! -/
def adderStrictDisjClause (r : Nat) : Clause (4 * r + 1) :=
  (List.finRange r).map fun i => ⟨adderZ r ⟨i.val, by omega⟩, true⟩

/-- **Strict Reverse-Lexicographic CNF `P_<(x, y)` (`KT '24 Appendix A.1`):**
`Δ ∧ z_r ∧ (⋁_{i=0}^{r-1} z_i)`. -/
def pLtCNF (r : Nat) : CNF (4 * r + 1) :=
  adderDeltaCNF r ++ [[⟨adderZ r ⟨r, by omega⟩, true⟩], adderStrictDisjClause r]

/-- Extract the carry bit `c_j` (`0 ≤ j ≤ r`, with `c_0 = false`). -/
def adderCarryBit {r : Nat} (a : Assignment (4 * r + 1)) (j : Nat) : Bool :=
  if h : 0 < j ∧ j ≤ r then a (adderC r ⟨j - 1, by omega⟩) else false

/-- **Bit-Carry Telescoping Invariant (`KT '24 Lemma 24` semantic backbone):**
for every assignment `a` satisfying `adderDeltaCNF r` and every `j ≤ r`,
`X_j + Z_j = Y_j + 2^j · c_j`. -/
theorem adderDelta_telescoping {r : Nat} {a : Assignment (4 * r + 1)}
    (hΔ : (adderDeltaCNF r).eval a = true) :
    ∀ j ≤ r,
      bitPrefixSum (fun i => if h : i < r then a (adderX r ⟨i, h⟩) else false) j +
      bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) j =
      bitPrefixSum (fun i => if h : i < r then a (adderY r ⟨i, h⟩) else false) j +
      2 ^ j * (if adderCarryBit a j then 1 else 0) := by
  have hbit : ∀ i : Fin r,
      (if a (adderX r i) then 1 else 0) + (if a (adderZ r ⟨i.val, by omega⟩) then 1 else 0) +
      (if adderCarryBit a i.val then 1 else 0) =
      (if a (adderY r i) then 1 else 0) + 2 * (if a (adderC r i) then 1 else 0) := by
    intro i
    have hclauses :
        (bitEqClauses (adderX r i) (adderY r i) (adderZ r ⟨i.val, by omega⟩) (adderC r i)
          (if h : i.val = 0 then none else some (adderC r ⟨i.val - 1, by omega⟩))).eval a = true := by
      rw [CNF.eval_eq_true_iff] at hΔ ⊢
      intro c hc
      apply hΔ c
      dsimp only [adderDeltaCNF]
      refine List.mem_append.mpr (Or.inl ?_)
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi] at hclauses
      have h0 := (bitEqClauses_none_eval_iff _ _ _ _ a).mp hclauses
      have hc0 : adderCarryBit a i.val = false := by simp [adderCarryBit, hi]
      rw [hc0]; simpa using h0
    · rw [dite_eq_right hi] at hclauses
      have h1 := (bitEqClauses_some_eval_iff _ _ _ _ _ a).mp hclauses
      have hci : adderCarryBit a i.val = a (adderC r ⟨i.val - 1, by omega⟩) := by
        have hpos : 0 < i.val ∧ i.val ≤ r := ⟨by omega, by omega⟩
        simp [adderCarryBit, hpos]
      rw [hci]; exact h1
  intro j
  induction j with
  | zero =>
      intro _
      simp [bitPrefixSum, adderCarryBit]
  | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hb := hbit ⟨j, by omega⟩
      have hcsucc : adderCarryBit a (j + 1) = a (adderC r ⟨j, by omega⟩) := by
        have hpos : 0 < j + 1 ∧ j + 1 ≤ r := ⟨by omega, hj⟩
        simp [adderCarryBit, hpos]
      simp only [bitPrefixSum, show j < r by omega, ↓reduceDIte, hcsucc, Nat.pow_succ]
      have hmul : 2 ^ j * ((if a (adderX r ⟨j, by omega⟩) then 1 else 0) +
          (if a (adderZ r ⟨j, by omega⟩) then 1 else 0) +
          (if adderCarryBit a j then 1 else 0)) =
          2 ^ j * ((if a (adderY r ⟨j, by omega⟩) then 1 else 0) +
          2 * (if a (adderC r ⟨j, by omega⟩) then 1 else 0)) := congrArg (2 ^ j * ·) hb
      cases hx : a (adderX r ⟨j, by omega⟩) <;>
        cases hz : a (adderZ r ⟨j, by omega⟩) <;>
        cases hy : a (adderY r ⟨j, by omega⟩) <;>
        cases hc1 : adderCarryBit a j <;>
        cases hc2 : a (adderC r ⟨j, by omega⟩) <;>
        simp only [hx, hz, hy, hc1, hc2, ↓reduceIte, Bool.false_eq_true] at hprev hmul ⊢ <;>
        omega

/-- Full-width bit-adder equation: for every `a` satisfying `adderDeltaCNF r`,
`X_r + Z_{r+1} = Y_r + 2^r` (where `Z_{r+1} = Z_r + 2^r · [z_r]`). -/
theorem adderDelta_full_eq {r : Nat} {a : Assignment (4 * r + 1)}
    (hΔ : (adderDeltaCNF r).eval a = true) :
    revLexVal (fun i : Fin r => a (adderX r i)) +
    revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) =
    revLexVal (fun i : Fin r => a (adderY r i)) + 2 ^ r := by
  have htel := adderDelta_telescoping hΔ r (Nat.le_refl r)
  have htop : (if a (adderZ r ⟨r, by omega⟩) then 1 else 0) +
      (if adderCarryBit a r then 1 else 0) = 1 := by
    have ht : (adderTopClauses r).eval a = true := by
      rw [CNF.eval_eq_true_iff] at hΔ ⊢
      intro c hc; exact hΔ c (List.mem_append.mpr (Or.inr hc))
    cases r with
    | zero =>
        simp only [adderTopClauses, CNF.eval, List.all_cons, List.all_nil, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Bool.and_true, Lit.eval, beq_true] at ht
        have hc0 : adderCarryBit a 0 = false := rfl
        rw [ht, hc0]; rfl
    | succ r' =>
        simp only [adderTopClauses, CNF.eval, List.all_cons, List.all_nil, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          Lit.eval] at ht
        have hcr : adderCarryBit a (r' + 1) = a (adderC (r' + 1) ⟨r', by omega⟩) := by
          simp [adderCarryBit]
        rw [hcr]
        cases hz : a (adderZ (r' + 1) ⟨r' + 1, by omega⟩) <;>
          cases hc : a (adderC (r' + 1) ⟨r', by omega⟩) <;>
          simp [hz, hc] at ht ⊢
  have hX := bitPrefixSum_eq_revLexVal (fun i : Fin r => a (adderX r i))
  have hY := bitPrefixSum_eq_revLexVal (fun i : Fin r => a (adderY r i))
  have hZfull : bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r +
      (if a (adderZ r ⟨r, by omega⟩) then 2 ^ r else 0) =
      revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) := by
    rw [← bitPrefixSum_eq_revLexVal (fun i : Fin (r + 1) => a (adderZ r i))]
    dsimp only [bitPrefixSum]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    congr 1
    suffices h : ∀ m ≤ r,
        bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) m =
        bitPrefixSum (fun i => if h : i < r + 1 then a (adderZ r ⟨i, h⟩) else false) m from
      h r (Nat.le_refl r)
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        simp only [bitPrefixSum, show m < r by omega, show m < r + 1 by omega, ↓reduceDIte]
        rw [ih (by omega)]
  rw [← hX, ← hY, ← hZfull]
  have hmul : 2 ^ r * ((if a (adderZ r ⟨r, by omega⟩) then 1 else 0) +
      (if adderCarryBit a r then 1 else 0)) = 2 ^ r := by rw [htop, Nat.mul_one]
  cases hz : a (adderZ r ⟨r, by omega⟩) <;> cases hc : adderCarryBit a r <;>
    simp only [hz, hc, ↓reduceIte, Bool.false_eq_true] at htel hmul ⊢ <;> omega

/-- Constructive assignment witnessing `adderDeltaCNF r` for any `x, y : Assignment r`,
setting `z = y + 2^r - x` in binary and computing the exact carries. -/
def adderWitnessAssign {r : Nat} (x y : Assignment r) : Assignment (4 * r + 1) :=
  let zVal : Nat := revLexVal y + 2 ^ r - revLexVal x
  let carryAt (k : Nat) : Bool :=
    decide (2 ^ k ≤ bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
      bitPrefixSum (fun i => zVal.testBit i) k -
      bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) k)
  fun v =>
    if h1 : v.val < r then x ⟨v.val, h1⟩
    else if h2 : v.val < 2 * r then y ⟨v.val - r, by omega⟩
    else if h3 : v.val < 3 * r + 1 then zVal.testBit (v.val - 2 * r)
    else carryAt (v.val - (3 * r + 1) + 1)

private theorem bitPrefixSum_testBit (m j : Nat) :
    bitPrefixSum (fun i => m.testBit i) j = m % 2 ^ j := by
  induction j with
  | zero => simp [bitPrefixSum, Nat.mod_one]
  | succ j ih =>
      rw [bitPrefixSum, ih, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
      have hdiv := Nat.div_add_mod m (2 ^ j)
      have hmod2 : (m / 2 ^ j) % 2 = 0 ∨ (m / 2 ^ j) % 2 = 1 := by omega
      have hrem : m % (2 ^ j * 2) = 2 ^ j * ((m / 2 ^ j) % 2) + m % 2 ^ j := by
        have h1 : m = (2 ^ j * 2) * (m / 2 ^ j / 2) + (2 ^ j * ((m / 2 ^ j) % 2) + m % 2 ^ j) := by
          have := Nat.div_add_mod (m / 2 ^ j) 2
          calc m = 2 ^ j * (m / 2 ^ j) + m % 2 ^ j := hdiv.symm
            _ = 2 ^ j * (2 * (m / 2 ^ j / 2) + (m / 2 ^ j) % 2) + m % 2 ^ j := by rw [this]
            _ = (2 ^ j * 2) * (m / 2 ^ j / 2) + (2 ^ j * ((m / 2 ^ j) % 2) + m % 2 ^ j) := by ring
        have hlt : 2 ^ j * ((m / 2 ^ j) % 2) + m % 2 ^ j < 2 ^ j * 2 := by
          have := Nat.mod_lt m (Nat.two_pow_pos j)
          rcases hmod2 with h0 | h1
          · rw [h0]; omega
          · rw [h1]; omega
        conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rcases hmod2 with h0 | h1
      · simp [h0, hrem]
      · rw [hrem, h1]; simp; omega

/-- `adderWitnessAssign x y` agrees with `x` and `y` and satisfies `adderDeltaCNF r`. -/
theorem adderWitnessAssign_spec {r : Nat} (x y : Assignment r) :
    (∀ i : Fin r, adderWitnessAssign x y (adderX r i) = x i) ∧
    (∀ i : Fin r, adderWitnessAssign x y (adderY r i) = y i) ∧
    (adderDeltaCNF r).eval (adderWitnessAssign x y) = true := by
  let a := adderWitnessAssign x y
  let zVal : Nat := revLexVal y + 2 ^ r - revLexVal x
  have hxlt : revLexVal x < 2 ^ r := by
    rw [← bitPrefixSum_eq_revLexVal]; exact bitPrefixSum_lt _ r
  have hylt : revLexVal y < 2 ^ r := by
    rw [← bitPrefixSum_eq_revLexVal]; exact bitPrefixSum_lt _ r
  have hz_eq : revLexVal x + zVal = revLexVal y + 2 ^ r := by dsimp only [zVal]; omega
  have hz_lt : zVal < 2 ^ (r + 1) := by dsimp only [zVal]; rw [Nat.pow_succ]; omega
  have haX : ∀ i : Fin r, a (adderX r i) = x i := fun i => by
    simp [a, adderWitnessAssign, adderX, i.isLt]
  have haY : ∀ i : Fin r, a (adderY r i) = y i := fun i => by
    have h1 : ¬(r + i.val < r) := by omega
    have h2 : r + i.val < 2 * r := by omega
    simp [a, adderWitnessAssign, adderY, h1, h2]
  have haZ : ∀ i : Fin (r + 1), a (adderZ r i) = zVal.testBit i.val := fun i => by
    have h1 : ¬(2 * r + i.val < r) := by omega
    have h2 : ¬(2 * r + i.val < 2 * r) := by omega
    have h3 : 2 * r + i.val < 3 * r + 1 := by omega
    dsimp only [a, adderWitnessAssign, adderZ]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
    simp [zVal]
  have hpref_mod : ∀ k ≤ r,
      (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
       bitPrefixSum (fun i => zVal.testBit i) k) % 2 ^ k =
      bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) k := by
    intro k hk
    have hmod_x : ∀ (f : Assignment r),
        bitPrefixSum (fun i => if h : i < r then f ⟨i, h⟩ else false) k = revLexVal f % 2 ^ k := by
      intro f
      rw [← bitPrefixSum_eq_revLexVal f]
      suffices h : ∀ d (hd : k + d ≤ r),
          bitPrefixSum (fun i => if h : i < r then f ⟨i, h⟩ else false) (k + d) % 2 ^ k =
          bitPrefixSum (fun i => if h : i < r then f ⟨i, h⟩ else false) k by
        have h0 := h (r - k) (by omega)
        rw [Nat.add_sub_cancel' hk] at h0
        exact h0.symm
      intro d
      induction d with
      | zero =>
          intro _
          exact Nat.mod_eq_of_lt (bitPrefixSum_lt _ k)
      | succ d ih =>
          intro hd
          have hstep : k + (d + 1) = (k + d) + 1 := by omega
          rw [hstep, bitPrefixSum]
          have hdvd : 2 ^ k ∣ 2 ^ (k + d) := Nat.pow_dvd_pow 2 (Nat.le_add_right k d)
          cases (if h : k + d < r then f ⟨k + d, h⟩ else false) with
          | false => simpa using ih (by omega)
          | true =>
              simp only [↓reduceIte]
              obtain ⟨q, hq⟩ := hdvd
              rw [hq, Nat.add_mul_mod_self_left]
              exact ih (by omega)
    rw [hmod_x x, hmod_x y, bitPrefixSum_testBit]
    have h1 : (revLexVal x % 2 ^ k + zVal % 2 ^ k) % 2 ^ k = (revLexVal x + zVal) % 2 ^ k :=
      (Nat.add_mod (revLexVal x) zVal (2 ^ k)).symm
    rw [h1, hz_eq]
    have hdvd : 2 ^ k ∣ 2 ^ r := Nat.pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.add_mul_mod_self_left]
  have hcarry_eq : ∀ k ≤ r,
      bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
      bitPrefixSum (fun i => zVal.testBit i) k =
      bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) k +
      2 ^ k * (if adderCarryBit a k then 1 else 0) := by
    intro k hk
    have hmod := hpref_mod k hk
    have hltX := bitPrefixSum_lt (fun i => if h : i < r then x ⟨i, h⟩ else false) k
    have hltZ := bitPrefixSum_lt (fun i => zVal.testBit i) k
    have hltY := bitPrefixSum_lt (fun i => if h : i < r then y ⟨i, h⟩ else false) k
    have hsum_lt : bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
        bitPrefixSum (fun i => zVal.testBit i) k < 2 * 2 ^ k := by omega
    have hq_le : (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
        bitPrefixSum (fun i => zVal.testBit i) k) / 2 ^ k ≤ 1 := by
      have := Nat.div_lt_of_lt_mul (by omega :
        bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
        bitPrefixSum (fun i => zVal.testBit i) k < 2 ^ k * 2)
      omega
    have hdiv := Nat.div_add_mod
      (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) k +
       bitPrefixSum (fun i => zVal.testBit i) k) (2 ^ k)
    rw [hmod] at hdiv
    cases k with
    | zero => simp [bitPrefixSum, adderCarryBit]
    | succ k' =>
        have hpos : 0 < k' + 1 ∧ k' + 1 ≤ r := ⟨by omega, hk⟩
        have hcval : adderCarryBit a (k' + 1) =
            decide (2 ^ (k' + 1) ≤
              bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
              bitPrefixSum (fun i => zVal.testBit i) (k' + 1) -
              bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) (k' + 1)) := by
          have hn1 : ¬(3 * r + 1 + k' < r) := by omega
          have hn2 : ¬(3 * r + 1 + k' < 2 * r) := by omega
          have hn3 : ¬(3 * r + 1 + k' < 3 * r + 1) := by omega
          dsimp only [adderCarryBit, a, adderWitnessAssign, adderC]
          rw [dite_eq_left hpos]
          simp only [Nat.add_sub_cancel]
          rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
          simp [zVal]
        rw [hcval]
        have hq_le' : (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
            bitPrefixSum (fun i => zVal.testBit i) (k' + 1)) / 2 ^ (k' + 1) ≤ 1 := hq_le
        have hq01 : (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
            bitPrefixSum (fun i => zVal.testBit i) (k' + 1)) / 2 ^ (k' + 1) = 0 ∨
            (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
            bitPrefixSum (fun i => zVal.testBit i) (k' + 1)) / 2 ^ (k' + 1) = 1 := by
          match hq : (bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
              bitPrefixSum (fun i => zVal.testBit i) (k' + 1)) / 2 ^ (k' + 1) with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr rfl
          | m + 2 => rw [hq] at hq_le'; omega
        rcases hq01 with hq0 | hq1
        · rw [hq0] at hdiv
          have hlt2 : ¬(2 ^ (k' + 1) ≤
              bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
              bitPrefixSum (fun i => zVal.testBit i) (k' + 1) -
              bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) (k' + 1)) := by
            have := Nat.two_pow_pos (k' + 1); omega
          simp [hlt2]; omega
        · rw [hq1] at hdiv
          have hge2 : 2 ^ (k' + 1) ≤
              bitPrefixSum (fun i => if h : i < r then x ⟨i, h⟩ else false) (k' + 1) +
              bitPrefixSum (fun i => zVal.testBit i) (k' + 1) -
              bitPrefixSum (fun i => if h : i < r then y ⟨i, h⟩ else false) (k' + 1) := by omega
          simp [hge2]; omega
  refine ⟨haX, haY, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  dsimp only [adderDeltaCNF] at hc
  rcases List.mem_append.mp hc with hbits | htop
  · rcases List.mem_flatMap.mp hbits with ⟨i, _, hci⟩
    have heq_lo := hcarry_eq i.val (by omega)
    have heq_hi := hcarry_eq (i.val + 1) (by omega)
    have hstep_eq :
        (if a (adderX r i) then 1 else 0) + (if a (adderZ r ⟨i.val, by omega⟩) then 1 else 0) +
        (if adderCarryBit a i.val then 1 else 0) =
        (if a (adderY r i) then 1 else 0) + 2 * (if a (adderC r i) then 1 else 0) := by
      have hc_hi : adderCarryBit a (i.val + 1) = a (adderC r i) := by
        have hp : 0 < i.val + 1 ∧ i.val + 1 ≤ r := ⟨by omega, by omega⟩
        simp [adderCarryBit, hp]
      rw [hc_hi] at heq_hi
      simp only [bitPrefixSum, i.isLt, ↓reduceDIte, Nat.pow_succ] at heq_hi
      rw [haX i, haY i, haZ ⟨i.val, by omega⟩]
      have hpos : 0 < 2 ^ i.val := Nat.two_pow_pos i.val
      cases hx : x i <;> cases hy : y i <;> cases hz : zVal.testBit i.val <;>
        cases hc1 : adderCarryBit a i.val <;> cases hc2 : a (adderC r i) <;>
        simp only [hx, hy, hz, hc1, hc2, ↓reduceIte, Bool.false_eq_true] at heq_lo heq_hi ⊢ <;>
        omega
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte] at hci
      have hc0 : adderCarryBit a i.val = false := by simp [adderCarryBit, hi0]
      rw [hc0] at hstep_eq
      have hev := (bitEqClauses_none_eval_iff (adderX r i) (adderY r i)
        (adderZ r ⟨i.val, by omega⟩) (adderC r i) a).mpr (by simpa using hstep_eq)
      simp only [hi0] at hev
      exact (CNF.eval_eq_true_iff _ a).mp hev c hci
    · simp only [hi0, ↓reduceDIte] at hci
      have hci_eq : adderCarryBit a i.val = a (adderC r ⟨i.val - 1, by omega⟩) := by
        have hp : 0 < i.val ∧ i.val ≤ r := ⟨by omega, by omega⟩
        simp [adderCarryBit, hp]
      rw [hci_eq] at hstep_eq
      have hev := (bitEqClauses_some_eval_iff (adderX r i) (adderY r i)
        (adderZ r ⟨i.val, by omega⟩) (adderC r i) (adderC r ⟨i.val - 1, by omega⟩) a).mpr hstep_eq
      exact (CNF.eval_eq_true_iff _ a).mp hev c hci
  · have heq_r := hcarry_eq r (Nat.le_refl r)
    rw [bitPrefixSum_eq_revLexVal x, bitPrefixSum_eq_revLexVal y, bitPrefixSum_testBit] at heq_r
    have hq_le : zVal / 2 ^ r ≤ 1 := by
      have := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hz_lt); omega
    have hq01 : zVal / 2 ^ r = 0 ∨ zVal / 2 ^ r = 1 := by
      match hq : zVal / 2 ^ r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | m + 2 => rw [hq] at hq_le; omega
    have hdiv := Nat.div_add_mod zVal (2 ^ r)
    have hlt := Nat.mod_lt zVal (Nat.two_pow_pos r)
    have hzr : a (adderZ r ⟨r, by omega⟩) = decide (2 ^ r ≤ zVal) := by
      rw [haZ ⟨r, by omega⟩, Nat.testBit_eq_decide_div_mod_eq]
      rcases hq01 with h0 | h1
      · rw [h0] at hdiv ⊢
        have hng : ¬(2 ^ r ≤ zVal) := by omega
        simp [hng]
      · rw [h1] at hdiv ⊢
        have hg : 2 ^ r ≤ zVal := by omega
        simp [hg]
    have hsum1 : (if a (adderZ r ⟨r, by omega⟩) then 1 else 0) +
        (if adderCarryBit a r then 1 else 0) = 1 := by
      rw [hzr]
      have hpos := Nat.two_pow_pos r
      rcases hq01 with h0 | h1
      · rw [h0] at hdiv
        have hng : ¬(2 ^ r ≤ zVal) := by omega
        have hmod : zVal % 2 ^ r = zVal := by omega
        rw [hmod] at heq_r
        cases hcb : adderCarryBit a r <;> simp [hng, hcb] at heq_r ⊢
        omega
      · rw [h1] at hdiv
        have hg : 2 ^ r ≤ zVal := by omega
        have hmod : zVal % 2 ^ r = zVal - 2 ^ r := by omega
        rw [hmod] at heq_r
        cases hcb : adderCarryBit a r <;> simp [hg, hcb] at heq_r ⊢
        omega
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [adderTopClauses, List.mem_singleton] at htop
      subst htop
      have hc0 : adderCarryBit a 0 = false := rfl
      rw [hc0] at hsum1
      have hzt : a (adderZ 0 ⟨0, by omega⟩) = true := by
        cases h : a (adderZ 0 ⟨0, by omega⟩)
        · rw [h] at hsum1; simp at hsum1
        · rfl
      dsimp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval]
      dsimp only [a] at hzt; rw [hzt]; rfl
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      have hcr : adderCarryBit a (r' + 1) = a (adderC (r' + 1) ⟨r', by omega⟩) := by
        simp [adderCarryBit]
      rw [hcr] at hsum1
      simp only [adderTopClauses, List.mem_cons, List.not_mem_nil, or_false] at htop
      rcases htop with rfl | rfl <;>
        cases hz : a (adderZ (r' + 1) ⟨r' + 1, by omega⟩) <;>
        cases hc' : a (adderC (r' + 1) ⟨r', by omega⟩) <;>
        (try (rw [hz, hc'] at hsum1; simp at hsum1)) <;>
        (dsimp only [Clause.eval, List.any_cons, List.any_nil, Lit.eval]
         dsimp only [a] at hz hc'; rw [hz, hc']; rfl)

/-- **Exact Semantic Characterization of `pLtCNF r` (`KT '24 Appendix A.1`):**
for any `r`-bit vectors `x, y`, there exists an assignment extending `(x, y)` that satisfies
`pLtCNF r` iff `revLexVal x < revLexVal y`. -/
theorem pLtCNF_sound_iff {r : Nat} (x y : Assignment r) :
    (∃ a : Assignment (4 * r + 1),
      (∀ i : Fin r, a (adderX r i) = x i) ∧
      (∀ i : Fin r, a (adderY r i) = y i) ∧
      (pLtCNF r).eval a = true) ↔
    revLexVal x < revLexVal y := by
  constructor
  · rintro ⟨a, haX, haY, hsat⟩
    dsimp only [pLtCNF] at hsat
    have hΔ : (adderDeltaCNF r).eval a = true := by
      rw [CNF.eval_eq_true_iff] at hsat ⊢
      intro c hc; exact hsat c (List.mem_append.mpr (Or.inl hc))
    have hzr : a (adderZ r ⟨r, by omega⟩) = true := by
      have hm := (CNF.eval_eq_true_iff _ a).mp hsat [⟨adderZ r ⟨r, by omega⟩, true⟩]
        (List.mem_append.mpr (Or.inr List.mem_cons_self))
      simpa [Clause.eval, Lit.eval] using hm
    have hdisj : (adderStrictDisjClause r).eval a = true :=
      (CNF.eval_eq_true_iff _ a).mp hsat (adderStrictDisjClause r)
        (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hpos_low : 0 < bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r := by
      rw [Clause.eval_eq_true_iff] at hdisj
      obtain ⟨l, hl, hla⟩ := hdisj
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      have hzi : a (adderZ r ⟨i.val, by omega⟩) = true := by simpa [Lit.eval] using hla
      suffices h : ∀ m, i.val < m → m ≤ r →
          0 < bitPrefixSum (fun j => if h : j < r then a (adderZ r ⟨j, by omega⟩) else false) m from
        h r i.isLt (Nat.le_refl r)
      intro m; induction m with
      | zero => intro hlt; cases hlt
      | succ m ih =>
          intro hlt hm
          rw [bitPrefixSum]
          by_cases heq : m = i.val
          · subst heq
            have h2 := Nat.two_pow_pos i.val
            simp [i.isLt, hzi]
          · have := ih (by omega) (by omega); omega
    have hfull := adderDelta_full_eq hΔ
    have hX : (fun i : Fin r => a (adderX r i)) = x := funext haX
    have hY : (fun i : Fin r => a (adderY r i)) = y := funext haY
    rw [hX, hY] at hfull
    have hZgt : 2 ^ r < revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) := by
      rw [← bitPrefixSum_eq_revLexVal]
      dsimp only [bitPrefixSum]
      simp only [Nat.lt_succ_self, ↓reduceDIte, hzr, ↓reduceIte]
      have hpref : bitPrefixSum (fun i => if h : i < r + 1 then a (adderZ r ⟨i, h⟩) else false) r =
          bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r := by
        suffices h : ∀ m ≤ r,
            bitPrefixSum (fun i => if h : i < r + 1 then a (adderZ r ⟨i, h⟩) else false) m =
            bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) m from
          h r (Nat.le_refl r)
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            simp only [bitPrefixSum, show m < r by omega, show m < r + 1 by omega, ↓reduceDIte]
            rw [ih (by omega)]
      rw [hpref]; omega
    omega
  · intro hlt
    obtain ⟨haX, haY, hΔ⟩ := adderWitnessAssign_spec x y
    let a := adderWitnessAssign x y
    refine ⟨a, haX, haY, ?_⟩
    have hfull := adderDelta_full_eq (a := a) hΔ
    have hX : (fun i : Fin r => a (adderX r i)) = x := funext haX
    have hY : (fun i : Fin r => a (adderY r i)) = y := funext haY
    rw [hX, hY] at hfull
    have hZgt : 2 ^ r < revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) := by omega
    have hZsplit : revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) =
        bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r +
        (if a (adderZ r ⟨r, by omega⟩) then 2 ^ r else 0) := by
      rw [← bitPrefixSum_eq_revLexVal]
      dsimp only [bitPrefixSum]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      suffices h : ∀ m ≤ r,
          bitPrefixSum (fun i => if h : i < r + 1 then a (adderZ r ⟨i, h⟩) else false) m =
          bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) m from
        h r (Nat.le_refl r)
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro hm
          simp only [bitPrefixSum, show m < r by omega, show m < r + 1 by omega, ↓reduceDIte]
          rw [ih (by omega)]
    have hlow_lt : bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r < 2 ^ r :=
      bitPrefixSum_lt _ r
    have hzr : a (adderZ r ⟨r, by omega⟩) = true := by
      cases hz : a (adderZ r ⟨r, by omega⟩)
      · rw [hz] at hZsplit; simp at hZsplit; omega
      · rfl
    have hlow_pos : 0 < bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r := by
      rw [hzr] at hZsplit; simp at hZsplit; omega
    have hex_z : ∃ i : Fin r, a (adderZ r ⟨i.val, by omega⟩) = true := by
      by_contra hnone
      have hall0 : ∀ m ≤ r,
          bitPrefixSum (fun j => if h : j < r then a (adderZ r ⟨j, by omega⟩) else false) m = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            have hm' : m < r := by omega
            have hf : a (adderZ r ⟨m, by omega⟩) = false := by
              cases h : a (adderZ r ⟨m, by omega⟩)
              · rfl
              · exact absurd ⟨⟨m, hm'⟩, h⟩ hnone
            simp [bitPrefixSum, hm', hf, ih (by omega)]
      have := hall0 r (Nat.le_refl r); omega
    obtain ⟨i₀, hi₀⟩ := hex_z
    rw [CNF.eval_eq_true_iff]
    intro c hc
    dsimp only [pLtCNF] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact (CNF.eval_eq_true_iff _ a).mp hΔ c h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · simp [Clause.eval, Lit.eval, hzr]
      · have heq : c = adderStrictDisjClause r := by simpa using h3
        subst heq
        rw [Clause.eval_eq_true_iff]
        exact ⟨⟨adderZ r ⟨i₀.val, by omega⟩, true⟩,
          List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩,
          by simp [Lit.eval, hi₀]⟩

/-- **Explicit Diagonal Guard (`x = y`, `KT '24 Appendix A.1`):**
Whenever `x = y`, EVERY assignment satisfying `adderDeltaCNF r` satisfies `z_r = true`
(so the unguarded formula `adderDeltaCNF r ++ [[+z_r]]` is satisfied on all `2^r` diagonal pairs!),
while EVERY lower difference bit `z_0, ..., z_{r-1}` is forced to `false` (`Z_{r+1} = 2^r`,
not `> 2^r`), falsifying the strict disjunction clause `adderStrictDisjClause r` (`⋁_{i<r} z_i`).
Thus the guard `⋁_{i<r} z_i` is strictly necessary for `P_<(x, y)`. -/
theorem pLtCNF_diagonal_guard {r : Nat} (x : Assignment r) :
    (∀ a : Assignment (4 * r + 1),
      (∀ i : Fin r, a (adderX r i) = x i) →
      (∀ i : Fin r, a (adderY r i) = x i) →
      (adderDeltaCNF r).eval a = true →
      a (adderZ r ⟨r, by omega⟩) = true ∧
      (∀ i : Fin r, a (adderZ r ⟨i.val, by omega⟩) = false) ∧
      (adderStrictDisjClause r).eval a = false) ∧
    (∃ a : Assignment (4 * r + 1),
      (∀ i : Fin r, a (adderX r i) = x i) ∧
      (∀ i : Fin r, a (adderY r i) = x i) ∧
      ((adderDeltaCNF r ++ [[⟨adderZ r ⟨r, by omega⟩, true⟩]]) : CNF (4 * r + 1)).eval a = true ∧
      (pLtCNF r).eval a = false) := by
  have hdiag : ∀ a : Assignment (4 * r + 1),
      (∀ i : Fin r, a (adderX r i) = x i) →
      (∀ i : Fin r, a (adderY r i) = x i) →
      (adderDeltaCNF r).eval a = true →
      a (adderZ r ⟨r, by omega⟩) = true ∧
      (∀ i : Fin r, a (adderZ r ⟨i.val, by omega⟩) = false) ∧
      (adderStrictDisjClause r).eval a = false := by
    intro a haX haY hΔ
    have hfull := adderDelta_full_eq hΔ
    have hX : (fun i : Fin r => a (adderX r i)) = x := funext haX
    have hY : (fun i : Fin r => a (adderY r i)) = x := funext haY
    rw [hX, hY] at hfull
    have hZeq : revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) = 2 ^ r := by omega
    have hZsplit : revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) =
        bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r +
        (if a (adderZ r ⟨r, by omega⟩) then 2 ^ r else 0) := by
      rw [← bitPrefixSum_eq_revLexVal]
      dsimp only [bitPrefixSum]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      suffices h : ∀ m ≤ r,
          bitPrefixSum (fun i => if h : i < r + 1 then a (adderZ r ⟨i, h⟩) else false) m =
          bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) m from
        h r (Nat.le_refl r)
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro hm
          simp only [bitPrefixSum, show m < r by omega, show m < r + 1 by omega, ↓reduceDIte]
          rw [ih (by omega)]
    have hlow_lt : bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r < 2 ^ r :=
      bitPrefixSum_lt _ r
    have hzr : a (adderZ r ⟨r, by omega⟩) = true := by
      cases hz : a (adderZ r ⟨r, by omega⟩)
      · rw [hz] at hZsplit; simp at hZsplit; omega
      · rfl
    have hlow0 : bitPrefixSum (fun i => if h : i < r then a (adderZ r ⟨i, by omega⟩) else false) r = 0 := by
      rw [hzr] at hZsplit; simp at hZsplit; omega
    have hall_false : ∀ i : Fin r, a (adderZ r ⟨i.val, by omega⟩) = false := by
      intro i
      cases hz : a (adderZ r ⟨i.val, by omega⟩)
      · rfl
      · exfalso
        have hpos : ∀ m, i.val < m → m ≤ r →
            0 < bitPrefixSum (fun j => if h : j < r then a (adderZ r ⟨j, by omega⟩) else false) m := by
          intro m; induction m with
          | zero => intro hlt; cases hlt
          | succ m ih =>
              intro hlt hm
              rw [bitPrefixSum]
              by_cases heq : m = i.val
              · subst heq; simp [i.isLt, hz]
              · have := ih (by omega) (by omega); omega
        have := hpos r i.isLt (Nat.le_refl r); omega
    have hdisj_false : (adderStrictDisjClause r).eval a = false := by
      cases hd : (adderStrictDisjClause r).eval a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff _ a).mp hd
          rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
          have := hall_false i
          simp [Lit.eval, this] at hla
    exact ⟨hzr, hall_false, hdisj_false⟩
  refine ⟨hdiag, ?_⟩
  obtain ⟨haX, haY, hΔ⟩ := adderWitnessAssign_spec x x
  obtain ⟨hzr, _, hdisj_f⟩ := hdiag (adderWitnessAssign x x) haX haY hΔ
  refine ⟨adderWitnessAssign x x, haX, haY, ?_, ?_⟩
  · rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact (CNF.eval_eq_true_iff _ _).mp hΔ c h1
    · have heq : c = [⟨adderZ r ⟨r, by omega⟩, true⟩] := by simpa using h2
      subst heq; simp [Clause.eval, Lit.eval, hzr]
  · cases hp : (pLtCNF r).eval (adderWitnessAssign x x) with
    | false => rfl
    | true =>
        exfalso
        have hm := (CNF.eval_eq_true_iff _ _).mp hp (adderStrictDisjClause r)
          (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
        rw [hdisj_f] at hm; cases hm

/-! ### Clause Negation & Lexicographic `≤` CNF (`adderLexLeCNF`, `substLexLeCNF`) -/

/-- Negation of a clause `C = l_1 ∨ ... ∨ l_k` as the unit-clause CNF `¬C = ¬l_1 ∧ ... ∧ ¬l_k`
(`KT '24 §1`). -/
def clauseNegCNF {n : Nat} (C : Clause n) : CNF n :=
  C.map fun l => [l.neg]

/-- Exact evaluation of `clauseNegCNF`: `(clauseNegCNF C).eval a = !(C.eval a)`. -/
@[simp] theorem clauseNegCNF_eval {n : Nat} (C : Clause n) (a : Assignment n) :
    (clauseNegCNF C).eval a = !(C.eval a) := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [clauseNegCNF, List.map_cons, CNF.eval, List.all_cons, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, lit_eval_neg, Bool.not_or] at ih ⊢
      exact congrArg ((!l.eval a) && ·) ih

/-- Construct a `LexLeaderGadget` on `Fin n` comparing `x̄` and `x̄↾ω` via the bit-adder CNF
`pLe` (equivalently `¬P_<(x̄↾ω, x̄)` in MSB-first bit order). -/
def adderLexLeCNF (r : Nat) : CNF (4 * r + 1 + 2) :=
  -- Variable `4*r + 1` = `d` (`d ↔ ⋁_{i<r} z_i`)
  -- Variable `4*r + 2` = `w` (`w ↔ z_r ∧ d`)
  -- Clauses encode `adderDeltaCNF` on swapped `(y, x)` reversed to MSB-first + `d ↔ ⋁ z_i` +
  -- `w ↔ (z_r ∧ d)` + `[¬w]`.
  let N := 4 * r + 1 + 2
  let swapRev : Fin (4 * r + 1) → Fin N := fun v =>
    if h1 : v.val < r then ⟨r + (r - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * r then ⟨r - 1 - (v.val - r), by omega⟩
    else ⟨v.val, by omega⟩
  let dVar : Fin N := ⟨4 * r + 1, by omega⟩
  let wVar : Fin N := ⟨4 * r + 2, by omega⟩
  let zrVar : Fin N := ⟨2 * r + r, by omega⟩
  let dClauses : CNF N :=
    (⟨dVar, false⟩ :: (List.finRange r).map fun i => ⟨⟨2 * r + i.val, by omega⟩, true⟩) ::
    (List.finRange r).map fun i => [⟨⟨2 * r + i.val, by omega⟩, false⟩, ⟨dVar, true⟩]
  let wClauses : CNF N :=
    [[⟨zrVar, false⟩, ⟨dVar, false⟩, ⟨wVar, true⟩],
     [⟨wVar, false⟩, ⟨zrVar, true⟩],
     [⟨wVar, false⟩, ⟨dVar, true⟩],
     [⟨wVar, false⟩]]
  mapCNF swapRev (adderDeltaCNF r) ++ dClauses ++ wClauses

/-- Exact semantic specification of `adderLexLeCNF r`: for MSB-first `x, y : Assignment r`,
`adderLexLeCNF r` is extensible to a satisfying assignment iff `lexVal x ≤ lexVal y`. -/
theorem adderLexLeCNF_sound_iff {r : Nat} (x y : Assignment r) :
    (∃ a : Assignment (4 * r + 1 + 2),
      (∀ i : Fin r, a ⟨i.val, by omega⟩ = x i) ∧
      (∀ i : Fin r, a ⟨r + i.val, by omega⟩ = y i) ∧
      (adderLexLeCNF r).eval a = true) ↔
    lexVal x ≤ lexVal y := by
  let N := 4 * r + 1 + 2
  let swapRev : Fin (4 * r + 1) → Fin N := fun v =>
    if h1 : v.val < r then ⟨r + (r - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * r then ⟨r - 1 - (v.val - r), by omega⟩
    else ⟨v.val, by omega⟩
  let xRev : Assignment r := fun i => x ⟨r - 1 - i.val, by omega⟩
  let yRev : Assignment r := fun i => y ⟨r - 1 - i.val, by omega⟩
  have hlex_iff : lexVal x ≤ lexVal y ↔ ¬(revLexVal yRev < revLexVal xRev) := by
    rw [revLexVal_reverse_eq_lexVal x, revLexVal_reverse_eq_lexVal y]; omega
  rw [hlex_iff]
  constructor
  · rintro ⟨a, haX, haY, hsat⟩ hlt
    let a' : Assignment (4 * r + 1) := fun v => a (swapRev v)
    have ha'X : ∀ i : Fin r, a' (adderX r i) = yRev i := fun i => by
      dsimp only [a', swapRev, adderX, yRev]
      simp only [i.isLt, ↓reduceDIte]
      exact haY ⟨r - 1 - i.val, by omega⟩
    have ha'Y : ∀ i : Fin r, a' (adderY r i) = xRev i := fun i => by
      dsimp only [a', swapRev, adderY, xRev]
      have h1 : ¬(r + i.val < r) := by omega
      have h2 : r + i.val < 2 * r := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact haX ⟨r - 1 - i.val, by omega⟩
    have hΔ : (adderDeltaCNF r).eval a' = true := by
      rw [← mapCNF_eval swapRev]
      rw [CNF.eval_eq_true_iff] at hsat ⊢
      intro c hc; exact hsat c (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))
    have hfull := adderDelta_full_eq hΔ
    have h1 : (fun i : Fin r => a' (adderX r i)) = yRev := funext ha'X
    have h2 : (fun i : Fin r => a' (adderY r i)) = xRev := funext ha'Y
    rw [h1, h2] at hfull
    have hZgt : 2 ^ r < revLexVal (fun i : Fin (r + 1) => a' (adderZ r i)) := by omega
    have hZsplit : revLexVal (fun i : Fin (r + 1) => a' (adderZ r i)) =
        bitPrefixSum (fun i => if h : i < r then a' (adderZ r ⟨i, by omega⟩) else false) r +
        (if a' (adderZ r ⟨r, by omega⟩) then 2 ^ r else 0) := by
      rw [← bitPrefixSum_eq_revLexVal]; dsimp only [bitPrefixSum]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      suffices h : ∀ m ≤ r,
          bitPrefixSum (fun i => if h : i < r + 1 then a' (adderZ r ⟨i, h⟩) else false) m =
          bitPrefixSum (fun i => if h : i < r then a' (adderZ r ⟨i, by omega⟩) else false) m from
        h r (Nat.le_refl r)
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro hm
          simp only [bitPrefixSum, show m < r by omega, show m < r + 1 by omega, ↓reduceDIte]
          rw [ih (by omega)]
    have hlow_lt := bitPrefixSum_lt
      (fun i => if h : i < r then a' (adderZ r ⟨i, by omega⟩) else false) r
    have hzr' : a' (adderZ r ⟨r, by omega⟩) = true := by
      cases hz : a' (adderZ r ⟨r, by omega⟩)
      · rw [hz] at hZsplit; simp at hZsplit; omega
      · rfl
    have hzr : a ⟨2 * r + r, by omega⟩ = true := by
      have hn1 : ¬(2 * r + r < r) := by omega
      have hn2 : ¬(2 * r + r < 2 * r) := by omega
      simpa [a', swapRev, adderZ, hn1, hn2] using hzr'
    have hlow_pos : 0 < bitPrefixSum
        (fun i => if h : i < r then a' (adderZ r ⟨i, by omega⟩) else false) r := by
      rw [hzr'] at hZsplit; simp at hZsplit; omega
    have hex_z : ∃ i : Fin r, a ⟨2 * r + i.val, by omega⟩ = true := by
      by_contra hnone
      have hall0 : ∀ m ≤ r,
          bitPrefixSum (fun j => if h : j < r then a' (adderZ r ⟨j, by omega⟩) else false) m = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            have hm' : m < r := by omega
            have hf : a' (adderZ r ⟨m, by omega⟩) = false := by
              have hn1 : ¬(2 * r + m < r) := by omega
              have hn2 : ¬(2 * r + m < 2 * r) := by omega
              cases h : a ⟨2 * r + m, by omega⟩
              · simp [a', swapRev, adderZ, hn1, hn2, h]
              · exact absurd ⟨⟨m, hm'⟩, h⟩ hnone
            simp [bitPrefixSum, hm', hf, ih (by omega)]
      have := hall0 r (Nat.le_refl r); omega
    obtain ⟨i₀, hi₀⟩ := hex_z
    have hd_cl : Clause.eval ([⟨⟨2 * r + i₀.val, by omega⟩, false⟩, ⟨⟨4 * r + 1, by omega⟩, true⟩] :
        Clause N) a = true := by
      apply (CNF.eval_eq_true_iff _ a).mp hsat
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩)
    have hd_true : a ⟨4 * r + 1, by omega⟩ = true := by
      simp [Clause.eval, Lit.eval, hi₀] at hd_cl; exact hd_cl
    have hw_neg : Clause.eval ([⟨⟨4 * r + 2, by omega⟩, false⟩] : Clause N) a = true := by
      apply (CNF.eval_eq_true_iff _ a).mp hsat
      exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hw_false : a ⟨4 * r + 2, by omega⟩ = false := by
      simp [Clause.eval, Lit.eval] at hw_neg; exact hw_neg
    have hw_and : Clause.eval ([⟨⟨2 * r + r, by omega⟩, false⟩, ⟨⟨4 * r + 1, by omega⟩, false⟩,
        ⟨⟨4 * r + 2, by omega⟩, true⟩] : Clause N) a = true := by
      apply (CNF.eval_eq_true_iff _ a).mp hsat
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    simp [Clause.eval, Lit.eval, hzr, hd_true, hw_false] at hw_and
  · intro hnlt
    obtain ⟨haX, haY, hΔ⟩ := adderWitnessAssign_spec yRev xRev
    let aw := adderWitnessAssign yRev xRev
    let dVal : Bool := (List.finRange r).any fun i => aw (adderZ r ⟨i.val, by omega⟩)
    let wVal : Bool := aw (adderZ r ⟨r, by omega⟩) && dVal
    have hw_false : wVal = false := by
      cases hw : wVal with
      | false => rfl
      | true =>
          exfalso
          have h1 : aw (adderZ r ⟨r, by omega⟩) = true ∧ dVal = true := Bool.and_eq_true_iff.mp hw
          have hplt : (pLtCNF r).eval aw = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            rcases List.mem_append.mp hc with hΔc | hrest
            · exact (CNF.eval_eq_true_iff _ aw).mp hΔ c hΔc
            · rcases List.mem_cons.mp hrest with rfl | hrest2
              · simp [Clause.eval, Lit.eval, h1.1]
              · have heq : c = adderStrictDisjClause r := by simpa using hrest2
                subst heq
                obtain ⟨i₀, _, hi₀⟩ := List.any_eq_true.mp h1.2
                rw [Clause.eval_eq_true_iff]
                exact ⟨⟨adderZ r ⟨i₀.val, by omega⟩, true⟩,
                  List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩,
                  by simp [Lit.eval, hi₀]⟩
          exact hnlt ((pLtCNF_sound_iff yRev xRev).mp ⟨aw, haX, haY, hplt⟩)
    let a : Assignment N := fun v =>
      if h1 : v.val < r then x ⟨v.val, h1⟩
      else if h2 : v.val < 2 * r then y ⟨v.val - r, by omega⟩
      else if h3 : v.val < 4 * r + 1 then aw ⟨v.val, h3⟩
      else if h4 : v.val = 4 * r + 1 then dVal
      else wVal
    refine ⟨a, fun i => by simp [a, i.isLt], fun i => by
      have hn1 : ¬(r + i.val < r) := by omega
      have h2 : r + i.val < 2 * r := by omega
      simp [a, hn1, h2], ?_⟩
    have ha_z_i : ∀ (j : Fin (r + 1)), a ⟨2 * r + j.val, by omega⟩ = aw (adderZ r j) := by
      intro j
      have hn1 : ¬(2 * r + j.val < r) := by omega
      have hn2 : ¬(2 * r + j.val < 2 * r) := by omega
      have h3 : 2 * r + j.val < 4 * r + 1 := by omega
      dsimp only [a]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]; rfl
    have ha_d : a ⟨4 * r + 1, by omega⟩ = dVal := by
      have hd1 : ¬(4 * r + 1 < r) := by omega
      have hd2 : ¬(4 * r + 1 < 2 * r) := by omega
      have hd3 : ¬(4 * r + 1 < 4 * r + 1) := by omega
      dsimp only [a]; rw [dite_eq_right hd1, dite_eq_right hd2, dite_eq_right hd3, dite_eq_left rfl]
    have ha_w : a ⟨4 * r + 2, by omega⟩ = wVal := by
      have hw1 : ¬(4 * r + 2 < r) := by omega
      have hw2 : ¬(4 * r + 2 < 2 * r) := by omega
      have hw3 : ¬(4 * r + 2 < 4 * r + 1) := by omega
      have hw4 : ¬(4 * r + 2 = 4 * r + 1) := by omega
      dsimp only [a]; rw [dite_eq_right hw1, dite_eq_right hw2, dite_eq_right hw3, dite_eq_right hw4]
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_append.mp hc with h12 | hwcl
    · rcases List.mem_append.mp h12 with hΔc | hdcl
      · have heval : (mapCNF swapRev (adderDeltaCNF r)).eval a = true := by
          rw [mapCNF_eval]
          have hfun : (fun v : Fin (4 * r + 1) => a (swapRev v)) = aw := by
            funext v
            dsimp only [swapRev]
            by_cases h1 : v.val < r
            · have hn1 : ¬(r + (r - 1 - v.val) < r) := by omega
              have h2 : r + (r - 1 - v.val) < 2 * r := by omega
              simp only [h1, ↓reduceDIte, a, hn1, h2, Nat.add_sub_cancel_left]
              have hv : v = adderX r ⟨v.val, h1⟩ := Fin.ext rfl
              conv_rhs => rw [hv]
              dsimp only [aw]; rw [haX]
            · by_cases h2 : v.val < 2 * r
              · have h1' : r - 1 - (v.val - r) < r := by omega
                simp only [h1, h2, ↓reduceDIte, a, h1']
                have hv : v = adderY r ⟨v.val - r, by omega⟩ := Fin.ext (by dsimp only [adderY]; omega)
                conv_rhs => rw [hv]
                dsimp only [aw]; rw [haY]
              · simp only [h1, h2, ↓reduceDIte, a, v.isLt]
          rw [hfun]; exact hΔ
        exact (CNF.eval_eq_true_iff _ a).mp heval c hΔc
      · rcases List.mem_cons.mp hdcl with rfl | hrest
        · cases hd : dVal with
          | false =>
              simp [Clause.eval, Lit.eval, ha_d, hd]
          | true =>
              obtain ⟨i₀, _, hi₀⟩ := List.any_eq_true.mp hd
              rw [Clause.eval_eq_true_iff]
              refine ⟨⟨⟨2 * r + i₀.val, by omega⟩, true⟩,
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩), ?_⟩
              simp [Lit.eval, ha_z_i ⟨i₀.val, by omega⟩, hi₀]
        · rcases List.mem_map.mp hrest with ⟨i, _, rfl⟩
          cases hzi : aw (adderZ r ⟨i.val, by omega⟩) with
          | false =>
              simp [Clause.eval, Lit.eval, ha_z_i ⟨i.val, by omega⟩, hzi]
          | true =>
              have hdt : dVal = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, hzi⟩
              simp [Clause.eval, Lit.eval, ha_d, hdt]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwcl
      rcases hwcl with rfl | rfl | rfl | rfl
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Lit.eval,
          ha_z_i ⟨r, by omega⟩, ha_d, ha_w]
        have : wVal = (aw (adderZ r ⟨r, by omega⟩) && dVal) := rfl
        cases h1 : aw (adderZ r ⟨r, by omega⟩) <;> cases h2 : dVal <;>
          simp [this, h1, h2]
      · simp [Clause.eval, Lit.eval, ha_w, hw_false]
      · simp [Clause.eval, Lit.eval, ha_w, hw_false]
      · simp [Clause.eval, Lit.eval, ha_w, hw_false]

/-- Instantiate `adderLexLeCNF n` on `(x, x↾ω)` inside `n + k + (2*n + 3)` variables (where
`x` occupies `0..n-1`, extension vars `y` occupy `n..n+k-1`, and fresh order aux vars occupy
`n+k .. n+k+(2*n+2)`), yielding the clausal formula `[x ≤_lex x↾ω]` for `ER-PLS`. -/
def substLexLeCNF {n k : Nat} (ω : Fin n → Fin (n + k)) : CNF (n + k + (2 * n + 3)) :=
  let M := n + k + (2 * n + 3)
  let mapIdx : Fin (4 * n + 1 + 2) → Fin M := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  mapCNF mapIdx (adderLexLeCNF n)

/-- Semantic evaluation of `substLexLeCNF ω`: any assignment `β : Assignment (n + k)` extends
on the fresh `2*n + 3` order auxiliary variables to satisfy `substLexLeCNF ω` iff
`lexVal (β|_{0..n-1}) ≤ lexVal (fun i => β (ω i))`. -/
theorem substLexLeCNF_sound_iff {n k : Nat} (ω : Fin n → Fin (n + k)) (β : Assignment (n + k)) :
    (∃ γ : Assignment (n + k + (2 * n + 3)),
      (∀ v : Fin (n + k), γ (Fin.castAdd (2 * n + 3) v) = β v) ∧
      (substLexLeCNF ω).eval γ = true) ↔
    lexVal (fun i : Fin n => β (Fin.castAdd k i)) ≤ lexVal (fun i : Fin n => β (ω i)) := by
  let x : Assignment n := fun i => β (Fin.castAdd k i)
  let y : Assignment n := fun i => β (ω i)
  rw [← adderLexLeCNF_sound_iff x y]
  constructor
  · rintro ⟨γ, hγβ, hsat⟩
    let mapIdx : Fin (4 * n + 1 + 2) → Fin (n + k + (2 * n + 3)) := fun v =>
      if h1 : v.val < n then ⟨v.val, by omega⟩
      else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
      else ⟨n + k + (v.val - 2 * n), by omega⟩
    refine ⟨fun v => γ (mapIdx v), ?_, ?_, ?_⟩
    · intro i
      dsimp only [mapIdx, x]
      simp only [i.isLt, ↓reduceDIte]
      exact hγβ (Fin.castAdd k i)
    · intro i
      dsimp only [mapIdx, y]
      have hn1 : ¬(n + i.val < n) := by omega
      have h2 : n + i.val < 2 * n := by omega
      simp only [hn1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hγβ (ω i)
    · simpa [substLexLeCNF, mapCNF_eval] using hsat
  · rintro ⟨a, haX, haY, hsat⟩
    let γ : Assignment (n + k + (2 * n + 3)) := fun v =>
      if h : v.val < n + k then β ⟨v.val, h⟩
      else a ⟨2 * n + (v.val - (n + k)), by omega⟩
    refine ⟨γ, fun v => by simp [γ, v.isLt], ?_⟩
    dsimp only [substLexLeCNF]
    rw [mapCNF_eval]
    have hfun : (fun v : Fin (4 * n + 1 + 2) =>
        γ (if h1 : v.val < n then ⟨v.val, by omega⟩
           else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
           else ⟨n + k + (v.val - 2 * n), by omega⟩)) = a := by
      funext v
      by_cases h1 : v.val < n
      · have hlt : v.val < n + k := by omega
        simp only [h1, ↓reduceDIte, γ, hlt]
        have := haX ⟨v.val, h1⟩
        simpa [x] using this.symm
      · by_cases h2 : v.val < 2 * n
        · have hlt : (ω ⟨v.val - n, by omega⟩).val < n + k := (ω _).isLt
          simp only [h1, h2, ↓reduceDIte, γ, hlt]
          have := haY ⟨v.val - n, by omega⟩
          have hveq : (⟨n + (v.val - n), by omega⟩ : Fin (4 * n + 1 + 2)) = v :=
            Fin.ext (by dsimp only; omega)
          rw [hveq] at this
          simpa [y] using this.symm
        · have hn : ¬(n + k + (v.val - 2 * n) < n + k) := by omega
          simp only [h1, h2, ↓reduceDIte, γ, hn]
          congr 1; apply Fin.ext; dsimp only; omega
    rw [hfun]; exact hsat


end PNP.PseudoBooleanDominanceCore
