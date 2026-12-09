/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore

/-!
# Resolution over Polynomial Calculus (`Res_R(PC_d)` and `Res*_R(PC_d)`) Core

This module formalizes Khaniki's proof systems `Res_R(PC_d)` (DAG-like, `DAGResPCProof`) and
`Res*_R(PC_d)` (tree-like, `TreeResPCProof`) over any finite nontrivial commutative ring `R`
and degree bound `1 ≤ d` (Khaniki, *On Proof Complexity of Resolution over Polynomial Calculus*,
*ACM TOCL* 2022, `doi:10.1145/3506702`, *ECCC TR20-034*):

1. **Multiset-Aware Clause Merge, CNF Embedding, & Boolean Semantics (`Section 1`):**
   - Defines `listDiff`, `dedupMerge` (`count (dedupMerge A B) x = max (count A x) (count B x)`),
     `ResPCClause R n`, literal encoding `resPCLitPoly R l` (`X v - 1` for `+v`, `X v` for `¬v`),
     `cnfClauseToResPC`, `cnfToResPC`, `resPCClauseEval`, and `isBoolOrConstLit`.
   - Proves exact CNF evaluation equivalence (`resPCClauseEval_cnfClauseToResPC` under
     `[Nontrivial R]`).

2. **DAG-Like (`DAGResPCProof`) & Tree-Like (`TreeResPCProof`) Systems (`Section 2`):**
   - Formalizes `DAGResPCStep` and `TreeResPCTree` with axiom introduction, Boolean axioms
     `[X i, X i - 1]` (requiring `1 ≤ d`), zero axiom `[0]`, weakening, linear combination
     (`dedupMerge` of side clauses plus `a • f + b • g`), variable multiplication `X v * f`,
     nonzero-constant simplification (`C c` with `c ≠ 0`), and Boolean/constant contraction.
   - Proves unconditional soundness over `[CommRing R] [Nontrivial R]` (`dagResPC_sound`,
     `dagResPC_cnf_sound`, `treeResPC_sound`, `treeResPC_cnf_sound`), packages both systems as
     `CNFProofSystem`s (`dagResPCSystem`, `treeResPCSystem`), and provides lossless tree-to-DAG
     linearization (`treeResPCToDAGResPC` and composable `treeSubproofToDAGSteps`).

3. **Propositions 3.1 & 3.2 in Bounded Width (`Section 3`):**
   - **Proposition 3.1 (`monomialBoolTree`, `litProdBoolTree`):** derives `[m, m - C c]` for
     every monomial `c • ∏ X_v` and `[∏ litPoly l, ∏ litPoly l - 1]` for every literal product of
     degree `≤ d` in `TreeResPCTree` (and `DAGResPC`) of width `≤ 3`.
   - **Proposition 3.2 (`polyRingDisjTree`, `polyRingDisj_dag`):** derives `⋁_{a ∈ R} (p - C a)`
     for every polynomial `p` of degree `≤ d` over any `[CommRing R] [Finite R] [Nontrivial R]`
     (`1 ≤ d`) in width `≤ Nat.card R + 1`.
-/

set_option autoImplicit false

namespace PNP.ResPCRingSystemCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.AlgebraicProofCore (polyDeg polyDeg_neg polyDeg_X_le polyDeg_sum_le boolAssign)

/-! ## Section 1: Clause Merge Helpers, `resPCLitPoly`, and Semantics -/

section ClauseHelpers

/-- Remove one occurrence of each element of `xs` from `ys`. -/
def listDiff {α : Type} [DecidableEq α] : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => listDiff xs (ys.erase x)

/-- Element count in `listDiff xs ys` equals `ys.count a - xs.count a`. -/
theorem count_listDiff {α : Type} [DecidableEq α] (xs ys : List α) (a : α) :
    (listDiff xs ys).count a = ys.count a - xs.count a := by
  induction xs generalizing ys with
  | nil => simp [listDiff]
  | cons x xs ih =>
      dsimp only [listDiff]
      rw [ih (ys.erase x), List.count_erase, List.count_cons]
      by_cases hax : a = x
      · subst hax
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (x == a) = false := beq_false_of_ne (Ne.symm hax)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Length of `listDiff xs ys` is at most `ys.length`. -/
theorem length_listDiff_le {α : Type} [DecidableEq α] (xs ys : List α) :
    (listDiff xs ys).length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact le_rfl
  | cons x xs ih =>
      dsimp only [listDiff]
      exact le_trans (ih (ys.erase x)) List.length_erase_le

/-- Every element of `listDiff xs ys` belongs to `ys`. -/
theorem mem_listDiff_imp {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (ha : a ∈ listDiff xs ys) : a ∈ ys := by
  rw [← List.count_pos_iff, count_listDiff] at ha
  rw [← List.count_pos_iff]
  omega

/-- Membership characterization for `listDiff xs ys`. -/
theorem mem_listDiff_iff {α : Type} [DecidableEq α] {xs ys : List α} {a : α} :
    a ∈ listDiff xs ys ↔ xs.count a < ys.count a := by
  rw [← List.count_pos_iff, count_listDiff]
  omega

/-- Multiset union of `xs` and `ys`, preserving exact elementwise maximum multiplicities. -/
def dedupMerge {α : Type} [DecidableEq α] (xs ys : List α) : List α :=
  xs ++ listDiff xs ys

/-- Element count in `dedupMerge xs ys` equals `max (xs.count a) (ys.count a)`. -/
theorem count_dedupMerge {α : Type} [DecidableEq α] (xs ys : List α) (a : α) :
    (dedupMerge xs ys).count a = max (xs.count a) (ys.count a) := by
  dsimp only [dedupMerge]
  rw [List.count_append, count_listDiff]
  omega

/-- Membership in `dedupMerge xs ys` is disjunction of memberships in `xs` and `ys`. -/
theorem mem_dedupMerge_iff {α : Type} [DecidableEq α] {xs ys : List α} {a : α} :
    a ∈ dedupMerge xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  rw [← List.count_pos_iff, count_dedupMerge, ← List.count_pos_iff, ← List.count_pos_iff]
  omega

/-- Length of `dedupMerge xs ys` is at most `xs.length + ys.length`. -/
theorem length_dedupMerge_le {α : Type} [DecidableEq α] (xs ys : List α) :
    (dedupMerge xs ys).length ≤ xs.length + ys.length := by
  dsimp only [dedupMerge]
  rw [List.length_append]
  exact Nat.add_le_add_left (length_listDiff_le xs ys) xs.length

/-- `dedupMerge xs ys` is a permutation of `ys ++ listDiff ys xs`. -/
theorem dedupMerge_perm_right {α : Type} [DecidableEq α] (xs ys : List α) :
    List.Perm (dedupMerge xs ys) (ys ++ listDiff ys xs) := by
  rw [List.perm_iff_count]
  intro a
  rw [count_dedupMerge, List.count_append, count_listDiff]
  omega

/-- If `xs` and `ys` are duplicate-free, then `dedupMerge xs ys` is duplicate-free. -/
theorem nodup_dedupMerge {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) : (dedupMerge xs ys).Nodup := by
  rw [List.nodup_iff_count_le_one] at hx hy ⊢
  intro a
  rw [count_dedupMerge]
  exact max_le (hx a) (hy a)

/-- Length of a list whose every element belongs to `u` with count `≤ 1` is at most `u.length`. -/
theorem length_le_of_count_le {α : Type} [DecidableEq α] (xs u : List α)
    (hcnt : ∀ a, xs.count a ≤ u.count a) : xs.length ≤ u.length := by
  induction xs generalizing u with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have hx : x ∈ u := by
        rw [← List.count_pos_iff]
        have := hcnt x
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
        omega
      have hlen_u : (u.erase x).length + 1 = u.length := by
        rw [List.length_erase_of_mem hx]
        have hpos : 0 < u.length := List.length_pos_of_mem hx
        omega
      have ih_res := ih (u.erase x) fun a => by
        have hca := hcnt a
        rw [List.count_erase]
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true, ↓reduceIte]
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hca
          omega
        · have hne : (x == a) = false := beq_false_of_ne (Ne.symm hax)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte] at hca
          omega
      rw [List.length_cons, ← hlen_u]
      exact Nat.add_le_add_right ih_res 1

end ClauseHelpers

section ResPCClauses

/-- A `PC_d`-clause over `R` in `n` variables, represented as a list of polynomial equations
`p = 0`. -/
abbrev ResPCClause (R : Type) [CommRing R] (n : Nat) := List (MvPolynomial (Fin n) R)

/-- Polynomial encoding of a Boolean literal in `Res_R(PC_d)`: `X v - 1` for `+v` (`x_v = 1`) and
`X v` for `¬v` (`x_v = 0`). -/
noncomputable def resPCLitPoly (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin n) R :=
  if l.sign then MvPolynomial.X l.var - 1 else MvPolynomial.X l.var

/-- Degree of `resPCLitPoly R l` is at most `1`. -/
theorem polyDeg_resPCLitPoly_le (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    polyDeg (resPCLitPoly R l) ≤ 1 := by
  dsimp only [resPCLitPoly]
  split_ifs
  · dsimp only [polyDeg]
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    have hX : polyDeg (MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≤ 1 := polyDeg_X_le l.var
    have h1 : (-1 : MvPolynomial (Fin n) R).totalDegree = 0 := by
      rw [← polyDeg, polyDeg_neg]
      simp [polyDeg]
    dsimp only [polyDeg] at hX
    omega
  · exact polyDeg_X_le l.var

/-- Evaluation of `resPCLitPoly R l` at `boolAssign R α`: `0` when `l.eval α = true`, else `1` or
`-1`. -/
theorem eval_resPCLitPoly (R : Type) [CommRing R] {n : Nat} (l : Lit n) (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R α) (resPCLitPoly R l) =
      if l.eval α then 0 else if l.sign then -1 else 1 := by
  by_cases hs : l.sign = true <;> by_cases ha : α l.var = true <;>
    simp [resPCLitPoly, Lit.eval, boolAssign, hs, ha]

/-- Over any nontrivial commutative ring `R`, `resPCLitPoly R l` evaluates to `0` at `boolAssign R α`
iff `l.eval α = true`. -/
theorem eval_resPCLitPoly_eq_zero_iff (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
    (l : Lit n) (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign R α) (resPCLitPoly R l) = 0 ↔ l.eval α = true := by
  rw [eval_resPCLitPoly]
  cases hev : l.eval α <;> cases hs : l.sign
  · simp [one_ne_zero]
  · simp [neg_eq_zero, one_ne_zero]
  · simp
  · simp

/-- Encode a CNF clause `c : Clause n` as a `ResPCClause R n` of degree-`≤ 1` polynomials. -/
noncomputable def cnfClauseToResPC (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    ResPCClause R n :=
  c.map (resPCLitPoly R)

/-- Every polynomial in `cnfClauseToResPC R c` has degree at most `1`. -/
theorem polyDeg_mem_cnfClauseToResPC_le (R : Type) [CommRing R] {n : Nat} (c : Clause n)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ cnfClauseToResPC R c) : polyDeg p ≤ 1 := by
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
  exact polyDeg_resPCLitPoly_le R l

/-- Encode a `CNF n` formula as a list of `ResPCClause R n` axioms. -/
noncomputable def cnfToResPC (R : Type) [CommRing R] {n : Nat} (cnf : CNF n) :
    List (ResPCClause R n) :=
  cnf.map (cnfClauseToResPC R)

/-- Every polynomial in every clause of `cnfToResPC R cnf` has degree at most `1`. -/
theorem polyDeg_mem_cnfToResPC_le (R : Type) [CommRing R] {n : Nat} (cnf : CNF n)
    {C : ResPCClause R n} (hC : C ∈ cnfToResPC R cnf)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ C) : polyDeg p ≤ 1 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC
  exact polyDeg_mem_cnfClauseToResPC_le R c hp

/-- Disjunctive semantic evaluation of a `ResPCClause`: at least one equation `p = 0` holds under
`x : Fin n → R`. -/
def resPCClauseEval {R : Type} [CommRing R] {n : Nat} (x : Fin n → R)
    (C : ResPCClause R n) : Prop :=
  ∃ p ∈ C, MvPolynomial.eval x p = 0

/-- The empty `ResPCClause` never evaluates to true. -/
theorem resPCClauseEval_nil {R : Type} [CommRing R] {n : Nat} (x : Fin n → R) :
    ¬ resPCClauseEval x ([] : ResPCClause R n) := by
  rintro ⟨_, h, _⟩
  cases h

/-- `resPCClauseEval` commutes with `dedupMerge`. -/
theorem resPCClauseEval_dedupMerge {R : Type} [CommRing R] {n : Nat} (x : Fin n → R)
    (A B : ResPCClause R n) :
    resPCClauseEval x (dedupMerge A B) ↔ resPCClauseEval x A ∨ resPCClauseEval x B := by
  constructor
  · rintro ⟨p, hp, hev⟩
    rcases mem_dedupMerge_iff.mp hp with hA | hB
    · exact Or.inl ⟨p, hA, hev⟩
    · exact Or.inr ⟨p, hB, hev⟩
  · rintro (⟨p, hp, hev⟩ | ⟨p, hp, hev⟩)
    · exact ⟨p, mem_dedupMerge_iff.mpr (Or.inl hp), hev⟩
    · exact ⟨p, mem_dedupMerge_iff.mpr (Or.inr hp), hev⟩

/-- Over any nontrivial commutative ring `R`, `cnfClauseToResPC R c` holds under `boolAssign R α`
iff `c.eval α = true`. -/
theorem resPCClauseEval_cnfClauseToResPC {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (c : Clause n) (α : Fin n → Bool) :
    resPCClauseEval (boolAssign R α) (cnfClauseToResPC R c) ↔ c.eval α = true := by
  rw [PigeonholeTreeResolution.Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨p, hp, hev⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact ⟨l, hl, (eval_resPCLitPoly_eq_zero_iff R l α).mp hev⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨resPCLitPoly R l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (eval_resPCLitPoly_eq_zero_iff R l α).mpr hev⟩

/-- Predicate identifying Boolean literals (`X i`, `X i - 1`) and constants (`0`, `C c`), whose
idempotence/scalar contraction preserves low-degree `PC` derivations. -/
def isBoolOrConstLit (R : Type) [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) : Prop :=
  p = 0 ∨ (∃ c : R, p = MvPolynomial.C c) ∨
    (∃ i : Fin n, p = MvPolynomial.X i ∨ p = MvPolynomial.X i - 1)

/-- `0` satisfies `isBoolOrConstLit`. -/
theorem isBoolOrConstLit_zero (R : Type) [CommRing R] {n : Nat} :
    isBoolOrConstLit R (0 : MvPolynomial (Fin n) R) := Or.inl rfl

/-- `MvPolynomial.C c` satisfies `isBoolOrConstLit`. -/
theorem isBoolOrConstLit_C (R : Type) [CommRing R] {n : Nat} (c : R) :
    isBoolOrConstLit R (MvPolynomial.C c : MvPolynomial (Fin n) R) := Or.inr (Or.inl ⟨c, rfl⟩)

/-- `MvPolynomial.X i` satisfies `isBoolOrConstLit`. -/
theorem isBoolOrConstLit_X (R : Type) [CommRing R] {n : Nat} (i : Fin n) :
    isBoolOrConstLit R (MvPolynomial.X i : MvPolynomial (Fin n) R) :=
  Or.inr (Or.inr ⟨i, Or.inl rfl⟩)

/-- `MvPolynomial.X i - 1` satisfies `isBoolOrConstLit`. -/
theorem isBoolOrConstLit_X_sub_one (R : Type) [CommRing R] {n : Nat} (i : Fin n) :
    isBoolOrConstLit R (MvPolynomial.X i - 1 : MvPolynomial (Fin n) R) :=
  Or.inr (Or.inr ⟨i, Or.inr rfl⟩)

end ResPCClauses

/-! ## Section 2: `DAGResPCProof` (`Res_R(PC_d)`), `TreeResPCProof` (`Res*_R(PC_d)`), & Soundness -/

section DAGAndTreeResPC

/-- Single inference step in a DAG-like `Res_R(PC_d)` derivation over `n` variables. -/
inductive DAGResPCStep (R : Type) [CommRing R] (n : Nat) where
  -- Introduce an initial axiom clause `c` from the formula.
  | axiomClause (c : ResPCClause R n)
  -- Introduce the degree-`1` Boolean axiom `[X i, X i - 1]` (requires `1 ≤ d`).
  | boolAx (i : Fin n)
  -- Introduce the trivial constant zero clause `[0]`.
  | zeroAx
  -- Weaken a prior clause `prev[idx]` by appending extra polynomials `extra`.
  | weaken (idx : Nat) (extra : ResPCClause R n)
  -- Combine `f ∈ prev[i₁]` and `g ∈ prev[i₂]` into `a • f + b • g`, merging side clauses.
  | lincomb (a b : R) (i₁ i₂ : Nat) (f g : MvPolynomial (Fin n) R)
  -- Multiply `f ∈ prev[idx]` by variable `X v`.
  | mulVar (v : Fin n) (idx : Nat) (f : MvPolynomial (Fin n) R)
  -- Delete a nonzero scalar constant `C c` (`c ≠ 0`) from `prev[idx]`.
  | simplify (idx : Nat) (c : R)
  -- Contract one duplicate copy of a Boolean or constant literal `l` in `prev[idx]`.
  | contractBool (idx : Nat) (l : MvPolynomial (Fin n) R)

/-- Evaluate the `ResPCClause` produced by one `DAGResPCStep` given prefix `prev`. -/
noncomputable def dagResPCStepClause {R : Type} [CommRing R] {n : Nat}
    (prev : List (ResPCClause R n)) : DAGResPCStep R n → ResPCClause R n
  | .axiomClause c => c
  | .boolAx i => [MvPolynomial.X i, MvPolynomial.X i - 1]
  | .zeroAx => [0]
  | .weaken idx extra => prev.getD idx [] ++ extra
  | .lincomb a b i₁ i₂ f g =>
      dedupMerge ((prev.getD i₁ []).erase f) ((prev.getD i₂ []).erase g) ++ [a • f + b • g]
  | .mulVar v idx f => ((prev.getD idx []).erase f) ++ [MvPolynomial.X v * f]
  | .simplify idx c => (prev.getD idx []).erase (MvPolynomial.C c)
  | .contractBool idx l => (prev.getD idx []).erase l

/-- Validity predicate for one `DAGResPCStep` against `axioms`, degree cap `d`, and prefix
`prev`. Requires `1 ≤ d` for `boolAx` and `polyDeg ≤ d` on every introduced polynomial. -/
noncomputable def DAGResPCStep.isValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) (prev : List (ResPCClause R n)) :
    DAGResPCStep R n → Bool
  | .axiomClause c =>
      decide (c ∈ axioms) && c.all (fun p => decide (polyDeg p ≤ d))
  | .boolAx _ => decide (1 ≤ d)
  | .zeroAx => true
  | .weaken idx extra =>
      decide (idx < prev.length) && extra.all (fun p => decide (polyDeg p ≤ d))
  | .lincomb a b i₁ i₂ f g =>
      decide (i₁ < prev.length) && decide (i₂ < prev.length) &&
      decide (f ∈ prev.getD i₁ []) && decide (g ∈ prev.getD i₂ []) &&
      decide (polyDeg (a • f + b • g) ≤ d)
  | .mulVar v idx f =>
      decide (idx < prev.length) && decide (f ∈ prev.getD idx []) &&
      decide (polyDeg (MvPolynomial.X v * f) ≤ d)
  | .simplify idx c =>
      decide (idx < prev.length) && decide (c ≠ 0) &&
      decide (MvPolynomial.C c ∈ prev.getD idx [])
  | .contractBool idx l =>
      decide (idx < prev.length) && decide (isBoolOrConstLit R l) &&
      decide (2 ≤ (prev.getD idx []).count l)

/-- Accumulate derived `ResPCClause`s for a list of `DAGResPCStep`s starting from `acc`. -/
noncomputable def dagResPCLinesAux {R : Type} [CommRing R] {n : Nat}
    (acc : List (ResPCClause R n)) : List (DAGResPCStep R n) → List (ResPCClause R n)
  | [] => acc
  | s :: ss => dagResPCLinesAux (acc ++ [dagResPCStepClause acc s]) ss

/-- Full list of derived `ResPCClause`s for `steps`. -/
noncomputable def dagResPCLines {R : Type} [CommRing R] {n : Nat}
    (steps : List (DAGResPCStep R n)) : List (ResPCClause R n) :=
  dagResPCLinesAux [] steps

/-- Sequential validity checker for a list of `DAGResPCStep`s. -/
noncomputable def dagResPCStepsValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) (acc : List (ResPCClause R n)) :
    List (DAGResPCStep R n) → Bool
  | [] => true
  | s :: ss =>
      s.isValid axioms d acc &&
      dagResPCStepsValid axioms d (acc ++ [dagResPCStepClause acc s]) ss

/-- Length of `dagResPCLinesAux acc steps` equals `acc.length + steps.length`. -/
theorem dagResPCLinesAux_length {R : Type} [CommRing R] {n : Nat}
    (acc : List (ResPCClause R n)) (steps : List (DAGResPCStep R n)) :
    (dagResPCLinesAux acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [dagResPCLinesAux]
  | cons s ss ih =>
      dsimp only [dagResPCLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Appending two step lists executes `dagResPCLinesAux` sequentially. -/
theorem dagResPCLinesAux_append {R : Type} [CommRing R] {n : Nat}
    (acc : List (ResPCClause R n)) (s₁ s₂ : List (DAGResPCStep R n)) :
    dagResPCLinesAux acc (s₁ ++ s₂) = dagResPCLinesAux (dagResPCLinesAux acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Appending two step lists checks `dagResPCStepsValid` sequentially. -/
theorem dagResPCStepsValid_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) (acc : List (ResPCClause R n)) (s₁ s₂ : List (DAGResPCStep R n)) :
    dagResPCStepsValid axioms d acc (s₁ ++ s₂) =
      (dagResPCStepsValid axioms d acc s₁ &&
        dagResPCStepsValid axioms d (dagResPCLinesAux acc s₁) s₂) := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [List.cons_append, dagResPCStepsValid, dagResPCLinesAux]
      rw [ih, Bool.and_assoc]

/-- Prefix elements of `dagResPCLinesAux acc steps` stay invariant at indices `< acc.length`. -/
theorem dagResPCLinesAux_getD_lt {R : Type} [CommRing R] {n : Nat}
    (acc steps : List (ResPCClause R n)) {k : Nat} (hk : k < acc.length) :
    (acc ++ steps).getD k [] = acc.getD k [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Prefix elements of `dagResPCLinesAux acc steps` stay invariant under step extensions. -/
theorem dagResPCLinesAux_getD_step_lt {R : Type} [CommRing R] {n : Nat}
    (acc : List (ResPCClause R n)) (steps : List (DAGResPCStep R n))
    {k : Nat} (hk : k < acc.length) :
    (dagResPCLinesAux acc steps).getD k [] = acc.getD k [] := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [dagResPCLinesAux]
      rw [ih (acc ++ [dagResPCStepClause acc s]) (by rw [List.length_append]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- A valid DAG-like `Res_R(PC_d)` refutation of `axioms` deriving the empty clause `[]`. -/
structure DAGResPCProof (R : Type) [CommRing R] {n : Nat} (d : Nat)
    (axioms : List (ResPCClause R n)) where
  -- Sequence of derivation steps.
  steps : List (DAGResPCStep R n)
  -- Sequential validity of all derivation steps.
  valid : dagResPCStepsValid axioms d [] steps = true
  -- Non-emptiness of the step sequence.
  nonempty : steps ≠ []
  -- The final derived clause is the empty clause `[]`.
  last_nil : (dagResPCLines steps).getLast? = some []

/-- Step count (`π.steps.length`) of a `DAGResPCProof`. -/
def DAGResPCProof.size {R : Type} [CommRing R] {n : Nat} {d : Nat}
    {axioms : List (ResPCClause R n)} (π : DAGResPCProof R d axioms) : Nat :=
  π.steps.length

/-- Maximum width (number of polynomial equations per clause) across a list of `ResPCClause`s. -/
def resPCClausesWidth {R : Type} [CommRing R] {n : Nat} (cs : List (ResPCClause R n)) : Nat :=
  cs.foldl (fun m c => max m c.length) 0

/-- Width of a `DAGResPCProof`: maximum clause length across all derived lines. -/
noncomputable def DAGResPCProof.width {R : Type} [CommRing R] {n : Nat} {d : Nat}
    {axioms : List (ResPCClause R n)} (π : DAGResPCProof R d axioms) : Nat :=
  resPCClausesWidth (dagResPCLines π.steps)

/-- Every `DAGResPCProof` has size at least `1`. -/
theorem DAGResPCProof.one_le_size {R : Type} [CommRing R] {n : Nat} {d : Nat}
    {axioms : List (ResPCClause R n)} (π : DAGResPCProof R d axioms) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- Every clause in `cs` has length at most `resPCClausesWidth cs`. -/
theorem length_le_resPCClausesWidth {R : Type} [CommRing R] {n : Nat} {cs : List (ResPCClause R n)}
    {c : ResPCClause R n} (hc : c ∈ cs) : c.length ≤ resPCClausesWidth cs := by
  suffices h : ∀ (ds : List (ResPCClause R n)) (init : Nat),
      (∀ x ∈ ds, x.length ≤ ds.foldl (fun m y => max m y.length) init) ∧
      init ≤ ds.foldl (fun m y => max m y.length) init from
    (h cs 0).1 c hc
  intro ds
  induction ds with
  | nil => intro init; exact ⟨fun _ hx => False.elim (by cases hx), le_rfl⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init d.length)
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right _ _) ih2
      · exact ih1 x hmem

/-- If every clause in `cs` has length `≤ w`, then `resPCClausesWidth cs ≤ w`. -/
theorem resPCClausesWidth_le_of_all {R : Type} [CommRing R] {n : Nat} {cs : List (ResPCClause R n)} {w : Nat}
    (h : ∀ c ∈ cs, c.length ≤ w) : resPCClausesWidth cs ≤ w := by
  suffices hgen : ∀ (ds : List (ResPCClause R n)) (init : Nat),
      init ≤ w → (∀ c ∈ ds, c.length ≤ w) →
      ds.foldl (fun m c => max m c.length) init ≤ w from
    hgen cs 0 (Nat.zero_le w) h
  intro ds
  induction ds with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hds
      exact ih (max init d.length) (max_le hi (hds d List.mem_cons_self))
        (fun c hc => hds c (List.mem_cons_of_mem _ hc))

/-- Every derived clause in `dagResPCLines steps` has all polynomials of degree `≤ d`. -/
theorem dagResPCLines_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} :
    ∀ (steps : List (DAGResPCStep R n)) (acc : List (ResPCClause R n)),
      (∀ C ∈ acc, ∀ p ∈ C, polyDeg p ≤ d) →
      dagResPCStepsValid axioms d acc steps = true →
      ∀ C ∈ dagResPCLinesAux acc steps, ∀ p ∈ C, polyDeg p ≤ d
  | [], _, hacc, _, C, hC => hacc C hC
  | s :: ss, acc, hacc, hv, C, hC => by
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      dsimp only [dagResPCLinesAux] at hC
      refine dagResPCLines_deg_le ss (acc ++ [dagResPCStepClause acc s]) ?_ hv.2 C hC
      intro D hD p hp
      rcases List.mem_append.mp hD with hD_acc | hD_last
      · exact hacc D hD_acc p hp
      · rw [List.mem_singleton] at hD_last
        subst hD_last
        have hstep := hv.1
        cases s with
        | axiomClause c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hstep
            exact hstep.2 p hp
        | boolAx i =>
            have hd1 : 1 ≤ d := of_decide_eq_true hstep
            dsimp only [dagResPCStepClause] at hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact le_trans (polyDeg_X_le i) hd1
            · exact le_trans (polyDeg_resPCLitPoly_le R ⟨i, true⟩) hd1
        | zeroAx =>
            dsimp only [dagResPCStepClause] at hp
            rw [List.mem_singleton.mp hp]
            simp [polyDeg]
        | weaken idx extra =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true] at hstep
            dsimp only [dagResPCStepClause] at hp
            rcases List.mem_append.mp hp with hp_prev | hp_ex
            · have hidx_mem : acc.getD idx [] ∈ acc := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1, Option.getD_some]
                exact List.getElem_mem hstep.1
              exact hacc _ hidx_mem p hp_prev
            · exact hstep.2 p hp_ex
        | lincomb a b i₁ i₂ f g =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨⟨⟨hi₁, hi₂⟩, _⟩, _⟩, hdeg⟩ := hstep
            dsimp only [dagResPCStepClause] at hp
            rcases List.mem_append.mp hp with hp_m | hp_s
            · rcases mem_dedupMerge_iff.mp hp_m with h1 | h2
              · have hm1 : acc.getD i₁ [] ∈ acc := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
                  exact List.getElem_mem hi₁
                exact hacc _ hm1 p (List.mem_of_mem_erase h1)
              · have hm2 : acc.getD i₂ [] ∈ acc := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
                  exact List.getElem_mem hi₂
                exact hacc _ hm2 p (List.mem_of_mem_erase h2)
            · rw [List.mem_singleton.mp hp_s]
              exact hdeg
        | mulVar v idx f =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, _⟩, hdeg⟩ := hstep
            dsimp only [dagResPCStepClause] at hp
            rcases List.mem_append.mp hp with hp_p | hp_s
            · have hm : acc.getD idx [] ∈ acc := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact List.getElem_mem hidx
              exact hacc _ hm p (List.mem_of_mem_erase hp_p)
            · rw [List.mem_singleton.mp hp_s]
              exact hdeg
        | simplify idx c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            dsimp only [dagResPCStepClause] at hp
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1.1, Option.getD_some]
              exact List.getElem_mem hstep.1.1
            exact hacc _ hm p (List.mem_of_mem_erase hp)
        | contractBool idx l =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            dsimp only [dagResPCStepClause] at hp
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1.1, Option.getD_some]
              exact List.getElem_mem hstep.1.1
            exact hacc _ hm p (List.mem_of_mem_erase hp)

/-- Soundness invariant for `dagResPCLinesAux`: any `{0, 1}`-valued ring assignment satisfying
`axioms` satisfies every derived clause in `dagResPCLinesAux acc steps`. -/
theorem dagResPCLinesAux_sound {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} (x : Fin n → R)
    (hax : ∀ C ∈ axioms, resPCClauseEval x C)
    (hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    ∀ (steps : List (DAGResPCStep R n)) (acc : List (ResPCClause R n)),
      (∀ C ∈ acc, resPCClauseEval x C) →
      dagResPCStepsValid axioms d acc steps = true →
      ∀ C ∈ dagResPCLinesAux acc steps, resPCClauseEval x C
  | [], _, hacc, _, C, hC => hacc C hC
  | s :: ss, acc, hacc, hv, C, hC => by
      simp only [dagResPCStepsValid, Bool.and_eq_true] at hv
      dsimp only [dagResPCLinesAux] at hC
      refine dagResPCLinesAux_sound x hax hbool ss (acc ++ [dagResPCStepClause acc s]) ?_ hv.2 C hC
      intro D hD
      rcases List.mem_append.mp hD with hD_acc | hD_last
      · exact hacc D hD_acc
      · rw [List.mem_singleton] at hD_last
        subst hD_last
        have hstep := hv.1
        cases s with
        | axiomClause c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            exact hax c hstep.1
        | boolAx i =>
            dsimp only [dagResPCStepClause, resPCClauseEval]
            rcases hbool i with hx0 | hx1
            · exact ⟨MvPolynomial.X i, List.mem_cons_self, by simp [hx0]⟩
            · exact ⟨MvPolynomial.X i - 1, List.mem_cons_of_mem _ List.mem_cons_self, by simp [hx1]⟩
        | zeroAx =>
            exact ⟨0, List.mem_cons_self, by simp⟩
        | weaken idx extra =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1, Option.getD_some]
              exact List.getElem_mem hstep.1
            obtain ⟨p, hp, hev⟩ := hacc _ hm
            exact ⟨p, List.mem_append_left extra hp, hev⟩
        | lincomb a b i₁ i₂ f g =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨⟨⟨hi₁, hi₂⟩, _⟩, _⟩, _⟩ := hstep
            have hm1 : acc.getD i₁ [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
              exact List.getElem_mem hi₁
            have hm2 : acc.getD i₂ [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
              exact List.getElem_mem hi₂
            obtain ⟨p₁, hp₁, hev₁⟩ := hacc _ hm1
            obtain ⟨p₂, hp₂, hev₂⟩ := hacc _ hm2
            dsimp only [dagResPCStepClause]
            by_cases hf1 : p₁ = f
            · by_cases hg2 : p₂ = g
              · refine ⟨a • f + b • g, List.mem_append_right _ List.mem_cons_self, ?_⟩
                simp only [map_add, Algebra.smul_def, map_mul, ← hf1, ← hg2, hev₁, hev₂,
                  mul_zero, add_zero]
              · have hp₂e : p₂ ∈ (acc.getD i₂ []).erase g :=
                  (List.mem_erase_of_ne hg2).mpr hp₂
                exact ⟨p₂, List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inr hp₂e)), hev₂⟩
            · have hp₁e : p₁ ∈ (acc.getD i₁ []).erase f :=
                (List.mem_erase_of_ne hf1).mpr hp₁
              exact ⟨p₁, List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inl hp₁e)), hev₁⟩
        | mulVar v idx f =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep.1.1, Option.getD_some]
              exact List.getElem_mem hstep.1.1
            obtain ⟨p, hp, hev⟩ := hacc _ hm
            dsimp only [dagResPCStepClause]
            by_cases hpf : p = f
            · exact ⟨MvPolynomial.X v * f, List.mem_append_right _ List.mem_cons_self,
                by rw [map_mul, ← hpf, hev, mul_zero]⟩
            · exact ⟨p, List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp), hev⟩
        | simplify idx c =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, hcnz⟩, _⟩ := hstep
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact List.getElem_mem hidx
            obtain ⟨p, hp, hev⟩ := hacc _ hm
            dsimp only [dagResPCStepClause]
            by_cases hpc : p = MvPolynomial.C c
            · rw [hpc, MvPolynomial.eval_C] at hev
              exact absurd hev hcnz
            · exact ⟨p, (List.mem_erase_of_ne hpc).mpr hp, hev⟩
        | contractBool idx l =>
            simp only [DAGResPCStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hstep
            obtain ⟨⟨hidx, _⟩, hcnt⟩ := hstep
            have hm : acc.getD idx [] ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact List.getElem_mem hidx
            obtain ⟨p, hp, hev⟩ := hacc _ hm
            dsimp only [dagResPCStepClause]
            by_cases hpl : p = l
            · subst hpl
              have hmem_e : p ∈ (acc.getD idx []).erase p := by
                rw [← List.count_pos_iff]
                simp only [List.count_erase, beq_self_eq_true, ↓reduceIte]
                omega
              exact ⟨p, hmem_e, hev⟩
            · exact ⟨p, (List.mem_erase_of_ne hpl).mpr hp, hev⟩

/-- Soundness of `DAGResPCProof`: no `{0, 1}`-valued assignment satisfies every clause in `axioms`. -/
theorem dagResPC_sound {R : Type} [CommRing R] {n d : Nat} {axioms : List (ResPCClause R n)}
    (π : DAGResPCProof R d axioms) (x : Fin n → R)
    (hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    ¬ ∀ C ∈ axioms, resPCClauseEval x C := by
  intro hax
  have hnil_mem : ([] : ResPCClause R n) ∈ dagResPCLines π.steps :=
    List.mem_of_getLast? π.last_nil
  exact resPCClauseEval_nil x (dagResPCLinesAux_sound x hax hbool π.steps []
    (fun _ h => False.elim (by cases h)) π.valid [] hnil_mem)

/-- `DAGResPCProof` is sound over `cnfToResPC R cnf` for any nontrivial commutative ring `R`. -/
theorem dagResPC_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n d : Nat} {cnf : CNF n}
    (π : DAGResPCProof R d (cnfToResPC R cnf)) : cnf.Unsatisfiable := by
  intro α
  cases hsat : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      apply dagResPC_sound π (boolAssign R α) (fun i => by
        by_cases ha : α i = true <;> simp [boolAssign, ha])
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact (resPCClauseEval_cnfClauseToResPC c α).mpr
        ((PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf α).mp hsat c hc)

/-- Package `DAGResPCProof R d (cnfToResPC R cnf)` (`Res_R(PC_d)`) as a `CNFProofSystem`. -/
noncomputable def dagResPCSystem (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    CNFProofSystem where
  Proof cnf := DAGResPCProof R d (cnfToResPC R cnf)
  size π := π.size
  sound := dagResPC_cnf_sound

/-- Tree-like `Res*_R(PC_d)` derivation tree over `n` variables. -/
inductive TreeResPCTree (R : Type) [CommRing R] (n : Nat) where
  -- Introduce an axiom clause `c`.
  | axiomLeaf (c : ResPCClause R n)
  -- Introduce the Boolean axiom `[X i, X i - 1]` (`1 ≤ d`).
  | boolAxLeaf (i : Fin n)
  -- Introduce the zero axiom `[0]`.
  | zeroAxLeaf
  -- Weaken the derived clause of `sub` by appending `extra`.
  | weaken (extra : ResPCClause R n) (sub : TreeResPCTree R n)
  -- Combine `f ∈ left.rootClause` and `g ∈ right.rootClause` into `a • f + b • g`.
  | lincomb (a b : R) (f g : MvPolynomial (Fin n) R) (left right : TreeResPCTree R n)
  -- Multiply `f ∈ sub.rootClause` by `X v`.
  | mulVar (v : Fin n) (f : MvPolynomial (Fin n) R) (sub : TreeResPCTree R n)
  -- Delete a nonzero constant `C k` (`k ≠ 0`) from `sub.rootClause`.
  | simplify (k : R) (sub : TreeResPCTree R n)
  -- Contract one duplicate occurrence of a Boolean or constant literal `l`.
  | contractBool (l : MvPolynomial (Fin n) R) (sub : TreeResPCTree R n)

/-- Clause derived at the root of a `TreeResPCTree`. -/
noncomputable def TreeResPCTree.rootClause {R : Type} [CommRing R] {n : Nat} :
    TreeResPCTree R n → ResPCClause R n
  | .axiomLeaf c => c
  | .boolAxLeaf i => [MvPolynomial.X i, MvPolynomial.X i - 1]
  | .zeroAxLeaf => [0]
  | .weaken extra sub => sub.rootClause ++ extra
  | .lincomb a b f g left right =>
      dedupMerge (left.rootClause.erase f) (right.rootClause.erase g) ++ [a • f + b • g]
  | .mulVar v f sub => (sub.rootClause.erase f) ++ [MvPolynomial.X v * f]
  | .simplify k sub => sub.rootClause.erase (MvPolynomial.C k)
  | .contractBool l sub => sub.rootClause.erase l

/-- Total number of nodes (leaves and inference steps) in a `TreeResPCTree`. -/
def TreeResPCTree.size {R : Type} [CommRing R] {n : Nat} : TreeResPCTree R n → Nat
  | .axiomLeaf _ => 1
  | .boolAxLeaf _ => 1
  | .zeroAxLeaf => 1
  | .weaken _ sub => 1 + sub.size
  | .lincomb _ _ _ _ left right => 1 + left.size + right.size
  | .mulVar _ _ sub => 1 + sub.size
  | .simplify _ sub => 1 + sub.size
  | .contractBool _ sub => 1 + sub.size

/-- Every `TreeResPCTree` has size at least `1`. -/
theorem TreeResPCTree.one_le_size {R : Type} [CommRing R] {n : Nat} (t : TreeResPCTree R n) : 1 ≤ t.size := by
  cases t <;> dsimp only [TreeResPCTree.size] <;> omega

/-- Width (maximum clause length across all nodes) of a `TreeResPCTree`. -/
noncomputable def TreeResPCTree.width {R : Type} [CommRing R] {n : Nat} :
    TreeResPCTree R n → Nat
  | .axiomLeaf c => c.length
  | .boolAxLeaf _ => 2
  | .zeroAxLeaf => 1
  | .weaken extra sub => max (sub.rootClause.length + extra.length) sub.width
  | .lincomb a b f g left right =>
      max (TreeResPCTree.lincomb a b f g left right).rootClause.length (max left.width right.width)
  | .mulVar v f sub => max (TreeResPCTree.mulVar v f sub).rootClause.length sub.width
  | .simplify k sub => max (TreeResPCTree.simplify k sub).rootClause.length sub.width
  | .contractBool l sub => max (TreeResPCTree.contractBool l sub).rootClause.length sub.width

/-- The root clause length of `t` is at most `t.width`. -/
theorem TreeResPCTree.rootClause_length_le_width {R : Type} [CommRing R] {n : Nat}
    (t : TreeResPCTree R n) : t.rootClause.length ≤ t.width := by
  cases t with
  | axiomLeaf c => exact le_rfl
  | boolAxLeaf i => simp [TreeResPCTree.rootClause, TreeResPCTree.width]
  | zeroAxLeaf => simp [TreeResPCTree.rootClause, TreeResPCTree.width]
  | weaken extra sub =>
      dsimp only [TreeResPCTree.rootClause, TreeResPCTree.width]
      rw [List.length_append]
      exact le_max_left _ _
  | lincomb _ _ _ _ _ _ => exact le_max_left _ _
  | mulVar _ _ _ => exact le_max_left _ _
  | simplify _ _ => exact le_max_left _ _
  | contractBool _ _ => exact le_max_left _ _

/-- Validity checker for a `TreeResPCTree` against `axioms` and degree cap `d`. -/
noncomputable def TreeResPCTree.isValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (ResPCClause R n)) (d : Nat) : TreeResPCTree R n → Bool
  | .axiomLeaf c => decide (c ∈ axioms) && c.all (fun p => decide (polyDeg p ≤ d))
  | .boolAxLeaf _ => decide (1 ≤ d)
  | .zeroAxLeaf => true
  | .weaken extra sub =>
      sub.isValid axioms d && extra.all (fun p => decide (polyDeg p ≤ d))
  | .lincomb a b f g left right =>
      left.isValid axioms d && right.isValid axioms d &&
      decide (f ∈ left.rootClause) && decide (g ∈ right.rootClause) &&
      decide (polyDeg (a • f + b • g) ≤ d)
  | .mulVar v f sub =>
      sub.isValid axioms d && decide (f ∈ sub.rootClause) &&
      decide (polyDeg (MvPolynomial.X v * f) ≤ d)
  | .simplify k sub =>
      sub.isValid axioms d && decide (k ≠ 0) &&
      decide (MvPolynomial.C k ∈ sub.rootClause)
  | .contractBool l sub =>
      sub.isValid axioms d && decide (isBoolOrConstLit R l) &&
      decide (2 ≤ sub.rootClause.count l)

/-- Monotonicity of `TreeResPCTree.isValid` under inclusion of axiom lists. -/
theorem TreeResPCTree.isValid_mono {R : Type} [CommRing R] {n d : Nat}
    {ax₁ ax₂ : List (ResPCClause R n)} (hsub : ∀ c ∈ ax₁, c ∈ ax₂) :
    ∀ t : TreeResPCTree R n, t.isValid ax₁ d = true → t.isValid ax₂ d = true
  | .axiomLeaf c, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hsub c hv.1, hv.2⟩
  | .boolAxLeaf _, hv => hv
  | .zeroAxLeaf, hv => hv
  | .weaken extra sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨TreeResPCTree.isValid_mono hsub sub hv.1, hv.2⟩
  | .lincomb a b f g left right, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨⟨⟨TreeResPCTree.isValid_mono hsub left hv.1.1.1.1,
        TreeResPCTree.isValid_mono hsub right hv.1.1.1.2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
  | .mulVar v f sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨TreeResPCTree.isValid_mono hsub sub hv.1.1, hv.1.2⟩, hv.2⟩
  | .simplify k sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨TreeResPCTree.isValid_mono hsub sub hv.1.1, hv.1.2⟩, hv.2⟩
  | .contractBool l sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv ⊢
      exact ⟨⟨TreeResPCTree.isValid_mono hsub sub hv.1.1, hv.1.2⟩, hv.2⟩

/-- Every polynomial appearing in `t.rootClause` of a valid `TreeResPCTree` has degree `≤ d`. -/
theorem TreeResPCTree.rootClause_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} :
    ∀ (t : TreeResPCTree R n), t.isValid axioms d = true →
      ∀ p ∈ t.rootClause, polyDeg p ≤ d
  | .axiomLeaf c, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hv
      exact hv.2 p hp
  | .boolAxLeaf i, hv, p, hp => by
      have hd1 : 1 ≤ d := of_decide_eq_true hv
      dsimp only [TreeResPCTree.rootClause] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact le_trans (polyDeg_X_le i) hd1
      · exact le_trans (polyDeg_resPCLitPoly_le R ⟨i, true⟩) hd1
  | .zeroAxLeaf, _, p, hp => by
      rw [TreeResPCTree.rootClause, List.mem_singleton] at hp
      subst hp
      simp [polyDeg]
  | .weaken extra sub, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hv
      rcases List.mem_append.mp hp with hsub | hex
      · exact TreeResPCTree.rootClause_deg_le sub hv.1 p hsub
      · exact hv.2 p hex
  | .lincomb a b f g left right, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases List.mem_append.mp hp with hm | hs
      · rcases mem_dedupMerge_iff.mp hm with h1 | h2
        · exact TreeResPCTree.rootClause_deg_le left hv.1.1.1.1 p (List.mem_of_mem_erase h1)
        · exact TreeResPCTree.rootClause_deg_le right hv.1.1.1.2 p (List.mem_of_mem_erase h2)
      · rw [List.mem_singleton.mp hs]
        exact hv.2
  | .mulVar v f sub, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases List.mem_append.mp hp with hsub | hs
      · exact TreeResPCTree.rootClause_deg_le sub hv.1.1 p (List.mem_of_mem_erase hsub)
      · rw [List.mem_singleton.mp hs]
        exact hv.2
  | .simplify k sub, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      exact TreeResPCTree.rootClause_deg_le sub hv.1.1 p (List.mem_of_mem_erase hp)
  | .contractBool l sub, hv, p, hp => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      exact TreeResPCTree.rootClause_deg_le sub hv.1.1 p (List.mem_of_mem_erase hp)

/-- Semantic soundness of `TreeResPCTree`: any `{0, 1}`-valued assignment satisfying `axioms`
satisfies `t.rootClause`. -/
theorem treeResPCTree_sound_eval {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} (x : Fin n → R)
    (hax : ∀ C ∈ axioms, resPCClauseEval x C)
    (hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    ∀ (t : TreeResPCTree R n), t.isValid axioms d = true → resPCClauseEval x t.rootClause
  | .axiomLeaf c, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hax c hv.1
  | .boolAxLeaf i, _ => by
      dsimp only [TreeResPCTree.rootClause, resPCClauseEval]
      rcases hbool i with hx0 | hx1
      · exact ⟨MvPolynomial.X i, List.mem_cons_self, by simp [hx0]⟩
      · exact ⟨MvPolynomial.X i - 1, List.mem_cons_of_mem _ List.mem_cons_self, by simp [hx1]⟩
  | .zeroAxLeaf, _ => ⟨0, List.mem_cons_self, by simp⟩
  | .weaken extra sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨p, hp, hev⟩ := treeResPCTree_sound_eval x hax hbool sub hv.1
      exact ⟨p, List.mem_append_left extra hp, hev⟩
  | .lincomb a b f g left right, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨p₁, hp₁, hev₁⟩ := treeResPCTree_sound_eval x hax hbool left hv.1.1.1.1
      obtain ⟨p₂, hp₂, hev₂⟩ := treeResPCTree_sound_eval x hax hbool right hv.1.1.1.2
      dsimp only [TreeResPCTree.rootClause]
      by_cases hf1 : p₁ = f
      · by_cases hg2 : p₂ = g
        · refine ⟨a • f + b • g, List.mem_append_right _ List.mem_cons_self, ?_⟩
          simp only [map_add, Algebra.smul_def, map_mul, ← hf1, ← hg2, hev₁, hev₂, mul_zero,
            add_zero]
        · have hp₂e : p₂ ∈ right.rootClause.erase g := (List.mem_erase_of_ne hg2).mpr hp₂
          exact ⟨p₂, List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inr hp₂e)), hev₂⟩
      · have hp₁e : p₁ ∈ left.rootClause.erase f := (List.mem_erase_of_ne hf1).mpr hp₁
        exact ⟨p₁, List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inl hp₁e)), hev₁⟩
  | .mulVar v f sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨p, hp, hev⟩ := treeResPCTree_sound_eval x hax hbool sub hv.1.1
      dsimp only [TreeResPCTree.rootClause]
      by_cases hpf : p = f
      · exact ⟨MvPolynomial.X v * f, List.mem_append_right _ List.mem_cons_self,
          by rw [map_mul, ← hpf, hev, mul_zero]⟩
      · exact ⟨p, List.mem_append_left _ ((List.mem_erase_of_ne hpf).mpr hp), hev⟩
  | .simplify k sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨p, hp, hev⟩ := treeResPCTree_sound_eval x hax hbool sub hv.1.1
      dsimp only [TreeResPCTree.rootClause]
      by_cases hpk : p = MvPolynomial.C k
      · rw [hpk, MvPolynomial.eval_C] at hev
        exact absurd hev hv.1.2
      · exact ⟨p, (List.mem_erase_of_ne hpk).mpr hp, hev⟩
  | .contractBool l sub, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨p, hp, hev⟩ := treeResPCTree_sound_eval x hax hbool sub hv.1.1
      dsimp only [TreeResPCTree.rootClause]
      by_cases hpl : p = l
      · subst hpl
        have hmem_e : p ∈ sub.rootClause.erase p := by
          rw [← List.count_pos_iff]
          simp only [List.count_erase, beq_self_eq_true, ↓reduceIte]
          have := hv.2
          omega
        exact ⟨p, hmem_e, hev⟩
      · exact ⟨p, (List.mem_erase_of_ne hpl).mpr hp, hev⟩

/-- A valid tree-like `Res*_R(PC_d)` refutation of `axioms` deriving `[]` at the root. -/
structure TreeResPCProof (R : Type) [CommRing R] {n : Nat} (d : Nat)
    (axioms : List (ResPCClause R n)) where
  -- Underlying `Res*_R(PC_d)` derivation tree.
  tree : TreeResPCTree R n
  -- Local validity of all nodes in `tree`.
  valid : tree.isValid axioms d = true
  -- The root derives the empty clause `[]`.
  root_nil : tree.rootClause = []

/-- Node count (`t.tree.size`) of a `TreeResPCProof`. -/
def TreeResPCProof.size {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (t : TreeResPCProof R d axioms) : Nat :=
  t.tree.size

/-- Width of a `TreeResPCProof`: maximum clause length over all nodes of `t.tree`. -/
noncomputable def TreeResPCProof.width {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (t : TreeResPCProof R d axioms) : Nat :=
  t.tree.width

/-- Soundness of `TreeResPCProof`: no `{0, 1}`-valued assignment satisfies every clause in
`axioms`. -/
theorem treeResPC_sound {R : Type} [CommRing R] {n d : Nat} {axioms : List (ResPCClause R n)}
    (t : TreeResPCProof R d axioms) (x : Fin n → R)
    (hbool : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    ¬ ∀ C ∈ axioms, resPCClauseEval x C := by
  intro hax
  have hev := treeResPCTree_sound_eval x hax hbool t.tree t.valid
  rw [t.root_nil] at hev
  exact resPCClauseEval_nil x hev

/-- `TreeResPCProof` is sound over `cnfToResPC R cnf` for any nontrivial commutative ring `R`. -/
theorem treeResPC_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n d : Nat} {cnf : CNF n}
    (t : TreeResPCProof R d (cnfToResPC R cnf)) : cnf.Unsatisfiable := by
  intro α
  cases hsat : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      apply treeResPC_sound t (boolAssign R α) (fun i => by
        by_cases ha : α i = true <;> simp [boolAssign, ha])
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      exact (resPCClauseEval_cnfClauseToResPC c α).mpr
        ((PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf α).mp hsat c hc)

/-- Package `TreeResPCProof R d (cnfToResPC R cnf)` (`Res*_R(PC_d)`) as a `CNFProofSystem`. -/
noncomputable def treeResPCSystem (R : Type) [CommRing R] [Nontrivial R] (d : Nat) :
    CNFProofSystem where
  Proof cnf := TreeResPCProof R d (cnfToResPC R cnf)
  size t := t.size
  sound := treeResPC_cnf_sound

/-- Linearize a `TreeResPCTree` into a sequence of `DAGResPCStep`s starting at line index
`baseLen`, returning `(steps, rootIdx)`. -/
noncomputable def treeToDAGAux {R : Type} [CommRing R] {n : Nat}
    (baseLen : Nat) : TreeResPCTree R n → List (DAGResPCStep R n) × Nat
  | .axiomLeaf c => ([.axiomClause c], baseLen)
  | .boolAxLeaf i => ([.boolAx i], baseLen)
  | .zeroAxLeaf => ([.zeroAx], baseLen)
  | .weaken extra sub =>
      let res := treeToDAGAux baseLen sub
      (res.1 ++ [.weaken res.2 extra], baseLen + res.1.length)
  | .lincomb a b f g left right =>
      let resL := treeToDAGAux baseLen left
      let resR := treeToDAGAux (baseLen + resL.1.length) right
      (resL.1 ++ resR.1 ++ [.lincomb a b resL.2 resR.2 f g],
        baseLen + resL.1.length + resR.1.length)
  | .mulVar v f sub =>
      let res := treeToDAGAux baseLen sub
      (res.1 ++ [.mulVar v res.2 f], baseLen + res.1.length)
  | .simplify k sub =>
      let res := treeToDAGAux baseLen sub
      (res.1 ++ [.simplify res.2 k], baseLen + res.1.length)
  | .contractBool l sub =>
      let res := treeToDAGAux baseLen sub
      (res.1 ++ [.contractBool res.2 l], baseLen + res.1.length)

/-- Exact length, root index, validity, root clause, and width preservation for
`treeToDAGAux`. -/
theorem treeToDAGAux_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} :
    ∀ (t : TreeResPCTree R n) (acc : List (ResPCClause R n)),
      t.isValid axioms d = true →
      (treeToDAGAux acc.length t).1.length = t.size ∧
      (treeToDAGAux acc.length t).2 = acc.length + t.size - 1 ∧
      dagResPCStepsValid axioms d acc (treeToDAGAux acc.length t).1 = true ∧
      (dagResPCLinesAux acc (treeToDAGAux acc.length t).1).getD
        (treeToDAGAux acc.length t).2 [] = t.rootClause ∧
      ∀ C ∈ dagResPCLinesAux acc (treeToDAGAux acc.length t).1,
        C ∈ acc ∨ C.length ≤ t.width
  | .axiomLeaf c, acc, hv => by
      refine ⟨rfl, by dsimp only [treeToDAGAux, TreeResPCTree.size]; omega, ?_, ?_, ?_⟩
      · simp only [treeToDAGAux, dagResPCStepsValid, Bool.and_true]
        exact hv
      · dsimp only [treeToDAGAux, dagResPCLinesAux, dagResPCStepClause, TreeResPCTree.rootClause]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_singleton] at h2
          subst h2
          exact Or.inr (TreeResPCTree.rootClause_length_le_width (TreeResPCTree.axiomLeaf C))
  | .boolAxLeaf i, acc, hv => by
      refine ⟨rfl, by dsimp only [treeToDAGAux, TreeResPCTree.size]; omega, ?_, ?_, ?_⟩
      · simp only [treeToDAGAux, dagResPCStepsValid, Bool.and_true]
        exact hv
      · dsimp only [treeToDAGAux, dagResPCLinesAux, dagResPCStepClause, TreeResPCTree.rootClause]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_singleton] at h2
          subst h2
          simp [dagResPCStepClause, TreeResPCTree.width]
  | .zeroAxLeaf, acc, _ => by
      refine ⟨rfl, by dsimp only [treeToDAGAux, TreeResPCTree.size]; omega, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, dagResPCStepsValid, DAGResPCStep.isValid]
        rfl
      · dsimp only [treeToDAGAux, dagResPCLinesAux, dagResPCStepClause, TreeResPCTree.rootClause]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        rcases List.mem_append.mp hC with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_singleton] at h2
          subst h2
          simp [dagResPCStepClause, TreeResPCTree.width]
  | .weaken extra sub, acc, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hlen, hidx, hval, hget, hw⟩ := treeToDAGAux_spec sub acc hv.1
      set s₁ := (treeToDAGAux acc.length sub).1
      set i₁ := (treeToDAGAux acc.length sub).2
      set acc₁ := dagResPCLinesAux acc s₁
      have hpos : 1 ≤ sub.size := sub.one_le_size
      have hlen1 : acc₁.length = acc.length + s₁.length := dagResPCLinesAux_length acc s₁
      have hi1_lt : i₁ < acc₁.length := by rw [hlen1, hlen, hidx]; omega
      have hroot_eq : acc₁.getD i₁ [] = sub.rootClause := hget
      have hlast_cl : dagResPCStepClause acc₁ (.weaken i₁ extra) =
          (TreeResPCTree.weaken extra sub).rootClause := by
        dsimp only [dagResPCStepClause, TreeResPCTree.rootClause]
        rw [hroot_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [List.length_append, List.length_singleton, hlen]
        omega
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [hlen]
        omega
      · dsimp only [treeToDAGAux]
        rw [dagResPCStepsValid_append axioms d acc s₁ [.weaken i₁ extra], hval]
        simp only [Bool.true_and, dagResPCStepsValid, DAGResPCStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hi1_lt, hv.2⟩, True.intro⟩
      · dsimp only [treeToDAGAux]
        rw [dagResPCLinesAux_append]
        dsimp only [dagResPCLinesAux]
        rw [hlast_cl, ← hlen1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        dsimp only [treeToDAGAux] at hC
        rw [dagResPCLinesAux_append] at hC
        dsimp only [dagResPCLinesAux] at hC
        rcases List.mem_append.mp hC with hC1 | hC2
        · rcases hw C hC1 with ha | hw1
          · exact Or.inl ha
          · exact Or.inr (le_trans hw1 (le_max_right _ _))
        · rw [List.mem_singleton.mp hC2, hlast_cl]
          exact Or.inr (TreeResPCTree.rootClause_length_le_width _)
  | .lincomb a b f g left right, acc, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hlen1, hidx1, hval1, hget1, hw1⟩ := treeToDAGAux_spec left acc hv.1.1.1.1
      set s₁ := (treeToDAGAux acc.length left).1
      set i₁ := (treeToDAGAux acc.length left).2
      set acc₁ := dagResPCLinesAux acc s₁
      have hlen_acc1 : acc₁.length = acc.length + s₁.length := dagResPCLinesAux_length acc s₁
      have hspec2 := treeToDAGAux_spec right acc₁ hv.1.1.1.2
      rw [hlen_acc1] at hspec2
      obtain ⟨hlen2, hidx2, hval2, hget2, hw2⟩ := hspec2
      set s₂ := (treeToDAGAux (acc.length + s₁.length) right).1
      set i₂ := (treeToDAGAux (acc.length + s₁.length) right).2
      set acc₂ := dagResPCLinesAux acc₁ s₂
      have hlen_acc2 : acc₂.length = acc₁.length + s₂.length := dagResPCLinesAux_length acc₁ s₂
      have hpos1 : 1 ≤ left.size := left.one_le_size
      have hpos2 : 1 ≤ right.size := right.one_le_size
      have hi1_lt1 : i₁ < acc₁.length := by rw [hlen_acc1, hlen1, hidx1]; omega
      have hi1_lt2 : i₁ < acc₂.length := by rw [hlen_acc2]; omega
      have hi2_lt2 : i₂ < acc₂.length := by rw [hlen_acc2, hlen_acc1, hlen2, hidx2]; omega
      have hget1_2 : acc₂.getD i₁ [] = left.rootClause := by
        rw [← hget1]
        exact dagResPCLinesAux_getD_step_lt acc₁ s₂ hi1_lt1
      have hget2_2 : acc₂.getD i₂ [] = right.rootClause := by
        simpa [hlen_acc1] using hget2
      have hlast_cl : dagResPCStepClause acc₂ (.lincomb a b i₁ i₂ f g) =
          (TreeResPCTree.lincomb a b f g left right).rootClause := by
        dsimp only [dagResPCStepClause, TreeResPCTree.rootClause]
        rw [hget1_2, hget2_2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [List.length_append, List.length_append, List.length_singleton]
        change s₁.length + s₂.length + 1 = 1 + left.size + right.size
        omega
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        change acc.length + s₁.length + s₂.length = acc.length + (1 + left.size + right.size) - 1
        omega
      · dsimp only [treeToDAGAux]
        rw [List.append_assoc, dagResPCStepsValid_append, hval1]
        change (true && dagResPCStepsValid axioms d acc₁ (s₂ ++ [.lincomb a b i₁ i₂ f g])) = true
        rw [Bool.true_and, dagResPCStepsValid_append, hval2]
        simp only [Bool.true_and, dagResPCStepsValid, DAGResPCStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [hget1_2, hget2_2]
        exact ⟨⟨⟨⟨⟨hi1_lt2, hi2_lt2⟩, hv.1.1.2⟩, hv.1.2⟩, hv.2⟩, True.intro⟩
      · dsimp only [treeToDAGAux]
        rw [List.append_assoc, dagResPCLinesAux_append, dagResPCLinesAux_append]
        dsimp only [dagResPCLinesAux]
        rw [hlast_cl]
        change (acc₂ ++ [(TreeResPCTree.lincomb a b f g left right).rootClause]).getD
          (acc.length + s₁.length + s₂.length) [] = _
        have hlen2' : acc.length + s₁.length + s₂.length = acc₂.length := by
          rw [hlen_acc2, hlen_acc1]
        rw [hlen2', List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        dsimp only [treeToDAGAux] at hC
        rw [List.append_assoc, dagResPCLinesAux_append, dagResPCLinesAux_append] at hC
        dsimp only [dagResPCLinesAux] at hC
        rcases List.mem_append.mp hC with hC2 | hC3
        · rcases hw2 C hC2 with hC1 | hle2
          · rcases hw1 C hC1 with ha | hle1
            · exact Or.inl ha
            · exact Or.inr (le_trans hle1 (le_trans (le_max_left _ _) (le_max_right _ _)))
          · exact Or.inr (le_trans hle2 (le_trans (le_max_right _ _) (le_max_right _ _)))
        · rw [List.mem_singleton.mp hC3, hlast_cl]
          exact Or.inr (TreeResPCTree.rootClause_length_le_width _)
  | .mulVar v f sub, acc, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hlen, hidx, hval, hget, hw⟩ := treeToDAGAux_spec sub acc hv.1.1
      set s₁ := (treeToDAGAux acc.length sub).1
      set i₁ := (treeToDAGAux acc.length sub).2
      set acc₁ := dagResPCLinesAux acc s₁
      have hpos : 1 ≤ sub.size := sub.one_le_size
      have hlen1 : acc₁.length = acc.length + s₁.length := dagResPCLinesAux_length acc s₁
      have hi1_lt : i₁ < acc₁.length := by rw [hlen1, hlen, hidx]; omega
      have hlast_cl : dagResPCStepClause acc₁ (.mulVar v i₁ f) =
          (TreeResPCTree.mulVar v f sub).rootClause := by
        dsimp only [dagResPCStepClause, TreeResPCTree.rootClause]
        rw [hget]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [List.length_append, List.length_singleton, hlen]
        omega
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [hlen]
        omega
      · dsimp only [treeToDAGAux]
        rw [dagResPCStepsValid_append, hval]
        simp only [Bool.true_and, dagResPCStepsValid, DAGResPCStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [hget]
        exact ⟨⟨⟨hi1_lt, hv.1.2⟩, hv.2⟩, True.intro⟩
      · dsimp only [treeToDAGAux]
        rw [dagResPCLinesAux_append]
        dsimp only [dagResPCLinesAux]
        rw [hlast_cl, ← hlen1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        dsimp only [treeToDAGAux] at hC
        rw [dagResPCLinesAux_append] at hC
        dsimp only [dagResPCLinesAux] at hC
        rcases List.mem_append.mp hC with hC1 | hC2
        · rcases hw C hC1 with ha | hw1
          · exact Or.inl ha
          · exact Or.inr (le_trans hw1 (le_max_right _ _))
        · rw [List.mem_singleton.mp hC2, hlast_cl]
          exact Or.inr (TreeResPCTree.rootClause_length_le_width _)
  | .simplify k sub, acc, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hlen, hidx, hval, hget, hw⟩ := treeToDAGAux_spec sub acc hv.1.1
      set s₁ := (treeToDAGAux acc.length sub).1
      set i₁ := (treeToDAGAux acc.length sub).2
      set acc₁ := dagResPCLinesAux acc s₁
      have hpos : 1 ≤ sub.size := sub.one_le_size
      have hlen1 : acc₁.length = acc.length + s₁.length := dagResPCLinesAux_length acc s₁
      have hi1_lt : i₁ < acc₁.length := by rw [hlen1, hlen, hidx]; omega
      have hlast_cl : dagResPCStepClause acc₁ (.simplify i₁ k) =
          (TreeResPCTree.simplify k sub).rootClause := by
        dsimp only [dagResPCStepClause, TreeResPCTree.rootClause]
        rw [hget]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [List.length_append, List.length_singleton, hlen]
        omega
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [hlen]
        omega
      · dsimp only [treeToDAGAux]
        rw [dagResPCStepsValid_append, hval]
        simp only [Bool.true_and, dagResPCStepsValid, DAGResPCStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [hget]
        exact ⟨⟨⟨hi1_lt, hv.1.2⟩, hv.2⟩, True.intro⟩
      · dsimp only [treeToDAGAux]
        rw [dagResPCLinesAux_append]
        dsimp only [dagResPCLinesAux]
        rw [hlast_cl, ← hlen1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        dsimp only [treeToDAGAux] at hC
        rw [dagResPCLinesAux_append] at hC
        dsimp only [dagResPCLinesAux] at hC
        rcases List.mem_append.mp hC with hC1 | hC2
        · rcases hw C hC1 with ha | hw1
          · exact Or.inl ha
          · exact Or.inr (le_trans hw1 (le_max_right _ _))
        · rw [List.mem_singleton.mp hC2, hlast_cl]
          exact Or.inr (TreeResPCTree.rootClause_length_le_width _)
  | .contractBool l sub, acc, hv => by
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hlen, hidx, hval, hget, hw⟩ := treeToDAGAux_spec sub acc hv.1.1
      set s₁ := (treeToDAGAux acc.length sub).1
      set i₁ := (treeToDAGAux acc.length sub).2
      set acc₁ := dagResPCLinesAux acc s₁
      have hpos : 1 ≤ sub.size := sub.one_le_size
      have hlen1 : acc₁.length = acc.length + s₁.length := dagResPCLinesAux_length acc s₁
      have hi1_lt : i₁ < acc₁.length := by rw [hlen1, hlen, hidx]; omega
      have hlast_cl : dagResPCStepClause acc₁ (.contractBool i₁ l) =
          (TreeResPCTree.contractBool l sub).rootClause := by
        dsimp only [dagResPCStepClause, TreeResPCTree.rootClause]
        rw [hget]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [List.length_append, List.length_singleton, hlen]
        omega
      · dsimp only [treeToDAGAux, TreeResPCTree.size]
        rw [hlen]
        omega
      · dsimp only [treeToDAGAux]
        rw [dagResPCStepsValid_append, hval]
        simp only [Bool.true_and, dagResPCStepsValid, DAGResPCStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [hget]
        exact ⟨⟨⟨hi1_lt, hv.1.2⟩, hv.2⟩, True.intro⟩
      · dsimp only [treeToDAGAux]
        rw [dagResPCLinesAux_append]
        dsimp only [dagResPCLinesAux]
        rw [hlast_cl, ← hlen1, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl _)]
        simp
      · intro C hC
        dsimp only [treeToDAGAux] at hC
        rw [dagResPCLinesAux_append] at hC
        dsimp only [dagResPCLinesAux] at hC
        rcases List.mem_append.mp hC with hC1 | hC2
        · rcases hw C hC1 with ha | hw1
          · exact Or.inl ha
          · exact Or.inr (le_trans hw1 (le_max_right _ _))
        · rw [List.mem_singleton.mp hC2, hlast_cl]
          exact Or.inr (TreeResPCTree.rootClause_length_le_width _)

/-- Embed a `TreeResPCProof` into a `DAGResPCProof` with identical size and at most `t.width`
width. -/
noncomputable def treeResPCToDAGResPC {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (t : TreeResPCProof R d axioms) :
    DAGResPCProof R d axioms where
  steps := (treeToDAGAux 0 t.tree).1
  valid := (treeToDAGAux_spec t.tree [] t.valid).2.2.1
  nonempty := by
    intro hemp
    have hlen : (treeToDAGAux 0 t.tree).1.length = t.tree.size :=
      (treeToDAGAux_spec t.tree [] t.valid).1
    rw [hemp, List.length_nil] at hlen
    have hpos := t.tree.one_le_size
    omega
  last_nil := by
    have hs := treeToDAGAux_spec t.tree [] t.valid
    set steps := (treeToDAGAux 0 t.tree).1
    set rIdx := (treeToDAGAux 0 t.tree).2
    have hlen : (dagResPCLines steps).length = steps.length := by
      dsimp only [dagResPCLines]
      rw [dagResPCLinesAux_length, List.length_nil, zero_add]
    have hlen_s : steps.length = t.tree.size := by simpa using hs.1
    have hrIdx : rIdx = steps.length - 1 := by
      have h2 := hs.2.1
      simp only [List.length_nil, zero_add] at h2
      change rIdx = t.tree.size - 1 at h2
      rw [h2, hlen_s]
    have hpos : 1 ≤ steps.length := by
      rw [hlen_s]
      exact t.tree.one_le_size
    have hlt : steps.length - 1 < (dagResPCLines steps).length := by
      rw [hlen]; omega
    have hget : (dagResPCLines steps).getD (steps.length - 1) [] = [] := by
      have h0 := hs.2.2.2.1
      change (dagResPCLines steps).getD rIdx [] = t.tree.rootClause at h0
      rw [hrIdx, t.root_nil] at h0
      exact h0
    rw [List.getLast?_eq_getElem?]
    have hlen_sub : (dagResPCLines steps).length - 1 = steps.length - 1 := by rw [hlen]
    rw [hlen_sub, List.getElem?_eq_getElem hlt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    exact congrArg some hget

/-- `treeResPCToDAGResPC` preserves proof size (`= t.size`) and satisfies `width ≤ t.width`. -/
theorem treeResPCToDAGResPC_size_width {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (t : TreeResPCProof R d axioms) :
    (treeResPCToDAGResPC t).size = t.size ∧ (treeResPCToDAGResPC t).width ≤ t.width := by
  have hs := treeToDAGAux_spec t.tree [] t.valid
  constructor
  · dsimp only [DAGResPCProof.size, treeResPCToDAGResPC, TreeResPCProof.size]
    exact hs.1
  · dsimp only [DAGResPCProof.width, treeResPCToDAGResPC, TreeResPCProof.width]
    refine resPCClausesWidth_le_of_all fun C hC => ?_
    rcases hs.2.2.2.2 C hC with hmem | hle
    · cases hmem
    · exact hle

end DAGAndTreeResPC

/-! ## Section 3: Propositions 3.1 & 3.2 in Bounded Width (`≤ 3` and `≤ |R| + 1`) -/

section Prop31And32

/-- Degree of a scalar constant polynomial is `0`. -/
private theorem polyDeg_C_eq_zero {R : Type} [CommRing R] {n : Nat} (c : R) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 := by
  simp [polyDeg]

/-- Degree of `p - q` is at most `max (polyDeg p) (polyDeg q)`. -/
private theorem polyDeg_sub_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  have hqn := polyDeg_neg q
  dsimp only [polyDeg] at hqn ⊢
  omega

/-- Degree of `p - C c` is at most `polyDeg p`. -/
private theorem polyDeg_sub_C_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) (c : R) : polyDeg (p - MvPolynomial.C c) ≤ polyDeg p := by
  refine le_trans (polyDeg_sub_le p (MvPolynomial.C c)) ?_
  rw [polyDeg_C_eq_zero]
  exact le_of_eq (Nat.max_zero _)

/-- Monomial polynomial `C c * ∏ v ∈ vs, X v`. -/
noncomputable def monomialPoly {R : Type} [CommRing R] {n : Nat}
    (c : R) (vs : List (Fin n)) : MvPolynomial (Fin n) R :=
  MvPolynomial.C c * (vs.map MvPolynomial.X).prod

/-- Degree of `monomialPoly c vs` is at most `vs.length`. -/
theorem polyDeg_monomialPoly_le {R : Type} [CommRing R] {n : Nat}
    (c : R) (vs : List (Fin n)) : polyDeg (monomialPoly c vs) ≤ vs.length := by
  dsimp only [monomialPoly, polyDeg]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  induction vs with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hX : (MvPolynomial.X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := polyDeg_X_le v
      omega

/-- Helper lemma: `(L :: [P]).erase P = [L]`. -/
private theorem erase_second_of_pair {α : Type} [DecidableEq α] (L P : α) :
    ([L, P] : List α).erase P = [L] := by
  dsimp only [List.erase]
  by_cases h : L = P
  · subst h
    simp
  · have hbe : (L == P) = false := beq_false_of_ne h
    simp [hbe]

-- Helper tree deriving `[L, c • (base * ∏_{u ∈ vs} X u)]` from `tInit : [L, base]` in width
-- `≤ max tInit.width 2`.
private noncomputable def mulVarChainTree {R : Type} [CommRing R] {n : Nat}
    (L base : MvPolynomial (Fin n) R) (tInit : TreeResPCTree R n) :
    List (Fin n) → TreeResPCTree R n
  | [] => tInit
  | u :: us =>
      mulVarChainTree L (MvPolynomial.X u * base) (TreeResPCTree.mulVar u base tInit) us

private theorem mulVarChainTree_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} (L : MvPolynomial (Fin n) R) :
    ∀ (us : List (Fin n)) (base : MvPolynomial (Fin n) R) (tInit : TreeResPCTree R n),
      tInit.isValid axioms d = true →
      tInit.rootClause = [L, base] →
      polyDeg base + us.length ≤ d →
      tInit.width ≤ 3 →
      (mulVarChainTree L base tInit us).isValid axioms d = true ∧
      (mulVarChainTree L base tInit us).rootClause = [L, (us.map MvPolynomial.X).prod * base] ∧
      (mulVarChainTree L base tInit us).width ≤ 3
  | [], base, tInit, hv, hroot, _, hw => by
      dsimp only [mulVarChainTree]
      refine ⟨hv, ?_, hw⟩
      rw [hroot]
      simp
  | u :: us, base, tInit, hv, hroot, hdeg, hw => by
      have hdeg_step : polyDeg (MvPolynomial.X u * base) ≤ d := by
        dsimp only [polyDeg] at hdeg ⊢
        have hX := polyDeg_X_le (R := R) u
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u : MvPolynomial (Fin n) R) base
        dsimp only [polyDeg] at hX
        simp only [List.length_cons] at hdeg
        omega
      let tNext := TreeResPCTree.mulVar u base tInit
      have hv_next : tNext.isValid axioms d = true := by
        simp only [tNext, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hv, ?_⟩, hdeg_step⟩
        rw [hroot]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hroot_next : tNext.rootClause = [L, MvPolynomial.X u * base] := by
        dsimp only [tNext, TreeResPCTree.rootClause]
        rw [hroot, erase_second_of_pair, List.cons_append, List.nil_append]
      have hw_next : tNext.width ≤ 3 := by
        dsimp only [tNext, TreeResPCTree.width]
        rw [hroot_next]
        exact max_le (by simp) hw
      have hdeg_le : polyDeg (MvPolynomial.X u * base) ≤ polyDeg base + 1 := by
        dsimp only [polyDeg]
        have hX := polyDeg_X_le (R := R) u
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u : MvPolynomial (Fin n) R) base
        dsimp only [polyDeg] at hX
        omega
      have hdeg_rec : polyDeg (MvPolynomial.X u * base) + us.length ≤ d := by
        simp only [List.length_cons] at hdeg
        omega
      obtain ⟨ihv, ihr, ihw⟩ := mulVarChainTree_spec L us (MvPolynomial.X u * base) tNext
        hv_next hroot_next hdeg_rec hw_next
      refine ⟨ihv, ?_, ihw⟩
      dsimp only [mulVarChainTree]
      rw [ihr]
      simp [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm]

-- Scale the second element of a `[L, P]` clause by `c` via `zeroAxLeaf`.
private noncomputable def scaleSecondTree {R : Type} [CommRing R] {n : Nat}
    (c : R) (P : MvPolynomial (Fin n) R) (t : TreeResPCTree R n) : TreeResPCTree R n :=
  TreeResPCTree.lincomb c 0 P 0 t TreeResPCTree.zeroAxLeaf

private theorem scaleSecondTree_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} (c : R) (L P : MvPolynomial (Fin n) R)
    (t : TreeResPCTree R n) (hv : t.isValid axioms d = true) (hroot : t.rootClause = [L, P])
    (hdeg : polyDeg (c • P) ≤ d) (hw : t.width ≤ 3) :
    (scaleSecondTree c P t).isValid axioms d = true ∧
    (scaleSecondTree c P t).rootClause = [L, c • P] ∧
    (scaleSecondTree c P t).width ≤ 3 := by
  have hroot' : (scaleSecondTree c P t).rootClause = [L, c • P] := by
    dsimp only [scaleSecondTree, TreeResPCTree.rootClause]
    rw [hroot, erase_second_of_pair]
    simp [dedupMerge, listDiff]
  refine ⟨?_, hroot', ?_⟩
  · simp only [scaleSecondTree, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hv, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hroot]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · simp [TreeResPCTree.rootClause]
    · simpa only [zero_smul, add_zero] using hdeg
  · dsimp only [scaleSecondTree, TreeResPCTree.width]
    have hrt := hroot'
    dsimp only [scaleSecondTree] at hrt
    rw [hrt]
    exact max_le (by simp) (max_le hw (by decide))

/-- **Proposition 3.1 (Monomials, Khaniki '22):** For any commutative ring `[Nontrivial R]` and
`1 ≤ d`, if `vs.length ≤ d`, then `[monomialPoly c vs, monomialPoly c vs - C c]` is derivable in
`TreeResPCTree` (over ANY `axioms` list) of width `≤ 3`. -/
noncomputable def monomialBoolTree {R : Type} [CommRing R] {n : Nat}
    (c : R) : List (Fin n) → TreeResPCTree R n
  | [] =>
      TreeResPCTree.lincomb 1 0 0 0
        (TreeResPCTree.weaken [MvPolynomial.C c] TreeResPCTree.zeroAxLeaf)
        TreeResPCTree.zeroAxLeaf
  | v :: vs =>
      let ih := monomialBoolTree c vs
      let m := monomialPoly c vs
      let m' := MvPolynomial.X v * m
      let tZeroBase := scaleSecondTree 1 (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)
      let tZero := scaleSecondTree c (MvPolynomial.X v * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v - 1) (MvPolynomial.X v) tZeroBase vs)
      let tOneSwap := TreeResPCTree.lincomb 1 0 (MvPolynomial.X v - 1) 0
        (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf
      let tOne := scaleSecondTree c ((MvPolynomial.X v - 1) * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v) (MvPolynomial.X v - 1) tOneSwap vs)
      let tA := TreeResPCTree.lincomb 1 1 ((MvPolynomial.X v - 1) * m) (m - MvPolynomial.C c) tOne ih
      let tB := TreeResPCTree.mulVar v m tA
      if m = MvPolynomial.X v then
        TreeResPCTree.lincomb 1 0 (m' - MvPolynomial.C c) 0 tB TreeResPCTree.zeroAxLeaf
      else
        let tC := TreeResPCTree.lincomb 1 (-1) (MvPolynomial.X v) (MvPolynomial.X v - 1) tB tZero
        let tD := TreeResPCTree.simplify 1 tC
        TreeResPCTree.lincomb 1 0 (m' - MvPolynomial.C c) 0 tD TreeResPCTree.zeroAxLeaf

/-- Helper: `(a :: b :: cs).erase b = a :: cs` whenever `a ≠ b`. -/
private theorem erase_second_of_triple {α : Type} [DecidableEq α] {a b : α} (hne : a ≠ b)
    (cs : List α) : (a :: b :: cs).erase b = a :: cs := by
  have hba : (a == b) = false := beq_false_of_ne hne
  simp [List.erase, hba]

/-- Helper: `dedupMerge [a, b] [b] = [a, b]` unconditionally. -/
private theorem dedupMerge_pair_second {α : Type} [DecidableEq α] (a b : α) :
    dedupMerge [a, b] [b] = [a, b] := by
  have hdiff : listDiff [a, b] [b] = [] := by
    by_cases h : a = b
    · subst h; simp [listDiff]
    · have hba : (b == a) = false := beq_false_of_ne (Ne.symm h)
      simp [listDiff, List.erase, hba]
  simp [dedupMerge, hdiff]

/-- Helper: `dedupMerge [a] [a] = [a]` unconditionally. -/
private theorem dedupMerge_self_singleton {α : Type} [DecidableEq α] (a : α) :
    dedupMerge [a] [a] = [a] := by
  simp [dedupMerge, listDiff]

/-- Verification of `monomialBoolTree` (Proposition 3.1 for monomials): exact derived clause
`[m, m - C c]`, validity for arbitrary `axioms`, and width `≤ 3`. -/
theorem monomialBoolTree_spec {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    (hd : 1 ≤ d) (axioms : List (ResPCClause R n)) (c : R) :
    ∀ vs : List (Fin n), vs.length ≤ d →
      (monomialBoolTree c vs).isValid axioms d = true ∧
      (monomialBoolTree c vs).rootClause =
        [monomialPoly c vs, monomialPoly c vs - MvPolynomial.C c] ∧
      (monomialBoolTree c vs).width ≤ 3
  | [], _ => by
      dsimp only [monomialBoolTree]
      have hrt : (TreeResPCTree.lincomb 1 0 (0 : MvPolynomial (Fin n) R) 0
          (TreeResPCTree.weaken [MvPolynomial.C c] TreeResPCTree.zeroAxLeaf)
          TreeResPCTree.zeroAxLeaf).rootClause =
          [monomialPoly c [], monomialPoly c [] - MvPolynomial.C c] := by
        simp [TreeResPCTree.rootClause, monomialPoly, dedupMerge, listDiff]
      refine ⟨?_, hrt, ?_⟩
      · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨True.intro, fun p hp => ?_⟩, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [List.mem_singleton.mp hp]; simp [polyDeg]
        · simp [TreeResPCTree.rootClause]
        · simp [TreeResPCTree.rootClause]
        · simp [polyDeg]
      · dsimp only [TreeResPCTree.width]
        rw [hrt]
        simp only [TreeResPCTree.rootClause, List.length_cons, List.length_nil]; decide
  | v :: vs, hlen => by
      have hvs_le : vs.length ≤ d := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ihv, ihr, ihw⟩ := monomialBoolTree_spec hd axioms c vs hvs_le
      set ih := monomialBoolTree c vs
      set m := monomialPoly c vs
      set m' := MvPolynomial.X v * m
      have hm'_eq : monomialPoly c (v :: vs) = m' := by
        dsimp only [m', m, monomialPoly]
        rw [List.map_cons, List.prod_cons]
        ring
      have hdeg_m : polyDeg m ≤ vs.length := polyDeg_monomialPoly_le c vs
      have hdeg_m' : polyDeg m' ≤ d := by
        rw [← hm'_eq]
        exact le_trans (polyDeg_monomialPoly_le c (v :: vs)) hlen
      have hdeg_m'_sub : polyDeg (m' - MvPolynomial.C c) ≤ d :=
        le_trans (polyDeg_sub_C_le m' c) hdeg_m'
      have hdeg_m_sub : polyDeg (m - MvPolynomial.C c) ≤ d :=
        le_trans (polyDeg_sub_C_le m c) (le_trans hdeg_m hvs_le)
      have hzb_r : (scaleSecondTree (1 : R) (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)).rootClause =
          [MvPolynomial.X v - 1, MvPolynomial.X v] := by
        dsimp only [scaleSecondTree, TreeResPCTree.rootClause]
        rw [List.erase_cons_head]
        simp [dedupMerge, listDiff]
      have hzb_v : (scaleSecondTree (1 : R) (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)).isValid
          axioms d = true := by
        simp only [scaleSecondTree, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hd, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
        · simp [TreeResPCTree.rootClause]
        · simp [TreeResPCTree.rootClause]
        · simpa using le_trans (polyDeg_X_le v) hd
      have hzb_w : (scaleSecondTree (1 : R) (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)).width ≤ 3 := by
        dsimp only [scaleSecondTree, TreeResPCTree.width]
        rw [show (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X v) 0
          (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf).rootClause =
          [MvPolynomial.X v - 1, MvPolynomial.X v] from hzb_r]
        simp only [List.length_cons, List.length_nil]; decide
      have hzc := mulVarChainTree_spec (axioms := axioms) (d := d)
        (MvPolynomial.X v - 1) vs (MvPolynomial.X v)
        (scaleSecondTree 1 (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v))
        hzb_v hzb_r
        (by
          have hX := polyDeg_X_le (R := R) v
          simp only [List.length_cons] at hlen
          omega)
        hzb_w
      have htz := scaleSecondTree_spec (axioms := axioms) (d := d) c
        (MvPolynomial.X v - 1) (MvPolynomial.X v * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v - 1) (MvPolynomial.X v)
          (scaleSecondTree 1 (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)) vs)
        hzc.1 (by rw [hzc.2.1]; congr 2; ring)
        (by
          have hsm : c • (MvPolynomial.X v * (vs.map MvPolynomial.X).prod) = m' := by
            rw [MvPolynomial.smul_eq_C_mul]; dsimp only [m', m, monomialPoly]; ring
          rw [hsm]; exact hdeg_m')
        hzc.2.2
      have htOneSwap_root : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X v - 1) 0
          (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf).rootClause =
          [MvPolynomial.X v, MvPolynomial.X v - 1] := by
        dsimp only [TreeResPCTree.rootClause]
        rw [erase_second_of_pair]
        simp [dedupMerge, listDiff]
      have htOneSwap_v : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X v - 1) 0
          (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf).isValid axioms d = true := by
        simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hd, True.intro⟩,
          by simp [TreeResPCTree.rootClause]⟩, by simp [TreeResPCTree.rootClause]⟩, ?_⟩
        simpa only [one_smul, zero_smul, add_zero, resPCLitPoly, ↓reduceIte] using
          le_trans (polyDeg_resPCLitPoly_le R ⟨v, true⟩) hd
      have htOneSwap_w : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X v - 1) 0
          (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf).width ≤ 3 := by
        dsimp only [TreeResPCTree.width]
        rw [htOneSwap_root]
        simp only [List.length_cons, List.length_nil]
        decide
      have hoc := mulVarChainTree_spec (axioms := axioms) (d := d)
        (MvPolynomial.X v) vs (MvPolynomial.X v - 1)
        (TreeResPCTree.lincomb 1 0 (MvPolynomial.X v - 1) 0
          (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf)
        htOneSwap_v htOneSwap_root
        (by
          have hXv1 : polyDeg (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R) ≤ 1 := by
            simpa only [resPCLitPoly, ↓reduceIte] using polyDeg_resPCLitPoly_le R ⟨v, true⟩
          simp only [List.length_cons] at hlen
          omega)
        htOneSwap_w
      have h_one_deg : polyDeg (c • (((MvPolynomial.X v - 1 : MvPolynomial (Fin n) R)) *
          (vs.map MvPolynomial.X).prod)) ≤ d := by
        dsimp only [polyDeg]
        rw [MvPolynomial.smul_eq_C_mul]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hXv1 : (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
          simpa only [resPCLitPoly, ↓reduceIte, polyDeg] using polyDeg_resPCLitPoly_le R ⟨v, true⟩
        have hp : ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) R).totalDegree ≤ vs.length := by
          simpa [monomialPoly, polyDeg] using polyDeg_monomialPoly_le (1 : R) vs
        simp only [List.length_cons] at hlen
        omega
      have hto := scaleSecondTree_spec (axioms := axioms) (d := d) c
        (MvPolynomial.X v) ((MvPolynomial.X v - 1) * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v) (MvPolynomial.X v - 1)
          (TreeResPCTree.lincomb 1 0 (MvPolynomial.X v - 1) 0
            (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf) vs)
        hoc.1 (by rw [hoc.2.1]; congr 2; ring) h_one_deg hoc.2.2
      set tZero := scaleSecondTree c (MvPolynomial.X v * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v - 1) (MvPolynomial.X v)
          (scaleSecondTree 1 (MvPolynomial.X v) (TreeResPCTree.boolAxLeaf v)) vs)
      set tOne := scaleSecondTree c ((MvPolynomial.X v - 1) * (vs.map MvPolynomial.X).prod)
        (mulVarChainTree (MvPolynomial.X v) (MvPolynomial.X v - 1)
          (TreeResPCTree.lincomb 1 0 (MvPolynomial.X v - 1) 0
            (TreeResPCTree.boolAxLeaf v) TreeResPCTree.zeroAxLeaf) vs)
      have htZero_root : tZero.rootClause = [MvPolynomial.X v - 1, m'] := by
        rw [htz.2.1]; congr 2; rw [MvPolynomial.smul_eq_C_mul]; dsimp only [m', m, monomialPoly]; ring
      have htOne_root : tOne.rootClause = [MvPolynomial.X v, (MvPolynomial.X v - 1) * m] := by
        rw [hto.2.1]; congr 2; rw [MvPolynomial.smul_eq_C_mul]; dsimp only [m, monomialPoly]; ring
      have hsum_id : (1 : R) • ((MvPolynomial.X v - 1) * m) + (1 : R) • (m - MvPolynomial.C c) =
          m' - MvPolynomial.C c := by
        dsimp only [m']; simp only [one_smul]; ring
      set tA := TreeResPCTree.lincomb 1 1 ((MvPolynomial.X v - 1) * m) (m - MvPolynomial.C c) tOne ih
      set tB := TreeResPCTree.mulVar v m tA
      have htA_v : tA.isValid axioms d = true := by
        simp only [tA, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hto.1, ihv⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [htOne_root]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [ihr]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [hsum_id]; exact hdeg_m'_sub
      have htA_raw : tA.rootClause = dedupMerge [MvPolynomial.X v] [m] ++ [m' - MvPolynomial.C c] := by
        dsimp only [tA, TreeResPCTree.rootClause]
        rw [htOne_root, ihr, erase_second_of_pair, erase_second_of_pair, hsum_id]
      rw [hm'_eq]
      dsimp only [monomialBoolTree]
      by_cases hmv : monomialPoly c vs = MvPolynomial.X v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmv)]
        change m = MvPolynomial.X v at hmv
        have htA_r : tA.rootClause = [MvPolynomial.X v, m' - MvPolynomial.C c] := by
          rw [htA_raw, ← hmv, dedupMerge_self_singleton, List.cons_append, List.nil_append]
        have htA_w : tA.width ≤ 3 := by
          dsimp only [tA, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb 1 1 ((MvPolynomial.X v - 1) * m) (m - MvPolynomial.C c)
            tOne ih).rootClause = tA.rootClause from rfl, htA_r]
          exact max_le (by simp) (max_le hto.2.2 ihw)
        have htB_v : tB.isValid axioms d = true := by
          dsimp only [tB]
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨htA_v, ?_⟩, hdeg_m'⟩
          rw [htA_r, hmv]; exact List.mem_cons_self
        have htB_r : tB.rootClause = [m' - MvPolynomial.C c, m'] := by
          dsimp only [tB, TreeResPCTree.rootClause]
          rw [htA_r]
          rw [show ([MvPolynomial.X v, m' - MvPolynomial.C c] : ResPCClause R n).erase m =
            [m' - MvPolynomial.C c] by rw [hmv, List.erase_cons_head]]
          rfl
        have htB_w : tB.width ≤ 3 := by
          dsimp only [tB, TreeResPCTree.width]
          rw [show (TreeResPCTree.mulVar v m tA).rootClause = tB.rootClause from rfl, htB_r]
          exact max_le (by simp) htA_w
        have hfin_r : (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tB
            TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - MvPolynomial.C c] := by
          dsimp only [TreeResPCTree.rootClause]
          rw [htB_r, List.erase_cons_head]
          simp [dedupMerge, listDiff]
        refine ⟨?_, hfin_r, ?_⟩
        · change TreeResPCTree.isValid axioms d
              (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tB
                TreeResPCTree.zeroAxLeaf) = true
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htB_v, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htB_r]; exact List.mem_cons_self
          · simp [TreeResPCTree.rootClause]
          · simpa using hdeg_m'_sub
        · change (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tB
              TreeResPCTree.zeroAxLeaf).width ≤ 3
          dsimp only [TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tB
            TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - MvPolynomial.C c] from hfin_r]
          exact max_le (by simp) (max_le htB_w (by decide))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmv)]
        have hmv' : m ≠ MvPolynomial.X v := hmv
        have hne_Xm : (MvPolynomial.X v : MvPolynomial (Fin n) R) ≠ m := fun h => hmv' h.symm
        have hdiff_Xm : listDiff [MvPolynomial.X v] [m] = [m] := by
          have hbe : (m == MvPolynomial.X v) = false := beq_false_of_ne hmv'
          simp [listDiff, List.erase, hbe]
        have htA_r : tA.rootClause = [MvPolynomial.X v, m, m' - MvPolynomial.C c] := by
          rw [htA_raw]
          simp [dedupMerge, hdiff_Xm]
        have htA_w : tA.width ≤ 3 := by
          dsimp only [tA, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb 1 1 ((MvPolynomial.X v - 1) * m) (m - MvPolynomial.C c)
            tOne ih).rootClause = tA.rootClause from rfl, htA_r]
          exact max_le (by simp) (max_le hto.2.2 ihw)
        have htB_v : tB.isValid axioms d = true := by
          dsimp only [tB]
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨htA_v, ?_⟩, hdeg_m'⟩
          rw [htA_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have htB_r : tB.rootClause = [MvPolynomial.X v, m' - MvPolynomial.C c, m'] := by
          dsimp only [tB, TreeResPCTree.rootClause]
          rw [htA_r, erase_second_of_triple hne_Xm]
          dsimp only [m']
          simp
        have htB_w : tB.width ≤ 3 := by
          dsimp only [tB, TreeResPCTree.width]
          rw [show (TreeResPCTree.mulVar v m tA).rootClause = tB.rootClause from rfl, htB_r]
          exact max_le (by simp) htA_w
        have hC_comb : (1 : R) • MvPolynomial.X v +
            (-1 : R) • (MvPolynomial.X v - 1 : MvPolynomial (Fin n) R) =
            (MvPolynomial.C 1 : MvPolynomial (Fin n) R) := by
          simp only [one_smul, neg_smul, map_one]; ring
        have hC_deg : polyDeg (MvPolynomial.C (1 : R) : MvPolynomial (Fin n) R) ≤ d := by
          dsimp only [polyDeg]; rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d
        set tC : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) (-1) (MvPolynomial.X v) (MvPolynomial.X v - 1) tB tZero
        have htC_v : tC.isValid axioms d = true := by
          simp only [tC, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htB_v, htz.1⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htB_r]; exact List.mem_cons_self
          · rw [htZero_root]; exact List.mem_cons_self
          · rw [hC_comb]; exact hC_deg
        have htC_r : tC.rootClause = [m' - MvPolynomial.C c, m', MvPolynomial.C 1] := by
          dsimp only [tC, TreeResPCTree.rootClause]
          rw [htB_r, htZero_root, List.erase_cons_head, List.erase_cons_head,
            dedupMerge_pair_second, hC_comb]
          simp
        have htC_w : tC.width ≤ 3 := by
          dsimp only [tC, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb 1 (-1) (MvPolynomial.X v) (MvPolynomial.X v - 1)
            tB tZero).rootClause = tC.rootClause from rfl, htC_r]
          exact max_le (by simp) (max_le htB_w htz.2.2)
        have hm'sub_ne : m' - MvPolynomial.C c ≠ MvPolynomial.C 1 := by
          intro heq
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) heq
          have hp1 : MvPolynomial.eval (fun _ : Fin n => (1 : R))
              ((vs.map MvPolynomial.X).prod : MvPolynomial (Fin n) R) = 1 := by
            generalize vs = us
            induction us with
            | nil => simp
            | cons _ _ ih_us => simp [ih_us]
          have h1 : MvPolynomial.eval (fun _ : Fin n => (1 : R)) m' = c := by
            dsimp only [m', m, monomialPoly]; simp [hp1]
          simp [h1] at hev
        have hm'_ne : m' ≠ MvPolynomial.C 1 := by
          intro heq
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : R))) heq
          dsimp only [m'] at hev
          simp at hev
        set tD := TreeResPCTree.simplify 1 tC
        have htD_v : tD.isValid axioms d = true := by
          simp only [tD, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨htC_v, one_ne_zero⟩, ?_⟩
          rw [htC_r]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have htD_r : tD.rootClause = [m' - MvPolynomial.C c, m'] := by
          dsimp only [tD, TreeResPCTree.rootClause]
          rw [htC_r]
          have h1 : ((m' - MvPolynomial.C c) == (1 : MvPolynomial (Fin n) R)) = false :=
            beq_false_of_ne (by simpa only [map_one] using hm'sub_ne)
          have h2 : (m' == (1 : MvPolynomial (Fin n) R)) = false :=
            beq_false_of_ne (by simpa only [map_one] using hm'_ne)
          rw [map_one, List.erase_cons, ite_eq_right_iff.mpr (fun he => by simp [h1] at he),
            List.erase_cons, ite_eq_right_iff.mpr (fun he => by simp [h2] at he),
            List.erase_cons_head]
        have htD_w : tD.width ≤ 3 := by
          dsimp only [tD, TreeResPCTree.width]
          rw [show (TreeResPCTree.simplify 1 tC).rootClause = tD.rootClause from rfl, htD_r]
          exact max_le (by simp) htC_w
        have hfin_r : (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tD
            TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - MvPolynomial.C c] := by
          dsimp only [TreeResPCTree.rootClause]
          rw [htD_r, List.erase_cons_head]
          simp [dedupMerge, listDiff]
        refine ⟨?_, hfin_r, ?_⟩
        · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htD_v, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htD_r]; exact List.mem_cons_self
          · simp [TreeResPCTree.rootClause]
          · simpa using hdeg_m'_sub
        · dsimp only [TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (1 : R) 0 (m' - MvPolynomial.C c) 0 tD
            TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - MvPolynomial.C c] from hfin_r]
          exact max_le (by simp) (max_le htD_w (by simp))

/-- Boolean `{0, 1}`-valued literal polynomial `1 - X v` (positive) or `X v` (negative). -/
noncomputable def boolUnitLitPoly (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin n) R :=
  if l.sign then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var

/-- Degree of `boolUnitLitPoly R l` is at most `1`. -/
theorem polyDeg_boolUnitLitPoly_le (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    polyDeg (boolUnitLitPoly R l) ≤ 1 := by
  dsimp only [boolUnitLitPoly]
  split_ifs
  · simpa only [map_one] using polyDeg_sub_C_le (MvPolynomial.X l.var : MvPolynomial (Fin n) R) 1 |>
      fun _ => by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        have hXn := polyDeg_neg (MvPolynomial.X l.var : MvPolynomial (Fin n) R)
        have hXl := polyDeg_X_le (R := R) l.var
        dsimp only [polyDeg] at hXn hXl ⊢
        omega
  · exact polyDeg_X_le l.var

/-- Product `∏ l ∈ ls, boolUnitLitPoly R l` of Boolean literal polynomials. -/
noncomputable def litProdPoly (R : Type) [CommRing R] {n : Nat} (ls : List (Lit n)) :
    MvPolynomial (Fin n) R :=
  (ls.map (boolUnitLitPoly R)).prod

/-- Degree of `litProdPoly R ls` is at most `ls.length`. -/
theorem polyDeg_litProdPoly_le (R : Type) [CommRing R] {n : Nat} (ls : List (Lit n)) :
    polyDeg (litProdPoly R ls) ≤ ls.length := by
  dsimp only [litProdPoly, polyDeg]
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hl : (boolUnitLitPoly R l).totalDegree ≤ 1 := polyDeg_boolUnitLitPoly_le R l
      omega

-- Helper tree deriving `[L, (∏_{u ∈ ls} boolUnitLitPoly R u) * base]` from `[L, base]` in
-- width `≤ 3`.
private noncomputable def litProdChainTree {R : Type} [CommRing R] {n : Nat}
    (L : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R → TreeResPCTree R n → List (Lit n) → TreeResPCTree R n
  | _, tInit, [] => tInit
  | base, tInit, u :: us =>
      if u.sign then
        let tMul := TreeResPCTree.mulVar u.var base tInit
        let tNext := TreeResPCTree.lincomb (-1) 1 (MvPolynomial.X u.var * base) base tMul tInit
        litProdChainTree L ((1 - MvPolynomial.X u.var) * base) tNext us
      else
        let tNext := TreeResPCTree.mulVar u.var base tInit
        litProdChainTree L (MvPolynomial.X u.var * base) tNext us

private theorem litProdChainTree_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d : Nat} (L : MvPolynomial (Fin n) R) :
    ∀ (us : List (Lit n)) (base : MvPolynomial (Fin n) R) (tInit : TreeResPCTree R n),
      tInit.isValid axioms d = true →
      tInit.rootClause = [L, base] →
      polyDeg base + us.length ≤ d →
      tInit.width ≤ 3 →
      (litProdChainTree L base tInit us).isValid axioms d = true ∧
      (litProdChainTree L base tInit us).rootClause = [L, litProdPoly R us * base] ∧
      (litProdChainTree L base tInit us).width ≤ 3
  | [], base, tInit, hv, hroot, _, hw => by
      dsimp only [litProdChainTree]
      refine ⟨hv, ?_, hw⟩
      rw [hroot]
      simp [litProdPoly]
  | u :: us, base, tInit, hv, hroot, hdeg, hw => by
      have hdeg_mul : polyDeg (MvPolynomial.X u.var * base) ≤ d := by
        dsimp only [polyDeg] at hdeg ⊢
        have hX := polyDeg_X_le (R := R) u.var
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u.var : MvPolynomial (Fin n) R) base
        dsimp only [polyDeg] at hX
        simp only [List.length_cons] at hdeg
        omega
      have htMul_v : (TreeResPCTree.mulVar u.var base tInit).isValid axioms d = true := by
        simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hv, ?_⟩, hdeg_mul⟩
        rw [hroot]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have htMul_r : (TreeResPCTree.mulVar u.var base tInit).rootClause =
          [L, MvPolynomial.X u.var * base] := by
        dsimp only [TreeResPCTree.rootClause]
        rw [hroot, erase_second_of_pair, List.cons_append, List.nil_append]
      have htMul_w : (TreeResPCTree.mulVar u.var base tInit).width ≤ 3 := by
        dsimp only [TreeResPCTree.width]
        rw [htMul_r]
        exact max_le (by simp) hw
      dsimp only [litProdChainTree]
      split_ifs with hsign
      · have hcomb : (-1 : R) • (MvPolynomial.X u.var * base) + (1 : R) • base =
            (1 - MvPolynomial.X u.var) * base := by
          simp only [neg_smul, one_smul]; ring
        have hdeg_next : polyDeg ((1 - MvPolynomial.X u.var) * base) ≤ d := by
          dsimp only [polyDeg] at hdeg ⊢
          have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u.var) base
          have h1X : polyDeg (1 - MvPolynomial.X u.var : MvPolynomial (Fin n) R) ≤ 1 := by
            simpa [boolUnitLitPoly] using polyDeg_boolUnitLitPoly_le R ⟨u.var, true⟩
          dsimp only [polyDeg] at h1X
          simp only [List.length_cons] at hdeg
          omega
        set tMul := TreeResPCTree.mulVar u.var base tInit
        set tNext := TreeResPCTree.lincomb (-1) 1 (MvPolynomial.X u.var * base) base tMul tInit
        have htNext_v : tNext.isValid axioms d = true := by
          simp only [tNext, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htMul_v, hv⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htMul_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hroot]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hcomb]; exact hdeg_next
        have htNext_r : tNext.rootClause = [L, (1 - MvPolynomial.X u.var) * base] := by
          dsimp only [tNext, TreeResPCTree.rootClause]
          rw [htMul_r, hroot, erase_second_of_pair, erase_second_of_pair, dedupMerge_self_singleton,
            hcomb, List.cons_append, List.nil_append]
        have htNext_w : tNext.width ≤ 3 := by
          dsimp only [tNext, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (-1) 1 (MvPolynomial.X u.var * base) base tMul tInit).rootClause =
            tNext.rootClause from rfl, htNext_r]
          exact max_le (by simp) (max_le htMul_w hw)
        have hdeg_1x_le : polyDeg ((1 - MvPolynomial.X u.var) * base) ≤ polyDeg base + 1 := by
          dsimp only [polyDeg]
          have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u.var) base
          have h1X : polyDeg (1 - MvPolynomial.X u.var : MvPolynomial (Fin n) R) ≤ 1 := by
            simpa [boolUnitLitPoly] using polyDeg_boolUnitLitPoly_le R ⟨u.var, true⟩
          dsimp only [polyDeg] at h1X
          omega
        have hdeg_rec : polyDeg ((1 - MvPolynomial.X u.var) * base) + us.length ≤ d := by
          simp only [List.length_cons] at hdeg
          omega
        obtain ⟨ihv, ihr, ihw⟩ := litProdChainTree_spec L us ((1 - MvPolynomial.X u.var) * base)
          tNext htNext_v htNext_r hdeg_rec htNext_w
        refine ⟨ihv, ?_, ihw⟩
        rw [ihr]
        simp [litProdPoly, boolUnitLitPoly, hsign, mul_assoc, mul_left_comm]
      · have hdeg_mul_le : polyDeg (MvPolynomial.X u.var * base) ≤ polyDeg base + 1 := by
          dsimp only [polyDeg]
          have hX := polyDeg_X_le (R := R) u.var
          have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u.var : MvPolynomial (Fin n) R) base
          dsimp only [polyDeg] at hX
          omega
        have hdeg_rec : polyDeg (MvPolynomial.X u.var * base) + us.length ≤ d := by
          simp only [List.length_cons] at hdeg
          omega
        obtain ⟨ihv, ihr, ihw⟩ := litProdChainTree_spec L us (MvPolynomial.X u.var * base)
          (TreeResPCTree.mulVar u.var base tInit) htMul_v htMul_r hdeg_rec htMul_w
        refine ⟨ihv, ?_, ihw⟩
        rw [ihr]
        simp [litProdPoly, boolUnitLitPoly, hsign, mul_assoc, mul_left_comm]

/-- **Proposition 3.1 (Boolean literal products, Khaniki '22):** For any `[Nontrivial R]` and
`1 ≤ d`, if `ls.length ≤ d`, then `[litProdPoly R ls, litProdPoly R ls - 1]` is derivable in
`TreeResPCTree` (over ANY `axioms` list) of width `≤ 3`. -/
noncomputable def litProdBoolTree (R : Type) [CommRing R] {n : Nat} :
    List (Lit n) → TreeResPCTree R n
  | [] => monomialBoolTree (1 : R) []
  | l :: ls =>
      let ih := litProdBoolTree R ls
      let m := litProdPoly R ls
      let m' := boolUnitLitPoly R l * m
      if l.sign = false then
        let tZeroBase : TreeResPCTree R n :=
          scaleSecondTree (1 : R) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var)
        let tZero : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var) tZeroBase ls
        let tOneSwap : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf
        let tOne : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var) (MvPolynomial.X l.var - 1) tOneSwap ls
        let tA : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) 1 ((MvPolynomial.X l.var - 1) * m) (m - 1) tOne ih
        let tB : TreeResPCTree R n := TreeResPCTree.mulVar l.var m tA
        if m = MvPolynomial.X l.var then
          TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tB TreeResPCTree.zeroAxLeaf
        else
          let tC : TreeResPCTree R n :=
            TreeResPCTree.lincomb (1 : R) (-1) (MvPolynomial.X l.var) (MvPolynomial.X l.var - 1)
              tB tZero
          let tD : TreeResPCTree R n := TreeResPCTree.simplify (1 : R) tC
          if m' - 1 = MvPolynomial.C 1 then tD
          else TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tD TreeResPCTree.zeroAxLeaf
      else
        let tOneNegSwap : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf
        let tOneBase : TreeResPCTree R n :=
          scaleSecondTree (-1 : R) (MvPolynomial.X l.var - 1) tOneNegSwap
        let tOne : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var) (1 - MvPolynomial.X l.var) tOneBase ls
        let tZeroBase : TreeResPCTree R n :=
          scaleSecondTree (-1 : R) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var)
        let tZero : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var - 1) (-(MvPolynomial.X l.var)) tZeroBase ls
        let tA : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) 1 (-(MvPolynomial.X l.var) * m) (m - 1) tZero ih
        let tZM : TreeResPCTree R n :=
          scaleSecondTree (1 : R) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var)
        let tZM2 : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var) tZM ls
        let tStep : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) (-1) m (MvPolynomial.X l.var * m) tA tZM2
        let tC : TreeResPCTree R n :=
          TreeResPCTree.lincomb (-1 : R) 1 (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var)
            tStep tOne
        let tD : TreeResPCTree R n := TreeResPCTree.simplify (1 : R) tC
        if m' - 1 = MvPolynomial.C 1 then tD
        else TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tD TreeResPCTree.zeroAxLeaf

/-- Helper: `(a :: b :: [c]).erase a = [b, c]` unconditionally. -/
private theorem erase_first_of_triple {α : Type} [DecidableEq α] (a b c : α) :
    ([a, b, c] : List α).erase a = [b, c] := List.erase_cons_head a [b, c]

/-- Helper: `[m' - 1, m', C 1].erase (C 1)` equals `[m', m' - 1]` when `m' - 1 = C 1`, and
`[m' - 1, m']` when `m' - 1 ≠ C 1` and `m' ≠ C 1`. -/
private theorem finalize_litProd_spec {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    {axioms : List (ResPCClause R n)} (_hd : 1 ≤ d) (m' : MvPolynomial (Fin n) R)
    (hdeg_m'_sub : polyDeg (m' - 1) ≤ d) (hm'_ne_one : m' ≠ MvPolynomial.C 1)
    (tC : TreeResPCTree R n) (htC_v : tC.isValid axioms d = true)
    (htC_r : tC.rootClause = [m' - 1, m', MvPolynomial.C 1]) (htC_w : tC.width ≤ 3) :
    let tD := TreeResPCTree.simplify 1 tC
    let tFin := if m' - 1 = MvPolynomial.C 1 then tD
      else TreeResPCTree.lincomb 1 0 (m' - 1) 0 tD TreeResPCTree.zeroAxLeaf
    tFin.isValid axioms d = true ∧ tFin.rootClause = [m', m' - 1] ∧ tFin.width ≤ 3 := by
  intro tD tFin
  have htD_v : tD.isValid axioms d = true := by
    simp only [tD, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨htC_v, one_ne_zero⟩, ?_⟩
    rw [htC_r]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  dsimp only [tFin]
  split_ifs with hsub_eq
  · have htD_r : tD.rootClause = [m', m' - 1] := by
      dsimp only [tD, TreeResPCTree.rootClause]
      rw [htC_r, hsub_eq, List.erase_cons_head]
    have htD_w : tD.width ≤ 3 := by
      dsimp only [tD, TreeResPCTree.width]
      rw [show (TreeResPCTree.simplify 1 tC).rootClause = tD.rootClause from rfl, htD_r]
      exact max_le (by simp) htC_w
    exact ⟨htD_v, htD_r, htD_w⟩
  · have htD_r : tD.rootClause = [m' - 1, m'] := by
      dsimp only [tD, TreeResPCTree.rootClause]
      rw [htC_r]
      have hsub_ne1 : m' - 1 ≠ (1 : MvPolynomial (Fin n) R) := by
        simpa only [map_one] using hsub_eq
      have hm'_ne1 : m' ≠ (1 : MvPolynomial (Fin n) R) := by
        simpa only [map_one] using hm'_ne_one
      have h1 : ((m' - 1) == (1 : MvPolynomial (Fin n) R)) = false := beq_false_of_ne hsub_ne1
      have h2 : (m' == (1 : MvPolynomial (Fin n) R)) = false := beq_false_of_ne hm'_ne1
      rw [map_one, List.erase_cons, ite_eq_right_iff.mpr (fun he => by simp [h1] at he),
        List.erase_cons, ite_eq_right_iff.mpr (fun he => by simp [h2] at he),
        List.erase_cons_head]
    have htD_w : tD.width ≤ 3 := by
      dsimp only [tD, TreeResPCTree.width]
      rw [show (TreeResPCTree.simplify 1 tC).rootClause = tD.rootClause from rfl, htD_r]
      exact max_le (by simp) htC_w
    have hfin_r : (TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tD
        TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - 1] := by
      dsimp only [TreeResPCTree.rootClause]; rw [htD_r, List.erase_cons_head]
      simp [dedupMerge, listDiff]
    refine ⟨?_, hfin_r, ?_⟩
    · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨htD_v, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [htD_r]; exact List.mem_cons_self
      · simp [TreeResPCTree.rootClause]
      · simpa using hdeg_m'_sub
    · dsimp only [TreeResPCTree.width]
      rw [show (TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tD
        TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - 1] from hfin_r]
      exact max_le (by simp) (max_le htD_w (by decide))

/-- Evaluation of `boolUnitLitPoly R l` vanishes when variable `l.var` matches `l.sign`. -/
private theorem eval_boolUnitLitPoly_zero (R : Type) [CommRing R] {n : Nat} (l : Lit n) :
    MvPolynomial.eval (fun i : Fin n => if i = l.var then (if l.sign then (1 : R) else 0) else 0)
      (boolUnitLitPoly R l) = 0 := by
  dsimp only [boolUnitLitPoly]
  cases l.sign <;> simp

/-- Verification of `litProdBoolTree` (Proposition 3.1 for Boolean literal products): exact derived
clause `[litProdPoly R ls, litProdPoly R ls - 1]`, validity for arbitrary `axioms`, width `≤ 3`. -/
theorem litProdBoolTree_spec {R : Type} [CommRing R] [Nontrivial R] {n d : Nat}
    (hd : 1 ≤ d) (axioms : List (ResPCClause R n)) :
    ∀ ls : List (Lit n), ls.length ≤ d →
      (litProdBoolTree R ls).isValid axioms d = true ∧
      (litProdBoolTree R ls).rootClause =
        [litProdPoly R ls, litProdPoly R ls - 1] ∧
      (litProdBoolTree R ls).width ≤ 3
  | [], hlen => by
      simpa [litProdBoolTree, litProdPoly, monomialPoly] using
        monomialBoolTree_spec hd axioms (1 : R) [] hlen
  | l :: ls, hlen => by
      have hls_le : ls.length ≤ d := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ihv, ihr, ihw⟩ := litProdBoolTree_spec hd axioms ls hls_le
      set ih := litProdBoolTree R ls
      set m := litProdPoly R ls
      set m' := boolUnitLitPoly R l * m
      have hm'_eq : litProdPoly R (l :: ls) = m' := by
        dsimp only [m', m, litProdPoly, List.map_cons, List.prod_cons]; rfl
      have hdeg_m : polyDeg m ≤ ls.length := polyDeg_litProdPoly_le R ls
      have hdeg_m' : polyDeg m' ≤ d := by
        rw [← hm'_eq]; exact le_trans (polyDeg_litProdPoly_le R (l :: ls)) hlen
      have hdeg_m'_sub : polyDeg (m' - 1) ≤ d := by
        simpa only [map_one] using le_trans (polyDeg_sub_C_le m' (1 : R)) hdeg_m'
      have hm'_ne_one : m' ≠ MvPolynomial.C (1 : R) := by
        intro heq
        let x : Fin n → R := fun i => if i = l.var then (if l.sign then 1 else 0) else 0
        have hev := congrArg (MvPolynomial.eval x) heq
        have hzero : MvPolynomial.eval x m' = 0 := by
          dsimp only [m']
          rw [map_mul, eval_boolUnitLitPoly_zero R l, zero_mul]
        rw [hzero, MvPolynomial.eval_C] at hev
        exact one_ne_zero hev.symm
      rw [hm'_eq]
      dsimp only [litProdBoolTree]
      by_cases hsign : l.sign = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsign)]
        have hl_eq : boolUnitLitPoly R l = MvPolynomial.X l.var := by simp [boolUnitLitPoly, hsign]
        have hm'_mul : m' = MvPolynomial.X l.var * m := by dsimp only [m']; rw [hl_eq]
        have hzb_r : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).rootClause =
            [MvPolynomial.X l.var - 1, MvPolynomial.X l.var] := by
          dsimp only [scaleSecondTree, TreeResPCTree.rootClause]
          rw [List.erase_cons_head]; simp [dedupMerge, listDiff]
        have hzb_v : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).isValid axioms d = true := by
          simp only [scaleSecondTree, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hd, True.intro⟩, by simp [TreeResPCTree.rootClause]⟩,
            by simp [TreeResPCTree.rootClause]⟩, ?_⟩
          simpa using le_trans (polyDeg_X_le l.var) hd
        have hzb_w : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).width ≤ 3 := by
          dsimp only [scaleSecondTree, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).rootClause =
            [MvPolynomial.X l.var - 1, MvPolynomial.X l.var] from hzb_r]
          simp only [List.length_cons, List.length_nil]; decide
        have hzc := litProdChainTree_spec (axioms := axioms) (d := d)
          (MvPolynomial.X l.var - 1) ls (MvPolynomial.X l.var)
          (scaleSecondTree 1 (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var))
          hzb_v hzb_r
          (by have := polyDeg_X_le (R := R) l.var; simp only [List.length_cons] at hlen; omega)
          hzb_w
        have htOneSwap_root : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).rootClause =
            [MvPolynomial.X l.var, MvPolynomial.X l.var - 1] := by
          dsimp only [TreeResPCTree.rootClause]
          rw [erase_second_of_pair]; simp [dedupMerge, listDiff]
        have htOneSwap_v : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).isValid axioms d = true := by
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hd, True.intro⟩,
            by simp [TreeResPCTree.rootClause]⟩, by simp [TreeResPCTree.rootClause]⟩, ?_⟩
          simpa only [one_smul, zero_smul, add_zero, resPCLitPoly, ↓reduceIte] using
            le_trans (polyDeg_resPCLitPoly_le R ⟨l.var, true⟩) hd
        have htOneSwap_w : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).width ≤ 3 := by
          dsimp only [TreeResPCTree.width]; rw [htOneSwap_root]
          simp only [List.length_cons, List.length_nil]; decide
        have hoc := litProdChainTree_spec (axioms := axioms) (d := d)
          (MvPolynomial.X l.var) ls (MvPolynomial.X l.var - 1)
          (TreeResPCTree.lincomb 1 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf)
          htOneSwap_v htOneSwap_root
          (by
            have hX1 : polyDeg (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) ≤ 1 := by
              simpa only [resPCLitPoly, ↓reduceIte] using polyDeg_resPCLitPoly_le R ⟨l.var, true⟩
            simp only [List.length_cons] at hlen; omega)
          htOneSwap_w
        set tZero : TreeResPCTree R n := litProdChainTree (MvPolynomial.X l.var - 1)
          (MvPolynomial.X l.var) (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)) ls
        set tOne : TreeResPCTree R n := litProdChainTree (MvPolynomial.X l.var)
          (MvPolynomial.X l.var - 1) (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf) ls
        have htZero_root : tZero.rootClause = [MvPolynomial.X l.var - 1, m'] := by
          rw [hzc.2.1]; dsimp only [m']; rw [hl_eq, mul_comm]
        have htOne_root : tOne.rootClause = [MvPolynomial.X l.var, (MvPolynomial.X l.var - 1) * m] := by
          rw [hoc.2.1]; congr 2; dsimp only [m]; ring
        have hsum_id : (1 : R) • ((MvPolynomial.X l.var - 1) * m) + (1 : R) • (m - 1) = m' - 1 := by
          rw [hm'_mul]; simp only [one_smul]; ring
        set tA : TreeResPCTree R n :=
          TreeResPCTree.lincomb (1 : R) 1 ((MvPolynomial.X l.var - 1) * m) (m - 1) tOne ih
        set tB : TreeResPCTree R n := TreeResPCTree.mulVar l.var m tA
        have htA_v : tA.isValid axioms d = true := by
          dsimp only [tA]
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hoc.1, ihv⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htOne_root]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [ihr]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hsum_id]; exact hdeg_m'_sub
        have htA_raw : tA.rootClause = dedupMerge [MvPolynomial.X l.var] [m] ++ [m' - 1] := by
          dsimp only [tA, TreeResPCTree.rootClause]
          rw [htOne_root, ihr, erase_second_of_pair, erase_second_of_pair, hsum_id]
        by_cases hmv : litProdPoly R ls = MvPolynomial.X l.var
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hmv)]
          change m = MvPolynomial.X l.var at hmv
          have htA_r : tA.rootClause = [MvPolynomial.X l.var, m' - 1] := by
            rw [htA_raw, ← hmv, dedupMerge_self_singleton, List.cons_append, List.nil_append]
          have htA_w : tA.width ≤ 3 := by
            dsimp only [tA, TreeResPCTree.width]
            rw [show (TreeResPCTree.lincomb 1 1 ((MvPolynomial.X l.var - 1) * m) (m - 1)
              tOne ih).rootClause = tA.rootClause from rfl, htA_r]
            exact max_le (by simp) (max_le hoc.2.2 ihw)
          have htB_v : tB.isValid axioms d = true := by
            simp only [tB, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨htA_v, ?_⟩, ?_⟩
            · rw [htA_r, hmv]; exact List.mem_cons_self
            · rw [← hm'_mul]; exact hdeg_m'
          have htB_r : tB.rootClause = [m' - 1, m'] := by
            dsimp only [tB, TreeResPCTree.rootClause]
            rw [htA_r]
            rw [show ([MvPolynomial.X l.var, m' - 1] : ResPCClause R n).erase m = [m' - 1] by
              rw [hmv, List.erase_cons_head]]
            rw [← hm'_mul]
            rfl
          have htB_w : tB.width ≤ 3 := by
            dsimp only [tB, TreeResPCTree.width]
            rw [show (TreeResPCTree.mulVar l.var m tA).rootClause = tB.rootClause from rfl, htB_r]
            exact max_le (by simp) htA_w
          have hfin_r : (TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tB
              TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - 1] := by
            dsimp only [TreeResPCTree.rootClause]; rw [htB_r, List.erase_cons_head]
            simp [dedupMerge, listDiff]
          refine ⟨?_, hfin_r, ?_⟩
          · simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨htB_v, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [htB_r]; exact List.mem_cons_self
            · simp [TreeResPCTree.rootClause]
            · simpa using hdeg_m'_sub
          · dsimp only [TreeResPCTree.width]
            rw [show (TreeResPCTree.lincomb (1 : R) 0 (m' - 1) 0 tB
              TreeResPCTree.zeroAxLeaf).rootClause = [m', m' - 1] from hfin_r]
            exact max_le (by simp) (max_le htB_w (by decide))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hmv)]
          have hmv' : m ≠ MvPolynomial.X l.var := hmv
          have hdiff_Xm : listDiff [MvPolynomial.X l.var] [m] = [m] := by
            have hbe : (m == MvPolynomial.X l.var) = false := beq_false_of_ne hmv'
            simp [listDiff, List.erase, hbe]
          have htA_r : tA.rootClause = [MvPolynomial.X l.var, m, m' - 1] := by
            rw [htA_raw]; simp [dedupMerge, hdiff_Xm]
          have htA_w : tA.width ≤ 3 := by
            dsimp only [tA, TreeResPCTree.width]
            rw [show (TreeResPCTree.lincomb 1 1 ((MvPolynomial.X l.var - 1) * m) (m - 1)
              tOne ih).rootClause = tA.rootClause from rfl, htA_r]
            exact max_le (by simp) (max_le hoc.2.2 ihw)
          have htB_v : tB.isValid axioms d = true := by
            simp only [tB, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨htA_v, ?_⟩, ?_⟩
            · rw [htA_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [← hm'_mul]; exact hdeg_m'
          have htB_r : tB.rootClause = [MvPolynomial.X l.var, m' - 1, m'] := by
            dsimp only [tB, TreeResPCTree.rootClause]
            rw [htA_r, erase_second_of_triple hmv'.symm, ← hm'_mul]
            simp
          have htB_w : tB.width ≤ 3 := by
            dsimp only [tB, TreeResPCTree.width]
            rw [show (TreeResPCTree.mulVar l.var m tA).rootClause = tB.rootClause from rfl, htB_r]
            exact max_le (by simp) htA_w
          have hC_comb : (1 : R) • MvPolynomial.X l.var +
              (-1 : R) • (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) =
              (MvPolynomial.C 1 : MvPolynomial (Fin n) R) := by
            simp only [one_smul, neg_smul, map_one]; ring
          have hC_deg : polyDeg (MvPolynomial.C (1 : R) : MvPolynomial (Fin n) R) ≤ d := by
            dsimp only [polyDeg]; rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d
          set tC : TreeResPCTree R n :=
            TreeResPCTree.lincomb (1 : R) (-1) (MvPolynomial.X l.var) (MvPolynomial.X l.var - 1)
              tB tZero
          have htC_v : tC.isValid axioms d = true := by
            simp only [tC, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨htB_v, hzc.1⟩, ?_⟩, ?_⟩, ?_⟩
            · rw [htB_r]; exact List.mem_cons_self
            · rw [htZero_root]; exact List.mem_cons_self
            · rw [hC_comb]; exact hC_deg
          have htC_r : tC.rootClause = [m' - 1, m', MvPolynomial.C 1] := by
            dsimp only [tC, TreeResPCTree.rootClause]
            rw [htB_r, htZero_root, List.erase_cons_head, List.erase_cons_head,
              dedupMerge_pair_second, hC_comb]
            simp
          have htC_w : tC.width ≤ 3 := by
            dsimp only [tC, TreeResPCTree.width]
            rw [show (TreeResPCTree.lincomb 1 (-1) (MvPolynomial.X l.var) (MvPolynomial.X l.var - 1)
              tB tZero).rootClause = tC.rootClause from rfl, htC_r]
            exact max_le (by simp) (max_le htB_w hzc.2.2)
          exact finalize_litProd_spec hd m' hdeg_m'_sub hm'_ne_one tC htC_v htC_r htC_w
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsign)]
        have hsignT : l.sign = true := by
          cases hls : l.sign
          · exact absurd hls hsign
          · rfl
        have hl_eq : boolUnitLitPoly R l = 1 - MvPolynomial.X l.var := by
          simp [boolUnitLitPoly, hsignT]
        have hm'_mul : m' = (1 - MvPolynomial.X l.var) * m := by dsimp only [m']; rw [hl_eq]
        have htOneNegSwap_r : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).rootClause =
            [MvPolynomial.X l.var, MvPolynomial.X l.var - 1] := by
          dsimp only [TreeResPCTree.rootClause]; rw [erase_second_of_pair]; simp [dedupMerge, listDiff]
        have htOneNegSwap_v : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).isValid axioms d = true := by
          simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hd, True.intro⟩,
            by simp [TreeResPCTree.rootClause]⟩, by simp [TreeResPCTree.rootClause]⟩, ?_⟩
          simpa only [one_smul, zero_smul, add_zero, resPCLitPoly, ↓reduceIte] using
            le_trans (polyDeg_resPCLitPoly_le R ⟨l.var, true⟩) hd
        have htOneNegSwap_w : (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).width ≤ 3 := by
          dsimp only [TreeResPCTree.width]; rw [htOneNegSwap_r]
          simp only [List.length_cons, List.length_nil]; decide
        have htOneBase := scaleSecondTree_spec (axioms := axioms) (d := d) (-1 : R)
          (MvPolynomial.X l.var) (MvPolynomial.X l.var - 1)
          (TreeResPCTree.lincomb 1 0 (MvPolynomial.X l.var - 1) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf)
          htOneNegSwap_v htOneNegSwap_r
          (by
            have hneg : (-1 : R) • (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) =
                1 - MvPolynomial.X l.var := by simp only [neg_smul, one_smul]; ring
            rw [hneg]
            simpa [boolUnitLitPoly] using le_trans (polyDeg_boolUnitLitPoly_le R ⟨l.var, true⟩) hd)
          htOneNegSwap_w
        have htOneBase_r : (scaleSecondTree (-1 : R) (MvPolynomial.X l.var - 1)
            (TreeResPCTree.lincomb 1 0 (MvPolynomial.X l.var - 1) 0
              (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf)).rootClause =
            [MvPolynomial.X l.var, 1 - MvPolynomial.X l.var] := by
          rw [htOneBase.2.1]; simp only [neg_smul, one_smul]; congr 2; ring
        have hoc := litProdChainTree_spec (axioms := axioms) (d := d)
          (MvPolynomial.X l.var) ls (1 - MvPolynomial.X l.var)
          (scaleSecondTree (-1) (MvPolynomial.X l.var - 1)
            (TreeResPCTree.lincomb 1 0 (MvPolynomial.X l.var - 1) 0
              (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf))
          htOneBase.1 htOneBase_r
          (by
            have h1X : polyDeg (1 - MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≤ 1 := by
              simpa [boolUnitLitPoly] using polyDeg_boolUnitLitPoly_le R ⟨l.var, true⟩
            simp only [List.length_cons] at hlen; omega)
          htOneBase.2.2
        have htZeroBase_r : (scaleSecondTree (-1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).rootClause =
            [MvPolynomial.X l.var - 1, -(MvPolynomial.X l.var)] := by
          dsimp only [scaleSecondTree, TreeResPCTree.rootClause]
          rw [List.erase_cons_head]; simp [dedupMerge, listDiff]
        have htZeroBase_v : (scaleSecondTree (-1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).isValid axioms d = true := by
          simp only [scaleSecondTree, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hd, True.intro⟩, by simp [TreeResPCTree.rootClause]⟩,
            by simp [TreeResPCTree.rootClause]⟩, ?_⟩
          rw [neg_smul, one_smul, zero_smul, add_zero, polyDeg_neg]
          exact le_trans (polyDeg_X_le l.var) hd
        have htZeroBase_w : (scaleSecondTree (-1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).width ≤ 3 := by
          dsimp only [scaleSecondTree, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (-1 : R) 0 (MvPolynomial.X l.var) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).rootClause =
            [MvPolynomial.X l.var - 1, -(MvPolynomial.X l.var)] from htZeroBase_r]
          simp only [List.length_cons, List.length_nil]; decide
        have hzc := litProdChainTree_spec (axioms := axioms) (d := d)
          (MvPolynomial.X l.var - 1) ls (-(MvPolynomial.X l.var))
          (scaleSecondTree (-1) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var))
          htZeroBase_v htZeroBase_r
          (by
            have hdeg_nx : polyDeg (-(MvPolynomial.X l.var) : MvPolynomial (Fin n) R) ≤ 1 := by
              rw [polyDeg_neg]; exact polyDeg_X_le l.var
            simp only [List.length_cons] at hlen; omega)
          htZeroBase_w
        have hzb_r : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).rootClause =
            [MvPolynomial.X l.var - 1, MvPolynomial.X l.var] := by
          dsimp only [scaleSecondTree, TreeResPCTree.rootClause]
          rw [List.erase_cons_head]; simp [dedupMerge, listDiff]
        have hzb_v : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).isValid axioms d = true := by
          simp only [scaleSecondTree, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hd, True.intro⟩, by simp [TreeResPCTree.rootClause]⟩,
            by simp [TreeResPCTree.rootClause]⟩, ?_⟩
          simpa using le_trans (polyDeg_X_le l.var) hd
        have hzb_w : (scaleSecondTree (1 : R) (MvPolynomial.X l.var)
            (TreeResPCTree.boolAxLeaf l.var)).width ≤ 3 := by
          dsimp only [scaleSecondTree, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var) 0
            (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf).rootClause =
            [MvPolynomial.X l.var - 1, MvPolynomial.X l.var] from hzb_r]
          simp only [List.length_cons, List.length_nil]; decide
        have hzm := litProdChainTree_spec (axioms := axioms) (d := d)
          (MvPolynomial.X l.var - 1) ls (MvPolynomial.X l.var)
          (scaleSecondTree 1 (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var))
          hzb_v hzb_r
          (by have := polyDeg_X_le (R := R) l.var; simp only [List.length_cons] at hlen; omega)
          hzb_w
        set tOne : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var) (1 - MvPolynomial.X l.var)
            (scaleSecondTree (-1 : R) (MvPolynomial.X l.var - 1)
              (TreeResPCTree.lincomb (1 : R) 0 (MvPolynomial.X l.var - 1) 0
                (TreeResPCTree.boolAxLeaf l.var) TreeResPCTree.zeroAxLeaf)) ls
        set tZero : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var - 1) (-(MvPolynomial.X l.var))
            (scaleSecondTree (-1 : R) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var)) ls
        set tZM2 : TreeResPCTree R n :=
          litProdChainTree (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var)
            (scaleSecondTree (1 : R) (MvPolynomial.X l.var) (TreeResPCTree.boolAxLeaf l.var)) ls
        have htOne_r : tOne.rootClause = [MvPolynomial.X l.var, m'] := by
          rw [hoc.2.1]; dsimp only [m']; rw [hl_eq, mul_comm]
        have htZero_r : tZero.rootClause = [MvPolynomial.X l.var - 1, -(MvPolynomial.X l.var) * m] := by
          rw [hzc.2.1]; congr 2; dsimp only [m]; ring
        have htZM2_r : tZM2.rootClause = [MvPolynomial.X l.var - 1, MvPolynomial.X l.var * m] := by
          rw [hzm.2.1]; congr 2; dsimp only [m]; ring
        have hsumA : (1 : R) • (-(MvPolynomial.X l.var) * m) + (1 : R) • (m - 1) = m' - 1 := by
          rw [hm'_mul]; simp only [one_smul]; ring
        set tA : TreeResPCTree R n := TreeResPCTree.lincomb (1 : R) 1 (-(MvPolynomial.X l.var) * m) (m - 1) tZero ih
        have htA_v : tA.isValid axioms d = true := by
          simp only [tA, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨hzc.1, ihv⟩, ?_⟩, ?_⟩, ?_⟩
          · rw [htZero_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [ihr]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hsumA]; exact hdeg_m'_sub
        have htA_raw : tA.rootClause = dedupMerge [MvPolynomial.X l.var - 1] [m] ++ [m' - 1] := by
          dsimp only [tA, TreeResPCTree.rootClause]
          rw [htZero_r, ihr, erase_second_of_pair, erase_second_of_pair, hsumA]
        have hsumStep : (1 : R) • m + (-1 : R) • (MvPolynomial.X l.var * m) = m' := by
          rw [hm'_mul]; simp only [one_smul, neg_smul]; ring
        set tStep : TreeResPCTree R n := TreeResPCTree.lincomb (1 : R) (-1) m (MvPolynomial.X l.var * m) tA tZM2
        have hmem_m_tA : m ∈ tA.rootClause := by
          rw [htA_raw]
          exact List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inr List.mem_cons_self))
        have htStep_v : tStep.isValid axioms d = true := by
          simp only [tStep, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htA_v, hzm.1⟩, hmem_m_tA⟩, ?_⟩, ?_⟩
          · rw [htZM2_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hsumStep]; exact hdeg_m'
        have htStep_er : tA.rootClause.erase m =
            if m = MvPolynomial.X l.var - 1 then [m' - 1] else [MvPolynomial.X l.var - 1, m' - 1] := by
          rw [htA_raw]
          split_ifs with hme
          · rw [← hme, dedupMerge_self_singleton, List.cons_append, List.nil_append,
              List.erase_cons_head]
          · have hne : (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) ≠ m := fun h => hme h.symm
            have hdiff : listDiff [MvPolynomial.X l.var - 1] [m] = [m] := by
              have hbm : (m == (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R)) = false :=
                beq_false_of_ne hme
              simp [listDiff, List.erase, hbm]
            simp only [dedupMerge, hdiff, List.cons_append, List.nil_append]
            exact erase_second_of_triple hne [m' - 1]
        have htStep_r : tStep.rootClause =
            if m = MvPolynomial.X l.var - 1 then [m' - 1, MvPolynomial.X l.var - 1, m']
            else [MvPolynomial.X l.var - 1, m' - 1, m'] := by
          dsimp only [tStep, TreeResPCTree.rootClause]
          rw [htStep_er, htZM2_r, erase_second_of_pair, hsumStep]
          split_ifs with hme
          · have hdiff : listDiff [m' - 1] [MvPolynomial.X l.var - 1] =
                [MvPolynomial.X l.var - 1] := by
              have hne_sub : m' - 1 ≠ MvPolynomial.X l.var - 1 := by
                intro heq
                have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) heq
                have hzero1 : MvPolynomial.eval (fun _ : Fin n => (1 : R)) m' = 0 := by
                  rw [hm'_mul]; simp
                simp [hzero1] at hev
              have hbs : ((MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) == (m' - 1)) = false :=
                beq_false_of_ne hne_sub.symm
              simp [listDiff, List.erase, hbs]
            simp [dedupMerge, hdiff]
          · have hdiff : listDiff [MvPolynomial.X l.var - 1, m' - 1] [MvPolynomial.X l.var - 1] = [] := by
              simp [listDiff]
            simp [dedupMerge, hdiff]
        have htStep_w : tStep.width ≤ 3 := by
          dsimp only [tStep, TreeResPCTree.width]
          have htA_w : tA.width ≤ 3 := by
            dsimp only [tA, TreeResPCTree.width]
            rw [show (TreeResPCTree.lincomb 1 1 (-(MvPolynomial.X l.var) * m) (m - 1)
              tZero ih).rootClause = tA.rootClause from rfl]
            refine max_le ?_ (max_le hzc.2.2 ihw)
            rw [htA_raw, List.length_append, List.length_singleton]
            have hm := length_dedupMerge_le [MvPolynomial.X l.var - 1] [m]
            simp only [List.length_singleton] at hm
            omega
          rw [show (TreeResPCTree.lincomb 1 (-1) m (MvPolynomial.X l.var * m)
            tA tZM2).rootClause = tStep.rootClause from rfl]
          refine max_le ?_ (max_le htA_w hzm.2.2)
          rw [htStep_r]
          split_ifs <;> simp
        have hmem_X1_tStep : MvPolynomial.X l.var - 1 ∈ tStep.rootClause := by
          rw [htStep_r]
          split_ifs
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self
        have h_er_tStep : tStep.rootClause.erase (MvPolynomial.X l.var - 1) = [m' - 1, m'] := by
          rw [htStep_r]
          split_ifs with hme
          · have hne_sub : m' - 1 ≠ MvPolynomial.X l.var - 1 := by
              intro heq
              have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : R))) heq
              have hzero1 : MvPolynomial.eval (fun _ : Fin n => (1 : R)) m' = 0 := by
                rw [hm'_mul]; simp
              simp [hzero1] at hev
            exact erase_second_of_triple hne_sub [m']
          · exact List.erase_cons_head _ _
        have hC_comb : (-1 : R) • (MvPolynomial.X l.var - 1 : MvPolynomial (Fin n) R) +
            (1 : R) • MvPolynomial.X l.var = (MvPolynomial.C 1 : MvPolynomial (Fin n) R) := by
          simp only [neg_smul, one_smul, map_one]; ring
        have hC_deg : polyDeg (MvPolynomial.C (1 : R) : MvPolynomial (Fin n) R) ≤ d := by
          dsimp only [polyDeg]; rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d
        set tC : TreeResPCTree R n := TreeResPCTree.lincomb (-1 : R) 1 (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var)
          tStep tOne
        have htC_v : tC.isValid axioms d = true := by
          simp only [tC, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨htStep_v, hoc.1⟩, hmem_X1_tStep⟩, ?_⟩, ?_⟩
          · rw [htOne_r]; exact List.mem_cons_self
          · rw [hC_comb]; exact hC_deg
        have htC_r : tC.rootClause = [m' - 1, m', MvPolynomial.C 1] := by
          dsimp only [tC, TreeResPCTree.rootClause]
          rw [h_er_tStep, htOne_r, List.erase_cons_head, dedupMerge_pair_second, hC_comb]
          simp
        have htC_w : tC.width ≤ 3 := by
          dsimp only [tC, TreeResPCTree.width]
          rw [show (TreeResPCTree.lincomb (-1) 1 (MvPolynomial.X l.var - 1) (MvPolynomial.X l.var)
            tStep tOne).rootClause = tC.rootClause from rfl, htC_r]
          exact max_le (by simp) (max_le htStep_w hoc.2.2)
        exact finalize_litProd_spec hd m' hdeg_m'_sub hm'_ne_one tC htC_v htC_r htC_w

-- Helper enumerating all elements of a `Fintype R` starting at `0`.
private noncomputable def ringEnumFintype (R : Type) [CommRing R] [Fintype R] : List R :=
  (0 : R) :: (Finset.univ : Finset R).toList.erase 0

private theorem ringEnumFintype_perm (R : Type) [CommRing R] [Fintype R] :
    List.Perm (ringEnumFintype R) (Finset.univ : Finset R).toList :=
  (List.perm_cons_erase (Finset.mem_toList.mpr (Finset.mem_univ (0 : R)))).symm

/-- Canonical list enumerating all elements of a finite commutative ring `R`, starting at `0`. -/
noncomputable def ringEnum (R : Type) [CommRing R] [Finite R] : List R :=
  @ringEnumFintype R _ (Fintype.ofFinite R)

/-- Every element of `R` belongs to `ringEnum R`. -/
theorem mem_ringEnum (R : Type) [CommRing R] [Finite R] (a : R) : a ∈ ringEnum R := by
  let _instF : Fintype R := Fintype.ofFinite R
  exact (ringEnumFintype_perm R).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a))

/-- `ringEnum R` has no duplicate entries. -/
theorem ringEnum_nodup (R : Type) [CommRing R] [Finite R] : (ringEnum R).Nodup := by
  let _instF : Fintype R := Fintype.ofFinite R
  exact ((ringEnumFintype_perm R).nodup_iff).mpr (Finset.nodup_toList _)

/-- The length of `ringEnum R` equals `Nat.card R`. -/
theorem ringEnum_length (R : Type) [CommRing R] [Finite R] :
    (ringEnum R).length = Nat.card R := by
  let _instF : Fintype R := Fintype.ofFinite R
  change (ringEnumFintype R).length = Nat.card R
  rw [(ringEnumFintype_perm R).length_eq, Finset.length_toList, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Shifting `ringEnum R` by any constant `c : R` yields a permutation of `ringEnum R`. -/
theorem ringEnum_map_add_perm (R : Type) [CommRing R] [Finite R] (c : R) :
    List.Perm ((ringEnum R).map (· + c)) (ringEnum R) := by
  have hnd1 : ((ringEnum R).map (· + c)).Nodup := by
    refine (ringEnum_nodup R).map ?_
    intro x y hxy
    exact add_right_cancel hxy
  have hnd2 : (ringEnum R).Nodup := ringEnum_nodup R
  rw [List.perm_iff_count]
  intro a
  have h1 : a ∈ (ringEnum R).map (· + c) := by
    rw [List.mem_map]
    exact ⟨a - c, mem_ringEnum R (a - c), sub_add_cancel a c⟩
  have h2 : a ∈ ringEnum R := mem_ringEnum R a
  rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
  simp [h1, h2]

/-- Ring-value disjunction clause `⋁_{a ∈ R} (p - C a)` over a finite commutative ring `R`. -/
noncomputable def ringDisjClause (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : ResPCClause R n :=
  (ringEnum R).map (fun a => p - MvPolynomial.C a)

/-- Helper: `fun a => p - C a` is injective on `R`. -/
private theorem sub_C_injective {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    Function.Injective (fun a : R => p - MvPolynomial.C a) := by
  intro a b hab
  have h1 : MvPolynomial.C a = (MvPolynomial.C b : MvPolynomial (Fin n) R) := by
    have hneg : p - (p - MvPolynomial.C a) = p - (p - MvPolynomial.C b) := congrArg (p - ·) hab
    simpa [sub_sub_cancel] using hneg
  exact MvPolynomial.C_injective (Fin n) R h1

/-- `ringDisjClause R p` has no duplicate polynomials. -/
theorem ringDisjClause_nodup (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (ringDisjClause R p).Nodup :=
  (ringEnum_nodup R).map (sub_C_injective p)

/-- Length of `ringDisjClause R p` equals `Nat.card R`. -/
theorem ringDisjClause_length (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (ringDisjClause R p).length = Nat.card R := by
  dsimp only [ringDisjClause]
  rw [List.length_map, ringEnum_length]

/-- Membership characterization for `ringDisjClause R p`. -/
theorem mem_ringDisjClause_iff (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p f : MvPolynomial (Fin n) R) :
    f ∈ ringDisjClause R p ↔ ∃ a : R, f = p - MvPolynomial.C a := by
  rw [ringDisjClause, List.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mem_ringEnum R a, rfl⟩

/-- Every polynomial in `ringDisjClause R p` has degree `≤ polyDeg p`. -/
theorem polyDeg_mem_ringDisjClause_le (R : Type) [CommRing R] [Finite R] {n : Nat}
    (p f : MvPolynomial (Fin n) R) (hf : f ∈ ringDisjClause R p) :
    polyDeg f ≤ polyDeg p := by
  obtain ⟨a, rfl⟩ := (mem_ringDisjClause_iff R p f).mp hf
  exact polyDeg_sub_C_le p a

/-- Translating every entry of `ringDisjClause R q` by `+ m` yields a permutation of
`ringDisjClause R (q + m)`. -/
theorem ringDisjClause_map_add_perm (R : Type) [CommRing R] [Finite R] {n : Nat}
    (q m : MvPolynomial (Fin n) R) :
    List.Perm ((ringDisjClause R q).map (· + m)) (ringDisjClause R (q + m)) := by
  dsimp only [ringDisjClause]
  rw [List.map_map]
  have hfn : ((fun x => x + m) ∘ fun a => q - MvPolynomial.C a) =
      fun a => (q + m) - MvPolynomial.C a := by
    funext a; dsimp only [Function.comp_apply]; ring
  rw [hfn]

/-- Translating every entry of `ringDisjClause R q` by `+ (m - C c)` yields a permutation of
`ringDisjClause R (q + m)`. -/
theorem ringDisjClause_map_add_shift_perm (R : Type) [CommRing R] [Finite R] {n : Nat}
    (q m : MvPolynomial (Fin n) R) (c : R) :
    List.Perm ((ringDisjClause R q).map (· + (m - MvPolynomial.C c)))
      (ringDisjClause R (q + m)) := by
  dsimp only [ringDisjClause]
  rw [List.map_map]
  have hfn : ((fun x => x + (m - MvPolynomial.C c)) ∘ fun a => q - MvPolynomial.C a) =
      (fun a => (q + m) - MvPolynomial.C a) ∘ (· + c) := by
    funext a; dsimp only [Function.comp_apply]; rw [map_add]; ring
  rw [hfn, ← List.map_map]
  exact (ringEnum_map_add_perm R c).map (fun a => (q + m) - MvPolynomial.C a)

-- Helper tree shifting each literal `u ∈ todo` of `tCur` by `+ shiftLit` using `tShift` (whose
-- root clause is `[otherLit, shiftLit]`) without exceeding `wMax` clause width.
private noncomputable def shiftClauseChainTree {R : Type} [CommRing R] {n : Nat}
    (shiftLit : MvPolynomial (Fin n) R) (tShift tCur : TreeResPCTree R n) :
    List (MvPolynomial (Fin n) R) → TreeResPCTree R n
  | [] => tCur
  | u :: us =>
      shiftClauseChainTree shiftLit tShift
        (TreeResPCTree.lincomb 1 1 u shiftLit tCur tShift) us

private theorem shiftClauseChainTree_spec {R : Type} [CommRing R] {n : Nat}
    {axioms : List (ResPCClause R n)} {d wMax : Nat}
    (otherLit shiftLit : MvPolynomial (Fin n) R) (tShift : TreeResPCTree R n)
    (htS_v : tShift.isValid axioms d = true)
    (htS_r : tShift.rootClause = [otherLit, shiftLit])
    (htS_w : tShift.width ≤ wMax) :
    ∀ (todo doneAcc : List (MvPolynomial (Fin n) R)) (tCur : TreeResPCTree R n),
      tCur.isValid axioms d = true →
      tCur.width ≤ wMax →
      (∀ u ∈ todo, polyDeg (u + shiftLit) ≤ d) →
      (∀ x, todo.count x ≤ tCur.rootClause.count x) →
      (∀ x, tCur.rootClause.count x ≤
        (todo ++ doneAcc).count x + (if x = otherLit then 1 else 0)) →
      (todo ++ doneAcc).length + 1 ≤ wMax →
      (todo ≠ [] ∨ otherLit ∈ tCur.rootClause) →
      (shiftClauseChainTree shiftLit tShift tCur todo).isValid axioms d = true ∧
      (shiftClauseChainTree shiftLit tShift tCur todo).width ≤ wMax ∧
      otherLit ∈ (shiftClauseChainTree shiftLit tShift tCur todo).rootClause ∧
      ∀ x, (shiftClauseChainTree shiftLit tShift tCur todo).rootClause.count x ≤
        (doneAcc ++ todo.map (· + shiftLit)).count x + (if x = otherLit then 1 else 0)
  | [], doneAcc, tCur, hv, hw, _, _, hcnt, _, hnon => by
      dsimp only [shiftClauseChainTree, List.map_nil, List.append_nil]
      rcases hnon with hne | hmem
      · exact absurd rfl hne
      · exact ⟨hv, hw, hmem, by simpa using hcnt⟩
  | u :: us, doneAcc, tCur, hv, hw, hdeg, hsub, hsup, hlen, _ => by
      have hu_mem : u ∈ tCur.rootClause := by
        rw [← List.count_pos_iff]
        have := hsub u
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at this
        omega
      have hdeg_u : polyDeg ((1 : R) • u + (1 : R) • shiftLit) ≤ d := by
        simpa only [one_smul] using hdeg u List.mem_cons_self
      set tNext := TreeResPCTree.lincomb 1 1 u shiftLit tCur tShift
      have htN_v : tNext.isValid axioms d = true := by
        simp only [tNext, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨hv, htS_v⟩, hu_mem⟩, ?_⟩, hdeg_u⟩
        rw [htS_r]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have htN_r : tNext.rootClause =
          dedupMerge (tCur.rootClause.erase u) [otherLit] ++ [u + shiftLit] := by
        dsimp only [tNext, TreeResPCTree.rootClause]
        rw [htS_r, erase_second_of_pair, one_smul, one_smul]
      have hsub_next : ∀ x, us.count x ≤ tNext.rootClause.count x := by
        intro x
        rw [htN_r, List.count_append, count_dedupMerge, List.count_erase]
        have hcx := hsub x
        rw [List.count_cons] at hcx
        by_cases hxu : u = x
        · subst hxu; simp only [beq_self_eq_true, ↓reduceIte] at hcx ⊢; omega
        · have hux : (u == x) = false := beq_false_of_ne hxu
          simp only [hux, Bool.false_eq_true, ↓reduceIte] at hcx ⊢; omega
      have hsup_next : ∀ x, tNext.rootClause.count x ≤
          (us ++ (u + shiftLit) :: doneAcc).count x + (if x = otherLit then 1 else 0) := by
        intro x
        rw [htN_r, List.count_append, count_dedupMerge, List.count_erase]
        have hcx := hsup x
        rw [List.count_append, List.count_cons] at hcx
        have her : (tCur.rootClause.count x - if u == x then 1 else 0) ≤
            (us.count x + doneAcc.count x + if x = otherLit then 1 else 0) := by
          by_cases hxu : u = x
          · subst hxu; simp only [beq_self_eq_true, ↓reduceIte] at hcx ⊢; omega
          · have hux : (u == x) = false := beq_false_of_ne hxu
            simp only [hux, Bool.false_eq_true, ↓reduceIte] at hcx ⊢; omega
        have h_other : ([otherLit] : List (MvPolynomial (Fin n) R)).count x =
            if x = otherLit then 1 else 0 := by
          by_cases hxo : otherLit = x
          · subst hxo; simp
          · have hne : (otherLit == x) = false := beq_false_of_ne hxo
            have hne2 : ¬(x = otherLit) := Ne.symm hxo
            simp [List.count_cons, hne, hne2]
        have h1 : ([u + shiftLit] : List (MvPolynomial (Fin n) R)).count x =
            if u + shiftLit == x then 1 else 0 := by
          simp [List.count_cons]
        rw [List.count_append, h_other, h1]
        have hc_add : ((u + shiftLit) :: doneAcc).count x =
            doneAcc.count x + if (u + shiftLit == x) = true then 1 else 0 := List.count_cons
        rw [hc_add]
        omega
      have hlen_next : (us ++ (u + shiftLit) :: doneAcc).length + 1 ≤ wMax := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hrt_len : tNext.rootClause.length ≤ wMax := by
        have hle := length_le_of_count_le tNext.rootClause
          (us ++ (u + shiftLit) :: doneAcc ++ [otherLit])
          (fun x => by
            have hx := hsup_next x
            rw [List.count_append]
            have hco : ([otherLit] : List (MvPolynomial (Fin n) R)).count x =
                if x = otherLit then 1 else 0 := by
              by_cases hxo : otherLit = x
              · subst hxo; simp
              · have hne : (otherLit == x) = false := beq_false_of_ne hxo
                have hne2 : ¬(x = otherLit) := Ne.symm hxo
                simp [List.count_cons, hne, hne2]
            rw [hco]
            omega)
        have hl : (us ++ (u + shiftLit) :: doneAcc ++ [otherLit]).length ≤ wMax := by
          rw [List.length_append, List.length_singleton]
          exact hlen_next
        exact le_trans hle hl
      have htN_w : tNext.width ≤ wMax := by
        dsimp only [tNext, TreeResPCTree.width]
        rw [show (TreeResPCTree.lincomb 1 1 u shiftLit tCur tShift).rootClause =
          tNext.rootClause from rfl]
        exact max_le hrt_len (max_le hw htS_w)
      have hmem_other : otherLit ∈ tNext.rootClause := by
        rw [htN_r]
        exact List.mem_append_left _ (mem_dedupMerge_iff.mpr (Or.inr List.mem_cons_self))
      obtain ⟨ihv, ihw, ihmem, ihcnt⟩ := shiftClauseChainTree_spec otherLit shiftLit tShift
        htS_v htS_r htS_w us ((u + shiftLit) :: doneAcc) tNext htN_v htN_w
        (fun x hx => hdeg x (List.mem_cons_of_mem _ hx)) hsub_next hsup_next hlen_next
        (Or.inr hmem_other)
      dsimp only [shiftClauseChainTree]
      refine ⟨ihv, ihw, ihmem, fun x => ?_⟩
      have hcx := ihcnt x
      have hperm : ((u + shiftLit) :: doneAcc ++ List.map (· + shiftLit) us).count x =
          (doneAcc ++ List.map (· + shiftLit) (u :: us)).count x := by
        simp only [List.map_cons, List.count_append, List.count_cons]; omega
      rw [← hperm]
      exact hcx

-- Combine a derived permutation of `ringDisjClause R q` with a single monomial term `(c, vs)`
-- to derive a permutation of `ringDisjClause R (q + monomialPoly c vs)` in width `≤ Nat.card R + 1`.
private noncomputable def ringDisjStepTree (R : Type) [CommRing R] [Finite R] {n : Nat}
    (q : MvPolynomial (Fin n) R) (ih : TreeResPCTree R n) (c : R) (vs : List (Fin n)) :
    TreeResPCTree R n :=
  if c = 0 then ih
  else
    let m := monomialPoly c vs
    let e := m - MvPolynomial.C c
    let M := monomialBoolTree c vs
    let M_swap := TreeResPCTree.lincomb 1 0 m 0 M TreeResPCTree.zeroAxLeaf
    let Cr := shiftClauseChainTree m M_swap ih ih.rootClause
    let Dr := shiftClauseChainTree e M ih ih.rootClause
    let tComb := TreeResPCTree.lincomb (-1) 1 e m Cr Dr
    let tSimp := TreeResPCTree.simplify c tComb
    TreeResPCTree.weaken (listDiff tSimp.rootClause (ringDisjClause R (q + m))) tSimp

private theorem ringDisjStepTree_spec (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} {axioms : List (ResPCClause R n)} (hd : 1 ≤ d)
    (q : MvPolynomial (Fin n) R) (hq_deg : polyDeg q ≤ d) (ih : TreeResPCTree R n)
    (hih_v : ih.isValid axioms d = true)
    (hih_r : List.Perm ih.rootClause (ringDisjClause R q))
    (hih_w : ih.width ≤ Nat.card R + 1)
    (c : R) (vs : List (Fin n)) (hvs : vs.length ≤ d) :
    (ringDisjStepTree R q ih c vs).isValid axioms d = true ∧
    List.Perm (ringDisjStepTree R q ih c vs).rootClause
      (ringDisjClause R (q + monomialPoly c vs)) ∧
    (ringDisjStepTree R q ih c vs).width ≤ Nat.card R + 1 := by
  dsimp only [ringDisjStepTree]
  split_ifs with hc0
  · subst hc0
    have hm0 : monomialPoly (0 : R) vs = 0 := by simp [monomialPoly]
    rw [hm0, add_zero]
    exact ⟨hih_v, hih_r, hih_w⟩
  · set m := monomialPoly c vs
    set e := m - MvPolynomial.C c
    set M := monomialBoolTree c vs
    set M_swap := TreeResPCTree.lincomb 1 0 m 0 M TreeResPCTree.zeroAxLeaf
    have hcard2 : 2 ≤ Nat.card R := by
      have _instF : Fintype R := Fintype.ofFinite R
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    obtain ⟨hMv, hMr, hMw⟩ := monomialBoolTree_spec (R := R) hd axioms c vs hvs
    have hM_le : M.width ≤ Nat.card R + 1 := le_trans hMw (by omega)
    have hdeg_m : polyDeg m ≤ d := le_trans (polyDeg_monomialPoly_le c vs) hvs
    have hdeg_e : polyDeg e ≤ d := le_trans (polyDeg_sub_C_le m c) hdeg_m
    have hMsw_v : M_swap.isValid axioms d = true := by
      dsimp only [M_swap]
      simp only [TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hMv, True.intro⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [hMr]; exact List.mem_cons_self
      · simp [TreeResPCTree.rootClause]
      · simpa using hdeg_m
    have hMsw_r : M_swap.rootClause = [e, m] := by
      dsimp only [M_swap, TreeResPCTree.rootClause]
      rw [hMr]
      change dedupMerge ([m, m - MvPolynomial.C c].erase m) ([0].erase 0) ++ [1 • m + 0 • 0] = [e, m]
      rw [List.erase_cons_head]
      simp [dedupMerge, listDiff, e]
    have hMsw_w : M_swap.width ≤ Nat.card R + 1 := by
      dsimp only [M_swap, TreeResPCTree.width]
      rw [show (TreeResPCTree.lincomb 1 0 m 0 M TreeResPCTree.zeroAxLeaf).rootClause =
        M_swap.rootClause from rfl, hMsw_r]
      exact max_le (by simp; omega) (max_le hM_le (by omega))
    have hlen_ih : ih.rootClause.length = Nat.card R := by
      rw [hih_r.length_eq, ringDisjClause_length]
    have h_u_deg_m : ∀ u ∈ ih.rootClause, polyDeg (u + m) ≤ d := by
      intro u hu
      have hu' : u ∈ ringDisjClause R q := hih_r.mem_iff.mp hu
      have hdu := le_trans (polyDeg_mem_ringDisjClause_le R q u hu') hq_deg
      dsimp only [polyDeg] at hdu hdeg_m ⊢
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdu hdeg_m)
    have h_u_deg_e : ∀ u ∈ ih.rootClause, polyDeg (u + e) ≤ d := by
      intro u hu
      have hu' : u ∈ ringDisjClause R q := hih_r.mem_iff.mp hu
      have hdu := le_trans (polyDeg_mem_ringDisjClause_le R q u hu') hq_deg
      dsimp only [polyDeg] at hdu hdeg_e ⊢
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdu hdeg_e)
    have hCr := shiftClauseChainTree_spec (axioms := axioms) (d := d) (wMax := Nat.card R + 1)
      e m M_swap hMsw_v hMsw_r hMsw_w ih.rootClause [] ih hih_v hih_w h_u_deg_m
      (fun _ => le_rfl) (fun x => by rw [List.append_nil]; exact Nat.le_add_right _ _)
      (by rw [List.append_nil, hlen_ih])
      (Or.inl (by intro h; rw [h, List.length_nil] at hlen_ih; omega))
    have hDr := shiftClauseChainTree_spec (axioms := axioms) (d := d) (wMax := Nat.card R + 1)
      m e M hMv hMr hM_le ih.rootClause [] ih hih_v hih_w h_u_deg_e
      (fun _ => le_rfl) (fun x => by rw [List.append_nil]; exact Nat.le_add_right _ _)
      (by rw [List.append_nil, hlen_ih])
      (Or.inl (by intro h; rw [h, List.length_nil] at hlen_ih; omega))
    set Cr := shiftClauseChainTree m M_swap ih ih.rootClause
    set Dr := shiftClauseChainTree e M ih ih.rootClause
    have hvList_perm : List.Perm (ih.rootClause.map (· + m)) (ringDisjClause R (q + m)) :=
      (hih_r.map (· + m)).trans (ringDisjClause_map_add_perm R q m)
    have hwList_perm : List.Perm (ih.rootClause.map (· + e)) (ringDisjClause R (q + m)) :=
      (hih_r.map (· + e)).trans (ringDisjClause_map_add_shift_perm R q m c)
    have hcomb_eq : (-1 : R) • e + (1 : R) • m = MvPolynomial.C c := by
      dsimp only [e]; simp only [neg_smul, one_smul]; ring
    have hcomb_deg : polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) ≤ d := by
      dsimp only [polyDeg]; rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d
    set tComb := TreeResPCTree.lincomb (-1) 1 e m Cr Dr
    have htComb_v : tComb.isValid axioms d = true := by
      simp only [tComb, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hCr.1, hDr.1⟩, hCr.2.2.1⟩, hDr.2.2.1⟩, by rw [hcomb_eq]; exact hcomb_deg⟩
    have htComb_cnt : ∀ x, tComb.rootClause.count x ≤
        ((ringDisjClause R (q + m)) ++ [MvPolynomial.C c]).count x := by
      intro x
      dsimp only [tComb, TreeResPCTree.rootClause]
      rw [hcomb_eq, List.count_append, List.count_append, count_dedupMerge, List.count_erase,
        List.count_erase]
      have hcr := hCr.2.2.2 x
      have hdr := hDr.2.2.2 x
      rw [List.nil_append, hvList_perm.count_eq] at hcr
      rw [List.nil_append, hwList_perm.count_eq] at hdr
      have he_beq : (if (e == x) = true then (1 : Nat) else 0) = if x = e then 1 else 0 := by
        by_cases h : x = e
        · subst h; simp
        · simp [beq_false_of_ne (Ne.symm h), h]
      have hm_beq : (if (m == x) = true then (1 : Nat) else 0) = if x = m then 1 else 0 := by
        by_cases h : x = m
        · subst h; simp
        · simp [beq_false_of_ne (Ne.symm h), h]
      rw [he_beq, hm_beq]
      omega
    have htComb_len : tComb.rootClause.length ≤ Nat.card R + 1 := by
      refine le_trans (length_le_of_count_le _ _ htComb_cnt) ?_
      rw [List.length_append, ringDisjClause_length, List.length_singleton]
    have htComb_w : tComb.width ≤ Nat.card R + 1 := by
      dsimp only [tComb, TreeResPCTree.width]
      rw [show (TreeResPCTree.lincomb (-1) 1 e m Cr Dr).rootClause = tComb.rootClause from rfl]
      exact max_le htComb_len (max_le hCr.2.1 hDr.2.1)
    have hmem_C : MvPolynomial.C c ∈ tComb.rootClause := by
      dsimp only [tComb, TreeResPCTree.rootClause]
      rw [hcomb_eq]
      exact List.mem_append_right _ List.mem_cons_self
    set tSimp := TreeResPCTree.simplify c tComb
    have htSimp_v : tSimp.isValid axioms d = true := by
      simp only [tSimp, TreeResPCTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨htComb_v, hc0⟩, hmem_C⟩
    have htSimp_cnt : ∀ x, tSimp.rootClause.count x ≤ (ringDisjClause R (q + m)).count x := by
      intro x
      dsimp only [tSimp, TreeResPCTree.rootClause]
      rw [List.count_erase]
      have hcx := htComb_cnt x
      rw [List.count_append] at hcx
      by_cases hxc : x = MvPolynomial.C c
      · subst hxc
        simp only [beq_self_eq_true, ↓reduceIte]
        have hcc : ([MvPolynomial.C c] : List (MvPolynomial (Fin n) R)).count (MvPolynomial.C c) = 1 :=
          by simp
        rw [hcc] at hcx
        omega
      · have hcx' : (MvPolynomial.C c == x) = false := beq_false_of_ne (Ne.symm hxc)
        simp only [hcx', Bool.false_eq_true, ↓reduceIte]
        have hcc : ([MvPolynomial.C c] : List (MvPolynomial (Fin n) R)).count x = 0 := by
          rw [List.count_cons, List.count_nil, zero_add, hcx']
          rfl
        rw [hcc, add_zero] at hcx
        exact hcx
    have htSimp_len : tSimp.rootClause.length ≤ Nat.card R := by
      refine le_trans (length_le_of_count_le _ _ htSimp_cnt) ?_
      rw [ringDisjClause_length]
    have htSimp_w : tSimp.width ≤ Nat.card R + 1 := by
      dsimp only [tSimp, TreeResPCTree.width]
      rw [show (TreeResPCTree.simplify c tComb).rootClause = tSimp.rootClause from rfl]
      exact max_le (by omega) htComb_w
    set extra := listDiff tSimp.rootClause (ringDisjClause R (q + m))
    have hex_deg : extra.all (fun p => decide (polyDeg p ≤ d)) = true := by
      rw [List.all_eq_true]
      intro p hp
      rw [decide_eq_true_eq]
      have hp' := mem_listDiff_imp hp
      have hdqm : polyDeg (q + m) ≤ d := by
        dsimp only [polyDeg] at hq_deg hdeg_m ⊢
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hq_deg hdeg_m)
      exact le_trans (polyDeg_mem_ringDisjClause_le R (q + m) p hp') hdqm
    have hfin_perm : List.Perm (tSimp.rootClause ++ extra) (ringDisjClause R (q + m)) := by
      rw [List.perm_iff_count]
      intro x
      rw [List.count_append, count_listDiff]
      have := htSimp_cnt x
      omega
    have hfin_len : (tSimp.rootClause ++ extra).length = Nat.card R := by
      rw [hfin_perm.length_eq, ringDisjClause_length]
    refine ⟨?_, hfin_perm, ?_⟩
    · simp only [TreeResPCTree.isValid, Bool.and_eq_true]
      exact ⟨htSimp_v, hex_deg⟩
    · dsimp only [TreeResPCTree.width]
      rw [← List.length_append, hfin_len]
      exact max_le (Nat.le_add_right _ _) htSimp_w

/-- Ordered list of variable indices representing a monomial exponent vector `μ : Fin n →₀ Nat`. -/
noncomputable def monoVars {n : Nat} (μ : Fin n →₀ Nat) : List (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap (fun v => List.replicate (μ v) v)

private theorem finset_toList_toFinset {α : Type} [DecidableEq α] (s : Finset α) :
    s.toList.toFinset = s := by
  ext x; simp

private theorem nodup_list_map_sum {ι α : Type} [DecidableEq ι] [AddCommMonoid α]
    (l : List ι) (hnd : l.Nodup) (f : ι → α) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha : a ∉ as.toFinset := by simpa using (List.nodup_cons.mp hnd).1
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha,
        ih (List.nodup_cons.mp hnd).2]

private theorem nodup_flatMap_prod_replicate {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (l : List (Fin n)) (hnd : l.Nodup) :
    ((l.flatMap (fun v => List.replicate (μ v) v)).map (MvPolynomial.X (R := R))).prod =
      ∏ v ∈ l.toFinset, (MvPolynomial.X v : MvPolynomial (Fin n) R) ^ μ v := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha : a ∉ as.toFinset := by simpa using (List.nodup_cons.mp hnd).1
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.toFinset_cons, Finset.prod_insert ha,
        ih (List.nodup_cons.mp hnd).2]

/-- Exact variable count of `monoVars μ`. -/
theorem length_monoVars {n : Nat} (μ : Fin n →₀ Nat) :
    (monoVars μ).length = μ.sum (fun _ e => e) := by
  dsimp only [monoVars]
  rw [List.length_flatMap]
  have hlen : (List.map (fun x => (List.replicate (μ x) x).length)
      (Finset.univ : Finset (Fin n)).toList) =
      (Finset.univ : Finset (Fin n)).toList.map (fun v => μ v) := by
    simp
  rw [hlen, nodup_list_map_sum _ (Finset.nodup_toList _), finset_toList_toFinset, Finsupp.sum]
  exact (Finset.sum_subset (Finset.subset_univ μ.support) fun v _ hv =>
    Finsupp.notMem_support_iff.mp hv).symm

/-- Product of `MvPolynomial.X` over `monoVars μ` equals `MvPolynomial.monomial μ 1`. -/
theorem prod_monoVars {R : Type} [CommRing R] {n : Nat} (μ : Fin n →₀ Nat) :
    ((monoVars μ).map (MvPolynomial.X (R := R))).prod = MvPolynomial.monomial μ (1 : R) := by
  dsimp only [monoVars]
  rw [nodup_flatMap_prod_replicate μ _ (Finset.nodup_toList _), finset_toList_toFinset,
    MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  exact (Finset.prod_subset (Finset.subset_univ _) fun v _ hv => by
    rw [Finsupp.notMem_support_iff.mp hv, pow_zero]).symm

/-- Monomial expansion list `(coeff, monoVars)` of a multivariate polynomial `p`. -/
noncomputable def polyTerms {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : List (R × List (Fin n)) :=
  p.support.toList.map (fun μ => (p.coeff μ, monoVars μ))

/-- Folding `monomialPoly` over `polyTerms p` recovers `p`. -/
theorem sum_polyTerms {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ((polyTerms p).map (fun t => monomialPoly t.1 t.2)).sum = p := by
  dsimp only [polyTerms, monomialPoly]
  rw [List.map_map, nodup_list_map_sum _ (Finset.nodup_toList _), finset_toList_toFinset]
  have hfn : ((fun t : R × List (Fin n) => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod) ∘
      fun μ : Fin n →₀ Nat => (p.coeff μ, monoVars μ)) =
      fun μ => MvPolynomial.monomial μ (p.coeff μ) := by
    funext μ
    dsimp only [Function.comp_apply]
    rw [prod_monoVars, MvPolynomial.C_mul_monomial, mul_one]
  rw [hfn, ← MvPolynomial.as_sum p]

/-- Every term `(c, vs) ∈ polyTerms p` has `vs.length ≤ polyDeg p`. -/
theorem length_mem_polyTerms_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) {c : R} {vs : List (Fin n)}
    (ht : (c, vs) ∈ polyTerms p) : vs.length ≤ polyDeg p := by
  obtain ⟨μ, hμ, heq⟩ := List.mem_map.mp ht
  have hvs : vs = monoVars μ := congrArg Prod.snd heq |>.symm
  subst hvs
  rw [length_monoVars]
  exact Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e)
    (Finset.mem_toList.mp hμ)

-- Fold `ringDisjStepTree` over a list of `(c, vs)` monomial terms starting from `(q, ih)`.
private noncomputable def polyTermsDisjAux (R : Type) [CommRing R] [Finite R] {n : Nat} :
    MvPolynomial (Fin n) R → TreeResPCTree R n → List (R × List (Fin n)) → TreeResPCTree R n
  | _, ih, [] => ih
  | q, ih, (c, vs) :: ts =>
      polyTermsDisjAux R (q + monomialPoly c vs) (ringDisjStepTree R q ih c vs) ts

private theorem polyTermsDisjAux_spec (R : Type) [CommRing R] [Finite R] [Nontrivial R]
    {n d : Nat} {axioms : List (ResPCClause R n)} (hd : 1 ≤ d) :
    ∀ (ts : List (R × List (Fin n))) (q : MvPolynomial (Fin n) R) (ih : TreeResPCTree R n),
      polyDeg q ≤ d →
      (∀ t ∈ ts, t.2.length ≤ d) →
      ih.isValid axioms d = true →
      List.Perm ih.rootClause (ringDisjClause R q) →
      ih.width ≤ Nat.card R + 1 →
      (polyTermsDisjAux R q ih ts).isValid axioms d = true ∧
      List.Perm (polyTermsDisjAux R q ih ts).rootClause
        (ringDisjClause R (q + (ts.map (fun t => monomialPoly t.1 t.2)).sum)) ∧
      (polyTermsDisjAux R q ih ts).width ≤ Nat.card R + 1
  | [], q, ih, _, _, hv, hr, hw => by
      simpa [polyTermsDisjAux] using ⟨hv, hr, hw⟩
  | (c, vs) :: ts, q, ih, hqd, hts, hv, hr, hw => by
      have hvs : vs.length ≤ d := hts (c, vs) List.mem_cons_self
      obtain ⟨h1v, h1r, h1w⟩ := ringDisjStepTree_spec R hd q hqd ih hv hr hw c vs hvs
      have hqm : polyDeg (q + monomialPoly c vs) ≤ d := by
        have hdm := le_trans (polyDeg_monomialPoly_le c vs) hvs
        dsimp only [polyDeg] at hqd hdm ⊢
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hqd hdm)
      obtain ⟨ihv, ihr, ihw⟩ := polyTermsDisjAux_spec R hd ts (q + monomialPoly c vs)
        (ringDisjStepTree R q ih c vs) hqm (fun t ht => hts t (List.mem_cons_of_mem _ ht))
        h1v h1r h1w
      refine ⟨ihv, ?_, ihw⟩
      simpa [polyTermsDisjAux, List.map_cons, List.sum_cons, add_assoc] using ihr

-- Base `TreeResPCTree` deriving `ringDisjClause R 0` in width `Nat.card R ≤ Nat.card R + 1`.
private noncomputable def ringDisjZeroTree (R : Type) [CommRing R] [Finite R] (n : Nat) :
    TreeResPCTree R n :=
  letI := Fintype.ofFinite R
  TreeResPCTree.weaken
    (((Finset.univ : Finset R).toList.erase 0).map (fun a => 0 - MvPolynomial.C a))
    TreeResPCTree.zeroAxLeaf

private theorem ringDisjZeroTree_spec (R : Type) [CommRing R] [Finite R] {n d : Nat}
    (axioms : List (ResPCClause R n)) :
    (ringDisjZeroTree R n).isValid axioms d = true ∧
    (ringDisjZeroTree R n).rootClause = ringDisjClause R (0 : MvPolynomial (Fin n) R) ∧
    (ringDisjZeroTree R n).width ≤ Nat.card R + 1 := by
  have _instF : Fintype R := Fintype.ofFinite R
  have hrt : (ringDisjZeroTree R n).rootClause = ringDisjClause R (0 : MvPolynomial (Fin n) R) := by
    dsimp only [ringDisjZeroTree, ringDisjClause, ringEnum, ringEnumFintype, TreeResPCTree.rootClause]
    simp [List.map_cons]
  have hlen : (ringDisjZeroTree R n).rootClause.length = Nat.card R := by
    rw [hrt, ringDisjClause_length]
  refine ⟨?_, hrt, ?_⟩
  · simp only [ringDisjZeroTree, TreeResPCTree.isValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨True.intro, fun p hp => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact le_trans (polyDeg_sub_C_le 0 a) (by simp [polyDeg])
  · have hw_eq : (ringDisjZeroTree R n).width =
        max (ringDisjZeroTree R n).rootClause.length 1 := by
      dsimp only [ringDisjZeroTree, TreeResPCTree.width, TreeResPCTree.rootClause]
      rw [← List.length_append]
    rw [hw_eq, hlen]
    exact max_le (Nat.le_add_right _ _) (by
      have hp : 1 ≤ Nat.card R := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨0⟩
      omega)

/-- **Proposition 3.2 (Khaniki '22):** Over any finite nontrivial commutative ring `R`, for every
`1 ≤ d` and any polynomial `p` of degree `≤ d`, there is a `TreeResPCTree` (valid over ANY `axioms`
list) of width `≤ Nat.card R + 1` deriving a permutation of `ringDisjClause R p = ⋁_{a ∈ R} (p - C a)`. -/
noncomputable def polyRingDisjTree {R : Type} [CommRing R] [Finite R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : TreeResPCTree R n :=
  polyTermsDisjAux R 0 (ringDisjZeroTree R n) (polyTerms p)

/-- Verification of `polyRingDisjTree` (Proposition 3.2): valid against arbitrary `axioms`,
root clause is a permutation of `ringDisjClause R p`, and width is `≤ Nat.card R + 1`. -/
theorem polyRingDisjTree_spec {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat}
    (hd : 1 ≤ d) (axioms : List (ResPCClause R n)) (p : MvPolynomial (Fin n) R)
    (hp : polyDeg p ≤ d) :
    (polyRingDisjTree p).isValid axioms d = true ∧
    List.Perm (polyRingDisjTree p).rootClause (ringDisjClause R p) ∧
    (polyRingDisjTree p).width ≤ Nat.card R + 1 := by
  have hz := ringDisjZeroTree_spec (n := n) (d := d) R axioms
  have haux := polyTermsDisjAux_spec R hd (polyTerms p) 0 (ringDisjZeroTree R n)
    (by simp [polyDeg]) (fun _ ht => le_trans (length_mem_polyTerms_le p ht) hp)
    hz.1 (by rw [hz.2.1]) hz.2.2
  rw [zero_add, sum_polyTerms] at haux
  exact haux

/-- Composable DAG version of Proposition 3.2: emits valid `DAGResPCStep`s appending a permutation
of `ringDisjClause R p` onto `acc` while keeping all appended line widths `≤ Nat.card R + 1`. -/
theorem polyRingDisj_dag {R : Type} [CommRing R] [Finite R] [Nontrivial R] {n d : Nat}
    (hd : 1 ≤ d) (axioms : List (ResPCClause R n)) (acc : List (ResPCClause R n))
    (p : MvPolynomial (Fin n) R) (hp : polyDeg p ≤ d) :
    let res := treeToDAGAux acc.length (polyRingDisjTree p)
    res.1 ≠ [] ∧
    dagResPCStepsValid axioms d acc res.1 = true ∧
    res.2 < (dagResPCLinesAux acc res.1).length ∧
    List.Perm ((dagResPCLinesAux acc res.1).getD res.2 []) (ringDisjClause R p) ∧
    ∀ C ∈ dagResPCLinesAux acc res.1, C ∈ acc ∨ C.length ≤ Nat.card R + 1 := by
  obtain ⟨hv, hperm, hw⟩ := polyRingDisjTree_spec hd axioms p hp
  have hs := treeToDAGAux_spec (polyRingDisjTree p) acc hv
  refine ⟨?_, hs.2.2.1, ?_, ?_, ?_⟩
  · intro hemp
    have := hs.1
    rw [hemp, List.length_nil] at this
    have hpos := (polyRingDisjTree p).one_le_size
    omega
  · rw [dagResPCLinesAux_length, hs.1, hs.2.1]
    have hpos := (polyRingDisjTree p).one_le_size
    omega
  · rw [hs.2.2.2.1]
    exact hperm
  · intro C hC
    rcases hs.2.2.2.2 C hC with ha | hle
    · exact Or.inl ha
    · exact Or.inr (le_trans hle hw)

end Prop31And32

end PNP.ResPCRingSystemCore


