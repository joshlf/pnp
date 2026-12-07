/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Read-Once Arithmetic Formulas, Multilinearity, & Shpilka–Volkovich Justification Core

This module establishes the syntactic and algebraic foundations for read-once arithmetic formulas
(ROFs) following Amir Shpilka and Ilya Volkovich (*Read-once polynomial identity testing*,
*Comput. Complex.* 24(3):477–532, 2015, `doi:10.1007/s00037-015-0105-8`):

1. **Read-Once Arithmetic Formulas (`Section 1`):**
   - Defines binary arithmetic expression trees `ROFExpr F α` with constant leaves `const c`,
     affine leaves `affine a i b`, addition gates `add l r`, and multiplication gates `mul l r`.
   - Formalizes syntactic variable support `ROFExpr.vars`, the read-once disjointness invariant
     `ROFExpr.IsReadOnce`, bundled read-once formulas `ROF F α`, formula size `ROFExpr.size`,
     polynomial semantics `ROFExpr.toMvPoly`, evaluation `ROFExpr.eval`, partial substitution
     `ROFExpr.subst`, variable restriction `ROF.restrictSet` / `ROF.restrictZeroOutside`,
     origin shift `ROFExpr.shift`, ring-homomorphism base change `ROFExpr.map`, variable reindexing
     `ROFExpr.reindex`, and syntactic partial differentiation `ROFExpr.pderiv`.
2. **Multilinearity & Characteristic-Free Partial-Derivative Calculus (`Section 2`):**
   - Defines `IsMultilinear P` (`∀ m ∈ P.support, ∀ i, m i ≤ 1`) and proves every ROF computes a
     multilinear polynomial (`isMultilinear_evalROF`) with `vars ⊆ Φ.vars` and
     `totalDegree ≤ Φ.vars.card`.
   - Proves over every commutative ring / field (including characteristic `2`) the exact
     multilinear variable-dependence characterization `mem_vars_iff_pderiv_ne_zero`, the linear
     decomposition `multilinear_decomp_var` (`P = X i * pderiv i P + restrictVarPoly i 0 P`), and
     the finite-difference identity `pderiv_eq_restrictVar_one_sub_zero`.
3. **Shpilka–Volkovich Justifying Assignments & Hessian Gate Criterion (`Section 3`):**
   - Defines `ROFExpr.IsZeroJustified` (every nonzero subformula evaluates to a nonzero scalar at
     `0`) and `ROF.IsJustifying a Φ` (`Φ.shift a` is `0`-justified), proving closure under
     `ROF.restrictZeroOutside` and `ROF.pderiv`, the essential-variable witness lemma
     `sv15_rof_essential_var_witness`, the exact equivalence with subset-restriction variable
     preservation `sv15_zeroJustified_iff_var_preserved`, weight-`≤ 1` hitting around any
     justifying point `sv15_justified_single_rof_weight1_pit`, and the second-partial-derivative
     (`∂²Φ/(∂x_i ∂x_j)`) lowest-common-ancestor gate-type criterion (`sv15_rof_hessian_criterion`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SV15ReadOnceFormulaCore

open scoped BigOperators

/-! ## Section 1: Read-Once Arithmetic Formulas and Structural Operations -/

section ReadOnceSyntax

private theorem vars_X_subset_singleton {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    (MvPolynomial.X i : MvPolynomial α F).vars ⊆ {i} := by
  rcases subsingleton_or_nontrivial F with hsub | hnt
  · have h0 : (MvPolynomial.X i : MvPolynomial α F) = 0 := Subsingleton.elim _ _
    rw [h0]
    simp
  · rw [MvPolynomial.vars_X]

private theorem disjoint_image_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (hd : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  rcases Finset.mem_image.mp hys with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hyt with ⟨b, hb, hba⟩
  have hab : b = a := hf hba
  subst hab
  exact Finset.disjoint_left.mp hd ha hb

/-- Binary arithmetic expression tree with constant leaves, affine variable leaves `a * x_i + b`,
addition gates, and multiplication gates over a coefficient type `F` and variable type `α`. -/
inductive ROFExpr (F : Type*) (α : Type*) : Type _
  | const : F → ROFExpr F α
  | affine : F → α → F → ROFExpr F α
  | add : ROFExpr F α → ROFExpr F α → ROFExpr F α
  | mul : ROFExpr F α → ROFExpr F α → ROFExpr F α

/-- Syntactic set of variables appearing in an expression tree `ROFExpr F α`. -/
def ROFExpr.vars {F α : Type*} [DecidableEq α] : ROFExpr F α → Finset α
  | .const _ => ∅
  | .affine _ i _ => {i}
  | .add l r => l.vars ∪ r.vars
  | .mul l r => l.vars ∪ r.vars

/-- Number of nodes (gates and leaves) in an expression tree `ROFExpr F α`. -/
def ROFExpr.size {F α : Type*} : ROFExpr F α → Nat
  | .const _ => 1
  | .affine _ _ _ => 1
  | .add l r => 1 + l.size + r.size
  | .mul l r => 1 + l.size + r.size

/-- Read-once invariant: at every binary gate, the left and right subtrees have disjoint syntactic
variable sets and are recursively read-once. -/
def ROFExpr.IsReadOnce {F α : Type*} [DecidableEq α] : ROFExpr F α → Prop
  | .const _ => True
  | .affine _ _ _ => True
  | .add l r => Disjoint l.vars r.vars ∧ l.IsReadOnce ∧ r.IsReadOnce
  | .mul l r => Disjoint l.vars r.vars ∧ l.IsReadOnce ∧ r.IsReadOnce

/-- Bundled read-once arithmetic formula over coefficient type `F` and variable type `α`. -/
structure ROF (F : Type*) (α : Type*) [DecidableEq α] where
  -- Underlying binary expression tree.
  expr : ROFExpr F α
  -- Proof that every variable appears in at most one leaf.
  readOnce : expr.IsReadOnce

/-- Multivariate polynomial computed by an expression tree `ROFExpr F α`. -/
noncomputable def ROFExpr.toMvPoly {F α : Type*} [CommRing F] :
    ROFExpr F α → MvPolynomial α F
  | .const c => MvPolynomial.C c
  | .affine a i b => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b
  | .add l r => l.toMvPoly + r.toMvPoly
  | .mul l r => l.toMvPoly * r.toMvPoly

/-- Direct evaluation of an expression tree `ROFExpr F α` at an input point `x : α → F`. -/
def ROFExpr.eval {F α : Type*} [CommRing F] (x : α → F) : ROFExpr F α → F
  | .const c => c
  | .affine a i b => a * x i + b
  | .add l r => l.eval x + r.eval x
  | .mul l r => l.eval x * r.eval x

/-- `ROFExpr.eval` agrees identically with `MvPolynomial.eval` of `ROFExpr.toMvPoly`. -/
@[simp] theorem ROFExpr.eval_toMvPoly {F α : Type*} [CommRing F] (x : α → F) :
    ∀ e : ROFExpr F α, MvPolynomial.eval x e.toMvPoly = e.eval x
  | .const c => by simp [ROFExpr.toMvPoly, ROFExpr.eval]
  | .affine a i b => by simp [ROFExpr.toMvPoly, ROFExpr.eval]
  | .add l r => by
      simp [ROFExpr.toMvPoly, ROFExpr.eval, ROFExpr.eval_toMvPoly x l, ROFExpr.eval_toMvPoly x r]
  | .mul l r => by
      simp [ROFExpr.toMvPoly, ROFExpr.eval, ROFExpr.eval_toMvPoly x l, ROFExpr.eval_toMvPoly x r]

/-- Multivariate polynomial computed by a bundled read-once formula `Φ : ROF F α`. -/
noncomputable def ROF.toMvPoly {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) :
    MvPolynomial α F :=
  Φ.expr.toMvPoly

/-- Direct evaluation of a bundled read-once formula `Φ : ROF F α` at `x : α → F`. -/
def ROF.eval {F α : Type*} [CommRing F] [DecidableEq α] (x : α → F) (Φ : ROF F α) : F :=
  Φ.expr.eval x

/-- Syntactic variable set of a bundled read-once formula `Φ : ROF F α`. -/
def ROF.vars {F α : Type*} [DecidableEq α] (Φ : ROF F α) : Finset α :=
  Φ.expr.vars

/-- Node count of a bundled read-once formula `Φ : ROF F α`. -/
def ROF.size {F α : Type*} [DecidableEq α] (Φ : ROF F α) : Nat :=
  Φ.expr.size

/-- `ROF.eval` agrees identically with `MvPolynomial.eval` of `ROF.toMvPoly`. -/
@[simp] theorem ROF.eval_toMvPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (x : α → F) (Φ : ROF F α) :
    MvPolynomial.eval x Φ.toMvPoly = Φ.eval x :=
  ROFExpr.eval_toMvPoly x Φ.expr

/-- Constant read-once formula computing `C c`. -/
def ROF.const {F α : Type*} [DecidableEq α] (c : F) : ROF F α :=
  ⟨.const c, trivial⟩

/-- Single-variable read-once formula computing `X i`. -/
def ROF.var {F α : Type*} [CommRing F] [DecidableEq α] (i : α) : ROF F α :=
  ⟨.affine 1 i 0, trivial⟩

/-- Affine single-variable read-once formula computing `C a * X i + C b`. -/
def ROF.affine {F α : Type*} [DecidableEq α] (a : F) (i : α) (b : F) : ROF F α :=
  ⟨.affine a i b, trivial⟩

/-- Scalar multiple `c * Φ` of a read-once formula `Φ`. -/
def ROF.scale {F α : Type*} [DecidableEq α] (c : F) (Φ : ROF F α) : ROF F α :=
  ⟨.mul (.const c) Φ.expr, ⟨Finset.disjoint_empty_left _, trivial, Φ.readOnce⟩⟩

/-- Negation `-Φ` of a read-once formula `Φ`. -/
def ROF.neg {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) : ROF F α :=
  Φ.scale (-1)

/-- Constant shift `Φ + C c` of a read-once formula `Φ`. -/
def ROF.addConst {F α : Type*} [DecidableEq α] (c : F) (Φ : ROF F α) : ROF F α :=
  ⟨.add Φ.expr (.const c), ⟨Finset.disjoint_empty_right _, Φ.readOnce, trivial⟩⟩

/-- Sum of two variable-disjoint read-once formulas. -/
def ROF.add {F α : Type*} [DecidableEq α] (l r : ROF F α) (h : Disjoint l.vars r.vars) :
    ROF F α :=
  ⟨.add l.expr r.expr, ⟨h, l.readOnce, r.readOnce⟩⟩

/-- Product of two variable-disjoint read-once formulas. -/
def ROF.mul {F α : Type*} [DecidableEq α] (l r : ROF F α) (h : Disjoint l.vars r.vars) :
    ROF F α :=
  ⟨.mul l.expr r.expr, ⟨h, l.readOnce, r.readOnce⟩⟩

/-- Polynomial semantics of `ROF.const`. -/
@[simp] theorem ROF.toMvPoly_const {F α : Type*} [CommRing F] [DecidableEq α] (c : F) :
    (ROF.const c : ROF F α).toMvPoly = MvPolynomial.C c := rfl

/-- Polynomial semantics of `ROF.var`. -/
@[simp] theorem ROF.toMvPoly_var {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    (ROF.var i : ROF F α).toMvPoly = MvPolynomial.X i := by
  simp [ROF.var, ROF.toMvPoly, ROFExpr.toMvPoly]

/-- Polynomial semantics of `ROF.scale`. -/
@[simp] theorem ROF.toMvPoly_scale {F α : Type*} [CommRing F] [DecidableEq α]
    (c : F) (Φ : ROF F α) :
    (Φ.scale c).toMvPoly = MvPolynomial.C c * Φ.toMvPoly := rfl

/-- Polynomial semantics of `ROF.neg`. -/
@[simp] theorem ROF.toMvPoly_neg {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) :
    Φ.neg.toMvPoly = -Φ.toMvPoly := by
  simp [ROF.neg, ROF.scale, ROF.toMvPoly, ROFExpr.toMvPoly]

/-- Polynomial semantics of `ROF.addConst`. -/
@[simp] theorem ROF.toMvPoly_addConst {F α : Type*} [CommRing F] [DecidableEq α]
    (c : F) (Φ : ROF F α) :
    (Φ.addConst c).toMvPoly = Φ.toMvPoly + MvPolynomial.C c := rfl

/-- Partial substitution on an expression tree: replaces each leaf `i` where `σ i = some v` by
the constant `a * v + b`, keeping leaves with `σ i = none` symbolic. -/
def ROFExpr.subst {F α : Type*} [CommRing F] (σ : α → Option F) : ROFExpr F α → ROFExpr F α
  | .const c => .const c
  | .affine a i b =>
      match σ i with
      | some v => .const (a * v + b)
      | none => .affine a i b
  | .add l r => .add (l.subst σ) (r.subst σ)
  | .mul l r => .mul (l.subst σ) (r.subst σ)

/-- Syntactic variables of `e.subst σ` are a subset of `e.vars`. -/
theorem ROFExpr.vars_subst_subset {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) : ∀ e : ROFExpr F α, (e.subst σ).vars ⊆ e.vars
  | .const _ => Finset.Subset.refl _
  | .affine _ i _ => by
      cases h : σ i with
      | none => simp [ROFExpr.subst, h, ROFExpr.vars]
      | some _ => simp [ROFExpr.subst, h, ROFExpr.vars]
  | .add l r =>
      Finset.union_subset_union (ROFExpr.vars_subst_subset σ l) (ROFExpr.vars_subst_subset σ r)
  | .mul l r =>
      Finset.union_subset_union (ROFExpr.vars_subst_subset σ l) (ROFExpr.vars_subst_subset σ r)

/-- Exact variable set of `e.subst σ`: the variables of `e` left unassigned by `σ`. -/
theorem ROFExpr.mem_vars_subst {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) (j : α) :
    ∀ e : ROFExpr F α, j ∈ (e.subst σ).vars ↔ j ∈ e.vars ∧ σ j = none
  | .const _ => by simp [ROFExpr.subst, ROFExpr.vars]
  | .affine _ i _ => by
      cases h : σ i with
      | none =>
          simp only [ROFExpr.subst, h, ROFExpr.vars, Finset.mem_singleton]
          constructor
          · rintro rfl; exact ⟨rfl, h⟩
          · exact And.left
      | some v =>
          simp only [ROFExpr.subst, h, ROFExpr.vars, Finset.notMem_empty, Finset.mem_singleton,
            false_iff, not_and]
          rintro rfl hnone
          rw [h] at hnone
          cases hnone
  | .add l r => by
      simp only [ROFExpr.subst, ROFExpr.vars, Finset.mem_union,
        ROFExpr.mem_vars_subst σ j l, ROFExpr.mem_vars_subst σ j r]
      tauto
  | .mul l r => by
      simp only [ROFExpr.subst, ROFExpr.vars, Finset.mem_union,
        ROFExpr.mem_vars_subst σ j l, ROFExpr.mem_vars_subst σ j r]
      tauto

/-- Partial substitution preserves the read-once invariant. -/
theorem ROFExpr.isReadOnce_subst {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) : ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.subst σ).IsReadOnce
  | .const _, _ => trivial
  | .affine _ i _, _ => by cases h : σ i <;> simp [ROFExpr.subst, h, ROFExpr.IsReadOnce]
  | .add l r, ⟨hd, hl, hr⟩ =>
      ⟨hd.mono (ROFExpr.vars_subst_subset σ l) (ROFExpr.vars_subst_subset σ r),
        ROFExpr.isReadOnce_subst σ hl, ROFExpr.isReadOnce_subst σ hr⟩
  | .mul l r, ⟨hd, hl, hr⟩ =>
      ⟨hd.mono (ROFExpr.vars_subst_subset σ l) (ROFExpr.vars_subst_subset σ r),
        ROFExpr.isReadOnce_subst σ hl, ROFExpr.isReadOnce_subst σ hr⟩

/-- Polynomial ring homomorphism corresponding to a partial assignment `σ : α → Option F`. -/
noncomputable def partialSubstHom {F α : Type*} [CommRing F] (σ : α → Option F) :
    MvPolynomial α F →+* MvPolynomial α F :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    match σ i with
    | some v => MvPolynomial.C v
    | none => MvPolynomial.X i

/-- Syntactic partial substitution commutes with `toMvPoly` and `partialSubstHom`. -/
theorem ROFExpr.toMvPoly_subst {F α : Type*} [CommRing F] (σ : α → Option F) :
    ∀ e : ROFExpr F α, (e.subst σ).toMvPoly = partialSubstHom σ e.toMvPoly
  | .const c => by simp [ROFExpr.subst, ROFExpr.toMvPoly, partialSubstHom]
  | .affine a i b => by
      cases h : σ i with
      | none => simp [ROFExpr.subst, ROFExpr.toMvPoly, partialSubstHom, h]
      | some v => simp [ROFExpr.subst, ROFExpr.toMvPoly, partialSubstHom, h, map_mul, map_add]
  | .add l r => by
      simp [ROFExpr.subst, ROFExpr.toMvPoly, map_add,
        ROFExpr.toMvPoly_subst σ l, ROFExpr.toMvPoly_subst σ r]
  | .mul l r => by
      simp [ROFExpr.subst, ROFExpr.toMvPoly, map_mul,
        ROFExpr.toMvPoly_subst σ l, ROFExpr.toMvPoly_subst σ r]

/-- Partial substitution on bundled read-once formulas `ROF F α`. -/
def ROF.subst {F α : Type*} [CommRing F] [DecidableEq α] (σ : α → Option F) (Φ : ROF F α) :
    ROF F α :=
  ⟨Φ.expr.subst σ, ROFExpr.isReadOnce_subst σ Φ.readOnce⟩

/-- Polynomial semantics of `ROF.subst`. -/
theorem ROF.toMvPoly_subst {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) (Φ : ROF F α) :
    (Φ.subst σ).toMvPoly = partialSubstHom σ Φ.toMvPoly :=
  ROFExpr.toMvPoly_subst σ Φ.expr

/-- Restrict a polynomial by fixing every variable in `I : Finset α` to `a i`. -/
noncomputable def restrictPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (I : Finset α) (a : α → F) : MvPolynomial α F →+* MvPolynomial α F :=
  partialSubstHom (fun i => if i ∈ I then some (a i) else none)

/-- Restrict a polynomial by fixing every variable outside `S : Finset α` to `0`. -/
noncomputable def restrictZeroOutsidePoly {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) : MvPolynomial α F →+* MvPolynomial α F :=
  partialSubstHom (fun i => if i ∈ S then none else some 0)

/-- Restrict a single variable `i` to scalar `v` in a polynomial `P`. -/
noncomputable def restrictVarPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (i : α) (v : F) : MvPolynomial α F →+* MvPolynomial α F :=
  partialSubstHom (fun j => if j = i then some v else none)

/-- Evaluation of `partialSubstHom σ P` at `x` equals evaluation of `P` at the patched vector. -/
theorem eval_partialSubstHom {F α : Type*} [CommRing F]
    (σ : α → Option F) (x : α → F) (P : MvPolynomial α F) :
    MvPolynomial.eval x (partialSubstHom σ P) =
      MvPolynomial.eval (fun i => (σ i).getD (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [partialSubstHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih, map_mul]
      congr 1
      simp only [partialSubstHom, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      cases h : σ i <;> simp [h]

/-- Evaluation of `restrictPoly I a P` at `x` fixes coordinates in `I` to `a`. -/
theorem eval_restrictPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (I : Finset α) (a x : α → F) (P : MvPolynomial α F) :
    MvPolynomial.eval x (restrictPoly I a P) =
      MvPolynomial.eval (fun i => if i ∈ I then a i else x i) P := by
  rw [restrictPoly, eval_partialSubstHom]
  refine congrArg (fun f => MvPolynomial.eval f P) ?_
  funext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Evaluation of `restrictZeroOutsidePoly S P` at `x` zeros coordinates outside `S`. -/
theorem eval_restrictZeroOutsidePoly {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) (x : α → F) (P : MvPolynomial α F) :
    MvPolynomial.eval x (restrictZeroOutsidePoly S P) =
      MvPolynomial.eval (fun i => if i ∈ S then x i else 0) P := by
  rw [restrictZeroOutsidePoly, eval_partialSubstHom]
  refine congrArg (fun f => MvPolynomial.eval f P) ?_
  funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Evaluation of `restrictVarPoly i v P` at `x` updates coordinate `i` to `v`. -/
theorem eval_restrictVarPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (i : α) (v : F) (x : α → F) (P : MvPolynomial α F) :
    MvPolynomial.eval x (restrictVarPoly i v P) =
      MvPolynomial.eval (Function.update x i v) P := by
  rw [restrictVarPoly, eval_partialSubstHom]
  refine congrArg (fun f => MvPolynomial.eval f P) ?_
  funext j; by_cases hj : j = i <;> simp [hj, Function.update]

/-- Restrict a read-once formula by setting every variable in `I` to `a i`. -/
def ROF.restrictSet {F α : Type*} [CommRing F] [DecidableEq α]
    (I : Finset α) (a : α → F) (Φ : ROF F α) : ROF F α :=
  Φ.subst (fun i => if i ∈ I then some (a i) else none)

/-- Restrict a read-once formula by setting every variable outside `S` to `0`. -/
def ROF.restrictZeroOutside {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) (Φ : ROF F α) : ROF F α :=
  Φ.subst (fun i => if i ∈ S then none else some 0)

/-- Origin shift `e(x + a)` on an expression tree `ROFExpr F α`. -/
def ROFExpr.shift {F α : Type*} [CommRing F] (a : α → F) : ROFExpr F α → ROFExpr F α
  | .const c => .const c
  | .affine c i b => .affine c i (c * a i + b)
  | .add l r => .add (l.shift a) (r.shift a)
  | .mul l r => .mul (l.shift a) (r.shift a)

/-- `ROFExpr.shift` preserves syntactic variables identically. -/
@[simp] theorem ROFExpr.vars_shift {F α : Type*} [CommRing F] [DecidableEq α] (a : α → F) :
    ∀ e : ROFExpr F α, (e.shift a).vars = e.vars
  | .const _ => rfl
  | .affine _ _ _ => rfl
  | .add l r => by
      simp [ROFExpr.shift, ROFExpr.vars, ROFExpr.vars_shift a l, ROFExpr.vars_shift a r]
  | .mul l r => by
      simp [ROFExpr.shift, ROFExpr.vars, ROFExpr.vars_shift a l, ROFExpr.vars_shift a r]

/-- `ROFExpr.shift` preserves `IsReadOnce`. -/
theorem ROFExpr.isReadOnce_shift {F α : Type*} [CommRing F] [DecidableEq α] (a : α → F) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.shift a).IsReadOnce
  | .const _, _ => trivial
  | .affine _ _ _, _ => trivial
  | .add l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_shift a hl, ROFExpr.isReadOnce_shift a hr⟩
      simpa [ROFExpr.vars_shift] using hd
  | .mul l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_shift a hl, ROFExpr.isReadOnce_shift a hr⟩
      simpa [ROFExpr.vars_shift] using hd

/-- Polynomial shift ring homomorphism `X i ↦ X i + C (a i)`. -/
noncomputable def shiftPoly {F α : Type*} [CommRing F] (a : α → F) :
    MvPolynomial α F →+* MvPolynomial α F :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i + MvPolynomial.C (a i)

/-- `ROFExpr.shift` commutes with `toMvPoly` and `shiftPoly`. -/
theorem ROFExpr.toMvPoly_shift {F α : Type*} [CommRing F] (a : α → F) :
    ∀ e : ROFExpr F α, (e.shift a).toMvPoly = shiftPoly a e.toMvPoly
  | .const c => by simp [ROFExpr.shift, ROFExpr.toMvPoly, shiftPoly]
  | .affine c i b => by
      simp only [ROFExpr.shift, ROFExpr.toMvPoly, shiftPoly, map_add, map_mul,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      ring
  | .add l r => by
      simp [ROFExpr.shift, ROFExpr.toMvPoly, map_add,
        ROFExpr.toMvPoly_shift a l, ROFExpr.toMvPoly_shift a r]
  | .mul l r => by
      simp [ROFExpr.shift, ROFExpr.toMvPoly, map_mul,
        ROFExpr.toMvPoly_shift a l, ROFExpr.toMvPoly_shift a r]

/-- Evaluation of `shiftPoly a P` at `x` equals evaluation of `P` at `x + a`. -/
theorem eval_shiftPoly {F α : Type*} [CommRing F] (a x : α → F) (P : MvPolynomial α F) :
    MvPolynomial.eval x (shiftPoly a P) = MvPolynomial.eval (fun i => x i + a i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih, map_mul]
      simp [shiftPoly]

/-- `shiftPoly (-a)` is a two-sided inverse to `shiftPoly a`. -/
theorem shiftPoly_neg_comp {F α : Type*} [CommRing F] (a : α → F) (P : MvPolynomial α F) :
    shiftPoly (-a) (shiftPoly a P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      simp only [shiftPoly, MvPolynomial.eval₂Hom_X', map_add, MvPolynomial.eval₂Hom_C,
        Pi.neg_apply, map_neg, add_assoc, neg_add_cancel, add_zero]

/-- Partial differentiation commutes with `shiftPoly a`. -/
theorem pderiv_shiftPoly {F α : Type*} [CommRing F] [DecidableEq α]
    (a : α → F) (i : α) (P : MvPolynomial α F) :
    MvPolynomial.pderiv i (shiftPoly a P) = shiftPoly a (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPoly]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
      have hX : MvPolynomial.pderiv i (shiftPoly a (MvPolynomial.X j)) =
          shiftPoly a (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
        simp only [shiftPoly, MvPolynomial.eval₂Hom_X', map_add, MvPolynomial.pderiv_C, add_zero]
        by_cases hji : j = i
        · subst hji; simp
        · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero]
      rw [hX]

/-- Origin shift `Φ(x + a)` on a bundled read-once formula `ROF F α`. -/
def ROF.shift {F α : Type*} [CommRing F] [DecidableEq α] (a : α → F) (Φ : ROF F α) :
    ROF F α :=
  ⟨Φ.expr.shift a, ROFExpr.isReadOnce_shift a Φ.readOnce⟩

/-- Polynomial semantics of `ROF.shift`. -/
theorem ROF.toMvPoly_shift {F α : Type*} [CommRing F] [DecidableEq α]
    (a : α → F) (Φ : ROF F α) :
    (Φ.shift a).toMvPoly = shiftPoly a Φ.toMvPoly :=
  ROFExpr.toMvPoly_shift a Φ.expr

/-- Map coefficients of a `ROFExpr F α` along a ring homomorphism `φ : F →+* K`. -/
def ROFExpr.map {F K α : Type*} [CommRing F] [CommRing K] (φ : F →+* K) :
    ROFExpr F α → ROFExpr K α
  | .const c => .const (φ c)
  | .affine a i b => .affine (φ a) i (φ b)
  | .add l r => .add (l.map φ) (r.map φ)
  | .mul l r => .mul (l.map φ) (r.map φ)

/-- `ROFExpr.map` preserves syntactic variables identically. -/
@[simp] theorem ROFExpr.vars_map {F K α : Type*} [CommRing F] [CommRing K] [DecidableEq α]
    (φ : F →+* K) : ∀ e : ROFExpr F α, (e.map φ).vars = e.vars
  | .const _ => rfl
  | .affine _ _ _ => rfl
  | .add l r => by
      simp [ROFExpr.map, ROFExpr.vars, ROFExpr.vars_map φ l, ROFExpr.vars_map φ r]
  | .mul l r => by
      simp [ROFExpr.map, ROFExpr.vars, ROFExpr.vars_map φ l, ROFExpr.vars_map φ r]

/-- `ROFExpr.map` preserves `IsReadOnce`. -/
theorem ROFExpr.isReadOnce_map {F K α : Type*} [CommRing F] [CommRing K] [DecidableEq α]
    (φ : F →+* K) : ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.map φ).IsReadOnce
  | .const _, _ => trivial
  | .affine _ _ _, _ => trivial
  | .add l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_map φ hl, ROFExpr.isReadOnce_map φ hr⟩
      simpa [ROFExpr.vars_map] using hd
  | .mul l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_map φ hl, ROFExpr.isReadOnce_map φ hr⟩
      simpa [ROFExpr.vars_map] using hd

/-- `ROFExpr.map` commutes with evaluation at mapped coordinates. -/
theorem ROFExpr.eval_map {F K α : Type*} [CommRing F] [CommRing K]
    (φ : F →+* K) (x : α → F) :
    ∀ e : ROFExpr F α, (e.map φ).eval (fun i => φ (x i)) = φ (e.eval x)
  | .const c => rfl
  | .affine a i b => by simp [ROFExpr.map, ROFExpr.eval]
  | .add l r => by
      simp [ROFExpr.map, ROFExpr.eval, ROFExpr.eval_map φ x l, ROFExpr.eval_map φ x r]
  | .mul l r => by
      simp [ROFExpr.map, ROFExpr.eval, ROFExpr.eval_map φ x l, ROFExpr.eval_map φ x r]

/-- `ROFExpr.map` commutes with `toMvPoly` and `MvPolynomial.map`. -/
theorem ROFExpr.toMvPoly_map {F K α : Type*} [CommRing F] [CommRing K] (φ : F →+* K) :
    ∀ e : ROFExpr F α, (e.map φ).toMvPoly = MvPolynomial.map φ e.toMvPoly
  | .const c => by simp [ROFExpr.map, ROFExpr.toMvPoly]
  | .affine a i b => by simp [ROFExpr.map, ROFExpr.toMvPoly]
  | .add l r => by
      simp [ROFExpr.map, ROFExpr.toMvPoly, ROFExpr.toMvPoly_map φ l, ROFExpr.toMvPoly_map φ r]
  | .mul l r => by
      simp [ROFExpr.map, ROFExpr.toMvPoly, ROFExpr.toMvPoly_map φ l, ROFExpr.toMvPoly_map φ r]

/-- Map coefficients of a bundled read-once formula along `φ : F →+* K`. -/
def ROF.map {F K α : Type*} [CommRing F] [CommRing K] [DecidableEq α]
    (φ : F →+* K) (Φ : ROF F α) : ROF K α :=
  ⟨Φ.expr.map φ, ROFExpr.isReadOnce_map φ Φ.readOnce⟩

/-- Polynomial semantics of `ROF.map`. -/
theorem ROF.toMvPoly_map {F K α : Type*} [CommRing F] [CommRing K] [DecidableEq α]
    (φ : F →+* K) (Φ : ROF F α) :
    (Φ.map φ).toMvPoly = MvPolynomial.map φ Φ.toMvPoly :=
  ROFExpr.toMvPoly_map φ Φ.expr

/-- Reindex variables of a `ROFExpr F α` along a map `f : α → β`. -/
def ROFExpr.reindex {F α β : Type*} (f : α → β) : ROFExpr F α → ROFExpr F β
  | .const c => .const c
  | .affine a i b => .affine a (f i) b
  | .add l r => .add (l.reindex f) (r.reindex f)
  | .mul l r => .mul (l.reindex f) (r.reindex f)

/-- Syntactic variables of `e.reindex f` equal `e.vars.image f`. -/
@[simp] theorem ROFExpr.vars_reindex {F α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) : ∀ e : ROFExpr F α, (e.reindex f).vars = e.vars.image f
  | .const _ => by simp [ROFExpr.reindex, ROFExpr.vars]
  | .affine _ _ _ => by simp [ROFExpr.reindex, ROFExpr.vars]
  | .add l r => by
      simp [ROFExpr.reindex, ROFExpr.vars, Finset.image_union,
        ROFExpr.vars_reindex f l, ROFExpr.vars_reindex f r]
  | .mul l r => by
      simp [ROFExpr.reindex, ROFExpr.vars, Finset.image_union,
        ROFExpr.vars_reindex f l, ROFExpr.vars_reindex f r]

/-- Injective variable reindexing preserves `IsReadOnce`. -/
theorem ROFExpr.isReadOnce_reindex {F α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.reindex f).IsReadOnce
  | .const _, _ => trivial
  | .affine _ _ _, _ => trivial
  | .add l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_reindex hf hl, ROFExpr.isReadOnce_reindex hf hr⟩
      rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex]
      exact disjoint_image_of_inj hf hd
  | .mul l r, ⟨hd, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isReadOnce_reindex hf hl, ROFExpr.isReadOnce_reindex hf hr⟩
      rw [ROFExpr.vars_reindex, ROFExpr.vars_reindex]
      exact disjoint_image_of_inj hf hd

/-- `ROFExpr.reindex` commutes with direct evaluation. -/
theorem ROFExpr.eval_reindex {F α β : Type*} [CommRing F] (f : α → β) (x : β → F) :
    ∀ e : ROFExpr F α, (e.reindex f).eval x = e.eval (fun i => x (f i))
  | .const _ => rfl
  | .affine _ _ _ => rfl
  | .add l r => by
      simp [ROFExpr.reindex, ROFExpr.eval, ROFExpr.eval_reindex f x l, ROFExpr.eval_reindex f x r]
  | .mul l r => by
      simp [ROFExpr.reindex, ROFExpr.eval, ROFExpr.eval_reindex f x l, ROFExpr.eval_reindex f x r]

/-- `ROFExpr.reindex` commutes with `toMvPoly` and `MvPolynomial.rename`. -/
theorem ROFExpr.toMvPoly_reindex {F α β : Type*} [CommRing F] (f : α → β) :
    ∀ e : ROFExpr F α, (e.reindex f).toMvPoly = MvPolynomial.rename f e.toMvPoly
  | .const c => by simp [ROFExpr.reindex, ROFExpr.toMvPoly]
  | .affine a i b => by simp [ROFExpr.reindex, ROFExpr.toMvPoly]
  | .add l r => by
      simp [ROFExpr.reindex, ROFExpr.toMvPoly,
        ROFExpr.toMvPoly_reindex f l, ROFExpr.toMvPoly_reindex f r]
  | .mul l r => by
      simp [ROFExpr.reindex, ROFExpr.toMvPoly,
        ROFExpr.toMvPoly_reindex f l, ROFExpr.toMvPoly_reindex f r]

/-- Reindex a bundled read-once formula along an embedding `f : α ↪ β`. -/
def ROF.reindex {F α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (Φ : ROF F α) : ROF F β :=
  ⟨Φ.expr.reindex f, ROFExpr.isReadOnce_reindex f.injective Φ.readOnce⟩

/-- Polynomial semantics of `ROF.reindex`. -/
theorem ROF.toMvPoly_reindex {F α β : Type*} [CommRing F] [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (Φ : ROF F α) :
    (Φ.reindex f).toMvPoly = MvPolynomial.rename f Φ.toMvPoly :=
  ROFExpr.toMvPoly_reindex f Φ.expr

/-- Syntactic partial derivative `∂e / ∂x_i` of a read-once expression tree.
Because each variable appears in at most one branch of every gate, differentiating with respect
to `i` yields another read-once expression tree not containing `i`. -/
def ROFExpr.pderiv {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    ROFExpr F α → ROFExpr F α
  | .const _ => .const 0
  | .affine a j _ => if j = i then .const a else .const 0
  | .add l r =>
      if i ∈ l.vars then l.pderiv i
      else if i ∈ r.vars then r.pderiv i
      else .const 0
  | .mul l r =>
      if i ∈ l.vars then .mul (l.pderiv i) r
      else if i ∈ r.vars then .mul l (r.pderiv i)
      else .const 0

/-- Syntactic variables of `e.pderiv i` are contained in `e.vars.erase i`. -/
theorem ROFExpr.vars_pderiv_subset {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.pderiv i).vars ⊆ e.vars.erase i
  | .const _, _ => by simp [ROFExpr.pderiv, ROFExpr.vars]
  | .affine _ j _, _ => by
      by_cases h : j = i <;> simp [ROFExpr.pderiv, ROFExpr.vars, h]
  | .add l r, ⟨_, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs with h1 h2
      · exact (ROFExpr.vars_pderiv_subset i hl).trans
          (Finset.erase_subset_erase i Finset.subset_union_left)
      · exact (ROFExpr.vars_pderiv_subset i hr).trans
          (Finset.erase_subset_erase i Finset.subset_union_right)
      · simp [ROFExpr.vars]
  | .mul l r, ⟨hd, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs with h1 h2
      · intro v hv
        simp only [ROFExpr.vars, Finset.mem_union] at hv
        rcases hv with hvl | hvr
        · exact Finset.erase_subset_erase i Finset.subset_union_left
            (ROFExpr.vars_pderiv_subset i hl hvl)
        · have hne : v ≠ i := by
            rintro rfl
            exact Finset.disjoint_left.mp hd h1 hvr
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hvr⟩
      · intro v hv
        simp only [ROFExpr.vars, Finset.mem_union] at hv
        rcases hv with hvl | hvr
        · have hne : v ≠ i := by rintro rfl; exact h1 hvl
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hvl⟩
        · exact Finset.erase_subset_erase i Finset.subset_union_right
            (ROFExpr.vars_pderiv_subset i hr hvr)
      · simp [ROFExpr.vars]

/-- Syntactic partial differentiation preserves `IsReadOnce`. -/
theorem ROFExpr.isReadOnce_pderiv {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → (e.pderiv i).IsReadOnce
  | .const _, _ => trivial
  | .affine _ j _, _ => by by_cases h : j = i <;> simp [ROFExpr.pderiv, h, ROFExpr.IsReadOnce]
  | .add l r, ⟨_, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs
      · exact ROFExpr.isReadOnce_pderiv i hl
      · exact ROFExpr.isReadOnce_pderiv i hr
      · trivial
  | .mul l r, ⟨hd, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs
      · refine ⟨hd.mono ((ROFExpr.vars_pderiv_subset i hl).trans (Finset.erase_subset _ _))
            (Finset.Subset.refl _), ROFExpr.isReadOnce_pderiv i hl, hr⟩
      · refine ⟨hd.mono (Finset.Subset.refl _)
            ((ROFExpr.vars_pderiv_subset i hr).trans (Finset.erase_subset _ _)),
            hl, ROFExpr.isReadOnce_pderiv i hr⟩
      · trivial

/-- Every polynomial variable of `e.toMvPoly` belongs to the syntactic variable set `e.vars`. -/
theorem ROFExpr.vars_toMvPoly_subset {F α : Type*} [CommRing F] [DecidableEq α] :
    ∀ e : ROFExpr F α, e.toMvPoly.vars ⊆ e.vars
  | .const c => by simp [ROFExpr.toMvPoly, ROFExpr.vars]
  | .affine a i b => by
      intro v hv
      simp only [ROFExpr.toMvPoly] at hv
      have h1 := MvPolynomial.vars_add_subset (MvPolynomial.C a * MvPolynomial.X i)
        (MvPolynomial.C b) hv
      simp only [MvPolynomial.vars_C, Finset.union_empty] at h1
      have h2 := MvPolynomial.vars_mul (MvPolynomial.C a) (MvPolynomial.X i) h1
      simp only [MvPolynomial.vars_C, Finset.empty_union] at h2
      simpa [ROFExpr.vars] using vars_X_subset_singleton i h2
  | .add l r =>
      (MvPolynomial.vars_add_subset l.toMvPoly r.toMvPoly).trans
        (Finset.union_subset_union (ROFExpr.vars_toMvPoly_subset l)
          (ROFExpr.vars_toMvPoly_subset r))
  | .mul l r =>
      (MvPolynomial.vars_mul l.toMvPoly r.toMvPoly).trans
        (Finset.union_subset_union (ROFExpr.vars_toMvPoly_subset l)
          (ROFExpr.vars_toMvPoly_subset r))

/-- If `i ∉ P.vars`, then `MvPolynomial.pderiv i P = 0`. -/
theorem pderiv_eq_zero_of_notMem_vars {F α : Type*} [CommRing F] [DecidableEq α]
    {i : α} {P : MvPolynomial α F} (hi : i ∉ P.vars) :
    MvPolynomial.pderiv i P = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv]
  have h0 : P.coeff (m + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hmem : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    apply hi
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨m + Finsupp.single i 1, hmem, Finsupp.mem_support_iff.mpr (by simp)⟩
  simp [h0]

/-- If `i ∉ e.vars`, then `MvPolynomial.pderiv i e.toMvPoly = 0`. -/
theorem ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem {F α : Type*} [CommRing F] [DecidableEq α]
    {i : α} {e : ROFExpr F α} (hi : i ∉ e.vars) :
    MvPolynomial.pderiv i e.toMvPoly = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hv => hi (ROFExpr.vars_toMvPoly_subset e hv)

/-- Syntactic partial derivative `e.pderiv i` computes the algebraic partial derivative
`MvPolynomial.pderiv i e.toMvPoly` for every read-once expression `e`. -/
theorem ROFExpr.toMvPoly_pderiv {F α : Type*} [CommRing F] [DecidableEq α] (i : α) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce →
      (e.pderiv i).toMvPoly = MvPolynomial.pderiv i e.toMvPoly
  | .const c, _ => by simp [ROFExpr.pderiv, ROFExpr.toMvPoly]
  | .affine a j b, _ => by
      by_cases h : j = i
      · subst h; simp [ROFExpr.pderiv, ROFExpr.toMvPoly]
      · simp [ROFExpr.pderiv, ROFExpr.toMvPoly, h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  | .add l r, ⟨hd, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      rw [ROFExpr.toMvPoly, map_add]
      split_ifs with h1 h2
      · have hnr : i ∉ r.vars := Finset.disjoint_left.mp hd h1
        rw [ROFExpr.toMvPoly_pderiv i hl, ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hnr, add_zero]
      · rw [ROFExpr.toMvPoly_pderiv i hr, ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h1, zero_add]
      · rw [ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h1,
            ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h2, add_zero]
        simp [ROFExpr.toMvPoly]
  | .mul l r, ⟨hd, hl, hr⟩ => by
      dsimp only [ROFExpr.pderiv]
      rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul]
      split_ifs with h1 h2
      · have hnr : i ∉ r.vars := Finset.disjoint_left.mp hd h1
        simp [ROFExpr.toMvPoly, ROFExpr.toMvPoly_pderiv i hl,
          ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hnr, mul_comm]
      · simp [ROFExpr.toMvPoly, ROFExpr.toMvPoly_pderiv i hr,
          ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h1]
      · simp [ROFExpr.toMvPoly, ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h1,
          ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem h2]

/-- Bundled partial derivative of a read-once formula `Φ : ROF F α`. -/
def ROF.pderiv {F α : Type*} [CommRing F] [DecidableEq α] (i : α) (Φ : ROF F α) : ROF F α :=
  ⟨Φ.expr.pderiv i, ROFExpr.isReadOnce_pderiv i Φ.readOnce⟩

/-- Polynomial semantics of `ROF.pderiv`. -/
@[simp] theorem ROF.toMvPoly_pderiv {F α : Type*} [CommRing F] [DecidableEq α]
    (i : α) (Φ : ROF F α) :
    (Φ.pderiv i).toMvPoly = MvPolynomial.pderiv i Φ.toMvPoly :=
  ROFExpr.toMvPoly_pderiv i Φ.readOnce

end ReadOnceSyntax

/-! ## Section 2: Multilinearity and Characteristic-Free Partial-Derivative Calculus -/

section Multilinearity

/-- A multivariate polynomial is multilinear iff every variable has exponent at most `1` in every
monomial of its support. -/
def IsMultilinear {F α : Type*} [CommRing F] (P : MvPolynomial α F) : Prop :=
  ∀ m ∈ P.support, ∀ i : α, m i ≤ 1

/-- Constant polynomials are multilinear. -/
theorem isMultilinear_C {F α : Type*} [CommRing F] (c : F) :
    IsMultilinear (MvPolynomial.C c : MvPolynomial α F) := by
  classical
  intro m hm i
  have hm0 : m = 0 := by
    by_contra hne
    have hcoeff : (MvPolynomial.C c : MvPolynomial α F).coeff m = 0 := by
      simp [MvPolynomial.coeff_C, Ne.symm hne]
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
  subst hm0; simp

/-- Single variables `X j` are multilinear. -/
theorem isMultilinear_X {F α : Type*} [CommRing F] [DecidableEq α] (j : α) :
    IsMultilinear (MvPolynomial.X j : MvPolynomial α F) := by
  intro m hm i
  have hmj : m = Finsupp.single j 1 := by
    by_contra hne
    have hcoeff : (MvPolynomial.X j : MvPolynomial α F).coeff m = 0 := by
      simp [MvPolynomial.coeff_X, Ne.symm hne]
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
  subst hmj
  by_cases h : j = i
  · subst h; simp
  · have h0 : (Finsupp.single j 1) i = 0 := Finsupp.single_eq_of_ne (Ne.symm h)
    omega

/-- Sum of two multilinear polynomials is multilinear. -/
theorem isMultilinear_add {F α : Type*} [CommRing F] {P Q : MvPolynomial α F}
    (hP : IsMultilinear P) (hQ : IsMultilinear Q) :
    IsMultilinear (P + Q) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h i
  · exact hQ m h i

/-- Negation preserves multilinearity. -/
theorem isMultilinear_neg {F α : Type*} [CommRing F] {P : MvPolynomial α F}
    (hP : IsMultilinear P) : IsMultilinear (-P) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hm
  exact hP m (MvPolynomial.mem_support_iff.mpr hm) i

/-- Difference of two multilinear polynomials is multilinear. -/
theorem isMultilinear_sub {F α : Type*} [CommRing F] {P Q : MvPolynomial α F}
    (hP : IsMultilinear P) (hQ : IsMultilinear Q) : IsMultilinear (P - Q) := by
  rw [sub_eq_add_neg]; exact isMultilinear_add hP (isMultilinear_neg hQ)

/-- Finite sum of multilinear polynomials is multilinear. -/
theorem isMultilinear_sum {F α ι : Type*} [CommRing F] (s : Finset ι)
    (f : ι → MvPolynomial α F) (hf : ∀ j ∈ s, IsMultilinear (f j)) :
    IsMultilinear (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      intro m hm; simp at hm
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isMultilinear_add (hf a (Finset.mem_insert_self a s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Product of two variable-disjoint multilinear polynomials is multilinear. -/
theorem isMultilinear_mul_disjoint {F α : Type*} [CommRing F] [DecidableEq α]
    {P Q : MvPolynomial α F} (hP : IsMultilinear P) (hQ : IsMultilinear Q)
    (hd : Disjoint P.vars Q.vars) :
    IsMultilinear (P * Q) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  have ha : a ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
  have hb : b ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
  rw [← hab, Finsupp.add_apply]
  by_cases hai : a i = 0
  · rw [hai, zero_add]; exact hQ b hb i
  · have hiP : i ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hai⟩
    have hiQ : i ∉ Q.vars := Finset.disjoint_left.mp hd hiP
    have hbi : b i = 0 := by
      by_contra hbi
      exact hiQ ((MvPolynomial.mem_vars_iff_mem_support i).mpr
        ⟨b, hb, Finsupp.mem_support_iff.mpr hbi⟩)
    rw [hbi, add_zero]; exact hP a ha i

/-- Every read-once expression tree computes a multilinear polynomial. -/
theorem ROFExpr.isMultilinear_toMvPoly {F α : Type*} [CommRing F] [DecidableEq α] :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → IsMultilinear e.toMvPoly
  | .const c, _ => isMultilinear_C c
  | .affine a i b, _ => by
      refine isMultilinear_add ?_ (isMultilinear_C b)
      exact isMultilinear_mul_disjoint (isMultilinear_C a) (isMultilinear_X i) (by simp)
  | .add l r, ⟨_, hl, hr⟩ =>
      isMultilinear_add (ROFExpr.isMultilinear_toMvPoly hl) (ROFExpr.isMultilinear_toMvPoly hr)
  | .mul l r, ⟨hd, hl, hr⟩ =>
      isMultilinear_mul_disjoint (ROFExpr.isMultilinear_toMvPoly hl)
        (ROFExpr.isMultilinear_toMvPoly hr)
        (hd.mono (ROFExpr.vars_toMvPoly_subset l) (ROFExpr.vars_toMvPoly_subset r))

/-- Every read-once formula `Φ : ROF F α` computes a multilinear polynomial. -/
theorem isMultilinear_evalROF {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) :
    IsMultilinear Φ.toMvPoly :=
  ROFExpr.isMultilinear_toMvPoly Φ.readOnce

/-- Total degree of any multilinear polynomial is at most `|P.vars|`. -/
theorem totalDegree_le_card_vars_of_isMultilinear {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) :
    P.totalDegree ≤ P.vars.card := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  calc m.sum (fun _ e => e)
      = ∑ i ∈ m.support, m i := rfl
    _ ≤ ∑ _i ∈ m.support, 1 := Finset.sum_le_sum fun i _ => hP m hm i
    _ = m.support.card := by simp
    _ ≤ P.vars.card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [MvPolynomial.mem_vars_iff_mem_support]
        exact ⟨m, hm, hi⟩

/-- Total degree of any ROF is bounded by both `|Φ.toMvPoly.vars|` and `|Φ.vars|`. -/
theorem ROF.totalDegree_toMvPoly_le {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) :
    Φ.toMvPoly.totalDegree ≤ Φ.vars.card :=
  (totalDegree_le_card_vars_of_isMultilinear (isMultilinear_evalROF Φ)).trans
    (Finset.card_le_card (ROFExpr.vars_toMvPoly_subset Φ.expr))

/-- Partial differentiation preserves multilinearity. -/
theorem isMultilinear_pderiv {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    IsMultilinear (MvPolynomial.pderiv i P) := by
  intro m hm j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := hP (m + Finsupp.single i 1) hmem j
  rw [Finsupp.add_apply] at hle
  omega

/-- Partial differentiation of a multilinear polynomial with respect to `i` eliminates `i` from
`vars` (holds in every characteristic, including characteristic `2`). -/
theorem notMem_vars_pderiv_of_isMultilinear {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    i ∉ (MvPolynomial.pderiv i P).vars := by
  intro hi
  rw [MvPolynomial.mem_vars_iff_mem_support] at hi
  rcases hi with ⟨m, hm, hmi⟩
  have hmi_nz : m i ≠ 0 := Finsupp.mem_support_iff.mp hmi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hle := hP (m + Finsupp.single i 1) hmem i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

/-- **Characteristic-Free Essential Variable Equivalence (`mem_vars_iff_pderiv_ne_zero`):**
For any multilinear polynomial `P` over any commutative ring `F`, `i ∈ P.vars` if and only if
`MvPolynomial.pderiv i P ≠ 0`. -/
theorem mem_vars_iff_pderiv_ne_zero {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    i ∈ P.vars ↔ MvPolynomial.pderiv i P ≠ 0 := by
  constructor
  · intro hi hzero
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    rcases hi with ⟨m, hm, hmi⟩
    have hmi_nz : m i ≠ 0 := Finsupp.mem_support_iff.mp hmi
    have hmi1 : m i = 1 := Nat.le_antisymm (hP m hm i) (Nat.pos_of_ne_zero hmi_nz)
    let m' : α →₀ Nat := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases h : j = i
      · subst h; simp [hmi1]
      · rw [Finsupp.single_eq_of_ne h]; simp
    have hm'i : m' i = 0 := by
      simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hmi1, Nat.sub_self]
    have hcoeff : (MvPolynomial.pderiv i P).coeff m' = P.coeff m := by
      rw [MvPolynomial.coeff_pderiv, hadd, hm'i]
      simp
    have h0 : (MvPolynomial.pderiv i P).coeff m' = 0 := by
      rw [hzero]; simp
    rw [h0] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
  · intro hne
    by_contra hi
    exact hne (pderiv_eq_zero_of_notMem_vars hi)

/-- Coefficient formula for `restrictVarPoly i 0 P`: sets coefficients with `m i ≠ 0` to `0` and
preserves coefficients with `m i = 0`. -/
theorem coeff_restrictVarPoly_zero {F α : Type*} [CommRing F] [DecidableEq α]
    (i : α) (P : MvPolynomial α F) (m : α →₀ Nat) :
    (restrictVarPoly i 0 P).coeff m = if m i = 0 then P.coeff m else 0 := by
  induction P using MvPolynomial.induction_on generalizing m with
  | C c =>
      simp only [restrictVarPoly, partialSubstHom, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_C]
      by_cases hm : 0 = m
      · subst hm; simp
      · simp [hm]
  | add p q ihp ihq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ihp, ihq]
      split_ifs <;> simp
  | mul_X p j ih =>
      by_cases hji : j = i
      · subst hji
        simp only [restrictVarPoly, partialSubstHom, map_mul, MvPolynomial.eval₂Hom_X',
          ↓reduceIte, MvPolynomial.C_0, mul_zero]
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_mul_X']
        by_cases hmi : m j = 0 <;> simp [hmi]
      · simp only [restrictVarPoly, partialSubstHom, map_mul, MvPolynomial.eval₂Hom_X',
          hji, ↓reduceIte]
        rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
        by_cases hmj : j ∈ m.support
        · simp only [hmj, ↓reduceIte]
          have hsub : (m - Finsupp.single j 1 : α →₀ Nat) i = m i := by
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hji), Nat.sub_zero]
          change (restrictVarPoly i 0 p).coeff (m - Finsupp.single j 1) = _
          rw [ih (m - Finsupp.single j 1), hsub]
        · simp [hmj]

/-- **Multilinear Single-Variable Decomposition (`multilinear_decomp_var`):**
Every multilinear polynomial decomposes canonically along `x_i` as
`P = X i * pderiv i P + restrictVarPoly i 0 P`. -/
theorem multilinear_decomp_var {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    P = MvPolynomial.X i * MvPolynomial.pderiv i P + restrictVarPoly i 0 P := by
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_restrictVarPoly_zero, mul_comm,
    MvPolynomial.coeff_mul_X']
  by_cases hmi : m i = 0
  · simp [hmi]
  · have hmemi : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
    simp only [hmi, hmemi, ite_false, ite_true, add_zero, MvPolynomial.coeff_pderiv]
    have hle : Finsupp.single i 1 ≤ m := by
      intro j
      by_cases hji : j = i
      · subst hji; simp; omega
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
    have hadd : (m - Finsupp.single i 1) + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    rw [hadd]
    by_cases hm : m ∈ P.support
    · have hmi1 : m i = 1 := Nat.le_antisymm (hP m hm i) (Nat.pos_of_ne_zero hmi)
      have hsub0 : (m - Finsupp.single i 1 : α →₀ Nat) i = 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hmi1, Nat.sub_self]
      rw [hsub0]
      simp
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      simp

/-- If a partial assignment `σ` leaves every variable in `P.vars` unassigned, then
`partialSubstHom σ P = P`. -/
theorem partialSubstHom_eq_self_of_vars {F α : Type*} [CommRing F] [DecidableEq α]
    {σ : α → Option F} {P : MvPolynomial α F} (hσ : ∀ j ∈ P.vars, σ j = none) :
    partialSubstHom σ P = P := by
  classical
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  conv_lhs => rw [hPeq]
  conv_rhs => rw [hPeq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq, map_mul, partialSubstHom, MvPolynomial.eval₂Hom_C,
    Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjv : j ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩
  have hnone : σ j = none := hσ j hjv
  rw [map_pow, MvPolynomial.eval₂Hom_X', hnone]

/-- Restricting a variable `i ∉ Q.vars` leaves `Q` unchanged. -/
theorem restrictVarPoly_eq_self_of_notMem_vars {F α : Type*} [CommRing F] [DecidableEq α]
    {i : α} (v : F) {Q : MvPolynomial α F} (hQ : i ∉ Q.vars) :
    restrictVarPoly i v Q = Q := by
  refine partialSubstHom_eq_self_of_vars fun j hj => ?_
  have hji : j ≠ i := fun h => hQ (h ▸ hj)
  simp [hji]

/-- Restricting a multilinear polynomial along `x_i := v` equals
`C v * pderiv i P + restrictVarPoly i 0 P`. -/
theorem restrictVarPoly_eq_of_isMultilinear {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) (v : F) :
    restrictVarPoly i v P = MvPolynomial.C v * MvPolynomial.pderiv i P + restrictVarPoly i 0 P := by
  have h1 : restrictVarPoly i v (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i P :=
    restrictVarPoly_eq_self_of_notMem_vars v (notMem_vars_pderiv_of_isMultilinear hP i)
  have hnot0 : i ∉ (restrictVarPoly i 0 P).vars := by
    intro hi
    rw [MvPolynomial.mem_vars_iff_mem_support] at hi
    rcases hi with ⟨m, hm, hmi⟩
    have hmi_nz : m i ≠ 0 := Finsupp.mem_support_iff.mp hmi
    rw [MvPolynomial.mem_support_iff, coeff_restrictVarPoly_zero] at hm
    simp [hmi_nz] at hm
  have h2 : restrictVarPoly i v (restrictVarPoly i 0 P) = restrictVarPoly i 0 P :=
    restrictVarPoly_eq_self_of_notMem_vars v hnot0
  conv_lhs => rw [multilinear_decomp_var hP i]
  rw [map_add, map_mul, h1, h2]
  simp [restrictVarPoly, partialSubstHom]

/-- Finite-difference identity for multilinear polynomials in every characteristic:
`pderiv i P = restrictVarPoly i 1 P - restrictVarPoly i 0 P`. -/
theorem pderiv_eq_restrictVar_one_sub_zero {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (i : α) :
    MvPolynomial.pderiv i P = restrictVarPoly i 1 P - restrictVarPoly i 0 P := by
  rw [restrictVarPoly_eq_of_isMultilinear hP i 1]
  simp

/-- Pointwise linear variation of a multilinear polynomial along coordinate `i`. -/
theorem eval_update_of_isMultilinear {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) (x : α → F) (i : α) (v : F) :
    MvPolynomial.eval (Function.update x i v) P =
      MvPolynomial.eval x P + (v - x i) * MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  have hv := congrArg (MvPolynomial.eval x) (restrictVarPoly_eq_of_isMultilinear hP i v)
  have hx := congrArg (MvPolynomial.eval x) (restrictVarPoly_eq_of_isMultilinear hP i (x i))
  rw [eval_restrictVarPoly, map_add, map_mul, MvPolynomial.eval_C] at hv hx
  have hup : Function.update x i (x i) = x := Function.update_eq_self i x
  rw [hup] at hx
  rw [hv, hx]
  ring

/-- `partialSubstHom σ` preserves multilinearity. -/
theorem isMultilinear_partialSubstHom {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) {P : MvPolynomial α F} (hP : IsMultilinear P) :
    IsMultilinear (partialSubstHom σ P) := by
  classical
  have hterm : ∀ d ∈ P.support,
      IsMultilinear (partialSubstHom σ (MvPolynomial.monomial d (P.coeff d))) := by
    intro d hd
    rw [MvPolynomial.monomial_eq, map_mul, partialSubstHom, MvPolynomial.eval₂Hom_C,
      Finsupp.prod, map_prod]
    have hprod : IsMultilinear (∏ i ∈ d.support,
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
          match σ k with | some v => MvPolynomial.C v | none => MvPolynomial.X k))
          (MvPolynomial.X i ^ d i)) := by
      have hsub : ∀ s : Finset α, s ⊆ d.support →
          IsMultilinear (∏ i ∈ s,
            (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
              match σ k with | some v => MvPolynomial.C v | none => MvPolynomial.X k))
              (MvPolynomial.X i ^ d i)) ∧
          (∏ i ∈ s,
            (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
              match σ k with | some v => MvPolynomial.C v | none => MvPolynomial.X k))
              (MvPolynomial.X i ^ d i)).vars ⊆ s := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
            refine ⟨by simpa using (isMultilinear_C (1 : F)), by simp⟩
        | @insert a s ha ih =>
            have has : a ∈ d.support := hs (Finset.mem_insert_self a s)
            have hss : s ⊆ d.support := fun x hx => hs (Finset.mem_insert_of_mem hx)
            obtain ⟨ihm, ihv⟩ := ih hss
            have hda : d a = 1 := Nat.le_antisymm (hP d hd a)
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp has))
            rw [Finset.prod_insert ha, hda, pow_one, MvPolynomial.eval₂Hom_X']
            have hfactor :
                IsMultilinear (match σ a with | some v => MvPolynomial.C v | none => MvPolynomial.X a) ∧
                (match σ a with | some v => MvPolynomial.C v | none => MvPolynomial.X a).vars ⊆ {a} := by
              cases σ a with
              | some v => exact ⟨isMultilinear_C v, by simp⟩
              | none => exact ⟨isMultilinear_X a, vars_X_subset_singleton a⟩
            refine ⟨isMultilinear_mul_disjoint hfactor.1 ihm ?_, ?_⟩
            · exact (Finset.disjoint_singleton_left.mpr ha).mono hfactor.2 ihv
            · exact (MvPolynomial.vars_mul _ _).trans
                ((Finset.union_subset_union hfactor.2 ihv).trans (by simp))
      exact (hsub d.support (Finset.Subset.refl _)).1
    exact isMultilinear_mul_disjoint (isMultilinear_C (P.coeff d)) hprod (by simp)
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  rw [hPeq, map_sum]
  exact isMultilinear_sum P.support _ hterm

/-- Partial substitution commutes with `pderiv i` whenever `σ i = none`. -/
theorem pderiv_partialSubstHom_of_none {F α : Type*} [CommRing F] [DecidableEq α]
    {σ : α → Option F} {i : α} (hσ : σ i = none) (P : MvPolynomial α F) :
    MvPolynomial.pderiv i (partialSubstHom σ P) = partialSubstHom σ (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [partialSubstHom]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
      by_cases hji : j = i
      · subst hji
        simp [partialSubstHom, hσ]
      · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero, mul_zero, add_zero]
        have hzero : MvPolynomial.pderiv i (partialSubstHom σ (MvPolynomial.X j)) = 0 := by
          simp only [partialSubstHom, MvPolynomial.eval₂Hom_X']
          cases σ j with
          | some v => simp
          | none => exact MvPolynomial.pderiv_X_of_ne hji
        rw [hzero, mul_zero, add_zero]

/-- Variables of `partialSubstHom σ P` are contained in `{i ∈ P.vars | σ i = none}`. -/
theorem vars_partialSubstHom_subset {F α : Type*} [CommRing F] [DecidableEq α]
    (σ : α → Option F) (P : MvPolynomial α F) :
    (partialSubstHom σ P).vars ⊆ P.vars.filter (fun i => σ i = none) := by
  classical
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  intro j hj
  rw [hPeq, map_sum] at hj
  have hsub := MvPolynomial.vars_sum_subset P.support
    (fun d => partialSubstHom σ (MvPolynomial.monomial d (P.coeff d))) hj
  rw [Finset.mem_biUnion] at hsub
  rcases hsub with ⟨d, hd, hjd⟩
  rw [MvPolynomial.monomial_eq, map_mul, partialSubstHom, MvPolynomial.eval₂Hom_C,
    Finsupp.prod, map_prod] at hjd
  have hmul := MvPolynomial.vars_mul _ _ hjd
  simp only [MvPolynomial.vars_C, Finset.empty_union] at hmul
  have hprod := MvPolynomial.vars_prod (s := d.support)
    (fun i => (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
      match σ k with | some v => MvPolynomial.C v | none => MvPolynomial.X k))
      (MvPolynomial.X i ^ d i)) hmul
  rw [Finset.mem_biUnion] at hprod
  rcases hprod with ⟨i, hi, hji⟩
  rw [map_pow, MvPolynomial.eval₂Hom_X'] at hji
  have hpow := MvPolynomial.vars_pow _ _ hji
  cases hσi : σ i with
  | some v => simp [hσi] at hpow
  | none =>
      rw [hσi] at hpow
      have hjeq : j = i := Finset.mem_singleton.mp (vars_X_subset_singleton i hpow)
      subst hjeq
      exact Finset.mem_filter.mpr
        ⟨(MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hi⟩, hσi⟩

/-- If `P.vars = ∅`, then `P` is a constant polynomial equal to `C (eval a P)` for any `a`. -/
theorem eq_C_eval_of_vars_empty {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : P.vars = ∅) (a : α → F) :
    P = MvPolynomial.C (MvPolynomial.eval a P) := by
  have h0 : ∀ m ∈ P.support, m = 0 := by
    intro m hm
    ext i
    by_contra hmi
    have hi : i ∈ P.vars :=
      (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
    rw [hP] at hi
    exact Finset.notMem_empty i hi
  have hP0 : P = MvPolynomial.C (P.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]
      by_contra hne
      exact hm (h0 m (MvPolynomial.mem_support_iff.mpr hne))
  conv_rhs => rw [hP0, MvPolynomial.eval_C]
  exact hP0

/-- Exact coefficient formula for `restrictZeroOutsidePoly S P`: keeps monomials supported inside
`S` and zeroes all monomials containing any variable outside `S`. -/
theorem coeff_restrictZeroOutsidePoly {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) (P : MvPolynomial α F) (m : α →₀ Nat) :
    (restrictZeroOutsidePoly S P).coeff m = if m.support ⊆ S then P.coeff m else 0 := by
  classical
  have hPeq : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := MvPolynomial.as_sum P
  have hterm : ∀ d : α →₀ Nat,
      restrictZeroOutsidePoly S (MvPolynomial.monomial d (P.coeff d)) =
        if d.support ⊆ S then MvPolynomial.monomial d (P.coeff d) else 0 := by
    intro d
    rw [MvPolynomial.monomial_eq, map_mul, restrictZeroOutsidePoly, partialSubstHom,
      MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
    by_cases hd : d.support ⊆ S
    · simp only [hd, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiS : i ∈ S := hd hi
      simp [map_pow, hiS]
    · simp only [hd, ↓reduceIte]
      obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp hd
      have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hfactor0 :
          (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
            match if k ∈ S then none else some (0 : F) with
            | some v => MvPolynomial.C v | none => MvPolynomial.X k))
            (MvPolynomial.X i ^ d i) = 0 := by
        simp [map_pow, hiS, zero_pow hdi]
      have hprod0 := Finset.prod_eq_zero
        (f := fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (fun k =>
          match if k ∈ S then none else some (0 : F) with
          | some v => MvPolynomial.C v | none => MvPolynomial.X k)) (MvPolynomial.X x ^ d x))
        hi hfactor0
      rw [hprod0, mul_zero]
  conv_lhs => rw [hPeq, map_sum, MvPolynomial.coeff_sum]
  have hsum : (∑ d ∈ P.support,
      (restrictZeroOutsidePoly S (MvPolynomial.monomial d (P.coeff d))).coeff m) =
      ∑ d ∈ P.support,
        if d.support ⊆ S then (MvPolynomial.monomial d (P.coeff d)).coeff m else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hterm d]
    split_ifs <;> simp
  rw [hsum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro d _ hdm
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hdm]
      · rfl
    · intro hnot; exact absurd hm hnot
  · have hPm : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [Finset.sum_eq_zero]
    · simp [hPm]
    · intro d hd
      have hdm : d ≠ m := fun h => hm (h ▸ hd)
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hdm]
      · rfl

/-- Variables of `restrictZeroOutsidePoly S P` are contained in `P.vars ∩ S`. -/
theorem vars_restrictZeroOutsidePoly_subset {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) (P : MvPolynomial α F) :
    (restrictZeroOutsidePoly S P).vars ⊆ P.vars ∩ S := by
  intro i hi
  have h := vars_partialSubstHom_subset (fun j => if j ∈ S then none else some 0) P hi
  rw [Finset.mem_filter] at h
  refine Finset.mem_inter.mpr ⟨h.1, ?_⟩
  by_contra hiS
  simp [hiS] at h

/-- If `P.vars ⊆ S`, then `restrictZeroOutsidePoly S P = P`. -/
theorem restrictZeroOutsidePoly_eq_self_of_vars_subset {F α : Type*} [CommRing F] [DecidableEq α]
    {S : Finset α} {P : MvPolynomial α F} (hS : P.vars ⊆ S) :
    restrictZeroOutsidePoly S P = P := by
  ext m
  rw [coeff_restrictZeroOutsidePoly]
  by_cases hm : m.support ⊆ S
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    by_contra hne
    have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
    apply hm
    intro i hi
    exact hS ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hmem, hi⟩)

/-- `restrictZeroOutsidePoly S` commutes with `pderiv i` whenever `i ∈ S`. -/
theorem pderiv_restrictZeroOutsidePoly_of_mem {F α : Type*} [CommRing F] [DecidableEq α]
    {S : Finset α} {i : α} (hi : i ∈ S) (P : MvPolynomial α F) :
    MvPolynomial.pderiv i (restrictZeroOutsidePoly S P) =
      restrictZeroOutsidePoly S (MvPolynomial.pderiv i P) :=
  pderiv_partialSubstHom_of_none (by simp [hi]) P

/-- `restrictZeroOutsidePoly` is idempotent and composes by set intersection. -/
theorem restrictZeroOutsidePoly_comp {F α : Type*} [CommRing F] [DecidableEq α]
    (S T : Finset α) (P : MvPolynomial α F) :
    restrictZeroOutsidePoly S (restrictZeroOutsidePoly T P) =
      restrictZeroOutsidePoly (S ∩ T) P := by
  ext m
  rw [coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly, coeff_restrictZeroOutsidePoly]
  by_cases hS : m.support ⊆ S <;> by_cases hT : m.support ⊆ T <;>
    simp [hS, hT, Finset.subset_inter_iff]

/-- If `i ∉ S`, then `restrictZeroOutsidePoly S (X i * Q) = 0`. -/
theorem restrictZeroOutsidePoly_mul_X_of_notMem {F α : Type*} [CommRing F] [DecidableEq α]
    {S : Finset α} {i : α} (hi : i ∉ S) (Q : MvPolynomial α F) :
    restrictZeroOutsidePoly S (MvPolynomial.X i * Q) = 0 := by
  rw [map_mul]
  have hX : restrictZeroOutsidePoly S (MvPolynomial.X i) = (0 : MvPolynomial α F) := by
    simp [restrictZeroOutsidePoly, partialSubstHom, hi]
  rw [hX, zero_mul]

end Multilinearity

/-! ## Section 3: Shpilka–Volkovich Justifying Assignments & Hessian Gate Criterion -/

section JustificationAndHessian

/-- Recursive `0`-justification invariant on `ROFExpr F α`: every subformula `e'` of `e` whose
polynomial is nonzero evaluates to a nonzero scalar at the origin `0`. -/
def ROFExpr.IsZeroJustified {F α : Type*} [CommRing F] : ROFExpr F α → Prop
  | .const _ => True
  | .affine a i b => (ROFExpr.affine a i b).toMvPoly ≠ 0 → b ≠ 0
  | .add l r =>
      ((ROFExpr.add l r).toMvPoly ≠ 0 → (ROFExpr.add l r).eval 0 ≠ 0) ∧
        l.IsZeroJustified ∧ r.IsZeroJustified
  | .mul l r =>
      ((ROFExpr.mul l r).toMvPoly ≠ 0 → (ROFExpr.mul l r).eval 0 ≠ 0) ∧
        l.IsZeroJustified ∧ r.IsZeroJustified

/-- Every `0`-justified `ROFExpr F α` with nonzero polynomial evaluates to a nonzero value at `0`. -/
theorem ROFExpr.eval_zero_ne_zero_of_isZeroJustified {F α : Type*} [CommRing F] :
    ∀ {e : ROFExpr F α}, e.IsZeroJustified → e.toMvPoly ≠ 0 → e.eval 0 ≠ 0
  | .const c, _, hne => by
      intro h0
      exact hne (by simp [ROFExpr.toMvPoly, ROFExpr.eval] at h0 ⊢; exact h0)
  | .affine a i b, hj, hne => by
      simpa [ROFExpr.eval] using hj hne
  | .add l r, ⟨hroot, _, _⟩, hne => hroot hne
  | .mul l r, ⟨hroot, _, _⟩, hne => hroot hne

/-- Bundled `0`-justification predicate for `Φ : ROF F α`. -/
def ROF.IsZeroJustified {F α : Type*} [CommRing F] [DecidableEq α] (Φ : ROF F α) : Prop :=
  Φ.expr.IsZeroJustified

/-- An assignment `a : α → F` is a **justifying assignment** for `Φ : ROF F α` if the shifted
formula `Φ.shift a` is `0`-justified (equivalently, every nonzero subformula of `Φ` is nonzero at
`a`). -/
def ROF.IsJustifying {F α : Type*} [CommRing F] [DecidableEq α]
    (a : α → F) (Φ : ROF F α) : Prop :=
  (Φ.shift a).IsZeroJustified

/-- `0`-justification is closed under setting any subset of variables outside `S` to `0`. -/
theorem ROFExpr.isZeroJustified_restrictZeroOutside {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) :
    ∀ {e : ROFExpr F α}, e.IsZeroJustified →
      (e.subst (fun i => if i ∈ S then none else some 0)).IsZeroJustified
  | .const _, _ => trivial
  | .affine a i b, hj => by
      by_cases hi : i ∈ S
      · simp only [ROFExpr.subst, hi, ↓reduceIte, ROFExpr.IsZeroJustified]
        exact hj
      · simp [ROFExpr.subst, hi, ROFExpr.IsZeroJustified]
  | .add l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_restrictZeroOutside S hl,
        ROFExpr.isZeroJustified_restrictZeroOutside S hr⟩
      intro hne
      have heval :
          (ROFExpr.add (l.subst (fun i => if i ∈ S then none else some 0))
            (r.subst (fun i => if i ∈ S then none else some 0))).eval 0 =
            (ROFExpr.add l r).eval 0 := by
        change ((ROFExpr.add l r).subst (fun i => if i ∈ S then none else some 0)).eval 0 = _
        rw [← ROFExpr.eval_toMvPoly, ROFExpr.toMvPoly_subst, eval_partialSubstHom,
          ← ROFExpr.eval_toMvPoly]
        refine congrArg (fun f => MvPolynomial.eval f (ROFExpr.add l r).toMvPoly) ?_
        funext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [heval]
      refine hroot fun h0 => hne ?_
      change ((ROFExpr.add l r).subst (fun i => if i ∈ S then none else some 0)).toMvPoly = 0
      rw [ROFExpr.toMvPoly_subst, h0, map_zero]
  | .mul l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_restrictZeroOutside S hl,
        ROFExpr.isZeroJustified_restrictZeroOutside S hr⟩
      intro hne
      have heval :
          (ROFExpr.mul (l.subst (fun i => if i ∈ S then none else some 0))
            (r.subst (fun i => if i ∈ S then none else some 0))).eval 0 =
            (ROFExpr.mul l r).eval 0 := by
        change ((ROFExpr.mul l r).subst (fun i => if i ∈ S then none else some 0)).eval 0 = _
        rw [← ROFExpr.eval_toMvPoly, ROFExpr.toMvPoly_subst, eval_partialSubstHom,
          ← ROFExpr.eval_toMvPoly]
        refine congrArg (fun f => MvPolynomial.eval f (ROFExpr.mul l r).toMvPoly) ?_
        funext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [heval]
      refine hroot fun h0 => hne ?_
      change ((ROFExpr.mul l r).subst (fun i => if i ∈ S then none else some 0)).toMvPoly = 0
      rw [ROFExpr.toMvPoly_subst, h0, map_zero]

/-- `ROF.restrictZeroOutside` preserves `IsZeroJustified`. -/
theorem ROF.isZeroJustified_restrictZeroOutside {F α : Type*} [CommRing F] [DecidableEq α]
    (S : Finset α) {Φ : ROF F α} (hΦ : Φ.IsZeroJustified) :
    (Φ.restrictZeroOutside S).IsZeroJustified :=
  ROFExpr.isZeroJustified_restrictZeroOutside S hΦ

/-- Syntactic partial differentiation `ROFExpr.pderiv i` preserves `IsZeroJustified` over any
integral domain `F`. -/
theorem ROFExpr.isZeroJustified_pderiv {F α : Type*} [CommRing F] [IsDomain F] [DecidableEq α]
    (i : α) :
    ∀ {e : ROFExpr F α}, e.IsReadOnce → e.IsZeroJustified → (e.pderiv i).IsZeroJustified
  | .const _, _, _ => trivial
  | .affine a j b, _, _ => by
      by_cases h : j = i <;> simp [ROFExpr.pderiv, h, ROFExpr.IsZeroJustified]
  | .add l r, ⟨_, hl_ro, hr_ro⟩, ⟨_, hl_j, hr_j⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs
      · exact ROFExpr.isZeroJustified_pderiv i hl_ro hl_j
      · exact ROFExpr.isZeroJustified_pderiv i hr_ro hr_j
      · trivial
  | .mul l r, ⟨_, hl_ro, hr_ro⟩, ⟨_, hl_j, hr_j⟩ => by
      dsimp only [ROFExpr.pderiv]
      split_ifs
      · have hlp := ROFExpr.isZeroJustified_pderiv i hl_ro hl_j
        refine ⟨?_, hlp, hr_j⟩
        intro hne
        simp only [ROFExpr.toMvPoly] at hne
        have h1 : (l.pderiv i).toMvPoly ≠ 0 := left_ne_zero_of_mul hne
        have h2 : r.toMvPoly ≠ 0 := right_ne_zero_of_mul hne
        simp only [ROFExpr.eval]
        exact mul_ne_zero (ROFExpr.eval_zero_ne_zero_of_isZeroJustified hlp h1)
          (ROFExpr.eval_zero_ne_zero_of_isZeroJustified hr_j h2)
      · have hrp := ROFExpr.isZeroJustified_pderiv i hr_ro hr_j
        refine ⟨?_, hl_j, hrp⟩
        intro hne
        simp only [ROFExpr.toMvPoly] at hne
        have h1 : l.toMvPoly ≠ 0 := left_ne_zero_of_mul hne
        have h2 : (r.pderiv i).toMvPoly ≠ 0 := right_ne_zero_of_mul hne
        simp only [ROFExpr.eval]
        exact mul_ne_zero (ROFExpr.eval_zero_ne_zero_of_isZeroJustified hl_j h1)
          (ROFExpr.eval_zero_ne_zero_of_isZeroJustified hrp h2)
      · trivial

/-- `ROF.pderiv` preserves `IsZeroJustified` over any integral domain `F`. -/
theorem ROF.isZeroJustified_pderiv {F α : Type*} [CommRing F] [IsDomain F] [DecidableEq α]
    (i : α) {Φ : ROF F α} (hΦ : Φ.IsZeroJustified) :
    (Φ.pderiv i).IsZeroJustified :=
  ROFExpr.isZeroJustified_pderiv i Φ.readOnce hΦ

/-- If `e` is `0`-justified and `φ : F →+* K` is an injective ring homomorphism, then `e.map φ` is
`0`-justified. -/
theorem ROFExpr.isZeroJustified_map {F K α : Type*} [CommRing F] [CommRing K]
    {φ : F →+* K} (hφ : Function.Injective φ) :
    ∀ {e : ROFExpr F α}, e.IsZeroJustified → (e.map φ).IsZeroJustified
  | .const _, _ => trivial
  | .affine a i b, hj => by
      intro hne
      have hneF : (ROFExpr.affine a i b).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change (ROFExpr.map φ (ROFExpr.affine a i b)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_map, h0, map_zero]
      have hb := hj hneF
      intro h0
      exact hb (hφ (by simpa using h0))
  | .add l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_map hφ hl, ROFExpr.isZeroJustified_map hφ hr⟩
      intro hne
      have hneF : (ROFExpr.add l r).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change (ROFExpr.map φ (ROFExpr.add l r)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_map, h0, map_zero]
      have hnz := hroot hneF
      have hev : (ROFExpr.add (l.map φ) (r.map φ)).eval 0 = φ ((ROFExpr.add l r).eval 0) := by
        have h0 : (0 : α → K) = fun i => φ ((0 : α → F) i) := by funext _; simp
        change (ROFExpr.map φ (ROFExpr.add l r)).eval 0 = _
        rw [h0, ROFExpr.eval_map]
      rw [hev]
      intro h0
      exact hnz (hφ (by simpa using h0))
  | .mul l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_map hφ hl, ROFExpr.isZeroJustified_map hφ hr⟩
      intro hne
      have hneF : (ROFExpr.mul l r).toMvPoly ≠ 0 := by
        intro h0
        apply hne
        change (ROFExpr.map φ (ROFExpr.mul l r)).toMvPoly = 0
        rw [ROFExpr.toMvPoly_map, h0, map_zero]
      have hnz := hroot hneF
      have hev : (ROFExpr.mul (l.map φ) (r.map φ)).eval 0 = φ ((ROFExpr.mul l r).eval 0) := by
        have h0 : (0 : α → K) = fun i => φ ((0 : α → F) i) := by funext _; simp
        change (ROFExpr.map φ (ROFExpr.mul l r)).eval 0 = _
        rw [h0, ROFExpr.eval_map]
      rw [hev]
      intro h0
      exact hnz (hφ (by simpa using h0))

/-- Variable reindexing along an injection preserves `IsZeroJustified`. -/
theorem ROFExpr.isZeroJustified_reindex {F α β : Type*} [CommRing F]
    {f : α → β} (hf : Function.Injective f) :
    ∀ {e : ROFExpr F α}, e.IsZeroJustified → (e.reindex f).IsZeroJustified
  | .const _, _ => trivial
  | .affine a i b, hj => by
      intro hne
      apply hj
      intro h0
      apply hne
      change (ROFExpr.reindex f (ROFExpr.affine a i b)).toMvPoly = 0
      rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
  | .add l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_reindex hf hl, ROFExpr.isZeroJustified_reindex hf hr⟩
      intro hne
      have hev : (ROFExpr.add (l.reindex f) (r.reindex f)).eval 0 = (ROFExpr.add l r).eval 0 := by
        change (ROFExpr.reindex f (ROFExpr.add l r)).eval 0 = _
        rw [ROFExpr.eval_reindex]
        rfl
      rw [hev]
      refine hroot fun h0 => hne ?_
      change (ROFExpr.reindex f (ROFExpr.add l r)).toMvPoly = 0
      rw [ROFExpr.toMvPoly_reindex, h0, map_zero]
  | .mul l r, ⟨hroot, hl, hr⟩ => by
      refine ⟨?_, ROFExpr.isZeroJustified_reindex hf hl, ROFExpr.isZeroJustified_reindex hf hr⟩
      intro hne
      have hev : (ROFExpr.mul (l.reindex f) (r.reindex f)).eval 0 = (ROFExpr.mul l r).eval 0 := by
        change (ROFExpr.reindex f (ROFExpr.mul l r)).eval 0 = _
        rw [ROFExpr.eval_reindex]
        rfl
      rw [hev]
      refine hroot fun h0 => hne ?_
      change (ROFExpr.reindex f (ROFExpr.mul l r)).toMvPoly = 0
      rw [ROFExpr.toMvPoly_reindex, h0, map_zero]

/-- **Essential Variable / Justification Witness (`sv15_rof_essential_var_witness`):**
If `Φ : ROF F α` is `0`-justified over an integral domain `F` and `i ∈ Φ.toMvPoly.vars`, then:
1. `MvPolynomial.pderiv i Φ.toMvPoly ≠ 0`;
2. `MvPolynomial.eval 0 (MvPolynomial.pderiv i Φ.toMvPoly) ≠ 0`;
3. For every subset `S : Finset α` containing `i`, `i ∈ (Φ.restrictZeroOutside S).toMvPoly.vars`. -/
theorem sv15_rof_essential_var_witness {F α : Type*} [CommRing F] [IsDomain F] [DecidableEq α]
    {Φ : ROF F α} (hΦ : Φ.IsZeroJustified) {i : α} (hi : i ∈ Φ.toMvPoly.vars) :
    MvPolynomial.pderiv i Φ.toMvPoly ≠ 0 ∧
      MvPolynomial.eval 0 (MvPolynomial.pderiv i Φ.toMvPoly) ≠ 0 ∧
      ∀ S : Finset α, i ∈ S → i ∈ (Φ.restrictZeroOutside S).toMvPoly.vars := by
  have hpd_ne : MvPolynomial.pderiv i Φ.toMvPoly ≠ 0 :=
    (mem_vars_iff_pderiv_ne_zero (isMultilinear_evalROF Φ) i).mp hi
  have hpd_just : (Φ.pderiv i).IsZeroJustified := ROF.isZeroJustified_pderiv i hΦ
  have hpd_eval : MvPolynomial.eval 0 (MvPolynomial.pderiv i Φ.toMvPoly) ≠ 0 := by
    rw [← ROF.toMvPoly_pderiv, ROF.eval_toMvPoly]
    exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified hpd_just
      (by change (Φ.pderiv i).toMvPoly ≠ 0; rwa [ROF.toMvPoly_pderiv])
  refine ⟨hpd_ne, hpd_eval, fun S hiS => ?_⟩
  have hml := isMultilinear_evalROF (Φ.restrictZeroOutside S)
  rw [mem_vars_iff_pderiv_ne_zero hml i]
  intro hzero
  have heq : (Φ.restrictZeroOutside S).toMvPoly = restrictZeroOutsidePoly S Φ.toMvPoly :=
    ROF.toMvPoly_subst _ Φ
  rw [heq, pderiv_restrictZeroOutsidePoly_of_mem hiS] at hzero
  have hev := congrArg (MvPolynomial.eval (0 : α → F)) hzero
  rw [eval_restrictZeroOutsidePoly, map_zero] at hev
  have h0 : (fun j : α => if j ∈ S then (0 : α → F) j else 0) = (0 : α → F) := by
    funext j; split_ifs <;> rfl
  rw [h0] at hev
  exact hpd_eval hev

/-- **Shpilka–Volkovich Subset-Preservation Equivalence (`sv15_zeroJustified_iff_var_preserved`):**
For any multilinear polynomial `P` over a commutative ring `F`, having non-vanishing first partial
derivatives at `0` for every essential variable (`∀ i ∈ P.vars, eval 0 (pderiv i P) ≠ 0`) is
logically equivalent to exact variable preservation under every zero-restriction
(`∀ S : Finset α, (restrictZeroOutsidePoly S P).vars = P.vars ∩ S`). -/
theorem sv15_zeroJustified_iff_var_preserved {F α : Type*} [CommRing F] [DecidableEq α]
    {P : MvPolynomial α F} (hP : IsMultilinear P) :
    (∀ i ∈ P.vars, MvPolynomial.eval 0 (MvPolynomial.pderiv i P) ≠ 0) ↔
      ∀ S : Finset α, (restrictZeroOutsidePoly S P).vars = P.vars ∩ S := by
  constructor
  · intro h S
    refine Finset.Subset.antisymm (vars_restrictZeroOutsidePoly_subset S P) ?_
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiP, hiS⟩
    have hml : IsMultilinear (restrictZeroOutsidePoly S P) :=
      isMultilinear_partialSubstHom _ hP
    rw [mem_vars_iff_pderiv_ne_zero hml i, pderiv_restrictZeroOutsidePoly_of_mem hiS]
    intro hzero
    have hev := congrArg (MvPolynomial.eval (0 : α → F)) hzero
    rw [eval_restrictZeroOutsidePoly, map_zero] at hev
    have h0 : (fun j : α => if j ∈ S then (0 : α → F) j else 0) = (0 : α → F) := by
      funext j; split_ifs <;> rfl
    rw [h0] at hev
    exact h i hiP hev
  · intro h i hiP
    have hS := h {i}
    have hi_mem : i ∈ (restrictZeroOutsidePoly {i} P).vars := by
      rw [hS]; exact Finset.mem_inter.mpr ⟨hiP, Finset.mem_singleton_self i⟩
    have hml : IsMultilinear (restrictZeroOutsidePoly {i} P) :=
      isMultilinear_partialSubstHom _ hP
    have hpd_ne : MvPolynomial.pderiv i (restrictZeroOutsidePoly {i} P) ≠ 0 :=
      (mem_vars_iff_pderiv_ne_zero hml i).mp hi_mem
    have hvars_empty : (MvPolynomial.pderiv i (restrictZeroOutsidePoly {i} P)).vars = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact notMem_vars_pderiv_of_isMultilinear hml j hj
      · have hjS : j ∈ (restrictZeroOutsidePoly {i} P).vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support] at hj ⊢
          rcases hj with ⟨m, hm, hmj⟩
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
          refine ⟨m + Finsupp.single i 1,
            MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm), ?_⟩
          rw [Finsupp.mem_support_iff] at hmj ⊢
          simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), hmj]
        have := vars_restrictZeroOutsidePoly_subset {i} P hjS
        exact hji (Finset.mem_singleton.mp (Finset.mem_inter.mp this).2)
    have hconst := eq_C_eval_of_vars_empty hvars_empty (0 : α → F)
    rw [pderiv_restrictZeroOutsidePoly_of_mem (Finset.mem_singleton_self i)] at hconst hpd_ne
    have hev :
        MvPolynomial.eval (0 : α → F) (restrictZeroOutsidePoly {i} (MvPolynomial.pderiv i P)) =
          MvPolynomial.eval (0 : α → F) (MvPolynomial.pderiv i P) := by
      rw [eval_restrictZeroOutsidePoly]
      refine congrArg (fun f => MvPolynomial.eval f (MvPolynomial.pderiv i P)) ?_
      funext j; split_ifs <;> rfl
    intro h0
    apply hpd_ne
    rw [hconst, hev, h0, map_zero]

/-- **Justified Single-ROF Weight-`≤ 1` Hitting (`sv15_justified_single_rof_weight1_pit`):**
Around any justifying assignment `a : α → F` for a read-once formula `Φ` over any field `F`
(including `𝔽_2`), for any constant shift `c : F` with `Φ.toMvPoly + C c ≠ 0`, `Φ.toMvPoly + C c`
is nonzero either at `a` or at some Hamming-weight-`1` perturbation `Function.update a i (a i + 1)`
with `i ∈ Φ.toMvPoly.vars`. -/
theorem sv15_justified_single_rof_weight1_pit {F α : Type*} [Field F] [DecidableEq α]
    {Φ : ROF F α} {a : α → F} (ha : Φ.IsJustifying a) (c : F)
    (hne : Φ.toMvPoly + MvPolynomial.C c ≠ 0) :
    MvPolynomial.eval a (Φ.toMvPoly + MvPolynomial.C c) ≠ 0 ∨
      ∃ i ∈ Φ.toMvPoly.vars,
        MvPolynomial.eval (Function.update a i (a i + 1)) (Φ.toMvPoly + MvPolynomial.C c) ≠ 0 := by
  by_cases hev : MvPolynomial.eval a (Φ.toMvPoly + MvPolynomial.C c) ≠ 0
  · exact Or.inl hev
  · push Not at hev
    right
    have hnonempty : Φ.toMvPoly.vars.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hconst := eq_C_eval_of_vars_empty hempty a
      apply hne
      rw [hconst, ← map_add]
      have h0 : MvPolynomial.eval a Φ.toMvPoly + c = 0 := by
        simpa [map_add, MvPolynomial.eval_C] using hev
      rw [h0, map_zero]
    rcases hnonempty with ⟨i, hi⟩
    refine ⟨i, hi, ?_⟩
    have hml := isMultilinear_add (isMultilinear_evalROF Φ) (isMultilinear_C c)
    rw [eval_update_of_isMultilinear hml a i (a i + 1), hev, zero_add, add_sub_cancel_left,
      one_mul, map_add, MvPolynomial.pderiv_C, add_zero]
    have hi_shift : i ∈ (Φ.shift a).toMvPoly.vars := by
      rw [mem_vars_iff_pderiv_ne_zero (isMultilinear_evalROF (Φ.shift a)) i,
        ROF.toMvPoly_shift, pderiv_shiftPoly]
      intro h0
      have h1 := congrArg (shiftPoly (-a)) h0
      rw [shiftPoly_neg_comp, map_zero] at h1
      exact ((mem_vars_iff_pderiv_ne_zero (isMultilinear_evalROF Φ) i).mp hi) h1
    have hw := (sv15_rof_essential_var_witness ha hi_shift).2.1
    rw [ROF.toMvPoly_shift, pderiv_shiftPoly, eval_shiftPoly] at hw
    simpa using hw

/-- Second partial derivative vanishes across a `+` gate with disjoint variable sets. -/
theorem pderiv_pderiv_add_eq_zero {F α : Type*} [CommRing F] [DecidableEq α]
    {l r : ROFExpr F α} (hd : Disjoint l.vars r.vars)
    {i j : α} (hi : i ∈ l.vars) (hj : j ∈ r.vars) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly) = 0 := by
  have hir : i ∉ r.vars := Finset.disjoint_left.mp hd hi
  have hjl : j ∉ l.vars := Finset.disjoint_right.mp hd hj
  simp only [ROFExpr.toMvPoly, map_add, ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hir, add_zero]
  have hnot : j ∉ (MvPolynomial.pderiv i l.toMvPoly).vars := by
    intro hmem
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    rcases hmem with ⟨m, hm, hmj⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hne : j ≠ i := fun h => hir (h ▸ hj)
    have hmj1 : j ∈ (m + Finsupp.single i 1).support := by
      rw [Finsupp.mem_support_iff] at hmj ⊢
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), hmj]
    exact hjl (ROFExpr.vars_toMvPoly_subset l
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨_, hm1, hmj1⟩))
  exact pderiv_eq_zero_of_notMem_vars hnot

/-- Second partial derivative across a `*` gate equals the product of the two child first
partial derivatives. -/
theorem pderiv_pderiv_mul_eq {F α : Type*} [CommRing F] [DecidableEq α]
    {l r : ROFExpr F α} (hd : Disjoint l.vars r.vars)
    {i j : α} (hi : i ∈ l.vars) (hj : j ∈ r.vars) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly) =
      MvPolynomial.pderiv i l.toMvPoly * MvPolynomial.pderiv j r.toMvPoly := by
  have hir : i ∉ r.vars := Finset.disjoint_left.mp hd hi
  have hjl : j ∉ l.vars := Finset.disjoint_right.mp hd hj
  rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul,
    ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hir, mul_zero, add_zero, MvPolynomial.pderiv_mul]
  have hnot : j ∉ (MvPolynomial.pderiv i l.toMvPoly).vars := by
    intro hmem
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    rcases hmem with ⟨m, hm, hmj⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm1 := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hne : j ≠ i := fun h => hir (h ▸ hj)
    have hmj1 : j ∈ (m + Finsupp.single i 1).support := by
      rw [Finsupp.mem_support_iff] at hmj ⊢
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), hmj]
    exact hjl (ROFExpr.vars_toMvPoly_subset l
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨_, hm1, hmj1⟩))
  rw [pderiv_eq_zero_of_notMem_vars hnot, zero_mul, zero_add]

/-- **Shpilka–Volkovich Hessian Gate Criterion (`sv15_rof_hessian_criterion`):**
For any read-once formula `Φ` over an integral domain `F` and two distinct essential variables
`i, j ∈ Φ.toMvPoly.vars`:
1. If `Φ = add l r` with `i ∈ l.vars` and `j ∈ r.vars`, then `∂²Φ/(∂x_i ∂x_j) = 0`;
2. If `Φ = mul l r` with `i ∈ l.vars` and `j ∈ r.vars`, then `∂²Φ/(∂x_i ∂x_j) ≠ 0`, and whenever
   `Φ` is `0`-justified we also have `(∂²Φ/(∂x_i ∂x_j))(0) ≠ 0`. -/
theorem sv15_rof_hessian_criterion {F α : Type*} [CommRing F] [IsDomain F] [DecidableEq α]
    {l r : ROFExpr F α} (hd : Disjoint l.vars r.vars) (hl : l.IsReadOnce) (hr : r.IsReadOnce)
    {i j : α} (hi : i ∈ l.vars) (hj : j ∈ r.vars) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.add l r).toMvPoly) = 0 ∧
      (i ∈ (ROFExpr.mul l r).toMvPoly.vars → j ∈ (ROFExpr.mul l r).toMvPoly.vars →
        MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly) ≠ 0 ∧
        ((ROFExpr.mul l r).IsZeroJustified →
          MvPolynomial.eval 0
            (MvPolynomial.pderiv j (MvPolynomial.pderiv i (ROFExpr.mul l r).toMvPoly)) ≠ 0)) := by
  refine ⟨pderiv_pderiv_add_eq_zero hd hi hj, fun hiM hjM => ?_⟩
  have hmul := pderiv_pderiv_mul_eq hd hi hj
  rw [hmul]
  have hil : i ∈ l.toMvPoly.vars := by
    have hml := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.mul l r) ⟨hd, hl, hr⟩
    have hne := (mem_vars_iff_pderiv_ne_zero hml i).mp hiM
    have hir : i ∉ r.vars := Finset.disjoint_left.mp hd hi
    rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul,
      ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hir, mul_zero, add_zero] at hne
    exact (mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hl) i).mpr
      (left_ne_zero_of_mul hne)
  have hjr : j ∈ r.toMvPoly.vars := by
    have hml := ROFExpr.isMultilinear_toMvPoly (e := ROFExpr.mul l r) ⟨hd, hl, hr⟩
    have hne := (mem_vars_iff_pderiv_ne_zero hml j).mp hjM
    have hjl : j ∉ l.vars := Finset.disjoint_right.mp hd hj
    rw [ROFExpr.toMvPoly, MvPolynomial.pderiv_mul,
      ROFExpr.pderiv_toMvPoly_eq_zero_of_notMem hjl, zero_mul, zero_add] at hne
    exact (mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hr) j).mpr
      (right_ne_zero_of_mul hne)
  have h1 : MvPolynomial.pderiv i l.toMvPoly ≠ 0 :=
    (mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hl) i).mp hil
  have h2 : MvPolynomial.pderiv j r.toMvPoly ≠ 0 :=
    (mem_vars_iff_pderiv_ne_zero (ROFExpr.isMultilinear_toMvPoly hr) j).mp hjr
  refine ⟨mul_ne_zero h1 h2, fun hjust => ?_⟩
  have hfl : (ROF.mk l hl).IsZeroJustified := hjust.2.1
  have hfr : (ROF.mk r hr).IsZeroJustified := hjust.2.2
  rw [map_mul]
  exact mul_ne_zero (sv15_rof_essential_var_witness hfl hil).2.1
    (sv15_rof_essential_var_witness hfr hjr).2.1

/-- For any `0`-justified ROF `Φ`, `(∂²Φ/(∂x_i ∂x_j))(0) ≠ 0` iff `∂²Φ/(∂x_i ∂x_j) ≠ 0`. -/
theorem eval_zero_pderiv_pderiv_ne_zero_iff {F α : Type*} [CommRing F] [IsDomain F] [DecidableEq α]
    {Φ : ROF F α} (hΦ : Φ.IsZeroJustified) (i j : α) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv j (MvPolynomial.pderiv i Φ.toMvPoly)) ≠ 0 ↔
      MvPolynomial.pderiv j (MvPolynomial.pderiv i Φ.toMvPoly) ≠ 0 := by
  constructor
  · intro hev h0; rw [h0, map_zero] at hev; exact hev rfl
  · intro hne
    have h2 : ((Φ.pderiv i).pderiv j).IsZeroJustified :=
      ROF.isZeroJustified_pderiv j (ROF.isZeroJustified_pderiv i hΦ)
    have hpoly : ((Φ.pderiv i).pderiv j).toMvPoly =
        MvPolynomial.pderiv j (MvPolynomial.pderiv i Φ.toMvPoly) := by
      simp [ROF.toMvPoly_pderiv]
    rw [← hpoly, ROF.eval_toMvPoly]
    exact ROFExpr.eval_zero_ne_zero_of_isZeroJustified h2
      (by change ((Φ.pderiv i).pderiv j).toMvPoly ≠ 0; rwa [hpoly])

end JustificationAndHessian

end PNP.SV15ReadOnceFormulaCore
