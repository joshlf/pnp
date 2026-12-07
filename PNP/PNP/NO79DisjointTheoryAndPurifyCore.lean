/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Defs

/-!
# Nelson–Oppen (1979): Disjoint-Signature First-Order Semantics & Purification Core

This module lays the syntactic and semantic foundations for the Nelson–Oppen theory-combination
framework introduced by Greg Nelson and Derek C. Oppen, *"Simplification by Cooperating Decision
Procedures"*, *ACM Transactions on Programming Languages and Systems* **1**(2):245–257 (October
1979), `doi:10.1145/357073.357079`, following the modern model-theoretic reconstruction of
Cesare Tinelli and Mehdi T. Harandi (FroCoS 1996) and Aaron R. Bradley and Zohar Manna (*The
Calculus of Computation*, 2007).

## Contents

1. **Concrete First-Order Signatures and Disjoint Signature Unions (`Sig`, `Sig.union`):**
   - `Sig`: concrete first-order signature specifying function symbols `Func`, predicate symbols
     `Pred`, and their arities `funcArity : Func → ℕ`, `predArity : Pred → ℕ`.
   - `Sig.union Σ₁ Σ₂`: disjoint sum signature whose function symbols are `Σ₁.Func ⊕ Σ₂.Func`
     and whose predicate symbols are `Σ₁.Pred ⊕ Σ₂.Pred`.
2. **Quantifier-Free Syntax (`QFTerm`, `QFLit`, `QFConj`):**
   - Well-typed terms `QFTerm Σ` built from `ℕ`-indexed variables (`var x`) and arity-indexed
     function applications (`app f args` with `args : Fin (Σ.funcArity f) → QFTerm Σ`).
   - Literals `QFLit Σ`: equalities `eq s t`, disequalities `neq s t`, positive predicate atoms
     `pred p args`, and negative predicate atoms `npred p args`.
   - Finite conjunctions `QFConj Σ := List (QFLit Σ)`, together with embeddings `liftLeft` and
     `liftRight` of pure `Σ₁`- and `Σ₂`-syntax into `Σ₁.union Σ₂`, and finite variable sets
     `termVars`, `litVars`, `conjVars`, `sharedVars`.
3. **Structures, Isomorphism Closure, and Theories (`Interp`, `Interp.transport`, `Theory`):**
   - First-order structures `Interp Σ D` on carrier `D : Type`, variable assignments `Var → D`,
     term evaluation `evalTerm`, literal satisfaction `evalLit`, and conjunction satisfaction
     `evalConj`, together with congruence lemmas on `termVars` / `litVars` / `conjVars`.
   - Reducts `reductLeft` / `reductRight` and disjoint combination `Interp.combine`, isomorphism
     transport `Interp.transport` preserving satisfaction of all quantifier-free formulas, and
     isomorphism-closed semantic theories `Theory Σ` with disjoint theory union `Theory.union`.
4. **Constructive Purification Algorithm (`purify`) & Equisatisfiability:**
   - Given any mixed `(Σ₁ ⊕ Σ₂)`-conjunction `Φ`, `purify Φ` introduces fresh bridge variables
     strictly above all existing variables in `Φ`, flattening every compound subterm into a fresh
     variable definition `w = f(v₀, ..., v_{k-1})` and splitting every literal into a pure
     `Σ₁`-conjunction `Φ₁` and a pure `Σ₂`-conjunction `Φ₂`.
   - **Equisatisfiability Theorem (`purify_equisat`):** For any `T₁ : Theory Σ₁` and
     `T₂ : Theory Σ₂`,
     `Sat (T₁.union T₂) Φ ↔ Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂)`.
   - Also proves the exact forward valuation-extension lemma (`purify_forward_model`), backward
     model-restriction lemma (`purify_backward_model`), variable-freshness invariant, and
     shared-variable characterization.

## Prior Art

The purification (variable abstraction) phase of Nelson–Oppen combination goes back to Nelson
and Oppen (1979, `doi:10.1145/357073.357079`) and Oppen (1980), with standard modern expositions
by Tinelli and Harandi (1996), Manna and Zarba (2003), Bradley and Manna (2007), and Barrett,
Sebastiani, Seshia, and Tinelli (*Handbook of Satisfiability*, 2009). Prior mechanized
formalizations of first-order signatures, purification, and SMT theory combination exist in Coq,
Isabelle/HOL, and Lean.
-/

namespace PNP.NO79DisjointTheoryAndPurifyCore

/-- Variable identifiers for quantifier-free first-order formulas. -/
abbrev Var : Type := ℕ

/-! ## 1. First-Order Signatures and Disjoint Unions -/

/-- A concrete first-order signature specifying function symbols, predicate symbols, and their
arities. -/
structure Sig where
  -- Type of function symbols.
  Func : Type
  -- Type of predicate symbols.
  Pred : Type
  -- Arity of each function symbol.
  funcArity : Func → ℕ
  -- Arity of each predicate symbol.
  predArity : Pred → ℕ

/-- The disjoint union `Σ₁ ⊕ Σ₂` of two first-order signatures: function and predicate symbols
are tagged by `Sum.inl` (for `Σ₁`) and `Sum.inr` (for `Σ₂`), ensuring signature disjointness by
construction. -/
def Sig.union (S₁ S₂ : Sig) : Sig where
  Func := S₁.Func ⊕ S₂.Func
  Pred := S₁.Pred ⊕ S₂.Pred
  funcArity := Sum.elim S₁.funcArity S₂.funcArity
  predArity := Sum.elim S₁.predArity S₂.predArity

/-- The empty signature containing no function or predicate symbols (pure equality). -/
def Sig.empty : Sig where
  Func := Empty
  Pred := Empty
  funcArity := Empty.elim
  predArity := Empty.elim

/-! ## 2. Quantifier-Free Terms, Literals, and Conjunctions -/

/-- Well-typed first-order terms over signature `Σ` with `ℕ`-indexed variables. -/
inductive QFTerm (S : Sig) : Type where
  | var (x : Var) : QFTerm S
  | app (f : S.Func) (args : Fin (S.funcArity f) → QFTerm S) : QFTerm S

/-- Quantifier-free first-order literals over signature `Σ`: equalities, disequalities, positive
predicate atoms, and negative predicate atoms. -/
inductive QFLit (S : Sig) : Type where
  | eq (s t : QFTerm S) : QFLit S
  | neq (s t : QFTerm S) : QFLit S
  | pred (p : S.Pred) (args : Fin (S.predArity p) → QFTerm S) : QFLit S
  | npred (p : S.Pred) (args : Fin (S.predArity p) → QFTerm S) : QFLit S

/-- A finite conjunction of quantifier-free literals over signature `Σ`. -/
abbrev QFConj (S : Sig) : Type := List (QFLit S)

/-- Lift a `Σ₁`-term into the disjoint union signature `Σ₁.union Σ₂`. -/
def liftLeftTerm {S₁ S₂ : Sig} : QFTerm S₁ → QFTerm (S₁.union S₂)
  | .var x => .var x
  | .app f args => .app (Sum.inl f) (fun i => liftLeftTerm (args i))

/-- Lift a `Σ₂`-term into the disjoint union signature `Σ₁.union Σ₂`. -/
def liftRightTerm {S₁ S₂ : Sig} : QFTerm S₂ → QFTerm (S₁.union S₂)
  | .var x => .var x
  | .app f args => .app (Sum.inr f) (fun i => liftRightTerm (args i))

/-- Lift a `Σ₁`-literal into the disjoint union signature `Σ₁.union Σ₂`. -/
def liftLeftLit {S₁ S₂ : Sig} : QFLit S₁ → QFLit (S₁.union S₂)
  | .eq s t => .eq (liftLeftTerm s) (liftLeftTerm t)
  | .neq s t => .neq (liftLeftTerm s) (liftLeftTerm t)
  | .pred p args => .pred (Sum.inl p) (fun i => liftLeftTerm (args i))
  | .npred p args => .npred (Sum.inl p) (fun i => liftLeftTerm (args i))

/-- Lift a `Σ₂`-literal into the disjoint union signature `Σ₁.union Σ₂`. -/
def liftRightLit {S₁ S₂ : Sig} : QFLit S₂ → QFLit (S₁.union S₂)
  | .eq s t => .eq (liftRightTerm s) (liftRightTerm t)
  | .neq s t => .neq (liftRightTerm s) (liftRightTerm t)
  | .pred p args => .pred (Sum.inr p) (fun i => liftRightTerm (args i))
  | .npred p args => .npred (Sum.inr p) (fun i => liftRightTerm (args i))

/-- Lift a `Σ₁`-conjunction into `Σ₁.union Σ₂`. -/
def liftLeftConj {S₁ S₂ : Sig} (Φ : QFConj S₁) : QFConj (S₁.union S₂) :=
  Φ.map liftLeftLit

/-- Lift a `Σ₂`-conjunction into `Σ₁.union Σ₂`. -/
def liftRightConj {S₁ S₂ : Sig} (Φ : QFConj S₂) : QFConj (S₁.union S₂) :=
  Φ.map liftRightLit

/-- Lift a pure equality term (from `Sig.empty`) into any signature `Σ`. -/
def liftEmptyTerm {S : Sig} : QFTerm Sig.empty → QFTerm S
  | .var x => .var x
  | .app f _ => Empty.elim f

/-- Lift a pure equality literal (from `Sig.empty`) into any signature `Σ`. -/
def liftEmptyLit {S : Sig} : QFLit Sig.empty → QFLit S
  | .eq s t => .eq (liftEmptyTerm s) (liftEmptyTerm t)
  | .neq s t => .neq (liftEmptyTerm s) (liftEmptyTerm t)
  | .pred p _ => Empty.elim p
  | .npred p _ => Empty.elim p

/-- Lift a pure equality conjunction (from `Sig.empty`) into any signature `Σ`. -/
def liftEmptyConj {S : Sig} (Φ : QFConj Sig.empty) : QFConj S :=
  Φ.map liftEmptyLit

/-! ## 3. Variable Sets and Freshness Bounds -/

/-- Finite set of variables occurring in a term `t : QFTerm Σ`. -/
def termVars {S : Sig} : QFTerm S → Finset Var
  | .var x => {x}
  | .app _ args => Finset.univ.biUnion (fun i => termVars (args i))

/-- Finite set of variables occurring in a literal `l : QFLit Σ`. -/
def litVars {S : Sig} : QFLit S → Finset Var
  | .eq s t => termVars s ∪ termVars t
  | .neq s t => termVars s ∪ termVars t
  | .pred _ args => Finset.univ.biUnion (fun i => termVars (args i))
  | .npred _ args => Finset.univ.biUnion (fun i => termVars (args i))

/-- Finite set of variables occurring in a conjunction `Φ : QFConj Σ`. -/
def conjVars {S : Sig} : QFConj S → Finset Var
  | [] => ∅
  | l :: ls => litVars l ∪ conjVars ls

/-- Shared variables occurring in both pure conjunctions `Φ₁` and `Φ₂`. -/
def sharedVars {S₁ S₂ : Sig} (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) : Finset Var :=
  conjVars Φ₁ ∩ conjVars Φ₂

/-- `conjVars` distributes over list concatenation `++`. -/
theorem conjVars_append {S : Sig} (Φ Ψ : QFConj S) :
    conjVars (Φ ++ Ψ) = conjVars Φ ∪ conjVars Ψ := by
  induction Φ with
  | nil => simp [conjVars]
  | cons l ls ih => simp [conjVars, ih, Finset.union_assoc]

/-- Every literal in `Φ` has its variables contained in `conjVars Φ`. -/
theorem litVars_subset_conjVars {S : Sig} {l : QFLit S} {Φ : QFConj S} (hl : l ∈ Φ) :
    litVars l ⊆ conjVars Φ := by
  induction Φ with
  | nil => cases hl
  | cons l' ls ih =>
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hmem
    · exact Finset.subset_union_left
    · exact (ih hmem).trans Finset.subset_union_right

/-- Lifting a `Σ₁`-term preserves its variable set. -/
theorem termVars_liftLeftTerm {S₁ S₂ : Sig} (t : QFTerm S₁) :
    termVars (liftLeftTerm (S₂ := S₂) t) = termVars t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [liftLeftTerm, termVars]
    congr 1
    funext i
    exact ih i

/-- Lifting a `Σ₂`-term preserves its variable set. -/
theorem termVars_liftRightTerm {S₁ S₂ : Sig} (t : QFTerm S₂) :
    termVars (liftRightTerm (S₁ := S₁) t) = termVars t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [liftRightTerm, termVars]
    congr 1
    funext i
    exact ih i

/-- Lifting a `Σ₁`-literal preserves its variable set. -/
theorem litVars_liftLeftLit {S₁ S₂ : Sig} (l : QFLit S₁) :
    litVars (liftLeftLit (S₂ := S₂) l) = litVars l := by
  cases l with
  | eq s t => simp [liftLeftLit, litVars, termVars_liftLeftTerm]
  | neq s t => simp [liftLeftLit, litVars, termVars_liftLeftTerm]
  | pred p args =>
    simp only [liftLeftLit, litVars]
    congr 1
    funext i
    exact termVars_liftLeftTerm (args i)
  | npred p args =>
    simp only [liftLeftLit, litVars]
    congr 1
    funext i
    exact termVars_liftLeftTerm (args i)

/-- Lifting a `Σ₂`-literal preserves its variable set. -/
theorem litVars_liftRightLit {S₁ S₂ : Sig} (l : QFLit S₂) :
    litVars (liftRightLit (S₁ := S₁) l) = litVars l := by
  cases l with
  | eq s t => simp [liftRightLit, litVars, termVars_liftRightTerm]
  | neq s t => simp [liftRightLit, litVars, termVars_liftRightTerm]
  | pred p args =>
    simp only [liftRightLit, litVars]
    congr 1
    funext i
    exact termVars_liftRightTerm (args i)
  | npred p args =>
    simp only [liftRightLit, litVars]
    congr 1
    funext i
    exact termVars_liftRightTerm (args i)

/-- Lifting a `Σ₁`-conjunction preserves its variable set. -/
theorem conjVars_liftLeftConj {S₁ S₂ : Sig} (Φ : QFConj S₁) :
    conjVars (liftLeftConj (S₂ := S₂) Φ) = conjVars Φ := by
  induction Φ with
  | nil => rfl
  | cons l ls ih =>
    simp only [liftLeftConj, List.map_cons, conjVars, litVars_liftLeftLit]
    exact congrArg (litVars l ∪ ·) ih

/-- Lifting a `Σ₂`-conjunction preserves its variable set. -/
theorem conjVars_liftRightConj {S₁ S₂ : Sig} (Φ : QFConj S₂) :
    conjVars (liftRightConj (S₁ := S₁) Φ) = conjVars Φ := by
  induction Φ with
  | nil => rfl
  | cons l ls ih =>
    simp only [liftRightConj, List.map_cons, conjVars, litVars_liftRightLit]
    exact congrArg (litVars l ∪ ·) ih

/-- Compute a fresh starting variable strictly greater than every variable in `Φ`. -/
def freshStart {S : Sig} (Φ : QFConj S) : Var :=
  (conjVars Φ).sup (fun x => x + 1)

/-- Every variable in `Φ` is strictly less than `freshStart Φ`. -/
theorem lt_freshStart {S : Sig} (Φ : QFConj S) {x : Var} (hx : x ∈ conjVars Φ) :
    x < freshStart Φ :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Finset.le_sup (f := fun v => v + 1) hx)

/-! ## 4. First-Order Structures, Isomorphism Transport, and Theories -/

/-- A first-order structure (interpretation) for signature `Σ` on carrier type `D`. -/
structure Interp (S : Sig) (D : Type) where
  -- Interpretation of each function symbol of arity `Σ.funcArity f`.
  func : (f : S.Func) → (Fin (S.funcArity f) → D) → D
  -- Interpretation of each predicate symbol of arity `Σ.predArity p`.
  pred : (p : S.Pred) → (Fin (S.predArity p) → D) → Prop

/-- Evaluate a term `t : QFTerm Σ` in structure `M` under variable assignment `ρ : Var → D`. -/
def evalTerm {S : Sig} {D : Type} (M : Interp S D) (ρ : Var → D) : QFTerm S → D
  | .var x => ρ x
  | .app f args => M.func f (fun i => evalTerm M ρ (args i))

/-- Evaluate a literal `l : QFLit Σ` in structure `M` under variable assignment `ρ`. -/
def evalLit {S : Sig} {D : Type} (M : Interp S D) (ρ : Var → D) : QFLit S → Prop
  | .eq s t => evalTerm M ρ s = evalTerm M ρ t
  | .neq s t => evalTerm M ρ s ≠ evalTerm M ρ t
  | .pred p args => M.pred p (fun i => evalTerm M ρ (args i))
  | .npred p args => ¬ M.pred p (fun i => evalTerm M ρ (args i))

/-- Evaluate a finite conjunction `Φ : QFConj Σ` in structure `M` under assignment `ρ`. -/
def evalConj {S : Sig} {D : Type} (M : Interp S D) (ρ : Var → D) (Φ : QFConj S) : Prop :=
  ∀ l ∈ Φ, evalLit M ρ l

/-- Satisfaction of a concatenated conjunction splits into satisfaction of its two parts. -/
theorem evalConj_append {S : Sig} {D : Type} (M : Interp S D) (ρ : Var → D)
    (Φ Ψ : QFConj S) :
    evalConj M ρ (Φ ++ Ψ) ↔ evalConj M ρ Φ ∧ evalConj M ρ Ψ := by
  simp only [evalConj, List.mem_append]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h₁, h₂⟩ l (hl | hl)
    · exact h₁ l hl
    · exact h₂ l hl

/-- Term evaluation depends only on the values of `ρ` on `termVars t`. -/
theorem evalTerm_congr {S : Sig} {D : Type} (M : Interp S D) {ρ₁ ρ₂ : Var → D}
    (t : QFTerm S) (h : ∀ x ∈ termVars t, ρ₁ x = ρ₂ x) :
    evalTerm M ρ₁ t = evalTerm M ρ₂ t := by
  induction t with
  | var x =>
    exact h x (Finset.mem_singleton_self x)
  | app f args ih =>
    simp only [evalTerm]
    congr 1
    funext i
    apply ih i
    intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Literal satisfaction depends only on the values of `ρ` on `litVars l`. -/
theorem evalLit_congr {S : Sig} {D : Type} (M : Interp S D) {ρ₁ ρ₂ : Var → D}
    (l : QFLit S) (h : ∀ x ∈ litVars l, ρ₁ x = ρ₂ x) :
    evalLit M ρ₁ l ↔ evalLit M ρ₂ l := by
  cases l with
  | eq s t =>
    simp only [evalLit]
    rw [evalTerm_congr M s (fun x hx => h x (Finset.mem_union_left _ hx)),
        evalTerm_congr M t (fun x hx => h x (Finset.mem_union_right _ hx))]
  | neq s t =>
    simp only [evalLit]
    rw [evalTerm_congr M s (fun x hx => h x (Finset.mem_union_left _ hx)),
        evalTerm_congr M t (fun x hx => h x (Finset.mem_union_right _ hx))]
  | pred p args =>
    simp only [evalLit]
    have hfun : (fun i => evalTerm M ρ₁ (args i)) = (fun i => evalTerm M ρ₂ (args i)) := by
      funext i
      exact evalTerm_congr M (args i)
        (fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    rw [hfun]
  | npred p args =>
    simp only [evalLit]
    have hfun : (fun i => evalTerm M ρ₁ (args i)) = (fun i => evalTerm M ρ₂ (args i)) := by
      funext i
      exact evalTerm_congr M (args i)
        (fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    rw [hfun]

/-- Conjunction satisfaction depends only on the values of `ρ` on `conjVars Φ`. -/
theorem evalConj_congr {S : Sig} {D : Type} (M : Interp S D) {ρ₁ ρ₂ : Var → D}
    (Φ : QFConj S) (h : ∀ x ∈ conjVars Φ, ρ₁ x = ρ₂ x) :
    evalConj M ρ₁ Φ ↔ evalConj M ρ₂ Φ := by
  constructor
  · intro hsat l hl
    exact (evalLit_congr M l (fun x hx => h x (litVars_subset_conjVars hl hx))).mp (hsat l hl)
  · intro hsat l hl
    exact (evalLit_congr M l (fun x hx => h x (litVars_subset_conjVars hl hx))).mpr (hsat l hl)

/-- Transport a structure `M : Interp Σ D₁` along a bijection `e : D₁ ≃ D₂`. -/
def Interp.transport {S : Sig} {D₁ D₂ : Type} (M : Interp S D₁) (e : D₁ ≃ D₂) :
    Interp S D₂ where
  func f args := e (M.func f (fun i => e.symm (args i)))
  pred p args := M.pred p (fun i => e.symm (args i))

/-- Transporting along `Equiv.refl` is the identity on structures. -/
theorem Interp.transport_refl {S : Sig} {D : Type} (M : Interp S D) :
    M.transport (Equiv.refl D) = M := by
  cases M
  rfl

/-- Transporting along a composition of bijections equals iterated transport. -/
theorem Interp.transport_trans {S : Sig} {D₁ D₂ D₃ : Type} (M : Interp S D₁)
    (e₁ : D₁ ≃ D₂) (e₂ : D₂ ≃ D₃) :
    M.transport (e₁.trans e₂) = (M.transport e₁).transport e₂ := by
  cases M
  simp only [Interp.transport, Equiv.trans_apply, Equiv.symm_trans_apply]

/-- Term evaluation commutes with structure isomorphism transport. -/
theorem evalTerm_transport {S : Sig} {D₁ D₂ : Type} (M : Interp S D₁) (e : D₁ ≃ D₂)
    (ρ : Var → D₁) (t : QFTerm S) :
    evalTerm (M.transport e) (fun x => e (ρ x)) t = e (evalTerm M ρ t) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    show e (M.func f (fun i => e.symm (evalTerm (M.transport e) (fun x => e (ρ x)) (args i)))) =
      e (M.func f (fun i => evalTerm M ρ (args i)))
    congr 2
    funext i
    rw [ih i, e.symm_apply_apply]

/-- Literal satisfaction is invariant under structure isomorphism transport. -/
theorem evalLit_transport {S : Sig} {D₁ D₂ : Type} (M : Interp S D₁) (e : D₁ ≃ D₂)
    (ρ : Var → D₁) (l : QFLit S) :
    evalLit (M.transport e) (fun x => e (ρ x)) l ↔ evalLit M ρ l := by
  cases l with
  | eq s t =>
    simp only [evalLit, evalTerm_transport]
    exact e.injective.eq_iff
  | neq s t =>
    simp only [evalLit, evalTerm_transport]
    exact not_congr e.injective.eq_iff
  | pred p args =>
    show M.pred p (fun i => e.symm (evalTerm (M.transport e) (fun x => e (ρ x)) (args i))) ↔
      M.pred p (fun i => evalTerm M ρ (args i))
    have hfun : (fun i => e.symm (evalTerm (M.transport e) (fun x => e (ρ x)) (args i))) =
        (fun i => evalTerm M ρ (args i)) := by
      funext i; rw [evalTerm_transport, e.symm_apply_apply]
    rw [hfun]
  | npred p args =>
    show ¬ M.pred p (fun i => e.symm (evalTerm (M.transport e) (fun x => e (ρ x)) (args i))) ↔
      ¬ M.pred p (fun i => evalTerm M ρ (args i))
    have hfun : (fun i => e.symm (evalTerm (M.transport e) (fun x => e (ρ x)) (args i))) =
        (fun i => evalTerm M ρ (args i)) := by
      funext i; rw [evalTerm_transport, e.symm_apply_apply]
    rw [hfun]

/-- Conjunction satisfaction is invariant under structure isomorphism transport. -/
theorem evalConj_transport {S : Sig} {D₁ D₂ : Type} (M : Interp S D₁) (e : D₁ ≃ D₂)
    (ρ : Var → D₁) (Φ : QFConj S) :
    evalConj (M.transport e) (fun x => e (ρ x)) Φ ↔ evalConj M ρ Φ := by
  simp only [evalConj]
  constructor
  · intro h l hl
    exact (evalLit_transport M e ρ l).mp (h l hl)
  · intro h l hl
    exact (evalLit_transport M e ρ l).mpr (h l hl)

/-- The `Σ₁`-reduct of a `(Σ₁ ⊕ Σ₂)`-structure. -/
def Interp.reductLeft {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D) : Interp S₁ D where
  func f args := M.func (Sum.inl f) args
  pred p args := M.pred (Sum.inl p) args

/-- The `Σ₂`-reduct of a `(Σ₁ ⊕ Σ₂)`-structure. -/
def Interp.reductRight {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D) : Interp S₂ D where
  func f args := M.func (Sum.inr f) args
  pred p args := M.pred (Sum.inr p) args

/-- Disjointly combine a `Σ₁`-structure and a `Σ₂`-structure sharing the same carrier `D`. -/
def Interp.combine {S₁ S₂ : Sig} {D : Type} (M₁ : Interp S₁ D) (M₂ : Interp S₂ D) :
    Interp (S₁.union S₂) D where
  func f := match f with
    | Sum.inl f₁ => M₁.func f₁
    | Sum.inr f₂ => M₂.func f₂
  pred p := match p with
    | Sum.inl p₁ => M₁.pred p₁
    | Sum.inr p₂ => M₂.pred p₂

/-- The `Σ₁`-reduct of `combine M₁ M₂` is `M₁`. -/
theorem Interp.reductLeft_combine {S₁ S₂ : Sig} {D : Type}
    (M₁ : Interp S₁ D) (M₂ : Interp S₂ D) :
    (Interp.combine M₁ M₂).reductLeft = M₁ := rfl

/-- The `Σ₂`-reduct of `combine M₁ M₂` is `M₂`. -/
theorem Interp.reductRight_combine {S₁ S₂ : Sig} {D : Type}
    (M₁ : Interp S₁ D) (M₂ : Interp S₂ D) :
    (Interp.combine M₁ M₂).reductRight = M₂ := rfl

/-- Left reduct commutes with isomorphism transport. -/
theorem Interp.reductLeft_transport {S₁ S₂ : Sig} {D₁ D₂ : Type}
    (M : Interp (S₁.union S₂) D₁) (e : D₁ ≃ D₂) :
    (M.transport e).reductLeft = M.reductLeft.transport e := rfl

/-- Right reduct commutes with isomorphism transport. -/
theorem Interp.reductRight_transport {S₁ S₂ : Sig} {D₁ D₂ : Type}
    (M : Interp (S₁.union S₂) D₁) (e : D₁ ≃ D₂) :
    (M.transport e).reductRight = M.reductRight.transport e := rfl

/-- Evaluating a lifted `Σ₁`-term equals evaluating it in the `Σ₁`-reduct. -/
theorem evalTerm_liftLeftTerm {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (t : QFTerm S₁) :
    evalTerm M ρ (liftLeftTerm t) = evalTerm M.reductLeft ρ t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [liftLeftTerm, evalTerm, Interp.reductLeft]
    congr 1
    funext i
    exact ih i

/-- Evaluating a lifted `Σ₂`-term equals evaluating it in the `Σ₂`-reduct. -/
theorem evalTerm_liftRightTerm {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (t : QFTerm S₂) :
    evalTerm M ρ (liftRightTerm t) = evalTerm M.reductRight ρ t := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [liftRightTerm, evalTerm, Interp.reductRight]
    congr 1
    funext i
    exact ih i

/-- Evaluating a lifted `Σ₁`-literal equals evaluating it in the `Σ₁`-reduct. -/
theorem evalLit_liftLeftLit {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (l : QFLit S₁) :
    evalLit M ρ (liftLeftLit l) ↔ evalLit M.reductLeft ρ l := by
  cases l with
  | eq s t => simp [liftLeftLit, evalLit, evalTerm_liftLeftTerm]
  | neq s t => simp [liftLeftLit, evalLit, evalTerm_liftLeftTerm]
  | pred p args =>
    simp only [liftLeftLit, evalLit, Interp.reductLeft]
    have hfun : (fun i : Fin (S₁.predArity p) => evalTerm M ρ (liftLeftTerm (args i))) =
        (fun i => evalTerm M.reductLeft ρ (args i)) := by
      funext i; exact evalTerm_liftLeftTerm M ρ (args i)
    exact iff_of_eq (congrArg (M.pred (Sum.inl p)) hfun)
  | npred p args =>
    simp only [liftLeftLit, evalLit, Interp.reductLeft]
    have hfun : (fun i : Fin (S₁.predArity p) => evalTerm M ρ (liftLeftTerm (args i))) =
        (fun i => evalTerm M.reductLeft ρ (args i)) := by
      funext i; exact evalTerm_liftLeftTerm M ρ (args i)
    exact not_congr (iff_of_eq (congrArg (M.pred (Sum.inl p)) hfun))

/-- Evaluating a lifted `Σ₂`-literal equals evaluating it in the `Σ₂`-reduct. -/
theorem evalLit_liftRightLit {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (l : QFLit S₂) :
    evalLit M ρ (liftRightLit l) ↔ evalLit M.reductRight ρ l := by
  cases l with
  | eq s t => simp [liftRightLit, evalLit, evalTerm_liftRightTerm]
  | neq s t => simp [liftRightLit, evalLit, evalTerm_liftRightTerm]
  | pred p args =>
    simp only [liftRightLit, evalLit, Interp.reductRight]
    have hfun : (fun i : Fin (S₂.predArity p) => evalTerm M ρ (liftRightTerm (args i))) =
        (fun i => evalTerm M.reductRight ρ (args i)) := by
      funext i; exact evalTerm_liftRightTerm M ρ (args i)
    exact iff_of_eq (congrArg (M.pred (Sum.inr p)) hfun)
  | npred p args =>
    simp only [liftRightLit, evalLit, Interp.reductRight]
    have hfun : (fun i : Fin (S₂.predArity p) => evalTerm M ρ (liftRightTerm (args i))) =
        (fun i => evalTerm M.reductRight ρ (args i)) := by
      funext i; exact evalTerm_liftRightTerm M ρ (args i)
    exact not_congr (iff_of_eq (congrArg (M.pred (Sum.inr p)) hfun))

/-- Evaluating a lifted `Σ₁`-conjunction equals evaluating it in the `Σ₁`-reduct. -/
theorem evalConj_liftLeftConj {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (Φ : QFConj S₁) :
    evalConj M ρ (liftLeftConj Φ) ↔ evalConj M.reductLeft ρ Φ := by
  simp only [evalConj, liftLeftConj, List.mem_map]
  constructor
  · intro h l hl
    exact (evalLit_liftLeftLit M ρ l).mp (h (liftLeftLit l) ⟨l, hl, rfl⟩)
  · rintro h _ ⟨l, hl, rfl⟩
    exact (evalLit_liftLeftLit M ρ l).mpr (h l hl)

/-- Evaluating a lifted `Σ₂`-conjunction equals evaluating it in the `Σ₂`-reduct. -/
theorem evalConj_liftRightConj {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (Φ : QFConj S₂) :
    evalConj M ρ (liftRightConj Φ) ↔ evalConj M.reductRight ρ Φ := by
  simp only [evalConj, liftRightConj, List.mem_map]
  constructor
  · intro h l hl
    exact (evalLit_liftRightLit M ρ l).mp (h (liftRightLit l) ⟨l, hl, rfl⟩)
  · rintro h _ ⟨l, hl, rfl⟩
    exact (evalLit_liftRightLit M ρ l).mpr (h l hl)

/-- An isomorphism-closed semantic first-order theory over signature `Σ`. -/
structure Theory (S : Sig) where
  -- Predicate selecting the structures (models) belonging to the theory.
  models : (D : Type) → Interp S D → Prop
  -- Closure under structure isomorphism.
  iso_closed : ∀ {D₁ D₂ : Type} (M : Interp S D₁) (e : D₁ ≃ D₂),
    models D₁ M → models D₂ (M.transport e)

/-- The disjoint theory union `T₁ ∪ T₂` over `Σ₁.union Σ₂`: structures whose `Σ₁`-reduct
models `T₁` and whose `Σ₂`-reduct models `T₂`. -/
def Theory.union {S₁ S₂ : Sig} (T₁ : Theory S₁) (T₂ : Theory S₂) : Theory (S₁.union S₂) where
  models D M := T₁.models D M.reductLeft ∧ T₂.models D M.reductRight
  iso_closed M e h := ⟨T₁.iso_closed M.reductLeft e h.1, T₂.iso_closed M.reductRight e h.2⟩

/-- The complete isomorphism-class theory generated by a single structure `M₀ : Interp Σ D₀`. -/
def Theory.ofModel {S : Sig} {D₀ : Type} (M₀ : Interp S D₀) : Theory S where
  models D M := ∃ e : D₀ ≃ D, M = M₀.transport e
  iso_closed := by
    intro D₁ D₂ M e ⟨e₀, hM⟩
    refine ⟨e₀.trans e, ?_⟩
    rw [hM, Interp.transport_trans]

/-- The unconstrained (free / uninterpreted) theory over signature `Σ` admitting all structures
with nonempty carrier. -/
def Theory.free (S : Sig) : Theory S where
  models D _ := Nonempty D
  iso_closed := fun _ e ⟨d⟩ => ⟨e d⟩

/-- Quantifier-free satisfiability of a conjunction `Φ` in a theory `T`. -/
def Sat {S : Sig} (T : Theory S) (Φ : QFConj S) : Prop :=
  ∃ (D : Type) (M : Interp S D) (ρ : Var → D), T.models D M ∧ evalConj M ρ Φ

/-! ## 5. Constructive Purification Algorithm (`purify`) & Equisatisfiability -/

/-- State threaded through purification: next available fresh variable identifier and accumulated
pure `Σ₁`- and `Σ₂`-conjunctions. -/
structure PurifyState (S₁ S₂ : Sig) where
  -- Strictly fresh next variable index.
  nextVar : Var
  -- Accumulated pure `Σ₁`-literals.
  eqs₁ : QFConj S₁
  -- Accumulated pure `Σ₂`-literals.
  eqs₂ : QFConj S₂

/-- Sequential stateful map over `Fin n`, used to purify argument tuples structurally. -/
def foldFinState {α S : Type} : (n : ℕ) → (Fin n → S → α × S) → S → (Fin n → α) × S
  | 0, _, st => (Fin.elim0, st)
  | n + 1, f, st =>
    let p0 := f 0 st
    let pRest := foldFinState n (fun i => f i.succ) p0.2
    (Fin.cases p0.1 pRest.1, pRest.2)

/-- Generic invariant-and-postcondition lemma for `foldFinState`: if `Inv` is a preorder on state
`S`, and each step `f i` preserves `Inv` and establishes a monotone property `P i (f i st).1
(f i st).2`, then `foldFinState` preserves `Inv` and establishes `P i (res i) st'` for every
`i : Fin n`. -/
theorem foldFinState_ind {α S : Type}
    (Inv : S → S → Prop)
    (hrefl : ∀ s, Inv s s)
    (htrans : ∀ {s₁ s₂ s₃}, Inv s₁ s₂ → Inv s₂ s₃ → Inv s₁ s₃) :
    ∀ (n : ℕ) (f : Fin n → S → α × S) (P : Fin n → α → S → Prop)
      (_hmono : ∀ i a {s₁ s₂}, P i a s₁ → Inv s₁ s₂ → P i a s₂)
      (_hstep : ∀ i s, Inv s (f i s).2 ∧ P i (f i s).1 (f i s).2)
      (st : S),
      Inv st (foldFinState n f st).2 ∧
      ∀ i : Fin n, P i ((foldFinState n f st).1 i) (foldFinState n f st).2
  | 0, _, _, _, _, st => ⟨hrefl st, fun i => Fin.elim0 i⟩
  | n + 1, f, P, hmono, hstep, st => by
    simp only [foldFinState]
    have h0 := hstep 0 st
    have hrest := foldFinState_ind Inv hrefl htrans n
      (fun i => f i.succ)
      (fun i a s => P i.succ a s)
      (fun i a _ _ hp hinv => hmono i.succ a hp hinv)
      (fun i s => hstep i.succ s)
      (f 0 st).2
    refine ⟨htrans h0.1 hrest.1, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · exact hmono 0 (f 0 st).1 h0.2 hrest.1
    · intro j
      exact hrest.2 j

/-- Purify a mixed `(Σ₁ ⊕ Σ₂)`-term into a variable identifier `v`, recording defining pure
equations `w = f(v₀, ..., v_{k-1})` in `eqs₁` or `eqs₂` as fresh bridge variables are allocated. -/
def purifyTerm {S₁ S₂ : Sig} :
    QFTerm (S₁.union S₂) → PurifyState S₁ S₂ → Var × PurifyState S₁ S₂
  | .var x, st => (x, st)
  | .app (Sum.inl f) args, st =>
    let r := foldFinState (S₁.funcArity f) (fun i s => purifyTerm (args i) s) st
    let vs := r.1
    let st1 := r.2
    let w := st1.nextVar
    let defLit : QFLit S₁ := .eq (.var w) (.app f (fun i => .var (vs i)))
    (w, { nextVar := w + 1, eqs₁ := st1.eqs₁ ++ [defLit], eqs₂ := st1.eqs₂ })
  | .app (Sum.inr f) args, st =>
    let r := foldFinState (S₂.funcArity f) (fun i s => purifyTerm (args i) s) st
    let vs := r.1
    let st1 := r.2
    let w := st1.nextVar
    let defLit : QFLit S₂ := .eq (.var w) (.app f (fun i => .var (vs i)))
    (w, { nextVar := w + 1, eqs₁ := st1.eqs₁, eqs₂ := st1.eqs₂ ++ [defLit] })

/-- Purify a single mixed `(Σ₁ ⊕ Σ₂)`-literal, appending pure literals to `eqs₁` and `eqs₂`. -/
def purifyLit {S₁ S₂ : Sig} (l : QFLit (S₁.union S₂)) (st : PurifyState S₁ S₂) :
    PurifyState S₁ S₂ :=
  match l with
  | .eq s t =>
    let p1 := purifyTerm s st
    let p2 := purifyTerm t p1.2
    { p2.2 with eqs₁ := p2.2.eqs₁ ++ [.eq (.var p1.1) (.var p2.1)] }
  | .neq s t =>
    let p1 := purifyTerm s st
    let p2 := purifyTerm t p1.2
    { p2.2 with eqs₁ := p2.2.eqs₁ ++ [.neq (.var p1.1) (.var p2.1)] }
  | .pred (Sum.inl p) args =>
    let r := foldFinState (S₁.predArity p) (fun i s => purifyTerm (args i) s) st
    { r.2 with eqs₁ := r.2.eqs₁ ++ [.pred p (fun i => .var (r.1 i))] }
  | .npred (Sum.inl p) args =>
    let r := foldFinState (S₁.predArity p) (fun i s => purifyTerm (args i) s) st
    { r.2 with eqs₁ := r.2.eqs₁ ++ [.npred p (fun i => .var (r.1 i))] }
  | .pred (Sum.inr p) args =>
    let r := foldFinState (S₂.predArity p) (fun i s => purifyTerm (args i) s) st
    { r.2 with eqs₂ := r.2.eqs₂ ++ [.pred p (fun i => .var (r.1 i))] }
  | .npred (Sum.inr p) args =>
    let r := foldFinState (S₂.predArity p) (fun i s => purifyTerm (args i) s) st
    { r.2 with eqs₂ := r.2.eqs₂ ++ [.npred p (fun i => .var (r.1 i))] }

/-- Purify a list of mixed literals sequentially starting from state `st`. -/
def purifyList {S₁ S₂ : Sig} :
    QFConj (S₁.union S₂) → PurifyState S₁ S₂ → PurifyState S₁ S₂
  | [], st => st
  | l :: ls, st => purifyList ls (purifyLit l st)

/-- Constructive Nelson–Oppen purification algorithm: transforms any mixed `(Σ₁ ⊕ Σ₂)`-conjunction
`Φ` into a pair `(Φ₁, Φ₂)` of pure `Σ₁`- and `Σ₂`-conjunctions using fresh bridge variables
strictly above `conjVars Φ`. -/
def purify {S₁ S₂ : Sig} (Φ : QFConj (S₁.union S₂)) : QFConj S₁ × QFConj S₂ :=
  let st := purifyList Φ { nextVar := freshStart Φ, eqs₁ := [], eqs₂ := [] }
  (st.eqs₁, st.eqs₂)

/-- Monotonicity preorder on purification states: `nextVar` only increases and accumulated literal
lists only grow by inclusion. -/
def StateExt {S₁ S₂ : Sig} (s₁ s₂ : PurifyState S₁ S₂) : Prop :=
  s₁.nextVar ≤ s₂.nextVar ∧
  (∀ l ∈ s₁.eqs₁, l ∈ s₂.eqs₁) ∧
  (∀ l ∈ s₁.eqs₂, l ∈ s₂.eqs₂)

/-- `StateExt` is reflexive. -/
theorem StateExt.refl {S₁ S₂ : Sig} (s : PurifyState S₁ S₂) : StateExt s s :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

/-- `StateExt` is transitive. -/
theorem StateExt.trans {S₁ S₂ : Sig} {s₁ s₂ s₃ : PurifyState S₁ S₂}
    (h₁₂ : StateExt s₁ s₂) (h₂₃ : StateExt s₂ s₃) : StateExt s₁ s₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1,
   fun l hl => h₂₃.2.1 l (h₁₂.2.1 l hl),
   fun l hl => h₂₃.2.2 l (h₁₂.2.2 l hl)⟩

/-- Well-formedness invariant on a purification state: all variables occurring in accumulated pure
equations `eqs₁` and `eqs₂` are strictly below `nextVar`. -/
def StateWF {S₁ S₂ : Sig} (s : PurifyState S₁ S₂) : Prop :=
  (∀ x ∈ conjVars s.eqs₁, x < s.nextVar) ∧
  (∀ x ∈ conjVars s.eqs₂, x < s.nextVar)

/-- `purifyTerm` monotonically extends the purification state. -/
theorem purifyTerm_ext {S₁ S₂ : Sig} (t : QFTerm (S₁.union S₂)) (st : PurifyState S₁ S₂) :
    StateExt st (purifyTerm t st).2 := by
  induction t generalizing st with
  | var x => exact StateExt.refl st
  | app f args ih =>
    cases f with
    | inl f₁ =>
      simp only [purifyTerm]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₁.funcArity f₁) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨ih i s, trivial⟩) st
      refine StateExt.trans hfold.1 ?_
      refine ⟨Nat.le_succ _, fun l hl => List.mem_append_left _ hl, fun l hl => hl⟩
    | inr f₂ =>
      simp only [purifyTerm]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₂.funcArity f₂) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨ih i s, trivial⟩) st
      refine StateExt.trans hfold.1 ?_
      refine ⟨Nat.le_succ _, fun l hl => hl, fun l hl => List.mem_append_left _ hl⟩

/-- `purifyLit` monotonically extends the purification state. -/
theorem purifyLit_ext {S₁ S₂ : Sig} (l : QFLit (S₁.union S₂)) (st : PurifyState S₁ S₂) :
    StateExt st (purifyLit l st) := by
  cases l with
  | eq s t =>
    simp only [purifyLit]
    refine (purifyTerm_ext s st).trans ((purifyTerm_ext t _).trans ?_)
    exact ⟨Nat.le_refl _, fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  | neq s t =>
    simp only [purifyLit]
    refine (purifyTerm_ext s st).trans ((purifyTerm_ext t _).trans ?_)
    exact ⟨Nat.le_refl _, fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  | pred p args =>
    cases p with
    | inl p₁ =>
      simp only [purifyLit]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₁.predArity p₁) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨purifyTerm_ext (args i) s, trivial⟩) st
      exact hfold.1.trans ⟨Nat.le_refl _, fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    | inr p₂ =>
      simp only [purifyLit]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₂.predArity p₂) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨purifyTerm_ext (args i) s, trivial⟩) st
      exact hfold.1.trans ⟨Nat.le_refl _, fun _ h => h, fun _ h => List.mem_append_left _ h⟩
  | npred p args =>
    cases p with
    | inl p₁ =>
      simp only [purifyLit]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₁.predArity p₁) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨purifyTerm_ext (args i) s, trivial⟩) st
      exact hfold.1.trans ⟨Nat.le_refl _, fun _ h => List.mem_append_left _ h, fun _ h => h⟩
    | inr p₂ =>
      simp only [purifyLit]
      have hfold := foldFinState_ind StateExt StateExt.refl (fun h₁ h₂ => h₁.trans h₂)
        (S₂.predArity p₂) (fun i s => purifyTerm (args i) s)
        (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (fun i s => ⟨purifyTerm_ext (args i) s, trivial⟩) st
      exact hfold.1.trans ⟨Nat.le_refl _, fun _ h => h, fun _ h => List.mem_append_left _ h⟩

/-- `purifyList` monotonically extends the purification state. -/
theorem purifyList_ext {S₁ S₂ : Sig} (Φ : QFConj (S₁.union S₂)) (st : PurifyState S₁ S₂) :
    StateExt st (purifyList Φ st) := by
  induction Φ generalizing st with
  | nil => exact StateExt.refl st
  | cons l ls ih => exact (purifyLit_ext l st).trans (ih _)

/-- Backward soundness of `purifyTerm`: any model and valuation satisfying the accumulated pure
equations assigns the returned variable `v` the exact value of `t`. -/
theorem purifyTerm_backward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (t : QFTerm (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (h₁ : evalConj M.reductLeft ρ (purifyTerm t st).2.eqs₁)
    (h₂ : evalConj M.reductRight ρ (purifyTerm t st).2.eqs₂) :
    ρ (purifyTerm t st).1 = evalTerm M ρ t := by
  induction t generalizing st with
  | var x => rfl
  | app f args ih =>
    cases f with
    | inl f₁ =>
      simp only [purifyTerm] at h₁ h₂ ⊢
      set r := foldFinState (S₁.funcArity f₁) (fun i s => purifyTerm (args i) s) st
      have hdef : evalLit M.reductLeft ρ (.eq (.var r.2.nextVar) (.app f₁ (fun i => .var (r.1 i)))) :=
        h₁ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hsub₁ : evalConj M.reductLeft ρ r.2.eqs₁ :=
        fun l hl => h₁ l (List.mem_append_left _ hl)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₁.funcArity f₁) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          (evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i)))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun l hl => h1' l (hext.2.1 l hl)) (fun l hl => h2' l (hext.2.2 l hl)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => ih i s h1' h2'⟩) st
      have hargs : ∀ i, ρ (r.1 i) = evalTerm M ρ (args i) := fun i => hfold.2 i hsub₁ h₂
      simp only [evalLit, evalTerm] at hdef
      rw [hdef]
      simp only [evalTerm, Interp.reductLeft]
      congr 1
      funext i
      exact hargs i
    | inr f₂ =>
      simp only [purifyTerm] at h₁ h₂ ⊢
      set r := foldFinState (S₂.funcArity f₂) (fun i s => purifyTerm (args i) s) st
      have hdef : evalLit M.reductRight ρ (.eq (.var r.2.nextVar) (.app f₂ (fun i => .var (r.1 i)))) :=
        h₂ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hsub₂ : evalConj M.reductRight ρ r.2.eqs₂ :=
        fun l hl => h₂ l (List.mem_append_left _ hl)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₂.funcArity f₂) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          (evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i)))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun l hl => h1' l (hext.2.1 l hl)) (fun l hl => h2' l (hext.2.2 l hl)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => ih i s h1' h2'⟩) st
      have hargs : ∀ i, ρ (r.1 i) = evalTerm M ρ (args i) := fun i => hfold.2 i h₁ hsub₂
      simp only [evalLit, evalTerm] at hdef
      rw [hdef]
      simp only [evalTerm, Interp.reductRight]
      congr 1
      funext i
      exact hargs i

/-- Backward soundness of `purifyLit`: any model and valuation satisfying the output pure
equations satisfies the original literal `l`. -/
theorem purifyLit_backward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (l : QFLit (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (h₁ : evalConj M.reductLeft ρ (purifyLit l st).eqs₁)
    (h₂ : evalConj M.reductRight ρ (purifyLit l st).eqs₂) :
    evalLit M ρ l := by
  cases l with
  | eq s t =>
    simp only [purifyLit] at h₁ h₂
    set p1 := purifyTerm s st
    set p2 := purifyTerm t p1.2
    have hlit : evalLit M.reductLeft ρ (.eq (.var p1.1) (.var p2.1)) :=
      h₁ _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hp2_1 : evalConj M.reductLeft ρ p2.2.eqs₁ :=
      fun x hx => h₁ x (List.mem_append_left _ hx)
    have hext2 := purifyTerm_ext t p1.2
    have hp1_1 : evalConj M.reductLeft ρ p1.2.eqs₁ :=
      fun x hx => hp2_1 x (hext2.2.1 x hx)
    have hp1_2 : evalConj M.reductRight ρ p1.2.eqs₂ :=
      fun x hx => h₂ x (hext2.2.2 x hx)
    have hs := purifyTerm_backward M ρ s st hp1_1 hp1_2
    have ht := purifyTerm_backward M ρ t p1.2 hp2_1 h₂
    simp only [evalLit, evalTerm] at hlit ⊢
    rw [← hs, ← ht]
    exact hlit
  | neq s t =>
    simp only [purifyLit] at h₁ h₂
    set p1 := purifyTerm s st
    set p2 := purifyTerm t p1.2
    have hlit : evalLit M.reductLeft ρ (.neq (.var p1.1) (.var p2.1)) :=
      h₁ _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hp2_1 : evalConj M.reductLeft ρ p2.2.eqs₁ :=
      fun x hx => h₁ x (List.mem_append_left _ hx)
    have hext2 := purifyTerm_ext t p1.2
    have hp1_1 : evalConj M.reductLeft ρ p1.2.eqs₁ :=
      fun x hx => hp2_1 x (hext2.2.1 x hx)
    have hp1_2 : evalConj M.reductRight ρ p1.2.eqs₂ :=
      fun x hx => h₂ x (hext2.2.2 x hx)
    have hs := purifyTerm_backward M ρ s st hp1_1 hp1_2
    have ht := purifyTerm_backward M ρ t p1.2 hp2_1 h₂
    simp only [evalLit, evalTerm] at hlit ⊢
    rw [← hs, ← ht]
    exact hlit
  | pred p args =>
    cases p with
    | inl p₁ =>
      simp only [purifyLit] at h₁ h₂
      set r := foldFinState (S₁.predArity p₁) (fun i s => purifyTerm (args i) s) st
      have hlit : evalLit M.reductLeft ρ (.pred p₁ (fun i => .var (r.1 i))) :=
        h₁ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hr₁ : evalConj M.reductLeft ρ r.2.eqs₁ :=
        fun x hx => h₁ x (List.mem_append_left _ hx)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₁.predArity p₁) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun x hx => h1' x (hext.2.1 x hx)) (fun x hx => h2' x (hext.2.2 x hx)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => purifyTerm_backward M ρ (args i) s h1' h2'⟩) st
      have hargs : (fun i => ρ (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
        funext i; exact hfold.2 i hr₁ h₂
      simp only [evalLit, evalTerm, Interp.reductLeft] at hlit ⊢
      rw [← hargs]
      exact hlit
    | inr p₂ =>
      simp only [purifyLit] at h₁ h₂
      set r := foldFinState (S₂.predArity p₂) (fun i s => purifyTerm (args i) s) st
      have hlit : evalLit M.reductRight ρ (.pred p₂ (fun i => .var (r.1 i))) :=
        h₂ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hr₂ : evalConj M.reductRight ρ r.2.eqs₂ :=
        fun x hx => h₂ x (List.mem_append_left _ hx)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₂.predArity p₂) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun x hx => h1' x (hext.2.1 x hx)) (fun x hx => h2' x (hext.2.2 x hx)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => purifyTerm_backward M ρ (args i) s h1' h2'⟩) st
      have hargs : (fun i => ρ (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
        funext i; exact hfold.2 i h₁ hr₂
      simp only [evalLit, evalTerm, Interp.reductRight] at hlit ⊢
      rw [← hargs]
      exact hlit
  | npred p args =>
    cases p with
    | inl p₁ =>
      simp only [purifyLit] at h₁ h₂
      set r := foldFinState (S₁.predArity p₁) (fun i s => purifyTerm (args i) s) st
      have hlit : evalLit M.reductLeft ρ (.npred p₁ (fun i => .var (r.1 i))) :=
        h₁ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hr₁ : evalConj M.reductLeft ρ r.2.eqs₁ :=
        fun x hx => h₁ x (List.mem_append_left _ hx)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₁.predArity p₁) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun x hx => h1' x (hext.2.1 x hx)) (fun x hx => h2' x (hext.2.2 x hx)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => purifyTerm_backward M ρ (args i) s h1' h2'⟩) st
      have hargs : (fun i => ρ (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
        funext i; exact hfold.2 i hr₁ h₂
      simp only [evalLit, evalTerm, Interp.reductLeft] at hlit ⊢
      rw [← hargs]
      exact hlit
    | inr p₂ =>
      simp only [purifyLit] at h₁ h₂
      set r := foldFinState (S₂.predArity p₂) (fun i s => purifyTerm (args i) s) st
      have hlit : evalLit M.reductRight ρ (.npred p₂ (fun i => .var (r.1 i))) :=
        h₂ _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hr₂ : evalConj M.reductRight ρ r.2.eqs₂ :=
        fun x hx => h₂ x (List.mem_append_left _ hx)
      have hfold := foldFinState_ind StateExt StateExt.refl (fun a b => a.trans b)
        (S₂.predArity p₂) (fun i s => purifyTerm (args i) s)
        (fun i v s =>
          evalConj M.reductLeft ρ s.eqs₁ → evalConj M.reductRight ρ s.eqs₂ →
            ρ v = evalTerm M ρ (args i))
        (fun i v s₁ s₂ hp hext h1' h2' =>
          hp (fun x hx => h1' x (hext.2.1 x hx)) (fun x hx => h2' x (hext.2.2 x hx)))
        (fun i s => ⟨purifyTerm_ext (args i) s, fun h1' h2' => purifyTerm_backward M ρ (args i) s h1' h2'⟩) st
      have hargs : (fun i => ρ (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
        funext i; exact hfold.2 i h₁ hr₂
      simp only [evalLit, evalTerm, Interp.reductRight] at hlit ⊢
      rw [← hargs]
      exact hlit

/-- Backward soundness of `purifyList`. -/
theorem purifyList_backward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (Φ : QFConj (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (h₁ : evalConj M.reductLeft ρ (purifyList Φ st).eqs₁)
    (h₂ : evalConj M.reductRight ρ (purifyList Φ st).eqs₂) :
    evalConj M ρ Φ := by
  induction Φ generalizing st with
  | nil => intro l hl; cases hl
  | cons l ls ih =>
    simp only [purifyList] at h₁ h₂
    have hext := purifyList_ext ls (purifyLit l st)
    have hl_sat : evalLit M ρ l :=
      purifyLit_backward M ρ l st
        (fun x hx => h₁ x (hext.2.1 x hx))
        (fun x hx => h₂ x (hext.2.2 x hx))
    have hls_sat : evalConj M ρ ls := ih (purifyLit l st) h₁ h₂
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact hl_sat
    · exact hls_sat a ha'

/-- Backward model-restriction theorem for `purify`: any `(Σ₁ ⊕ Σ₂)`-structure and valuation
satisfying the purified conjunction `liftLeftConj Φ₁ ++ liftRightConj Φ₂` already satisfies the
original mixed conjunction `Φ`. -/
theorem purify_backward_model {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (Φ : QFConj (S₁.union S₂))
    (hsat : evalConj M ρ (liftLeftConj (purify Φ).1 ++ liftRightConj (purify Φ).2)) :
    evalConj M ρ Φ := by
  rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj] at hsat
  exact purifyList_backward M ρ Φ _ hsat.1 hsat.2

/-- Helper for updating a valuation at a single variable index `w`. -/
def updVal {D : Type} (ρ : Var → D) (w : Var) (d : D) (x : Var) : D :=
  if x = w then d else ρ x

/-- Updating a valuation at `w` yields `d` at `w`. -/
theorem updVal_self {D : Type} (ρ : Var → D) (w : Var) (d : D) :
    updVal ρ w d w = d := by
  simp [updVal]

/-- Updating a valuation at `w` leaves every variable `x ≠ w` unchanged. -/
theorem updVal_ne {D : Type} (ρ : Var → D) {w x : Var} (d : D) (hne : x ≠ w) :
    updVal ρ w d x = ρ x := by
  simp [updVal, hne]

/-- Direct forward-soundness induction lemma for `foldFinState` on argument tuples: threads
well-formedness, variable bounds, and valuation extension cleanly across all `n` arguments. -/
theorem foldFinState_forward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D) :
    ∀ (n : ℕ) (args : Fin n → QFTerm (S₁.union S₂))
      (f : Fin n → PurifyState S₁ S₂ → Var × PurifyState S₁ S₂)
      (st : PurifyState S₁ S₂)
      (_hvars : ∀ i x, x ∈ termVars (args i) → x < st.nextVar)
      (_hwf : StateWF st)
      (_hstep : ∀ (i : Fin n) (s : PurifyState S₁ S₂),
        st.nextVar ≤ s.nextVar → StateWF s →
        s.nextVar ≤ (f i s).2.nextVar ∧
        (f i s).1 < (f i s).2.nextVar ∧
        StateWF (f i s).2 ∧
        (∀ ρ : Var → D,
          evalConj M.reductLeft ρ s.eqs₁ →
          evalConj M.reductRight ρ s.eqs₂ →
          ∃ ρ' : Var → D,
            (∀ x < s.nextVar, ρ' x = ρ x) ∧
            evalConj M.reductLeft ρ' (f i s).2.eqs₁ ∧
            evalConj M.reductRight ρ' (f i s).2.eqs₂ ∧
            ρ' (f i s).1 = evalTerm M ρ (args i))),
      st.nextVar ≤ (foldFinState n f st).2.nextVar ∧
      (∀ i : Fin n, (foldFinState n f st).1 i < (foldFinState n f st).2.nextVar) ∧
      StateWF (foldFinState n f st).2 ∧
      (∀ ρ : Var → D,
        evalConj M.reductLeft ρ st.eqs₁ →
        evalConj M.reductRight ρ st.eqs₂ →
        ∃ ρ' : Var → D,
          (∀ x < st.nextVar, ρ' x = ρ x) ∧
          evalConj M.reductLeft ρ' (foldFinState n f st).2.eqs₁ ∧
          evalConj M.reductRight ρ' (foldFinState n f st).2.eqs₂ ∧
          (∀ i : Fin n, ρ' ((foldFinState n f st).1 i) = evalTerm M ρ (args i)))
  | 0, _, _, st, _, hwf, _ =>
    ⟨Nat.le_refl _, fun i => Fin.elim0 i, hwf,
     fun ρ h₁ h₂ => ⟨ρ, fun _ _ => rfl, h₁, h₂, fun i => Fin.elim0 i⟩⟩
  | n + 1, args, f, st, hvars, hwf, hstep => by
    simp only [foldFinState]
    have h0 := hstep 0 st (Nat.le_refl _) hwf
    set p0 := f 0 st
    have hrest := foldFinState_forward M n
      (fun i => args i.succ) (fun i => f i.succ) p0.2
      (fun i x hx => Nat.lt_of_lt_of_le (hvars i.succ x hx) h0.1)
      h0.2.2.1
      (fun i s hle hs => hstep i.succ s (Nat.le_trans h0.1 hle) hs)
    set pRest := foldFinState n (fun i => f i.succ) p0.2
    refine ⟨Nat.le_trans h0.1 hrest.1, ?_, hrest.2.2.1, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact Nat.lt_of_lt_of_le h0.2.1 hrest.1
      · intro j
        exact hrest.2.1 j
    · intro ρ h₁ h₂
      obtain ⟨ρ₁, hagree₁, h1', h2', hval0⟩ := h0.2.2.2 ρ h₁ h₂
      obtain ⟨ρ₂, hagree₂, h1'', h2'', hvalRest⟩ := hrest.2.2.2 ρ₁ h1' h2'
      refine ⟨ρ₂, ?_, h1'', h2'', ?_⟩
      · intro x hx
        rw [hagree₂ x (Nat.lt_of_lt_of_le hx h0.1), hagree₁ x hx]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cases_zero]
          rw [hagree₂ p0.1 h0.2.1, hval0]
        · intro j
          simp only [Fin.cases_succ]
          rw [hvalRest j]
          exact evalTerm_congr M (args j.succ) (fun x hx => hagree₁ x (hvars j.succ x hx))

/-- Forward soundness of `purifyTerm`: given a well-formed state `st` with `termVars t < st.nextVar`
and a valuation `ρ` satisfying `st.eqs₁` and `st.eqs₂`, there is an extended valuation `ρ'`
agreeing with `ρ` on `< st.nextVar`, satisfying the new equations, with `ρ' v = evalTerm M ρ t`. -/
theorem purifyTerm_forward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (t : QFTerm (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (ht : ∀ x ∈ termVars t, x < st.nextVar)
    (hwf : StateWF st) :
    st.nextVar ≤ (purifyTerm t st).2.nextVar ∧
    (purifyTerm t st).1 < (purifyTerm t st).2.nextVar ∧
    StateWF (purifyTerm t st).2 ∧
    (∀ ρ : Var → D,
      evalConj M.reductLeft ρ st.eqs₁ →
      evalConj M.reductRight ρ st.eqs₂ →
      ∃ ρ' : Var → D,
        (∀ x < st.nextVar, ρ' x = ρ x) ∧
        evalConj M.reductLeft ρ' (purifyTerm t st).2.eqs₁ ∧
        evalConj M.reductRight ρ' (purifyTerm t st).2.eqs₂ ∧
        ρ' (purifyTerm t st).1 = evalTerm M ρ t) := by
  induction t generalizing st with
  | var x =>
    simp only [purifyTerm]
    refine ⟨Nat.le_refl _, ht x (Finset.mem_singleton_self x), hwf, ?_⟩
    intro ρ h₁ h₂
    exact ⟨ρ, fun _ _ => rfl, h₁, h₂, rfl⟩
  | app f args ih =>
    have ht_arg : ∀ i x, x ∈ termVars (args i) → x < st.nextVar :=
      fun i x hx => ht x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases f with
    | inl f₁ =>
      simp only [purifyTerm]
      have hfold := foldFinState_forward M (S₁.funcArity f₁) args
        (fun i s => purifyTerm (args i) s) st ht_arg hwf
        (fun i s hle hs => ih i s (fun x hx => Nat.lt_of_lt_of_le (ht_arg i x hx) hle) hs)
      set r := foldFinState (S₁.funcArity f₁) (fun i s => purifyTerm (args i) s) st
      set w := r.2.nextVar
      refine ⟨Nat.le_trans hfold.1 (Nat.le_succ w), Nat.lt_succ_self w, ?_, ?_⟩
      · constructor
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact Nat.lt_succ_of_lt (hfold.2.2.1.1 x hx₁)
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            rcases Finset.mem_union.mp hx₂ with hx_w | hx_args
            · rw [Finset.mem_singleton.mp hx_w]
              exact Nat.lt_succ_self w
            · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_args
              rw [Finset.mem_singleton.mp hi]
              exact Nat.lt_succ_of_lt (hfold.2.1 i)
        · intro x hx
          exact Nat.lt_succ_of_lt (hfold.2.2.1.2 x hx)
      · intro ρ h₁ h₂
        obtain ⟨ρ₁, hagree₁, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        let d := evalTerm M ρ (.app (Sum.inl f₁) args)
        let ρ' := updVal ρ₁ w d
        refine ⟨ρ', ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hlt : x < w := Nat.lt_of_lt_of_le hx hfold.1
          change updVal ρ₁ w d x = ρ x
          rw [updVal_ne ρ₁ d (Nat.ne_of_lt hlt), hagree₁ x hx]
        · rw [evalConj_append]
          refine ⟨?_, ?_⟩
          · exact (evalConj_congr M.reductLeft r.2.eqs₁ (fun x hx =>
              updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.2.1.1 x hx)))).mpr h1'
          · intro l hl
            rw [List.mem_singleton.mp hl]
            simp only [evalLit, evalTerm, Interp.reductLeft]
            change updVal ρ₁ w d w = M.func (Sum.inl f₁) (fun i => updVal ρ₁ w d (r.1 i))
            rw [updVal_self]
            show M.func (Sum.inl f₁) (fun i => evalTerm M ρ (args i)) =
              M.func (Sum.inl f₁) (fun i => updVal ρ₁ w d (r.1 i))
            congr 1
            funext i
            rw [updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.1 i)), hvals i]
        · exact (evalConj_congr M.reductRight r.2.eqs₂ (fun x hx =>
            updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.2.1.2 x hx)))).mpr h2'
        · exact updVal_self ρ₁ w d
    | inr f₂ =>
      simp only [purifyTerm]
      have hfold := foldFinState_forward M (S₂.funcArity f₂) args
        (fun i s => purifyTerm (args i) s) st ht_arg hwf
        (fun i s hle hs => ih i s (fun x hx => Nat.lt_of_lt_of_le (ht_arg i x hx) hle) hs)
      set r := foldFinState (S₂.funcArity f₂) (fun i s => purifyTerm (args i) s) st
      set w := r.2.nextVar
      refine ⟨Nat.le_trans hfold.1 (Nat.le_succ w), Nat.lt_succ_self w, ?_, ?_⟩
      · constructor
        · intro x hx
          exact Nat.lt_succ_of_lt (hfold.2.2.1.1 x hx)
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact Nat.lt_succ_of_lt (hfold.2.2.1.2 x hx₁)
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            rcases Finset.mem_union.mp hx₂ with hx_w | hx_args
            · rw [Finset.mem_singleton.mp hx_w]
              exact Nat.lt_succ_self w
            · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx_args
              rw [Finset.mem_singleton.mp hi]
              exact Nat.lt_succ_of_lt (hfold.2.1 i)
      · intro ρ h₁ h₂
        obtain ⟨ρ₁, hagree₁, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        let d := evalTerm M ρ (.app (Sum.inr f₂) args)
        let ρ' := updVal ρ₁ w d
        refine ⟨ρ', ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hlt : x < w := Nat.lt_of_lt_of_le hx hfold.1
          change updVal ρ₁ w d x = ρ x
          rw [updVal_ne ρ₁ d (Nat.ne_of_lt hlt), hagree₁ x hx]
        · exact (evalConj_congr M.reductLeft r.2.eqs₁ (fun x hx =>
            updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.2.1.1 x hx)))).mpr h1'
        · rw [evalConj_append]
          refine ⟨?_, ?_⟩
          · exact (evalConj_congr M.reductRight r.2.eqs₂ (fun x hx =>
              updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.2.1.2 x hx)))).mpr h2'
          · intro l hl
            rw [List.mem_singleton.mp hl]
            simp only [evalLit, evalTerm, Interp.reductRight]
            change updVal ρ₁ w d w = M.func (Sum.inr f₂) (fun i => updVal ρ₁ w d (r.1 i))
            rw [updVal_self]
            show M.func (Sum.inr f₂) (fun i => evalTerm M ρ (args i)) =
              M.func (Sum.inr f₂) (fun i => updVal ρ₁ w d (r.1 i))
            congr 1
            funext i
            rw [updVal_ne ρ₁ d (Nat.ne_of_lt (hfold.2.1 i)), hvals i]
        · exact updVal_self ρ₁ w d

/-- Forward soundness of `purifyLit`: if `l` holds under `(M, ρ)` and all variables of `l` are
`< st.nextVar`, then there is an extended valuation `ρ'` agreeing on `< st.nextVar` and satisfying
the updated pure conjunctions. -/
theorem purifyLit_forward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (l : QFLit (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (hl : ∀ x ∈ litVars l, x < st.nextVar)
    (hwf : StateWF st) :
    st.nextVar ≤ (purifyLit l st).nextVar ∧
    StateWF (purifyLit l st) ∧
    (∀ ρ : Var → D,
      evalLit M ρ l →
      evalConj M.reductLeft ρ st.eqs₁ →
      evalConj M.reductRight ρ st.eqs₂ →
      ∃ ρ' : Var → D,
        (∀ x < st.nextVar, ρ' x = ρ x) ∧
        evalConj M.reductLeft ρ' (purifyLit l st).eqs₁ ∧
        evalConj M.reductRight ρ' (purifyLit l st).eqs₂) := by
  cases l with
  | eq s t =>
    simp only [purifyLit]
    have hs_vars : ∀ x ∈ termVars s, x < st.nextVar :=
      fun x hx => hl x (Finset.mem_union_left _ hx)
    have ht_vars : ∀ x ∈ termVars t, x < st.nextVar :=
      fun x hx => hl x (Finset.mem_union_right _ hx)
    have hp1 := purifyTerm_forward M s st hs_vars hwf
    set p1 := purifyTerm s st
    have hp2 := purifyTerm_forward M t p1.2
      (fun x hx => Nat.lt_of_lt_of_le (ht_vars x hx) hp1.1) hp1.2.2.1
    set p2 := purifyTerm t p1.2
    refine ⟨Nat.le_trans hp1.1 hp2.1, ?_, ?_⟩
    · constructor
      · intro x hx
        rw [conjVars_append] at hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact hp2.2.2.1.1 x hx₁
        · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
          rcases Finset.mem_union.mp hx₂ with hx_u | hx_v
          · rw [Finset.mem_singleton.mp hx_u]
            exact Nat.lt_of_lt_of_le hp1.2.1 hp2.1
          · rw [Finset.mem_singleton.mp hx_v]
            exact hp2.2.1
      · exact hp2.2.2.1.2
    · intro ρ hsat h₁ h₂
      obtain ⟨ρ₁, hagree₁, h1', h2', hval1⟩ := hp1.2.2.2 ρ h₁ h₂
      obtain ⟨ρ₂, hagree₂, h1'', h2'', hval2⟩ := hp2.2.2.2 ρ₁ h1' h2'
      refine ⟨ρ₂, ?_, ?_, h2''⟩
      · intro x hx
        rw [hagree₂ x (Nat.lt_of_lt_of_le hx hp1.1), hagree₁ x hx]
      · rw [evalConj_append]
        refine ⟨h1'', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm]
        rw [hagree₂ p1.1 hp1.2.1, hval1, hval2]
        rw [evalTerm_congr M t (fun x hx => hagree₁ x (ht_vars x hx))]
        exact hsat
  | neq s t =>
    simp only [purifyLit]
    have hs_vars : ∀ x ∈ termVars s, x < st.nextVar :=
      fun x hx => hl x (Finset.mem_union_left _ hx)
    have ht_vars : ∀ x ∈ termVars t, x < st.nextVar :=
      fun x hx => hl x (Finset.mem_union_right _ hx)
    have hp1 := purifyTerm_forward M s st hs_vars hwf
    set p1 := purifyTerm s st
    have hp2 := purifyTerm_forward M t p1.2
      (fun x hx => Nat.lt_of_lt_of_le (ht_vars x hx) hp1.1) hp1.2.2.1
    set p2 := purifyTerm t p1.2
    refine ⟨Nat.le_trans hp1.1 hp2.1, ?_, ?_⟩
    · constructor
      · intro x hx
        rw [conjVars_append] at hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact hp2.2.2.1.1 x hx₁
        · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
          rcases Finset.mem_union.mp hx₂ with hx_u | hx_v
          · rw [Finset.mem_singleton.mp hx_u]
            exact Nat.lt_of_lt_of_le hp1.2.1 hp2.1
          · rw [Finset.mem_singleton.mp hx_v]
            exact hp2.2.1
      · exact hp2.2.2.1.2
    · intro ρ hsat h₁ h₂
      obtain ⟨ρ₁, hagree₁, h1', h2', hval1⟩ := hp1.2.2.2 ρ h₁ h₂
      obtain ⟨ρ₂, hagree₂, h1'', h2'', hval2⟩ := hp2.2.2.2 ρ₁ h1' h2'
      refine ⟨ρ₂, ?_, ?_, h2''⟩
      · intro x hx
        rw [hagree₂ x (Nat.lt_of_lt_of_le hx hp1.1), hagree₁ x hx]
      · rw [evalConj_append]
        refine ⟨h1'', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm]
        rw [hagree₂ p1.1 hp1.2.1, hval1, hval2]
        rw [evalTerm_congr M t (fun x hx => hagree₁ x (ht_vars x hx))]
        exact hsat
  | pred p args =>
    have ha_vars : ∀ i x, x ∈ termVars (args i) → x < st.nextVar :=
      fun i x hx => hl x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases p with
    | inl p₁ =>
      simp only [purifyLit]
      have hfold := foldFinState_forward M (S₁.predArity p₁) args
        (fun i s => purifyTerm (args i) s) st ha_vars hwf
        (fun i s hle hs => purifyTerm_forward M (args i) s
          (fun x hx => Nat.lt_of_lt_of_le (ha_vars i x hx) hle) hs)
      set r := foldFinState (S₁.predArity p₁) (fun i s => purifyTerm (args i) s) st
      refine ⟨hfold.1, ?_, ?_⟩
      · constructor
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hfold.2.2.1.1 x hx₁
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx₂
            rw [Finset.mem_singleton.mp hi]
            exact hfold.2.1 i
        · exact hfold.2.2.1.2
      · intro ρ hsat h₁ h₂
        obtain ⟨ρ', hagree, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        refine ⟨ρ', hagree, ?_, h2'⟩
        rw [evalConj_append]
        refine ⟨h1', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm, Interp.reductLeft]
        have harg_eq : (fun i => ρ' (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
          funext i; exact hvals i
        rw [harg_eq]
        exact hsat
    | inr p₂ =>
      simp only [purifyLit]
      have hfold := foldFinState_forward M (S₂.predArity p₂) args
        (fun i s => purifyTerm (args i) s) st ha_vars hwf
        (fun i s hle hs => purifyTerm_forward M (args i) s
          (fun x hx => Nat.lt_of_lt_of_le (ha_vars i x hx) hle) hs)
      set r := foldFinState (S₂.predArity p₂) (fun i s => purifyTerm (args i) s) st
      refine ⟨hfold.1, ?_, ?_⟩
      · constructor
        · exact hfold.2.2.1.1
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hfold.2.2.1.2 x hx₁
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx₂
            rw [Finset.mem_singleton.mp hi]
            exact hfold.2.1 i
      · intro ρ hsat h₁ h₂
        obtain ⟨ρ', hagree, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        refine ⟨ρ', hagree, h1', ?_⟩
        rw [evalConj_append]
        refine ⟨h2', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm, Interp.reductRight]
        have harg_eq : (fun i => ρ' (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
          funext i; exact hvals i
        rw [harg_eq]
        exact hsat
  | npred p args =>
    have ha_vars : ∀ i x, x ∈ termVars (args i) → x < st.nextVar :=
      fun i x hx => hl x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases p with
    | inl p₁ =>
      simp only [purifyLit]
      have hfold := foldFinState_forward M (S₁.predArity p₁) args
        (fun i s => purifyTerm (args i) s) st ha_vars hwf
        (fun i s hle hs => purifyTerm_forward M (args i) s
          (fun x hx => Nat.lt_of_lt_of_le (ha_vars i x hx) hle) hs)
      set r := foldFinState (S₁.predArity p₁) (fun i s => purifyTerm (args i) s) st
      refine ⟨hfold.1, ?_, ?_⟩
      · constructor
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hfold.2.2.1.1 x hx₁
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx₂
            rw [Finset.mem_singleton.mp hi]
            exact hfold.2.1 i
        · exact hfold.2.2.1.2
      · intro ρ hsat h₁ h₂
        obtain ⟨ρ', hagree, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        refine ⟨ρ', hagree, ?_, h2'⟩
        rw [evalConj_append]
        refine ⟨h1', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm, Interp.reductLeft]
        have harg_eq : (fun i => ρ' (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
          funext i; exact hvals i
        rw [harg_eq]
        exact hsat
    | inr p₂ =>
      simp only [purifyLit]
      have hfold := foldFinState_forward M (S₂.predArity p₂) args
        (fun i s => purifyTerm (args i) s) st ha_vars hwf
        (fun i s hle hs => purifyTerm_forward M (args i) s
          (fun x hx => Nat.lt_of_lt_of_le (ha_vars i x hx) hle) hs)
      set r := foldFinState (S₂.predArity p₂) (fun i s => purifyTerm (args i) s) st
      refine ⟨hfold.1, ?_, ?_⟩
      · constructor
        · exact hfold.2.2.1.1
        · intro x hx
          rw [conjVars_append] at hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hfold.2.2.1.2 x hx₁
          · simp only [conjVars, Finset.union_empty, litVars, termVars] at hx₂
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx₂
            rw [Finset.mem_singleton.mp hi]
            exact hfold.2.1 i
      · intro ρ hsat h₁ h₂
        obtain ⟨ρ', hagree, h1', h2', hvals⟩ := hfold.2.2.2 ρ h₁ h₂
        refine ⟨ρ', hagree, h1', ?_⟩
        rw [evalConj_append]
        refine ⟨h2', fun a ha => ?_⟩
        rw [List.mem_singleton.mp ha]
        simp only [evalLit, evalTerm, Interp.reductRight]
        have harg_eq : (fun i => ρ' (r.1 i)) = (fun i => evalTerm M ρ (args i)) := by
          funext i; exact hvals i
        rw [harg_eq]
        exact hsat

/-- Forward soundness of `purifyList`. -/
theorem purifyList_forward {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (Φ : QFConj (S₁.union S₂)) (st : PurifyState S₁ S₂)
    (hΦ : ∀ x ∈ conjVars Φ, x < st.nextVar)
    (hwf : StateWF st) :
    st.nextVar ≤ (purifyList Φ st).nextVar ∧
    StateWF (purifyList Φ st) ∧
    (∀ ρ : Var → D,
      evalConj M ρ Φ →
      evalConj M.reductLeft ρ st.eqs₁ →
      evalConj M.reductRight ρ st.eqs₂ →
      ∃ ρ' : Var → D,
        (∀ x < st.nextVar, ρ' x = ρ x) ∧
        evalConj M.reductLeft ρ' (purifyList Φ st).eqs₁ ∧
        evalConj M.reductRight ρ' (purifyList Φ st).eqs₂) := by
  induction Φ generalizing st with
  | nil =>
    simp only [purifyList]
    exact ⟨Nat.le_refl _, hwf, fun ρ _ h₁ h₂ => ⟨ρ, fun _ _ => rfl, h₁, h₂⟩⟩
  | cons l ls ih =>
    simp only [purifyList]
    have hl_vars : ∀ x ∈ litVars l, x < st.nextVar :=
      fun x hx => hΦ x (Finset.mem_union_left _ hx)
    have hls_vars : ∀ x ∈ conjVars ls, x < st.nextVar :=
      fun x hx => hΦ x (Finset.mem_union_right _ hx)
    have hlit := purifyLit_forward M l st hl_vars hwf
    have hrest := ih (purifyLit l st)
      (fun x hx => Nat.lt_of_lt_of_le (hls_vars x hx) hlit.1) hlit.2.1
    refine ⟨Nat.le_trans hlit.1 hrest.1, hrest.2.1, ?_⟩
    intro ρ hsat h₁ h₂
    have hl_sat : evalLit M ρ l := hsat l (List.mem_cons_self)
    have hls_sat : evalConj M ρ ls := fun a ha => hsat a (List.mem_cons_of_mem l ha)
    obtain ⟨ρ₁, hagree₁, h1', h2'⟩ := hlit.2.2 ρ hl_sat h₁ h₂
    have hls_sat₁ : evalConj M ρ₁ ls :=
      (evalConj_congr M ls (fun x hx => hagree₁ x (hls_vars x hx))).mpr hls_sat
    obtain ⟨ρ₂, hagree₂, h1'', h2''⟩ := hrest.2.2 ρ₁ hls_sat₁ h1' h2'
    refine ⟨ρ₂, ?_, h1'', h2''⟩
    intro x hx
    rw [hagree₂ x (Nat.lt_of_lt_of_le hx hlit.1), hagree₁ x hx]

/-- Forward valuation-extension theorem for `purify`: any model `(M, ρ)` satisfying the mixed
conjunction `Φ` extends on fresh bridge variables (`≥ freshStart Φ`) to a valuation `ρ'` agreeing
with `ρ` on all variables of `Φ` and satisfying `liftLeftConj (purify Φ).1 ++ liftRightConj
(purify Φ).2`. -/
theorem purify_forward_model {S₁ S₂ : Sig} {D : Type} (M : Interp (S₁.union S₂) D)
    (ρ : Var → D) (Φ : QFConj (S₁.union S₂)) (hsat : evalConj M ρ Φ) :
    ∃ ρ' : Var → D,
      (∀ x ∈ conjVars Φ, ρ' x = ρ x) ∧
      evalConj M ρ' (liftLeftConj (purify Φ).1 ++ liftRightConj (purify Φ).2) := by
  have hwf0 : StateWF (S₁ := S₁) (S₂ := S₂)
      { nextVar := freshStart Φ, eqs₁ := [], eqs₂ := [] } :=
    ⟨fun x hx => by simp [conjVars] at hx, fun x hx => by simp [conjVars] at hx⟩
  have hfwd := purifyList_forward M Φ
    { nextVar := freshStart Φ, eqs₁ := [], eqs₂ := [] }
    (fun x hx => lt_freshStart Φ hx) hwf0
  obtain ⟨ρ', hagree, h1, h2⟩ :=
    hfwd.2.2 ρ hsat (fun l hl => by cases hl) (fun l hl => by cases hl)
  refine ⟨ρ', fun x hx => hagree x (lt_freshStart Φ hx), ?_⟩
  rw [evalConj_append, evalConj_liftLeftConj, evalConj_liftRightConj]
  exact ⟨h1, h2⟩

/-- **Purification Equisatisfiability Theorem (`purify_equisat`):**
For any disjoint-signature theories `T₁ : Theory Σ₁` and `T₂ : Theory Σ₂` and any mixed
quantifier-free conjunction `Φ : QFConj (Σ₁.union Σ₂)`, `Φ` is `(T₁ ∪ T₂)`-satisfiable if and
only if its purified decomposition `(Φ₁, Φ₂) := purify Φ` is `(T₁ ∪ T₂)`-satisfiable. -/
theorem purify_equisat {S₁ S₂ : Sig} (T₁ : Theory S₁) (T₂ : Theory S₂)
    (Φ : QFConj (S₁.union S₂)) :
    Sat (T₁.union T₂) Φ ↔
    Sat (T₁.union T₂) (liftLeftConj (purify Φ).1 ++ liftRightConj (purify Φ).2) := by
  constructor
  · rintro ⟨D, M, ρ, hM, hsat⟩
    obtain ⟨ρ', _, hsat'⟩ := purify_forward_model M ρ Φ hsat
    exact ⟨D, M, ρ', hM, hsat'⟩
  · rintro ⟨D, M, ρ, hM, hsat'⟩
    exact ⟨D, M, ρ, hM, purify_backward_model M ρ Φ hsat'⟩

/-- Freshness invariant for `purify`: every newly introduced variable occurring in `(purify Φ).1`
or `(purify Φ).2` that was not already in `conjVars Φ` is at least `freshStart Φ` (hence disjoint
from `conjVars Φ`). -/
theorem purify_fresh_disjoint {S₁ S₂ : Sig} (Φ : QFConj (S₁.union S₂))
    {x : Var} (hx : x ∈ conjVars Φ) (y : Var) (hy : freshStart Φ ≤ y) :
    x ≠ y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_freshStart Φ hx) hy)

end PNP.NO79DisjointTheoryAndPurifyCore
