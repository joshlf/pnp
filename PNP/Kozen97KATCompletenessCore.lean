/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen97KATAlgebraAndGuardedCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Kozen–Smith Guarded-String Completeness, Relational Completeness, and Decidability of KAT

This module formalizes the completeness and decidability theorems for Kleene algebra with tests
from Dexter Kozen & Frederick Smith, *"Kleene algebra with tests: completeness and
decidability"* (CSL '96, LNCS 1258, pp. 244–259, 1997) and Dexter Kozen, *"Kleene algebra with
tests"*, *ACM Transactions on Programming Languages and Systems* **19**(3):427–443 (May 1997),
`doi:10.1145/256167.256195`.

## Contents

1. **Matrix Kleene Algebras (`FMat Q K`):**
   - Finite square matrices over any `KleeneAlg K` form a Kleene algebra (`matStarFin` via
     recursive `1 + n` block-matrix star, lifted to arbitrary `[Fintype Q] [DecidableEq Q]`),
     together with vector induction and rectangular bisimulation (`fmat_bisim`).
2. **Self-Contained Kleene Algebra Completeness & Computable Equivalence Decider:**
   - Regular expression syntax `KARegExp Γ`, formal language model `LangKA Γ`, and Kozen's
     (1994) deductive system `KADeriv`.
   - Antimirov partial derivatives (`pderivList`, `closureList`) compiling every `KARegExp Γ`
     directly to an `ε`-free finite NFA with algebraic equivalence in every `KleeneAlg`.
   - Powerset determinization via subset bisimulation matrix and reachable-product DFA
     bisimulation, yielding **Kozen's (1994) Completeness Theorem**
     (`ka_completeness_theorem : KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang`).
   - Computable bitmask-BFS equivalence decider `decideKAEquivList` with verified soundness and
     completeness (`decideKAEquivList_iff`).
3. **KAT Deductive System, Free Quotient, and Kozen–Smith Reduction `r(e)`:**
   - Quasi-equational deductive system `KATDeriv` and free quotient `KATQuot T A`.
   - Computable `Atom × Atom` matrix reduction `katToMatList` and single-expression Kozen–Smith
     reduction `regRedList` over `(Atom T × A) ⊕ Atom T`, proving:
     - `katDeriv_katNormalFormList`: `KATDeriv e (katNormalFormList ts atoms e)`,
     - `regRedList_lang_eq_iff`: `e₁.gsLang = e₂.gsLang ↔ (regRedList atoms e₁).lang = (regRedList atoms e₂).lang`.
4. **Flagship Completeness & Decidability Theorems:**
   - **Guarded-String Completeness (`kozen97_kat_completeness`):**
     `KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang` (for finite test alphabets `T` and arbitrary
     `[DecidableEq A]` action alphabets `A`).
   - **Decidable KAT Equivalence (`decideKATEquivList_iff`, `decideKATEquiv_iff`):**
     verified computable decision procedure for KAT equational equivalence.
   - **Relational Completeness (`kozen97_relational_completeness`):**
     faithful embedding `gsToRel : GSKAT (Atom T) A → RelKAT (GuardedString (Atom T) A)`,
     proving `KATDeriv e₁ e₂ ↔ ∀ (S : Type) ρT ρA, e₁.relEval S ρT ρA = e₂.relEval S ρT ρA`.

## Prior-Art Credits

Prior mechanizations of KAT completeness and automata-based equivalence decision procedures
include Damien Pous's Coq `RelationAlgebra` library and the Isabelle/HOL `KAT_and_DRA` entry
by Armstrong, Gomes, and Struth. The self-contained Lean 4 proof below combines Antimirov
partial-derivative NFAs, powerset and reachable-product matrix bisimulations, and the
`Atom × Atom` guarded-string matrix reduction.
-/

namespace PNP.Kozen97KATCompletenessCore

open PNP.Kozen97KATAlgebraAndGuardedCore

universe u v w

/-! ## Section 1: Kozen (1994) Deductive System `KADeriv`, Finite Automata, and Completeness -/

/-- Kozen's (1994) finite quasi-equational deductive system for Kleene algebra. -/
inductive KADeriv {Γ : Type u} : KARegExp Γ → KARegExp Γ → Prop where
  | refl (e : KARegExp Γ) : KADeriv e e
  | symm {e₁ e₂} : KADeriv e₁ e₂ → KADeriv e₂ e₁
  | trans {e₁ e₂ e₃} : KADeriv e₁ e₂ → KADeriv e₂ e₃ → KADeriv e₁ e₃
  | add_congr {a₁ a₂ b₁ b₂} : KADeriv a₁ a₂ → KADeriv b₁ b₂ →
      KADeriv (.add a₁ b₁) (.add a₂ b₂)
  | mul_congr {a₁ a₂ b₁ b₂} : KADeriv a₁ a₂ → KADeriv b₁ b₂ →
      KADeriv (.mul a₁ b₁) (.mul a₂ b₂)
  | star_congr {a₁ a₂} : KADeriv a₁ a₂ → KADeriv (.star a₁) (.star a₂)
  | add_assoc (a b c) : KADeriv (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : KADeriv (.add a b) (.add b a)
  | add_zero (a) : KADeriv (.add a .zero) a
  | add_idem (a) : KADeriv (.add a a) a
  | mul_assoc (a b c) : KADeriv (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a) : KADeriv (.mul .one a) a
  | mul_one (a) : KADeriv (.mul a .one) a
  | zero_mul (a) : KADeriv (.mul .zero a) .zero
  | mul_zero (a) : KADeriv (.mul a .zero) .zero
  | left_distrib (a b c) : KADeriv (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | right_distrib (a b c) : KADeriv (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  | star_unfold_left (a) :
      KADeriv (.add (.add .one (.mul a (.star a))) (.star a)) (.star a)
  | star_unfold_right (a) :
      KADeriv (.add (.add .one (.mul (.star a) a)) (.star a)) (.star a)
  | star_ind_left {a b x} :
      KADeriv (.add (.add b (.mul a x)) x) x →
      KADeriv (.add (.mul (.star a) b) x) x
  | star_ind_right {a b x} :
      KADeriv (.add (.add b (.mul x a)) x) x →
      KADeriv (.add (.mul b (.star a)) x) x

/-- Soundness of `KADeriv` in every Kleene algebra `K`. -/
theorem kaDeriv_sound {Γ : Type u} {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) {e₁ e₂ : KARegExp Γ} (h : KADeriv e₁ e₂) :
    e₁.evalKA σ = e₂.evalKA σ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp [KARegExp.evalKA, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp [KARegExp.evalKA, ih₁, ih₂]
  | star_congr _ ih => simp [KARegExp.evalKA, ih]
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | add_comm _ _ => exact add_comm _ _
  | add_zero _ => exact add_zero _
  | add_idem _ => exact KleeneAlg.add_idem _
  | mul_assoc _ _ _ => exact mul_assoc _ _ _
  | one_mul _ => exact one_mul _
  | mul_one _ => exact mul_one _
  | zero_mul _ => exact zero_mul _
  | mul_zero _ => exact mul_zero _
  | left_distrib _ _ _ => exact left_distrib _ _ _
  | right_distrib _ _ _ => exact right_distrib _ _ _
  | star_unfold_left a => exact KleeneAlg.star_unfold_left (a.evalKA σ)
  | star_unfold_right a => exact KleeneAlg.star_unfold_right (a.evalKA σ)
  | star_ind_left _ ih => exact KleeneAlg.star_ind_left _ _ _ ih
  | star_ind_right _ ih => exact KleeneAlg.star_ind_right _ _ _ ih

/-- Setoid induced by `KADeriv` on `KARegExp Γ`. -/
def kaSetoid (Γ : Type u) : Setoid (KARegExp Γ) where
  r := KADeriv
  iseqv := ⟨KADeriv.refl, KADeriv.symm, KADeriv.trans⟩

/-- Free Kleene algebra quotient `KAQuot Γ := KARegExp Γ / KADeriv`. -/
def KAQuot (Γ : Type u) : Type u := Quotient (kaSetoid Γ)

namespace KAQuot

variable {Γ : Type u}

/-- Canonical projection from `KARegExp Γ` to `KAQuot Γ`. -/
def mk (e : KARegExp Γ) : KAQuot Γ := Quotient.mk (kaSetoid Γ) e

instance : Zero (KAQuot Γ) := ⟨mk .zero⟩
instance : One (KAQuot Γ) := ⟨mk .one⟩

instance : Add (KAQuot Γ) :=
  ⟨Quotient.lift₂ (fun a b => mk (.add a b))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (KADeriv.add_congr h₁ h₂)⟩

instance : Mul (KAQuot Γ) :=
  ⟨Quotient.lift₂ (fun a b => mk (.mul a b))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (KADeriv.mul_congr h₁ h₂)⟩

/-- Kleene star on `KAQuot Γ`. -/
def star : KAQuot Γ → KAQuot Γ :=
  Quotient.lift (fun a => mk (.star a))
    fun _ _ h => Quotient.sound (KADeriv.star_congr h)

instance : Semiring (KAQuot Γ) where
  add_assoc := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KADeriv.add_assoc a b c)
  zero_add := Quotient.ind fun a =>
    Quotient.sound (KADeriv.trans (KADeriv.add_comm .zero a) (KADeriv.add_zero a))
  add_zero := Quotient.ind fun a => Quotient.sound (KADeriv.add_zero a)
  add_comm := Quotient.ind₂ fun a b => Quotient.sound (KADeriv.add_comm a b)
  nsmul := nsmulRec
  mul_assoc := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KADeriv.mul_assoc a b c)
  zero_mul := Quotient.ind fun a => Quotient.sound (KADeriv.zero_mul a)
  mul_zero := Quotient.ind fun a => Quotient.sound (KADeriv.mul_zero a)
  one_mul := Quotient.ind fun a => Quotient.sound (KADeriv.one_mul a)
  mul_one := Quotient.ind fun a => Quotient.sound (KADeriv.mul_one a)
  left_distrib := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KADeriv.left_distrib a b c)
  right_distrib := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KADeriv.right_distrib a b c)

instance : KleeneAlg (KAQuot Γ) where
  add_idem := Quotient.ind fun a => Quotient.sound (KADeriv.add_idem a)
  kstar := star
  star_unfold_left := Quotient.ind fun a => Quotient.sound (KADeriv.star_unfold_left a)
  star_unfold_right := Quotient.ind fun a => Quotient.sound (KADeriv.star_unfold_right a)
  star_ind_left := Quotient.ind fun _ => Quotient.ind₂ fun _ _ h =>
    Quotient.sound (KADeriv.star_ind_left (Quotient.exact h))
  star_ind_right := Quotient.ind fun _ => Quotient.ind₂ fun _ _ h =>
    Quotient.sound (KADeriv.star_ind_right (Quotient.exact h))

/-- Evaluating `e` in `KAQuot Γ` under `fun a => mk (.sym a)` recovers `mk e`. -/
theorem evalKA_mk (e : KARegExp Γ) :
    e.evalKA (fun a => mk (.sym a)) = mk e := by
  induction e with
  | zero => rfl
  | one => rfl
  | sym a => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [KARegExp.evalKA, ih₁, ih₂]; rfl
  | mul e₁ e₂ ih₁ ih₂ => simp [KARegExp.evalKA, ih₁, ih₂]; rfl
  | star e ih => simp [KARegExp.evalKA, ih]; rfl

end KAQuot

/-- Finite `ε`-free NFA over alphabet `Γ` with state type `Q`. -/
structure FiniteNFA (Γ : Type u) (Q : Type v) where
  -- Initial state.
  init : Q
  -- Nondeterministic transition relation as a finite successor set.
  step : Q → Γ → Finset Q
  -- Accepting predicate.
  accept : Q → Bool

namespace FiniteNFA

variable {Γ : Type u} [Fintype Γ] [DecidableEq Γ] {Q : Type v} [Fintype Q] [DecidableEq Q]

/-- Transition matrix of a finite NFA in any Kleene algebra `K`. -/
def transMat {K : Type w} [Semiring K] (σ : Γ → K) (N : FiniteNFA Γ Q) : FMat Q K :=
  ⟨fun q q' => ∑ a : Γ, if q' ∈ N.step q a then σ a else 0⟩

/-- Acceptance column vector of a finite NFA in any `Semiring K`. -/
def accVec {K : Type w} [Semiring K] (N : FiniteNFA Γ Q) (q : Q) : K :=
  if N.accept q then 1 else 0

/-- Algebraic state-solution vector `(M⋆ * accVec) q` of a finite NFA in any `KleeneAlg K`. -/
noncomputable def stateVal {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (N : FiniteNFA Γ Q) (q : Q) : K :=
  ∑ q' : Q, ((N.transMat σ)⋆).entry q q' * N.accVec q'

/-- Algebraic value of a finite NFA at its initial state. -/
noncomputable def val {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (N : FiniteNFA Γ Q) : K :=
  N.stateVal σ N.init

omit [DecidableEq Γ] in
/-- Left unfold equation for `stateVal`: `stateVal q = accVec q + ∑ a, σ a * ∑ q' ∈ step q a, stateVal q'`. -/
theorem stateVal_unfold {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (N : FiniteNFA Γ Q) (q : Q) :
    N.stateVal σ q =
      N.accVec q + ∑ a : Γ, σ a * ∑ q' ∈ N.step q a, N.stateVal σ q' := by
  have hmat_eq : (1 + N.transMat σ * (N.transMat σ)⋆) = (N.transMat σ)⋆ :=
    kstar_unfold_left_eq (N.transMat σ)
  have h1 : N.stateVal σ q =
      N.accVec q + ∑ r : Q, (N.transMat σ).entry q r * N.stateVal σ r := by
    unfold stateVal
    calc
      (∑ q' : Q, ((N.transMat σ)⋆).entry q q' * N.accVec q')
          = ∑ q' : Q, (1 + N.transMat σ * (N.transMat σ)⋆).entry q q' * N.accVec q' := by
            rw [hmat_eq]
      _ = (∑ q' : Q, (if q = q' then (1 : K) else 0) * N.accVec q') +
          ∑ q' : Q, (∑ r : Q, (N.transMat σ).entry q r * ((N.transMat σ)⋆).entry r q') *
            N.accVec q' := by
            simp only [FMat.add_entry, FMat.one_entry, FMat.mul_entry, right_distrib,
                       Finset.sum_add_distrib]
      _ = N.accVec q +
          ∑ r : Q, (N.transMat σ).entry q r *
            ∑ q' : Q, ((N.transMat σ)⋆).entry r q' * N.accVec q' := by
            congr 1
            · simp
            · simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
  rw [h1]
  congr 1
  simp only [transMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul, Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun r : Q => r ∈ N.step q a)) = N.step q a := by
    ext r; simp
  rw [hfilt]

end FiniteNFA

/-- Finite DFA over alphabet `Γ` with state type `Q`. -/
structure FiniteDFA (Γ : Type u) (Q : Type v) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → Γ → Q
  -- Accepting predicate.
  accept : Q → Bool

namespace FiniteDFA

/-- Multi-step DFA execution from state `q` on word `w`. -/
def runFrom {Γ : Type u} {Q : Type v} (D : FiniteDFA Γ Q) : Q → List Γ → Q
  | q, [] => q
  | q, a :: w => D.runFrom (D.step q a) w

/-- Multi-step DFA execution from `D.start`. -/
def run {Γ : Type u} {Q : Type v} (D : FiniteDFA Γ Q) (w : List Γ) : Q :=
  D.runFrom D.start w

/-- `runFrom` on `w₁ ++ w₂`. -/
theorem runFrom_append {Γ : Type u} {Q : Type v} (D : FiniteDFA Γ Q) (q : Q) (w₁ w₂ : List Γ) :
    D.runFrom q (w₁ ++ w₂) = D.runFrom (D.runFrom q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a w₁ ih => exact ih (D.step q a)

/-- Formal language accepted by `D`. -/
def lang {Γ : Type u} {Q : Type v} (D : FiniteDFA Γ Q) : Set (List Γ) :=
  { w | D.accept (D.run w) = true }

variable {Γ : Type u} [Fintype Γ] [DecidableEq Γ] {Q : Type v} [Fintype Q] [DecidableEq Q]

/-- Transition matrix of a DFA in any Kleene algebra `K`. -/
def transMat {K : Type w} [Semiring K] (σ : Γ → K) (D : FiniteDFA Γ Q) : FMat Q K :=
  ⟨fun q q' => ∑ a : Γ, if D.step q a = q' then σ a else 0⟩

/-- Acceptance vector of a DFA. -/
def accVec {K : Type w} [Semiring K] (D : FiniteDFA Γ Q) (q : Q) : K :=
  if D.accept q then 1 else 0

/-- Algebraic value of a DFA in any `KleeneAlg K`. -/
noncomputable def val {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (D : FiniteDFA Γ Q) : K :=
  ∑ q' : Q, ((D.transMat σ)⋆).entry D.start q' * D.accVec q'

end FiniteDFA

/-- Antimirov `ε`-free NFA built from `closureList e`. -/
def antimirovNFA {Γ : Type u} [DecidableEq Γ] (e : KARegExp Γ) :
    FiniteNFA Γ { x : KARegExp Γ // x ∈ (KARegExp.closureList e).toFinset } where
  init := ⟨e, List.mem_toFinset.mpr (KARegExp.mem_closureList_self e)⟩
  step q a :=
    Finset.univ.filter fun q' => q'.val ∈ KARegExp.pderivList q.val a
  accept q := q.val.nullable

/-- One-step Antimirov unfold operator with right multiplier `r : K`. -/
def unfoldStepR {Γ : Type u} [Fintype Γ] [DecidableEq Γ] {K : Type v} [Semiring K]
    (σ : Γ → K) (r : K) (f : KARegExp Γ → K) (x : KARegExp Γ) : K :=
  (if x.nullable then r else 0) +
    ∑ a : Γ, σ a * ∑ d ∈ (KARegExp.pderivList x a).toFinset, f d

/-- Structural lower bound for Antimirov partial derivatives in any `KleeneAlg K`:
if `f` is a post-fixpoint of `unfoldStepR σ r` on `closureList e` and `unfoldStepR σ r f e ≤ₖ c`,
then `e.evalKA σ * r ≤ₖ c`. -/
theorem evalKA_mul_le_of_unfoldStepR {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {K : Type v} [Semiring K] [KleeneAlg K] (σ : Γ → K) (e : KARegExp Γ) :
    ∀ (f : KARegExp Γ → K) (r c : K),
      (∀ x ∈ KARegExp.closureList e, unfoldStepR σ r f x ≤ₖ f x) →
      unfoldStepR σ r f e ≤ₖ c →
      e.evalKA σ * r ≤ₖ c := by
  induction e with
  | zero =>
    intro f r c _ _
    simp [KARegExp.evalKA, zero_kleeneLE]
  | one =>
    intro f r c _ htop
    simpa [KARegExp.evalKA, unfoldStepR, KARegExp.nullable] using
      kleeneLE_trans (kleeneLE_add_left r _) htop
  | sym b =>
    intro f r c hcl htop
    have h1 : r ≤ₖ f .one := by
      have h := hcl .one (by simp [KARegExp.closureList])
      exact kleeneLE_trans (kleeneLE_add_left r _) (by simpa [unfoldStepR, KARegExp.nullable] using h)
    calc
      σ b * r ≤ₖ σ b * f .one := mul_kleeneLE_mul_left (σ b) h1
      _ ≤ₖ ∑ a : Γ, σ a * ∑ d ∈ (KARegExp.pderivList (.sym b) a).toFinset, f d := by
          have := le_finset_sum (Finset.univ : Finset Γ)
            (fun a => σ a * ∑ d ∈ (KARegExp.pderivList (.sym b) a).toFinset, f d)
            (Finset.mem_univ b)
          simpa [KARegExp.pderivList] using this
      _ ≤ₖ unfoldStepR σ r f (.sym b) := kleeneLE_add_right _ _
      _ ≤ₖ c := htop
  | add e₁ e₂ ih₁ ih₂ =>
    intro f r c hcl htop
    have hsub : ∀ x y : KARegExp Γ, unfoldStepR σ r f x ≤ₖ unfoldStepR σ r f (.add x y) ∧
        unfoldStepR σ r f y ≤ₖ unfoldStepR σ r f (.add x y) := by
      intro x y
      constructor
      · refine add_kleeneLE_add ?_ (finset_sum_kleeneLE_sum Finset.univ _ _ fun a _ =>
          mul_kleeneLE_mul_left (σ a) (finset_sum_kleeneLE _ _ _ fun d hd =>
            le_finset_sum _ _ (by
              simp only [KARegExp.pderivList, List.toFinset_append, Finset.mem_union]
              exact Or.inl hd)))
        by_cases hx : x.nullable = true
        · simp [hx, KARegExp.nullable, kleeneLE_refl]
        · simp [hx, zero_kleeneLE]
      · refine add_kleeneLE_add ?_ (finset_sum_kleeneLE_sum Finset.univ _ _ fun a _ =>
          mul_kleeneLE_mul_left (σ a) (finset_sum_kleeneLE _ _ _ fun d hd =>
            le_finset_sum _ _ (by
              simp only [KARegExp.pderivList, List.toFinset_append, Finset.mem_union]
              exact Or.inr hd)))
        by_cases hy : y.nullable = true
        · simp [hy, KARegExp.nullable, kleeneLE_refl]
        · simp [hy, zero_kleeneLE]
    have h1 := ih₁ f r c (fun x hx => hcl x (by simp [KARegExp.closureList, hx]))
      (kleeneLE_trans (hsub e₁ e₂).1 htop)
    have h2 := ih₂ f r c (fun x hx => hcl x (by simp [KARegExp.closureList, hx]))
      (kleeneLE_trans (hsub e₁ e₂).2 htop)
    simpa [KARegExp.evalKA, right_distrib] using add_kleeneLE h1 h2
  | mul e₁ e₂ ih₁ ih₂ =>
    intro f r c hcl htop
    have h₂ : e₂.evalKA σ * r ≤ₖ unfoldStepR σ r f e₂ :=
      ih₂ f r (unfoldStepR σ r f e₂)
        (fun x hx => hcl x (by simp [KARegExp.closureList, hx]))
        (kleeneLE_refl _)
    let g : KARegExp Γ → K := fun x => f (x.mul e₂)
    let r' : K := e₂.evalKA σ * r
    have hstep : ∀ x : KARegExp Γ, unfoldStepR σ r' g x ≤ₖ unfoldStepR σ r f (x.mul e₂) := by
      intro x
      refine add_kleeneLE ?_ ?_
      · by_cases hx : x.nullable = true
        · simp only [hx, ↓reduceIte]
          refine kleeneLE_trans h₂ ?_
          refine add_kleeneLE_add ?_ (finset_sum_kleeneLE_sum Finset.univ _ _ fun a _ =>
            mul_kleeneLE_mul_left (σ a) (finset_sum_kleeneLE _ _ _ fun d hd =>
              le_finset_sum _ _ (by
                simp only [KARegExp.pderivList, hx, ↓reduceIte, List.toFinset_append,
                           Finset.mem_union]
                exact Or.inr hd)))
          simp [KARegExp.nullable, hx, kleeneLE_refl]
        · simp [hx, zero_kleeneLE]
      · refine kleeneLE_trans ?_ (kleeneLE_add_right _ _)
        apply finset_sum_kleeneLE_sum Finset.univ
        intro a _
        apply mul_kleeneLE_mul_left (σ a)
        apply finset_sum_kleeneLE
        intro d hd
        exact le_finset_sum (KARegExp.pderivList (x.mul e₂) a).toFinset f (by
          simp only [KARegExp.pderivList, List.toFinset_append, Finset.mem_union,
                     List.mem_toFinset, List.mem_map] at hd ⊢
          exact Or.inl ⟨d, hd, rfl⟩)
    have h₁ : e₁.evalKA σ * r' ≤ₖ c :=
      ih₁ g r' c
        (fun x hx => kleeneLE_trans (hstep x)
          (hcl (x.mul e₂) (by simp only [KARegExp.closureList, List.mem_append, List.mem_map]
                              exact Or.inl ⟨x, hx, rfl⟩)))
        (kleeneLE_trans (hstep e₁) htop)
    simpa [KARegExp.evalKA, r', mul_assoc] using h₁
  | star e ih =>
    intro f r c hcl htop
    let u : K := unfoldStepR σ r f (.star e)
    let g : KARegExp Γ → K := fun x => f (x.mul (.star e))
    have hstep : ∀ x : KARegExp Γ, unfoldStepR σ u g x ≤ₖ unfoldStepR σ r f (x.mul (.star e)) := by
      intro x
      refine add_kleeneLE ?_ ?_
      · by_cases hx : x.nullable = true
        · simp only [hx, ↓reduceIte, u, unfoldStepR, KARegExp.nullable, Bool.and_true]
          refine add_kleeneLE_add (kleeneLE_refl r) (finset_sum_kleeneLE_sum Finset.univ _ _ fun a _ =>
            mul_kleeneLE_mul_left (σ a) (finset_sum_kleeneLE _ _ _ fun d hd =>
              le_finset_sum (KARegExp.pderivList (x.mul (.star e)) a).toFinset f (by
                simp only [KARegExp.pderivList, hx, ↓reduceIte, List.toFinset_append,
                           Finset.mem_union]
                exact Or.inr hd)))
        · simp [hx, zero_kleeneLE]
      · refine kleeneLE_trans ?_ (kleeneLE_add_right _ _)
        apply finset_sum_kleeneLE_sum Finset.univ
        intro a _
        apply mul_kleeneLE_mul_left (σ a)
        apply finset_sum_kleeneLE
        intro d hd
        exact le_finset_sum (KARegExp.pderivList (x.mul (.star e)) a).toFinset f (by
          simp only [KARegExp.pderivList, List.toFinset_append, Finset.mem_union,
                     List.mem_toFinset, List.mem_map] at hd ⊢
          exact Or.inl ⟨d, hd, rfl⟩)
    have htop_e : unfoldStepR σ u g e ≤ₖ u := by
      refine add_kleeneLE ?_ ?_
      · by_cases he : e.nullable = true
        · simp [he, kleeneLE_refl]
        · simp [he, zero_kleeneLE]
      · refine kleeneLE_trans ?_ (kleeneLE_add_right _ _)
        apply finset_sum_kleeneLE_sum Finset.univ
        intro a _
        apply mul_kleeneLE_mul_left (σ a)
        apply finset_sum_kleeneLE
        intro d hd
        exact le_finset_sum (KARegExp.pderivList (.star e) a).toFinset f (by
          simp only [KARegExp.pderivList, List.mem_toFinset, List.mem_map] at hd ⊢
          exact ⟨d, hd, rfl⟩)
    have he_u : e.evalKA σ * u ≤ₖ u :=
      ih g u u
        (fun x hx => kleeneLE_trans (hstep x)
          (hcl (x.mul (.star e)) (by simp only [KARegExp.closureList, List.mem_cons, List.mem_map]
                                     exact Or.inr ⟨x, hx, rfl⟩)))
        htop_e
    have hr_u : r ≤ₖ u := by
      simpa [u, unfoldStepR, KARegExp.nullable] using kleeneLE_add_left r _
    have hstar : (e.evalKA σ)⋆ * r ≤ₖ u :=
      KleeneAlg.star_ind_left (e.evalKA σ) r u (add_kleeneLE hr_u he_u)
    exact kleeneLE_trans hstar htop

/-- Algebraic equivalence of `e.evalKA σ` and `(antimirovNFA e).val σ` in every `KleeneAlg K`. -/
theorem antimirovNFA_val_eq {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {K : Type v} [Semiring K] [KleeneAlg K] (σ : Γ → K) (e : KARegExp Γ) :
    (antimirovNFA e).val σ = e.evalKA σ := by
  have hle : (antimirovNFA e).val σ ≤ₖ e.evalKA σ := by
    have hall : ∀ q : { x : KARegExp Γ // x ∈ (KARegExp.closureList e).toFinset },
        (antimirovNFA e).stateVal σ q ≤ₖ q.val.evalKA σ := by
      apply FMat.fmat_vec_ind_left ((antimirovNFA e).transMat σ)
        ((antimirovNFA e).accVec) (fun q => q.val.evalKA σ)
      intro q
      have heq := KARegExp.evalKA_eq_null_add_pderiv σ q.val
      rw [heq]
      refine add_kleeneLE_add (kleeneLE_refl _) ?_
      simp only [FiniteNFA.transMat, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply finset_sum_kleeneLE_sum
      intro a _
      rw [KARegExp.list_sum_evalKA_eq_toFinset_sum, Finset.mul_sum]
      apply finset_sum_kleeneLE
      intro q' _
      split_ifs with hmem
      · have hsub : q'.val ∈ (KARegExp.pderivList q.val a).toFinset :=
          List.mem_toFinset.mpr (by simpa [antimirovNFA] using hmem)
        exact le_finset_sum (KARegExp.pderivList q.val a).toFinset
          (fun d => σ a * d.evalKA σ) hsub
      · simp [zero_kleeneLE]
    exact hall (antimirovNFA e).init
  have hge : e.evalKA σ ≤ₖ (antimirovNFA e).val σ := by
    let f : KARegExp Γ → K := fun x =>
      if hx : x ∈ KARegExp.closureList e then
        (antimirovNFA e).stateVal σ ⟨x, List.mem_toFinset.mpr hx⟩
      else 0
    have hcl : ∀ x ∈ KARegExp.closureList e, unfoldStepR σ (1 : K) f x ≤ₖ f x := by
      intro x hx
      have hxf : x ∈ (KARegExp.closureList e).toFinset := List.mem_toFinset.mpr hx
      have hunf := (antimirovNFA e).stateVal_unfold σ ⟨x, hxf⟩
      have hfx : f x = (antimirovNFA e).stateVal σ ⟨x, hxf⟩ := by simp [f, hx]
      rw [hfx, hunf]
      refine add_kleeneLE_add (kleeneLE_refl _) (finset_sum_kleeneLE_sum Finset.univ _ _ fun a _ =>
        mul_kleeneLE_mul_left (σ a) ?_)
      apply finset_sum_kleeneLE
      intro d hd
      have hdp : d ∈ KARegExp.pderivList x a := List.mem_toFinset.mp hd
      have hdx : d ∈ KARegExp.closureList e :=
        KARegExp.pderivList_mem_closureList e x hx a d hdp
      have hdcl : d ∈ (KARegExp.closureList e).toFinset := List.mem_toFinset.mpr hdx
      have hstep_mem : (⟨d, hdcl⟩ : { y // y ∈ (KARegExp.closureList e).toFinset }) ∈
          (antimirovNFA e).step ⟨x, hxf⟩ a := by
        simp [antimirovNFA, hdp]
      have hfd : f d = (antimirovNFA e).stateVal σ ⟨d, hdcl⟩ := by simp [f, hdx]
      rw [hfd]
      exact le_finset_sum _ _ hstep_mem
    have hres := evalKA_mul_le_of_unfoldStepR σ e f 1 ((antimirovNFA e).val σ) hcl
      (by
        have h0 := hcl e (KARegExp.mem_closureList_self e)
        simpa [f, FiniteNFA.val, antimirovNFA, KARegExp.mem_closureList_self] using h0)
    simpa using hres
  exact kleeneLE_antisymm hle hge

/-! ### Powerset Determinization, Reachable-Product Bisimulation, and KA Completeness -/

/-- Powerset determinization of a finite NFA `N` into a `FiniteDFA Γ (Finset Q)`. -/
noncomputable def nfaToDFA {Γ : Type u} {Q : Type v} [DecidableEq Q] (N : FiniteNFA Γ Q) :
    FiniteDFA Γ (Finset Q) where
  start := {N.init}
  step S a := S.biUnion (fun q => N.step q a)
  accept S := S.toList.any N.accept

/-- Powerset DFA preserves algebraic Kleene-algebra value in every `KleeneAlg K` via the
subset-membership bisimulation matrix `X_{S, q} = (if q ∈ S then 1 else 0)`. -/
theorem nfaToDFA_val_eq {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {Q : Type v} [Fintype Q] [DecidableEq Q]
    {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (N : FiniteNFA Γ Q) :
    (nfaToDFA N).val σ = N.val σ := by
  let D := nfaToDFA N
  let X : Finset Q → Q → K := fun S q => if q ∈ S then 1 else 0
  have hcomm : ∀ (S : Finset Q) (q' : Q),
      (∑ T : Finset Q, (D.transMat σ).entry S T * X T q') =
      ∑ q : Q, X S q * (N.transMat σ).entry q q' := by
    intro S q'
    have hL : (∑ T : Finset Q, (D.transMat σ).entry S T * X T q') =
        ∑ a : Γ, if q' ∈ D.step S a then σ a else 0 := by
      simp only [FiniteDFA.transMat, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      calc
        (∑ T : Finset Q, (if D.step S a = T then σ a else 0) * X T q')
            = ∑ T : Finset Q, if T = D.step S a then σ a * X T q' else 0 := by
              apply Finset.sum_congr rfl
              intro T _
              by_cases h : T = D.step S a
              · subst h; simp
              · simp [h, Ne.symm h]
        _ = σ a * X (D.step S a) q' := by simp
        _ = if q' ∈ D.step S a then σ a else 0 := by
              by_cases h : q' ∈ D.step S a <;> simp [X, h]
    have hR : (∑ q : Q, X S q * (N.transMat σ).entry q q') =
        ∑ a : Γ, ∑ q ∈ S, if q' ∈ N.step q a then σ a else 0 := by
      simp only [FiniteNFA.transMat, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [X, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun q : Q => q ∈ S) = S := by ext q; simp
      rw [hf]
    rw [hL, hR]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hmem : q' ∈ D.step S a
    · simp only [hmem, ↓reduceIte]
      have hex : ∃ q ∈ S, q' ∈ N.step q a := Finset.mem_biUnion.mp hmem
      obtain ⟨q₀, hq₀S, hq₀⟩ := hex
      refine kleeneLE_antisymm ?_ ?_
      · have hle := le_finset_sum S (fun q => if q' ∈ N.step q a then σ a else 0) hq₀S
        simpa [hq₀] using hle
      · apply finset_sum_kleeneLE
        intro q _
        split_ifs
        · exact kleeneLE_refl _
        · exact zero_kleeneLE _
    · simp only [hmem, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro q hqS
      have hnot : q' ∉ N.step q a := fun hc => hmem (Finset.mem_biUnion.mpr ⟨q, hqS, hc⟩)
      simp [hnot]
  have hacc : ∀ S : Finset Q, (∑ q : Q, X S q * N.accVec q) = D.accVec S := by
    intro S
    have h1 : (∑ q : Q, X S q * N.accVec q) = ∑ q ∈ S, N.accVec q := by
      simp only [X, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun q : Q => q ∈ S) = S := by ext q; simp
      rw [hf]
    rw [h1]
    by_cases hex : ∃ q ∈ S, N.accept q = true
    · obtain ⟨q₀, hq₀S, hq₀⟩ := hex
      have hd : D.accept S = true := by
        simp only [D, nfaToDFA, List.any_eq_true, Finset.mem_toList]
        exact ⟨q₀, hq₀S, hq₀⟩
      simp only [FiniteDFA.accVec, hd, ↓reduceIte]
      refine kleeneLE_antisymm ?_ ?_
      · apply finset_sum_kleeneLE
        intro q _
        simp only [FiniteNFA.accVec]
        split_ifs
        · exact kleeneLE_refl _
        · exact zero_kleeneLE _
      · have hle := le_finset_sum S (N.accVec (K := K)) hq₀S
        simpa [FiniteNFA.accVec, hq₀] using hle
    · push Not at hex
      have hd : D.accept S = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        simp only [D, nfaToDFA, List.any_eq_true, Finset.mem_toList] at htrue
        obtain ⟨q, hqS, hacc⟩ := htrue
        exact hex q hqS hacc
      simp only [FiniteDFA.accVec, hd, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro q hqS
      have hf : N.accept q = false := Bool.eq_false_iff.mpr (hex q hqS)
      simp [FiniteNFA.accVec, hf]
  have hbisim := FMat.fmat_bisim (D.transMat σ) (N.transMat σ) X hcomm
  unfold FiniteDFA.val FiniteNFA.val FiniteNFA.stateVal
  calc
    (∑ T : Finset Q, ((D.transMat σ)⋆).entry D.start T * D.accVec T)
        = ∑ T : Finset Q, ((D.transMat σ)⋆).entry D.start T * (∑ q : Q, X T q * N.accVec q) := by
          apply Finset.sum_congr rfl; intro T _; rw [hacc T]
    _ = ∑ q : Q, (∑ T : Finset Q, ((D.transMat σ)⋆).entry D.start T * X T q) * N.accVec q := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ q : Q, (∑ q' : Q, X D.start q' * ((N.transMat σ)⋆).entry q' q) * N.accVec q := by
          apply Finset.sum_congr rfl; intro q _; rw [hbisim D.start q]
    _ = ∑ q : Q, ((N.transMat σ)⋆).entry N.init q * N.accVec q := by
          apply Finset.sum_congr rfl
          intro q _
          have hinit : (∑ q' : Q, X D.start q' * ((N.transMat σ)⋆).entry q' q) =
              ((N.transMat σ)⋆).entry N.init q := by
            simp [D, nfaToDFA, X]
          rw [hinit]

/-- The powerset DFA of `antimirovNFA e` accepts exactly `e.lang`. -/
theorem antimirovDFA_lang {Γ : Type u} [Fintype Γ] [DecidableEq Γ] (e : KARegExp Γ) :
    (nfaToDFA (antimirovNFA e)).lang = e.lang := by
  let N := antimirovNFA e
  let D := nfaToDFA N
  have hrun : ∀ (w : List Γ) (S : Finset { x : KARegExp Γ // x ∈ (KARegExp.closureList e).toFinset }),
      D.accept (D.runFrom S w) = true ↔ ∃ q ∈ S, w ∈ q.val.lang := by
    intro w
    induction w with
    | nil =>
      intro S
      simp only [FiniteDFA.runFrom, D, nfaToDFA, List.any_eq_true, Finset.mem_toList]
      constructor
      · rintro ⟨q, hqS, hacc⟩
        exact ⟨q, hqS, (KARegExp.nullable_iff_nil_mem_lang q.val).mp hacc⟩
      · rintro ⟨q, hqS, hnil⟩
        exact ⟨q, hqS, (KARegExp.nullable_iff_nil_mem_lang q.val).mpr hnil⟩
    | cons a w ih =>
      intro S
      simp only [FiniteDFA.runFrom, ih]
      constructor
      · rintro ⟨q', hq', hw⟩
        simp only [D, nfaToDFA, Finset.mem_biUnion] at hq'
        obtain ⟨q, hqS, hstep⟩ := hq'
        have hpd : q'.val ∈ KARegExp.pderivList q.val a := by simpa [N, antimirovNFA] using hstep
        exact ⟨q, hqS, (KARegExp.cons_mem_lang_iff_pderivList q.val a w).mpr ⟨q'.val, hpd, hw⟩⟩
      · rintro ⟨q, hqS, haw⟩
        obtain ⟨d, hpd, hw⟩ := (KARegExp.cons_mem_lang_iff_pderivList q.val a w).mp haw
        have hdcl : d ∈ (KARegExp.closureList e).toFinset :=
          List.mem_toFinset.mpr
            (KARegExp.pderivList_mem_closureList e q.val (List.mem_toFinset.mp q.property) a d hpd)
        refine ⟨⟨d, hdcl⟩, ?_, hw⟩
        simp only [D, nfaToDFA, Finset.mem_biUnion]
        exact ⟨q, hqS, by simp [N, antimirovNFA, hpd]⟩
  ext w
  change D.accept (D.runFrom {N.init} w) = true ↔ w ∈ e.lang
  rw [hrun w {N.init}]
  simp [N, antimirovNFA]

/-- **Reachable-Product Bisimulation Theorem:** Any two language-equivalent finite DFAs have
identical algebraic value `D₁.val σ = D₂.val σ` in every `KleeneAlg K`. -/
theorem dfa_val_eq_of_lang_eq {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {Q₁ Q₂ : Type v} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {K : Type w} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) (D₁ : FiniteDFA Γ Q₁) (D₂ : FiniteDFA Γ Q₂)
    (hlang : D₁.lang = D₂.lang) :
    D₁.val σ = D₂.val σ := by
  classical
  let R := { p : Q₁ × Q₂ // ∃ w : List Γ, D₁.run w = p.1 ∧ D₂.run w = p.2 }
  let DR : FiniteDFA Γ R :=
    { start := ⟨(D₁.start, D₂.start), [], rfl, rfl⟩
      step := fun r a =>
        ⟨(D₁.step r.val.1 a, D₂.step r.val.2 a), by
          obtain ⟨w, hw₁, hw₂⟩ := r.property
          refine ⟨w ++ [a], ?_, ?_⟩
          · simp [FiniteDFA.run, FiniteDFA.runFrom_append, ← hw₁, FiniteDFA.runFrom]
          · simp [FiniteDFA.run, FiniteDFA.runFrom_append, ← hw₂, FiniteDFA.runFrom]⟩
      accept := fun r => D₁.accept r.val.1 }
  have hacc_eq : ∀ r : R, D₁.accept r.val.1 = D₂.accept r.val.2 := by
    intro r
    obtain ⟨w, hw₁, hw₂⟩ := r.property
    apply Bool.eq_iff_iff.mpr
    have hm : w ∈ D₁.lang ↔ w ∈ D₂.lang := by rw [hlang]
    unfold FiniteDFA.lang at hm
    simpa [hw₁, hw₂] using hm
  have hproj : ∀ {Q : Type v} [Fintype Q] [DecidableEq Q] (D : FiniteDFA Γ Q)
      (π : R → Q) (hstart : π DR.start = D.start)
      (hstep : ∀ r a, π (DR.step r a) = D.step (π r) a)
      (hacc : ∀ r, DR.accept r = D.accept (π r)),
      DR.val σ = D.val σ := by
    intro Q _ _ D π hstart hstep hacc
    let H : R → Q → K := fun r q => if π r = q then 1 else 0
    have hcomm : ∀ (r : R) (q : Q),
        (∑ r' : R, (DR.transMat σ).entry r r' * H r' q) =
        ∑ q' : Q, H r q' * (D.transMat σ).entry q' q := by
      intro r q
      have hL : (∑ r' : R, (DR.transMat σ).entry r r' * H r' q) =
          ∑ a : Γ, if D.step (π r) a = q then σ a else 0 := by
        simp only [FiniteDFA.transMat, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        calc
          (∑ r' : R, (if DR.step r a = r' then σ a else 0) * H r' q)
              = ∑ r' : R, if r' = DR.step r a then σ a * H r' q else 0 := by
                apply Finset.sum_congr rfl
                intro r' _
                by_cases h : r' = DR.step r a
                · subst h; simp
                · simp [h, Ne.symm h]
          _ = σ a * H (DR.step r a) q := by
                rw [Finset.sum_eq_single (DR.step r a)]
                · simp
                · intro r' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = if D.step (π r) a = q then σ a else 0 := by
                simp only [H, hstep r a]
                split_ifs <;> simp
      have hR : (∑ q' : Q, H r q' * (D.transMat σ).entry q' q) =
          (D.transMat σ).entry (π r) q := by
        simp [H]
      rw [hL, hR]
      rfl
    have hbisim := FMat.fmat_bisim (DR.transMat σ) (D.transMat σ) H hcomm
    unfold FiniteDFA.val
    calc
      (∑ r' : R, ((DR.transMat σ)⋆).entry DR.start r' * DR.accVec r')
          = ∑ r' : R, ((DR.transMat σ)⋆).entry DR.start r' * (∑ q : Q, H r' q * D.accVec q) := by
            apply Finset.sum_congr rfl
            intro r' _
            congr 1
            rw [Finset.sum_eq_single (π r')]
            · simp [H, FiniteDFA.accVec, hacc r']
            · intro q _ hne; simp [H, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ q : Q, (∑ r' : R, ((DR.transMat σ)⋆).entry DR.start r' * H r' q) * D.accVec q := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ q : Q, (∑ q' : Q, H DR.start q' * ((D.transMat σ)⋆).entry q' q) * D.accVec q := by
            apply Finset.sum_congr rfl; intro q _; rw [hbisim DR.start q]
      _ = ∑ q : Q, ((D.transMat σ)⋆).entry D.start q * D.accVec q := by
            apply Finset.sum_congr rfl; intro q _; simp [H, hstart]
  have h1 := hproj D₁ (fun r => r.val.1) rfl (fun _ _ => rfl) (fun _ => rfl)
  have h2 := hproj D₂ (fun r => r.val.2) rfl (fun _ _ => rfl) hacc_eq
  exact h1.symm.trans h2

/-- **Kozen (1994) Completeness Theorem for Kleene Algebra:**
`KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang` for every finite alphabet `Γ`. -/
theorem ka_completeness_theorem {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    (e₁ e₂ : KARegExp Γ) :
    KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang := by
  constructor
  · intro h
    exact congrArg LangKA.carrier (kaDeriv_sound LangKA.singleton h)
  · intro hlang
    have hDlang : (nfaToDFA (antimirovNFA e₁)).lang = (nfaToDFA (antimirovNFA e₂)).lang := by
      rw [antimirovDFA_lang, antimirovDFA_lang, hlang]
    have hq : KAQuot.mk e₁ = KAQuot.mk e₂ := by
      let σ : Γ → KAQuot Γ := fun a => KAQuot.mk (.sym a)
      calc
        KAQuot.mk e₁ = e₁.evalKA σ := (KAQuot.evalKA_mk e₁).symm
        _ = (antimirovNFA e₁).val σ := (antimirovNFA_val_eq σ e₁).symm
        _ = (nfaToDFA (antimirovNFA e₁)).val σ := (nfaToDFA_val_eq σ (antimirovNFA e₁)).symm
        _ = (nfaToDFA (antimirovNFA e₂)).val σ := dfa_val_eq_of_lang_eq σ _ _ hDlang
        _ = (antimirovNFA e₂).val σ := nfaToDFA_val_eq σ (antimirovNFA e₂)
        _ = e₂.evalKA σ := antimirovNFA_val_eq σ e₂
        _ = KAQuot.mk e₂ := KAQuot.evalKA_mk e₂
    exact Quotient.exact hq

/-! ### Computable Bitmask-BFS Equivalence Decider for Kleene Algebra -/

/-- Set bit `i` in a `Nat` bitmask if `i < n`. -/
def bitOfIdx (i : ℕ) : ℕ := 1 <<< i

/-- Bitwise OR fold of a list of indices into a bitmask. -/
def maskOfIndices : List ℕ → ℕ
  | [] => 0
  | i :: is => bitOfIdx i ||| maskOfIndices is

/-- Index of `x` in a list `L` (`L.length` if absent). -/
def findIdxEq {α : Type u} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else findIdxEq x ys + 1

/-- `findIdxEq x L < L.length` whenever `x ∈ L`. -/
theorem findIdxEq_lt {α : Type u} [DecidableEq α] {x : α} {L : List α} (h : x ∈ L) :
    findIdxEq x L < L.length := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [findIdxEq, List.length_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hys
      · exact absurd rfl hxy
      · exact Nat.succ_lt_succ (ih hys)

/-- Element at `findIdxEq x L` equals `x` whenever `x ∈ L`. -/
theorem getElem_findIdxEq {α : Type u} [DecidableEq α] {x : α} {L : List α} (h : x ∈ L) :
    L[findIdxEq x L]'(findIdxEq_lt h) = x := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; simp [findIdxEq]
    · have hys : x ∈ ys := (List.mem_cons.mp h).resolve_left hxy
      simp [findIdxEq, hxy, ih hys]

/-- Bit `j` of `maskOfIndices is` is set iff `j ∈ is`. -/
theorem testBit_maskOfIndices (is : List ℕ) (j : ℕ) :
    (maskOfIndices is).testBit j = true ↔ j ∈ is := by
  induction is with
  | nil => simp [maskOfIndices]
  | cons i is ih =>
    simp only [maskOfIndices, bitOfIdx, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
               List.mem_cons, ih]
    constructor
    · intro h
      rcases h with h1 | hmem
      · have hle : i ≤ j := by
          by_contra hlt
          have hgt : ¬(j ≥ i) := hlt
          simp [hgt] at h1
        have htest : (1 : ℕ).testBit (j - i) = true := by
          simpa [hle] using h1
        have hsub : j - i = 0 := (Nat.testBit_one_eq_true_iff_self_eq_zero).mp htest
        exact Or.inl (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub) hle)
      · exact Or.inr hmem
    · rintro (rfl | hmem)
      · exact Or.inl (by simp)
      · exact Or.inr hmem

/-- Upper bound `maskOfIndices is < 2 ^ n` when every index in `is` is `< n`. -/
theorem maskOfIndices_lt_two_pow {is : List ℕ} {n : ℕ} (h : ∀ i ∈ is, i < n) :
    maskOfIndices is < 2 ^ n := by
  induction is with
  | nil => exact Nat.two_pow_pos n
  | cons i is ih =>
    simp only [maskOfIndices, bitOfIdx]
    have hi : i < n := h i List.mem_cons_self
    have hbit : 1 <<< i < 2 ^ n := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hi
    exact Nat.or_lt_two_pow hbit (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Check whether bitmask `m` contains a nullable expression from state list `L`. -/
def maskAccept {Γ : Type u} (L : List (KARegExp Γ)) (m : ℕ) : Bool :=
  (List.finRange L.length).any fun i => m.testBit i.val && (L[i.val]).nullable

/-- Advance bitmask `m` over state list `L` by letter `a`. -/
def maskStep {Γ : Type u} [DecidableEq Γ] (L : List (KARegExp Γ)) (m : ℕ) (a : Γ) : ℕ :=
  let nextExprs : List (KARegExp Γ) :=
    (List.finRange L.length).flatMap fun i =>
      if m.testBit i.val then KARegExp.pderivList (L[i.val]) a else []
  maskOfIndices (nextExprs.map fun d => findIdxEq d L)

/-- Initial bitmask `{e}` over state list `L`. -/
def maskStart {Γ : Type u} [DecidableEq Γ] (L : List (KARegExp Γ)) (e : KARegExp Γ) : ℕ :=
  bitOfIdx (findIdxEq e L)

/-- Multi-step bitmask execution over state list `L`. -/
def maskRun {Γ : Type u} [DecidableEq Γ] (L : List (KARegExp Γ)) : ℕ → List Γ → ℕ
  | m, [] => m
  | m, a :: w => maskRun L (maskStep L m a) w

/-- Language semantics invariant of `maskAccept` and `maskStep` on a derivative-closed list `L`. -/
theorem maskRun_accept_iff {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    (L : List (KARegExp Γ))
    (hclosed : ∀ x ∈ L, ∀ a : Γ, ∀ y ∈ KARegExp.pderivList x a, y ∈ L)
    (w : List Γ) :
    ∀ m : ℕ,
      maskAccept L (maskRun L m w) = true ↔
        ∃ (i : Fin L.length), m.testBit i.val = true ∧ w ∈ (L[i.val]).lang := by
  induction w with
  | nil =>
    intro m
    simp only [maskRun, maskAccept, List.any_eq_true, List.mem_finRange, true_and,
               Bool.and_eq_true]
    constructor
    · rintro ⟨i, hbit, hnull⟩
      exact ⟨i, hbit, (KARegExp.nullable_iff_nil_mem_lang _).mp hnull⟩
    · rintro ⟨i, hbit, hnil⟩
      exact ⟨i, hbit, (KARegExp.nullable_iff_nil_mem_lang _).mpr hnil⟩
  | cons a w ih =>
    intro m
    simp only [maskRun, ih]
    constructor
    · rintro ⟨j, hbit, hw⟩
      have hmem := (testBit_maskOfIndices _ j.val).mp hbit
      simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hmem
      obtain ⟨d, ⟨i, hd⟩, hidx⟩ := hmem
      split_ifs at hd with hmi
      · have hdL : d ∈ L := hclosed L[i.val] (List.getElem_mem _) a d hd
        have hdj : L[j.val] = d := by
          have hget := getElem_findIdxEq hdL
          simpa [hidx] using hget
        rw [hdj] at hw
        exact ⟨i, hmi, (KARegExp.cons_mem_lang_iff_pderivList _ a w).mpr ⟨d, hd, hw⟩⟩
      · cases hd
    · rintro ⟨i, hmi, haw⟩
      obtain ⟨d, hd, hw⟩ := (KARegExp.cons_mem_lang_iff_pderivList _ a w).mp haw
      have hdL : d ∈ L := hclosed L[i.val] (List.getElem_mem _) a d hd
      let j : Fin L.length := ⟨findIdxEq d L, findIdxEq_lt hdL⟩
      refine ⟨j, ?_, ?_⟩
      · apply (testBit_maskOfIndices _ j.val).mpr
        simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨d, ⟨i, by simp [hmi, hd]⟩, rfl⟩
      · simpa [j, getElem_findIdxEq hdL] using hw

/-- Fuel-bounded BFS checking bisimulation equivalence between two bitmask automata. -/
def bfsEquiv {Γ : Type u} [DecidableEq Γ] (gamma : List Γ)
    (L₁ L₂ : List (KARegExp Γ)) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | fuel + 1, p :: qs, vis =>
    if p ∈ vis then
      bfsEquiv gamma L₁ L₂ fuel qs vis
    else if maskAccept L₁ p.1 != maskAccept L₂ p.2 then
      false
    else
      let nexts := gamma.map fun a => (maskStep L₁ p.1 a, maskStep L₂ p.2 a)
      bfsEquiv gamma L₁ L₂ fuel (nexts ++ qs) (p :: vis)

/-- Computable bitmask-BFS equivalence decider for `KARegExp Γ` given an explicit alphabet list. -/
def decideKAEquivList {Γ : Type u} [DecidableEq Γ] (gamma : List Γ)
    (e₁ e₂ : KARegExp Γ) : Bool :=
  let L₁ := (KARegExp.closureList e₁).eraseDups
  let L₂ := (KARegExp.closureList e₂).eraseDups
  let nStates := 2 ^ L₁.length * 2 ^ L₂.length
  let fuel := nStates * (gamma.length + 1) + 1
  bfsEquiv gamma L₁ L₂ fuel [(maskStart L₁ e₁, maskStart L₂ e₂)] []

/-- Soundness of `bfsEquiv`: if `bfsEquiv` returns `true` on a closed invariant `(qs, vis)`,
then every state reachable from `qs ∪ vis` has matching acceptance. -/
theorem bfsEquiv_sound {Γ : Type u} [DecidableEq Γ] (gamma : List Γ)
    (hgamma : ∀ a : Γ, a ∈ gamma) (L₁ L₂ : List (KARegExp Γ)) :
    ∀ (fuel : ℕ) (qs vis : List (ℕ × ℕ)),
      (∀ p ∈ vis, maskAccept L₁ p.1 = maskAccept L₂ p.2 ∧
        ∀ a : Γ, (maskStep L₁ p.1 a, maskStep L₂ p.2 a) ∈ vis ∨
                 (maskStep L₁ p.1 a, maskStep L₂ p.2 a) ∈ qs) →
      bfsEquiv gamma L₁ L₂ fuel qs vis = true →
      ∃ vis' : List (ℕ × ℕ), (∀ p ∈ qs, p ∈ vis') ∧ (∀ p ∈ vis, p ∈ vis') ∧
        (∀ p ∈ vis', maskAccept L₁ p.1 = maskAccept L₂ p.2 ∧
          ∀ a : Γ, (maskStep L₁ p.1 a, maskStep L₂ p.2 a) ∈ vis') := by
  intro fuel
  induction fuel with
  | zero =>
    intro qs vis hinv htrue
    cases qs with
    | nil =>
      refine ⟨vis, (fun _ h => by cases h), (fun _ h => h), fun p hp => ?_⟩
      obtain ⟨hacc, hst⟩ := hinv p hp
      exact ⟨hacc, fun a => (hst a).resolve_right (by simp)⟩
    | cons p qs => simp [bfsEquiv] at htrue
  | succ fuel ih =>
    intro qs vis hinv htrue
    cases qs with
    | nil =>
      refine ⟨vis, (fun _ h => by cases h), (fun _ h => h), fun p hp => ?_⟩
      obtain ⟨hacc, hst⟩ := hinv p hp
      exact ⟨hacc, fun a => (hst a).resolve_right (by simp)⟩
    | cons p qs =>
      simp only [bfsEquiv] at htrue
      by_cases hpv : p ∈ vis
      · simp only [hpv, ↓reduceIte] at htrue
        have hinv' : ∀ q ∈ vis, maskAccept L₁ q.1 = maskAccept L₂ q.2 ∧
            ∀ a : Γ, (maskStep L₁ q.1 a, maskStep L₂ q.2 a) ∈ vis ∨
                     (maskStep L₁ q.1 a, maskStep L₂ q.2 a) ∈ qs := by
          intro q hq
          obtain ⟨hacc, hst⟩ := hinv q hq
          refine ⟨hacc, fun a => ?_⟩
          rcases hst a with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with heq | hqs
            · exact Or.inl (heq ▸ hpv)
            · exact Or.inr hqs
        obtain ⟨vis', hq', hv', hcl'⟩ := ih qs vis hinv' htrue
        refine ⟨vis', fun q hq => ?_, hv', hcl'⟩
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact hv' q hpv
        · exact hq' q hqs
      · simp only [hpv, ↓reduceIte] at htrue
        by_cases hne : (maskAccept L₁ p.1 != maskAccept L₂ p.2) = true
        · simp [hne] at htrue
        · simp only [hne, Bool.false_eq_true, ↓reduceIte] at htrue
          have heq : maskAccept L₁ p.1 = maskAccept L₂ p.2 := by
            cases h1 : maskAccept L₁ p.1 <;> cases h2 : maskAccept L₂ p.2 <;> simp_all
          let nexts := gamma.map fun a => (maskStep L₁ p.1 a, maskStep L₂ p.2 a)
          have hinv' : ∀ q ∈ p :: vis, maskAccept L₁ q.1 = maskAccept L₂ q.2 ∧
              ∀ a : Γ, (maskStep L₁ q.1 a, maskStep L₂ q.2 a) ∈ p :: vis ∨
                       (maskStep L₁ q.1 a, maskStep L₂ q.2 a) ∈ nexts ++ qs := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hqv
            · refine ⟨heq, fun a => Or.inr (List.mem_append_left qs ?_)⟩
              exact List.mem_map.mpr ⟨a, hgamma a, rfl⟩
            · obtain ⟨hacc, hst⟩ := hinv q hqv
              refine ⟨hacc, fun a => ?_⟩
              rcases hst a with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · rcases List.mem_cons.mp h2 with heqp | hqs
                · exact Or.inl (heqp ▸ List.mem_cons_self)
                · exact Or.inr (List.mem_append_right nexts hqs)
          obtain ⟨vis', hq', hv', hcl'⟩ := ih (nexts ++ qs) (p :: vis) hinv' htrue
          refine ⟨vis', fun q hq => ?_, fun q hq => hv' q (List.mem_cons_of_mem _ hq), hcl'⟩
          rcases List.mem_cons.mp hq with rfl | hqs
          · exact hv' q List.mem_cons_self
          · exact hq' q (List.mem_append_right nexts hqs)

/-- Completeness of `bfsEquiv`: if all reachable states from `qs` stay inside the bounded
bitmask product space and agree on acceptance, `bfsEquiv` returns `true` with sufficient fuel. -/
theorem bfsEquiv_complete {Γ : Type u} [DecidableEq Γ] (gamma : List Γ)
    (L₁ L₂ : List (KARegExp Γ))
    (P : ℕ × ℕ → Prop)
    (hP_acc : ∀ p, P p → maskAccept L₁ p.1 = maskAccept L₂ p.2)
    (hP_step : ∀ p, P p → ∀ a : Γ, P (maskStep L₁ p.1 a, maskStep L₂ p.2 a))
    (hP_lt : ∀ p, P p → p.1 < 2 ^ L₁.length ∧ p.2 < 2 ^ L₂.length) :
    let N := 2 ^ L₁.length * 2 ^ L₂.length
    ∀ (fuel : ℕ) (qs vis : List (ℕ × ℕ)),
      (∀ p ∈ qs, P p) →
      (∀ p ∈ vis, p.1 < 2 ^ L₁.length ∧ p.2 < 2 ^ L₂.length) →
      (N - vis.toFinset.card) * (gamma.length + 1) + qs.length ≤ fuel →
      bfsEquiv gamma L₁ L₂ fuel qs vis = true := by
  intro N fuel
  have hcard_le : ∀ vis : List (ℕ × ℕ),
      (∀ p ∈ vis, p.1 < 2 ^ L₁.length ∧ p.2 < 2 ^ L₂.length) →
      vis.toFinset.card ≤ N := by
    intro vis Hvis
    have hsub : vis.toFinset ⊆ Finset.range (2 ^ L₁.length) ×ˢ Finset.range (2 ^ L₂.length) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Hvis p (List.mem_toFinset.mp hp)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
    calc
      vis.toFinset.card ≤ (Finset.range (2 ^ L₁.length) ×ˢ Finset.range (2 ^ L₂.length)).card :=
        Finset.card_le_card hsub
      _ = N := by simp [N]
  induction fuel with
  | zero =>
    intro qs vis _ _ hfuel
    cases qs with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    intro qs vis hqs Hvis hfuel
    cases qs with
    | nil => rfl
    | cons p qs =>
      simp only [bfsEquiv]
      by_cases hpv : p ∈ vis
      · simp only [hpv, ↓reduceIte]
        apply ih qs vis (fun q hq => hqs q (List.mem_cons_of_mem _ hq)) Hvis
        simp only [List.length_cons] at hfuel
        omega
      · simp only [hpv, ↓reduceIte]
        have hpP : P p := hqs p List.mem_cons_self
        have hacc : maskAccept L₁ p.1 = maskAccept L₂ p.2 := hP_acc p hpP
        have hne : (maskAccept L₁ p.1 != maskAccept L₂ p.2) = false := by simp [hacc]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have Hvis' : ∀ q ∈ p :: vis, q.1 < 2 ^ L₁.length ∧ q.2 < 2 ^ L₂.length := by
          intro q hq
          rcases List.mem_cons.mp hq with heq | hqv
          · subst heq; exact hP_lt q hpP
          · exact Hvis q hqv
        have hcard_lt : vis.toFinset.card < N := by
          have hmem : p ∉ vis.toFinset := fun hc => hpv (List.mem_toFinset.mp hc)
          have hle := hcard_le (p :: vis) Hvis'
          rw [List.toFinset_cons, Finset.card_insert_of_notMem hmem] at hle
          omega
        have hcard_ins : (p :: vis).toFinset.card = vis.toFinset.card + 1 := by
          rw [List.toFinset_cons, Finset.card_insert_of_notMem (fun hc => hpv (List.mem_toFinset.mp hc))]
        apply ih ((gamma.map fun a => (maskStep L₁ p.1 a, maskStep L₂ p.2 a)) ++ qs) (p :: vis)
        · intro q hq
          rcases List.mem_append.mp hq with hm | hq'
          · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
            exact hP_step p hpP a
          · exact hqs q (List.mem_cons_of_mem _ hq')
        · exact Hvis'
        · rw [hcard_ins, List.length_append, List.length_map]
          simp only [List.length_cons] at hfuel
          have hsub : N - (vis.toFinset.card + 1) + 1 = N - vis.toFinset.card := by omega
          have hmul : (N - vis.toFinset.card) * (gamma.length + 1) =
              (N - (vis.toFinset.card + 1)) * (gamma.length + 1) + (gamma.length + 1) := by
            rw [← hsub, Nat.add_mul, one_mul]
          omega

/-- **Decidability of Kleene Algebra Equivalence:**
`decideKAEquivList gamma e₁ e₂ = true ↔ e₁.lang = e₂.lang` (and hence `↔ KADeriv e₁ e₂`). -/
theorem decideKAEquivList_iff {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    (gamma : List Γ) (hgamma : ∀ a : Γ, a ∈ gamma) (e₁ e₂ : KARegExp Γ) :
    decideKAEquivList gamma e₁ e₂ = true ↔ e₁.lang = e₂.lang := by
  let L₁ := (KARegExp.closureList e₁).eraseDups
  let L₂ := (KARegExp.closureList e₂).eraseDups
  have hcl₁ : ∀ x ∈ L₁, ∀ a : Γ, ∀ y ∈ KARegExp.pderivList x a, y ∈ L₁ := by
    intro x hx a y hy
    exact List.mem_eraseDups.mpr
      (KARegExp.pderivList_mem_closureList e₁ x (List.mem_eraseDups.mp hx) a y hy)
  have hcl₂ : ∀ x ∈ L₂, ∀ a : Γ, ∀ y ∈ KARegExp.pderivList x a, y ∈ L₂ := by
    intro x hx a y hy
    exact List.mem_eraseDups.mpr
      (KARegExp.pderivList_mem_closureList e₂ x (List.mem_eraseDups.mp hx) a y hy)
  have he₁L : e₁ ∈ L₁ := List.mem_eraseDups.mpr (KARegExp.mem_closureList_self e₁)
  have he₂L : e₂ ∈ L₂ := List.mem_eraseDups.mpr (KARegExp.mem_closureList_self e₂)
  have hstart₁ : ∀ w : List Γ,
      maskAccept L₁ (maskRun L₁ (maskStart L₁ e₁) w) = true ↔ w ∈ e₁.lang := by
    intro w
    rw [maskRun_accept_iff L₁ hcl₁ w (maskStart L₁ e₁)]
    constructor
    · rintro ⟨i, hbit, hw⟩
      have hi : i.val = findIdxEq e₁ L₁ := by
        have h1 : (maskOfIndices [findIdxEq e₁ L₁]).testBit i.val = true := by
          simpa [maskOfIndices, maskStart] using hbit
        simpa using (testBit_maskOfIndices [findIdxEq e₁ L₁] i.val).mp h1
      have hget := getElem_findIdxEq he₁L
      have hLi : L₁[i.val] = e₁ := by simpa [hi] using hget
      rwa [hLi] at hw
    · intro hw
      refine ⟨⟨findIdxEq e₁ L₁, findIdxEq_lt he₁L⟩, ?_, ?_⟩
      · have h1 : (maskOfIndices [findIdxEq e₁ L₁]).testBit (findIdxEq e₁ L₁) = true :=
          (testBit_maskOfIndices [findIdxEq e₁ L₁] (findIdxEq e₁ L₁)).mpr List.mem_cons_self
        simpa [maskOfIndices, maskStart] using h1
      · simpa [getElem_findIdxEq he₁L] using hw
  have hstart₂ : ∀ w : List Γ,
      maskAccept L₂ (maskRun L₂ (maskStart L₂ e₂) w) = true ↔ w ∈ e₂.lang := by
    intro w
    rw [maskRun_accept_iff L₂ hcl₂ w (maskStart L₂ e₂)]
    constructor
    · rintro ⟨i, hbit, hw⟩
      have hi : i.val = findIdxEq e₂ L₂ := by
        have h1 : (maskOfIndices [findIdxEq e₂ L₂]).testBit i.val = true := by
          simpa [maskOfIndices, maskStart] using hbit
        simpa using (testBit_maskOfIndices [findIdxEq e₂ L₂] i.val).mp h1
      have hget := getElem_findIdxEq he₂L
      have hLi : L₂[i.val] = e₂ := by simpa [hi] using hget
      rwa [hLi] at hw
    · intro hw
      refine ⟨⟨findIdxEq e₂ L₂, findIdxEq_lt he₂L⟩, ?_, ?_⟩
      · have h1 : (maskOfIndices [findIdxEq e₂ L₂]).testBit (findIdxEq e₂ L₂) = true :=
          (testBit_maskOfIndices [findIdxEq e₂ L₂] (findIdxEq e₂ L₂)).mpr List.mem_cons_self
        simpa [maskOfIndices, maskStart] using h1
      · simpa [getElem_findIdxEq he₂L] using hw
  constructor
  · intro hdec
    unfold decideKAEquivList at hdec
    obtain ⟨vis', hq', _, hcl'⟩ :=
      bfsEquiv_sound gamma hgamma L₁ L₂ _ [(maskStart L₁ e₁, maskStart L₂ e₂)] []
        (fun _ h => by cases h) hdec
    have hreach : ∀ w : List Γ,
        (maskRun L₁ (maskStart L₁ e₁) w, maskRun L₂ (maskStart L₂ e₂) w) ∈ vis' := by
      have hgen : ∀ (w : List Γ) (p : ℕ × ℕ), p ∈ vis' →
          (maskRun L₁ p.1 w, maskRun L₂ p.2 w) ∈ vis' := by
        intro w
        induction w with
        | nil => intro p hp; exact hp
        | cons a w ih =>
          intro p hp
          exact ih _ ((hcl' p hp).2 a)
      intro w
      exact hgen w (maskStart L₁ e₁, maskStart L₂ e₂) (hq' _ List.mem_cons_self)
    ext w
    rw [← hstart₁ w, ← hstart₂ w]
    rw [(hcl' _ (hreach w)).1]
  · intro hlang
    unfold decideKAEquivList
    let P : ℕ × ℕ → Prop := fun p =>
      ∃ w : List Γ, p = (maskRun L₁ (maskStart L₁ e₁) w, maskRun L₂ (maskStart L₂ e₂) w)
    have hlt_step : ∀ (L : List (KARegExp Γ))
        (hcl : ∀ x ∈ L, ∀ a : Γ, ∀ y ∈ KARegExp.pderivList x a, y ∈ L) (m : ℕ) (a : Γ),
        maskStep L m a < 2 ^ L.length := by
      intro L hcl m a
      apply maskOfIndices_lt_two_pow
      intro idx hidx
      simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hidx
      obtain ⟨d, ⟨i, hd⟩, rfl⟩ := hidx
      split_ifs at hd with hmi
      · exact findIdxEq_lt (hcl L[i.val] (List.getElem_mem _) a d hd)
      · cases hd
    have hlt_run : ∀ (L : List (KARegExp Γ))
        (hcl : ∀ x ∈ L, ∀ a : Γ, ∀ y ∈ KARegExp.pderivList x a, y ∈ L)
        (m : ℕ) (hm : m < 2 ^ L.length) (w : List Γ),
        maskRun L m w < 2 ^ L.length := by
      intro L hcl m hm w
      induction w generalizing m with
      | nil => exact hm
      | cons a w ih => exact ih (maskStep L m a) (hlt_step L hcl m a)
    have hm1 : maskStart L₁ e₁ < 2 ^ L₁.length := by
      rw [maskStart, bitOfIdx, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (findIdxEq_lt he₁L)
    have hm2 : maskStart L₂ e₂ < 2 ^ L₂.length := by
      rw [maskStart, bitOfIdx, Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (findIdxEq_lt he₂L)
    apply bfsEquiv_complete gamma L₁ L₂ P
    · rintro p ⟨w, rfl⟩
      apply Bool.eq_iff_iff.mpr
      rw [hstart₁ w, hstart₂ w, hlang]
    · rintro p ⟨w, rfl⟩ a
      refine ⟨w ++ [a], ?_⟩
      have hrun_app : ∀ (L : List (KARegExp Γ)) (m : ℕ) (u v : List Γ),
          maskRun L m (u ++ v) = maskRun L (maskRun L m u) v := by
        intro L m u v
        induction u generalizing m with
        | nil => rfl
        | cons b u ihu => exact ihu (maskStep L m b)
      simp [hrun_app, maskRun]
    · rintro p ⟨w, rfl⟩
      exact ⟨hlt_run L₁ hcl₁ _ hm1 w, hlt_run L₂ hcl₂ _ hm2 w⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨[], rfl⟩
    · intro p hp; cases hp
    · simp [L₁, L₂]

/-! ## Section 3: KAT Deductive System `KATDeriv`, Free Quotient, and Kozen–Smith Reduction `r(e)` -/

/-- Kozen's (1997) quasi-equational deductive system for Kleene Algebra with Tests (`KAT`). -/
inductive KATDeriv {T : Type u} {A : Type v} : KATExpr T A → KATExpr T A → Prop where
  | refl (e : KATExpr T A) : KATDeriv e e
  | symm {e₁ e₂} : KATDeriv e₁ e₂ → KATDeriv e₂ e₁
  | trans {e₁ e₂ e₃} : KATDeriv e₁ e₂ → KATDeriv e₂ e₃ → KATDeriv e₁ e₃
  | add_congr {a₁ a₂ b₁ b₂} : KATDeriv a₁ a₂ → KATDeriv b₁ b₂ →
      KATDeriv (.add a₁ b₁) (.add a₂ b₂)
  | mul_congr {a₁ a₂ b₁ b₂} : KATDeriv a₁ a₂ → KATDeriv b₁ b₂ →
      KATDeriv (.mul a₁ b₁) (.mul a₂ b₂)
  | star_congr {a₁ a₂} : KATDeriv a₁ a₂ → KATDeriv (.star a₁) (.star a₂)
  -- Kleene algebra axioms
  | add_assoc (a b c) : KATDeriv (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : KATDeriv (.add a b) (.add b a)
  | add_zero (a) : KATDeriv (.add a .zero) a
  | add_idem (a) : KATDeriv (.add a a) a
  | mul_assoc (a b c) : KATDeriv (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a) : KATDeriv (.mul .one a) a
  | mul_one (a) : KATDeriv (.mul a .one) a
  | zero_mul (a) : KATDeriv (.mul .zero a) .zero
  | mul_zero (a) : KATDeriv (.mul a .zero) .zero
  | left_distrib (a b c) : KATDeriv (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | right_distrib (a b c) : KATDeriv (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  | star_unfold_left (a) :
      KATDeriv (.add (.add .one (.mul a (.star a))) (.star a)) (.star a)
  | star_unfold_right (a) :
      KATDeriv (.add (.add .one (.mul (.star a) a)) (.star a)) (.star a)
  | star_ind_left {a b x} :
      KATDeriv (.add (.add b (.mul a x)) x) x →
      KATDeriv (.add (.mul (.star a) b) x) x
  | star_ind_right {a b x} :
      KATDeriv (.add (.add b (.mul x a)) x) x →
      KATDeriv (.add (.mul b (.star a)) x) x
  -- Boolean test subalgebra axioms
  | test_zero : KATDeriv (.test .zero) .zero
  | test_one : KATDeriv (.test .one) .one
  | test_add (b c) : KATDeriv (.test (.add b c)) (.add (.test b) (.test c))
  | test_mul (b c) : KATDeriv (.test (.mul b c)) (.mul (.test b) (.test c))
  | test_le_one (b) : KATDeriv (.add (.test b) .one) .one
  | test_mul_self (b) : KATDeriv (.mul (.test b) (.test b)) (.test b)
  | test_mul_comm (b c) : KATDeriv (.mul (.test b) (.test c)) (.mul (.test c) (.test b))
  | test_add_not (b) : KATDeriv (.add (.test b) (.test (.neg b))) .one
  | test_mul_not (b) : KATDeriv (.mul (.test b) (.test (.neg b))) .zero

/-- Soundness of `KATDeriv` in every `KAT K B`. -/
theorem katDeriv_sound {T : Type u} {A : Type v} {K : Type w} {B : Type*}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A → K) {e₁ e₂ : KATExpr T A} (h : KATDeriv e₁ e₂) :
    e₁.evalKAT σT σA = e₂.evalKAT σT σA := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp [KATExpr.evalKAT, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp [KATExpr.evalKAT, ih₁, ih₂]
  | star_congr _ ih => simp [KATExpr.evalKAT, ih]
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | add_comm _ _ => exact add_comm _ _
  | add_zero _ => exact add_zero _
  | add_idem _ => exact KleeneAlg.add_idem _
  | mul_assoc _ _ _ => exact mul_assoc _ _ _
  | one_mul _ => exact one_mul _
  | mul_one _ => exact mul_one _
  | zero_mul _ => exact zero_mul _
  | mul_zero _ => exact mul_zero _
  | left_distrib _ _ _ => exact left_distrib _ _ _
  | right_distrib _ _ _ => exact right_distrib _ _ _
  | star_unfold_left a => exact KleeneAlg.star_unfold_left (a.evalKAT σT σA)
  | star_unfold_right a => exact KleeneAlg.star_unfold_right (a.evalKAT σT σA)
  | star_ind_left _ ih => exact KleeneAlg.star_ind_left _ _ _ ih
  | star_ind_right _ ih => exact KleeneAlg.star_ind_right _ _ _ ih
  | test_zero => exact KAT.emb_zero
  | test_one => exact KAT.emb_one
  | test_add _ _ => exact KAT.emb_add _ _
  | test_mul _ _ => exact KAT.emb_mul _ _
  | test_le_one b => exact KAT.emb_le_one (BExpr.evalB σT b)
  | test_mul_self b => exact KAT.emb_mul_self (BExpr.evalB σT b)
  | test_mul_comm b c => exact KAT.emb_mul_comm (BExpr.evalB σT b) (BExpr.evalB σT c)
  | test_add_not b => exact KAT.emb_add_not (BExpr.evalB σT b)
  | test_mul_not b => exact KAT.emb_mul_not (BExpr.evalB σT b)

/-- Functoriality of `KATDeriv` under action renaming `KATExpr.mapAct`. -/
theorem katDeriv_mapAct {T : Type u} {A₁ A₂ : Type v} (f : A₁ → A₂)
    {e₁ e₂ : KATExpr T A₁} (h : KATDeriv e₁ e₂) :
    KATDeriv (e₁.mapAct f) (e₂.mapAct f) := by
  induction h with
  | refl e => exact KATDeriv.refl _
  | symm _ ih => exact KATDeriv.symm ih
  | trans _ _ ih₁ ih₂ => exact KATDeriv.trans ih₁ ih₂
  | add_congr _ _ ih₁ ih₂ => exact KATDeriv.add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => exact KATDeriv.mul_congr ih₁ ih₂
  | star_congr _ ih => exact KATDeriv.star_congr ih
  | add_assoc _ _ _ => exact KATDeriv.add_assoc _ _ _
  | add_comm _ _ => exact KATDeriv.add_comm _ _
  | add_zero _ => exact KATDeriv.add_zero _
  | add_idem _ => exact KATDeriv.add_idem _
  | mul_assoc _ _ _ => exact KATDeriv.mul_assoc _ _ _
  | one_mul _ => exact KATDeriv.one_mul _
  | mul_one _ => exact KATDeriv.mul_one _
  | zero_mul _ => exact KATDeriv.zero_mul _
  | mul_zero _ => exact KATDeriv.mul_zero _
  | left_distrib _ _ _ => exact KATDeriv.left_distrib _ _ _
  | right_distrib _ _ _ => exact KATDeriv.right_distrib _ _ _
  | star_unfold_left _ => exact KATDeriv.star_unfold_left _
  | star_unfold_right _ => exact KATDeriv.star_unfold_right _
  | star_ind_left _ ih => exact KATDeriv.star_ind_left ih
  | star_ind_right _ ih => exact KATDeriv.star_ind_right ih
  | test_zero => exact KATDeriv.test_zero
  | test_one => exact KATDeriv.test_one
  | test_add b c => exact KATDeriv.test_add b c
  | test_mul b c => exact KATDeriv.test_mul b c
  | test_le_one b => exact KATDeriv.test_le_one b
  | test_mul_self b => exact KATDeriv.test_mul_self b
  | test_mul_comm b c => exact KATDeriv.test_mul_comm b c
  | test_add_not b => exact KATDeriv.test_add_not b
  | test_mul_not b => exact KATDeriv.test_mul_not b

/-- Setoid induced by `KATDeriv` on `KATExpr T A`. -/
def katSetoid (T : Type u) (A : Type v) : Setoid (KATExpr T A) where
  r := KATDeriv
  iseqv := ⟨KATDeriv.refl, KATDeriv.symm, KATDeriv.trans⟩

/-- Free KAT quotient `KATQuot T A := KATExpr T A / KATDeriv`. -/
def KATQuot (T : Type u) (A : Type v) : Type (max u v) := Quotient (katSetoid T A)

namespace KATQuot

variable {T : Type u} {A : Type v}

/-- Canonical projection from `KATExpr T A` to `KATQuot T A`. -/
def mk (e : KATExpr T A) : KATQuot T A := Quotient.mk (katSetoid T A) e

instance : Zero (KATQuot T A) := ⟨mk .zero⟩
instance : One (KATQuot T A) := ⟨mk .one⟩

instance : Add (KATQuot T A) :=
  ⟨Quotient.lift₂ (fun a b => mk (.add a b))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (KATDeriv.add_congr h₁ h₂)⟩

instance : Mul (KATQuot T A) :=
  ⟨Quotient.lift₂ (fun a b => mk (.mul a b))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (KATDeriv.mul_congr h₁ h₂)⟩

/-- Kleene star on `KATQuot T A`. -/
def star : KATQuot T A → KATQuot T A :=
  Quotient.lift (fun a => mk (.star a))
    fun _ _ h => Quotient.sound (KATDeriv.star_congr h)

instance : Semiring (KATQuot T A) where
  add_assoc := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KATDeriv.add_assoc a b c)
  zero_add := Quotient.ind fun a =>
    Quotient.sound (KATDeriv.trans (KATDeriv.add_comm .zero a) (KATDeriv.add_zero a))
  add_zero := Quotient.ind fun a => Quotient.sound (KATDeriv.add_zero a)
  add_comm := Quotient.ind₂ fun a b => Quotient.sound (KATDeriv.add_comm a b)
  nsmul := nsmulRec
  mul_assoc := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KATDeriv.mul_assoc a b c)
  zero_mul := Quotient.ind fun a => Quotient.sound (KATDeriv.zero_mul a)
  mul_zero := Quotient.ind fun a => Quotient.sound (KATDeriv.mul_zero a)
  one_mul := Quotient.ind fun a => Quotient.sound (KATDeriv.one_mul a)
  mul_one := Quotient.ind fun a => Quotient.sound (KATDeriv.mul_one a)
  left_distrib := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KATDeriv.left_distrib a b c)
  right_distrib := Quotient.ind fun a => Quotient.ind₂ fun b c =>
    Quotient.sound (KATDeriv.right_distrib a b c)

instance : KleeneAlg (KATQuot T A) where
  add_idem := Quotient.ind fun a => Quotient.sound (KATDeriv.add_idem a)
  kstar := star
  star_unfold_left := Quotient.ind fun a => Quotient.sound (KATDeriv.star_unfold_left a)
  star_unfold_right := Quotient.ind fun a => Quotient.sound (KATDeriv.star_unfold_right a)
  star_ind_left := Quotient.ind fun _ => Quotient.ind₂ fun _ _ h =>
    Quotient.sound (KATDeriv.star_ind_left (Quotient.exact h))
  star_ind_right := Quotient.ind fun _ => Quotient.ind₂ fun _ _ h =>
    Quotient.sound (KATDeriv.star_ind_right (Quotient.exact h))

instance : KAT (KATQuot T A) (BExpr T) where
  testEmb b := mk (.test b)
  emb_zero := Quotient.sound KATDeriv.test_zero
  emb_one := Quotient.sound KATDeriv.test_one
  emb_add b c := Quotient.sound (KATDeriv.test_add b c)
  emb_mul b c := Quotient.sound (KATDeriv.test_mul b c)
  emb_le_one b := Quotient.sound (KATDeriv.test_le_one b)
  emb_mul_self b := Quotient.sound (KATDeriv.test_mul_self b)
  emb_mul_comm b c := Quotient.sound (KATDeriv.test_mul_comm b c)
  emb_add_not b := Quotient.sound (KATDeriv.test_add_not b)
  emb_mul_not b := Quotient.sound (KATDeriv.test_mul_not b)

/-- Evaluating `b : BExpr T` under `BExpr.var` in `BExpr T` is the identity. -/
theorem evalB_var_id (b : BExpr T) : BExpr.evalB BExpr.var b = b := by
  induction b with
  | zero => rfl
  | one => rfl
  | var _ => rfl
  | add _ _ ih₁ ih₂ => simp [BExpr.evalB, TestOps.tAdd, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [BExpr.evalB, TestOps.tMul, ih₁, ih₂]
  | neg _ ih => simp [BExpr.evalB, TestOps.tNot, ih]

/-- Evaluating `e` in `KATQuot T A` under canonical generators recovers `mk e`. -/
theorem evalKAT_mk (e : KATExpr T A) :
    e.evalKAT (K := KATQuot T A) BExpr.var (fun p => mk (.act p)) = mk e := by
  induction e with
  | zero => rfl
  | one => rfl
  | test b => simp [KATExpr.evalKAT, BExpr.evalK, evalB_var_id]; rfl
  | act p => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [KATExpr.evalKAT, ih₁, ih₂]; rfl
  | mul e₁ e₂ ih₁ ih₂ => simp [KATExpr.evalKAT, ih₁, ih₂]; rfl
  | star e ih => simp [KATExpr.evalKAT, ih]; rfl

end KATQuot

/-- Universal characterization of `KATDeriv`: derivability iff equality in every `KAT`. -/
theorem katDeriv_iff_forall_kat {T A : Type u} (e₁ e₂ : KATExpr T A) :
    KATDeriv e₁ e₂ ↔
      ∀ (K B : Type u) [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
        (σT : T → B) (σA : A → K),
        e₁.evalKAT σT σA = e₂.evalKAT σT σA := by
  constructor
  · intro h K B _ _ _ _ σT σA
    exact katDeriv_sound σT σA h
  · intro hall
    have hq := hall (KATQuot T A) (BExpr T) BExpr.var (fun p => KATQuot.mk (.act p))
    rw [KATQuot.evalKAT_mk, KATQuot.evalKAT_mk] at hq
    exact Quotient.exact hq

/-! ### Constructive Kozen–Smith Reduction `katToMatList` and `regRedList` -/

/-- Syntactic block-matrix Kleene star on `FMat (Fin n) (KARegExp Γ)`. -/
def regMatStarFin {Γ : Type u} :
    ∀ {n : ℕ}, FMat (Fin n) (KARegExp Γ) → FMat (Fin n) (KARegExp Γ)
  | 0, _ => ⟨fun i => Fin.elim0 i⟩
  | n + 1, M =>
    let a := M.entry 0 0
    let b : Fin n → KARegExp Γ := fun j => M.entry 0 j.succ
    let c : Fin n → KARegExp Γ := fun i => M.entry i.succ 0
    let d : FMat (Fin n) (KARegExp Γ) := ⟨fun i j => M.entry i.succ j.succ⟩
    let ds := regMatStarFin d
    let bds : Fin n → KARegExp Γ := fun j =>
      KARegExp.sumList ((List.finRange n).map fun k => .mul (b k) (ds.entry k j))
    let dsc : Fin n → KARegExp Γ := fun i =>
      KARegExp.sumList ((List.finRange n).map fun k => .mul (ds.entry i k) (c k))
    let f : KARegExp Γ :=
      .star (.add a (KARegExp.sumList ((List.finRange n).map fun k => .mul (b k) (dsc k))))
    ⟨fun i j =>
      Fin.cases
        (Fin.cases f (fun j' => .mul f (bds j')) j)
        (fun i' => Fin.cases (.mul (dsc i') f)
          (fun j' => .add (ds.entry i' j') (.mul (.mul (dsc i') f) (bds j'))) j)
        i⟩

/-- Evaluating a `List.finRange n` sum in any `Semiring K` equals `Finset.univ` sum. -/
theorem list_sum_finRange_eq {n : ℕ} {K : Type v} [Semiring K] (f : Fin n → K) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  have h1 : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [← h1, List.sum_toFinset _ (List.nodup_finRange n)]

/-- Entrywise evaluation of `regMatStarFin` agrees with `FMat.matStarFin` in every `KleeneAlg`. -/
theorem evalKA_regMatStarFin {Γ : Type u} {K : Type v} [Semiring K] [KleeneAlg K]
    (σ : Γ → K) : ∀ {n : ℕ} (M : FMat (Fin n) (KARegExp Γ)),
    (⟨fun i j => (regMatStarFin M).entry i j |>.evalKA σ⟩ : FMat (Fin n) K) =
      FMat.matStarFin ⟨fun i j => (M.entry i j).evalKA σ⟩
  | 0, _ => by ext i; exact Fin.elim0 i
  | n + 1, M => by
    have ih := evalKA_regMatStarFin σ (⟨fun i j => M.entry i.succ j.succ⟩ : FMat (Fin n) (KARegExp Γ))
    have ih_entry : ∀ i j : Fin n,
        ((regMatStarFin ⟨fun r c => M.entry r.succ c.succ⟩).entry i j).evalKA σ =
        (FMat.matStarFin ⟨fun r c => (M.entry r.succ c.succ).evalKA σ⟩).entry i j := by
      intro i j
      exact congrArg (fun X : FMat (Fin n) K => X.entry i j) ih
    have hbds : ∀ j : Fin n,
        (KARegExp.sumList ((List.finRange n).map fun k =>
          .mul (M.entry 0 k.succ) ((regMatStarFin ⟨fun r c => M.entry r.succ c.succ⟩).entry k j))).evalKA σ =
        ∑ k : Fin n, (M.entry 0 k.succ).evalKA σ *
          (FMat.matStarFin ⟨fun r c => (M.entry r.succ c.succ).evalKA σ⟩).entry k j := by
      intro j
      rw [KARegExp.evalKA_sumList, List.map_map, list_sum_finRange_eq]
      apply Finset.sum_congr rfl
      intro k _
      simp [KARegExp.evalKA, ih_entry]
    have hdsc : ∀ i : Fin n,
        (KARegExp.sumList ((List.finRange n).map fun k =>
          .mul ((regMatStarFin ⟨fun r c => M.entry r.succ c.succ⟩).entry i k) (M.entry k.succ 0))).evalKA σ =
        ∑ k : Fin n, (FMat.matStarFin ⟨fun r c => (M.entry r.succ c.succ).evalKA σ⟩).entry i k *
          (M.entry k.succ 0).evalKA σ := by
      intro i
      rw [KARegExp.evalKA_sumList, List.map_map, list_sum_finRange_eq]
      apply Finset.sum_congr rfl
      intro k _
      simp [KARegExp.evalKA, ih_entry]
    have hf :
        ((KARegExp.star (.add (M.entry 0 0)
          (KARegExp.sumList ((List.finRange n).map fun k =>
            .mul (M.entry 0 k.succ)
              (KARegExp.sumList ((List.finRange n).map fun l =>
                .mul ((regMatStarFin ⟨fun r c => M.entry r.succ c.succ⟩).entry k l)
                  (M.entry l.succ 0))))))).evalKA σ) =
        ((M.entry 0 0).evalKA σ +
          ∑ k : Fin n, (M.entry 0 k.succ).evalKA σ *
            ∑ l : Fin n, (FMat.matStarFin ⟨fun r c => (M.entry r.succ c.succ).evalKA σ⟩).entry k l *
              (M.entry l.succ 0).evalKA σ)⋆ := by
      simp only [KARegExp.evalKA, KARegExp.evalKA_sumList, List.map_map, list_sum_finRange_eq]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      simp only [Function.comp_apply, KARegExp.evalKA]
      congr 1
      exact hdsc k
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [regMatStarFin, FMat.matStarFin] using hf
      · simp only [regMatStarFin, FMat.matStarFin, Fin.cases_zero, Fin.cases_succ, KARegExp.evalKA]
        exact congrArg₂ (· * ·) hf (hbds j')
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [regMatStarFin, FMat.matStarFin, Fin.cases_zero, Fin.cases_succ, KARegExp.evalKA]
        exact congrArg₂ (· * ·) (hdsc i') hf
      · simp only [regMatStarFin, FMat.matStarFin, Fin.cases_succ, KARegExp.evalKA]
        exact congrArg₂ (· + ·) (ih_entry i' j')
          (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hdsc i') hf) (hbds j'))

/-- Computable `Atom × Atom` matrix reduction from `KATExpr T A` to plain KA expressions over
`Atom T × A`, indexed by an explicit list `atoms : List (Atom T)`. -/
def katToMatList {T : Type u} {A : Type v} (atoms : List (Atom T)) :
    KATExpr T A → FMat (Fin atoms.length) (KARegExp (Atom T × A))
  | .zero => ⟨fun _ _ => .zero⟩
  | .one => ⟨fun i j => if i = j then .one else .zero⟩
  | .test b => ⟨fun i j => if i = j ∧ b.eval (atoms[i.val]) = true then .one else .zero⟩
  | .act p => ⟨fun i _ => .sym (atoms[i.val], p)⟩
  | .add e₁ e₂ =>
    let M₁ := katToMatList atoms e₁
    let M₂ := katToMatList atoms e₂
    ⟨fun i j => .add (M₁.entry i j) (M₂.entry i j)⟩
  | .mul e₁ e₂ =>
    let M₁ := katToMatList atoms e₁
    let M₂ := katToMatList atoms e₂
    ⟨fun i j => KARegExp.sumList ((List.finRange atoms.length).map fun k =>
      .mul (M₁.entry i k) (M₂.entry k j))⟩
  | .star e => regMatStarFin (katToMatList atoms e)

/-- Single-expression Kozen–Smith reduction `r(e)` from `KATExpr T A` to a plain Kleene algebra
regular expression over `(Atom T × A) ⊕ Atom T`. -/
def regRedList {T : Type u} {A : Type v} (atoms : List (Atom T)) (e : KATExpr T A) :
    KARegExp ((Atom T × A) ⊕ Atom T) :=
  let M := katToMatList atoms e
  KARegExp.sumList ((List.finRange atoms.length).flatMap fun i =>
    (List.finRange atoms.length).map fun j =>
      .mul ((M.entry i j).map Sum.inl) (.sym (Sum.inr (atoms[j.val]))))

/-- Embed a plain KA expression over `Atom T × A` back into `KATExpr T A` via
`(α, p) ↦ atom(α) · p`. -/
def embedStepKAT {T : Type u} {A : Type v} (ts : List T) :
    KARegExp (Atom T × A) → KATExpr T A
  | .zero => .zero
  | .one => .one
  | .sym (α, p) => .mul (.test (BExpr.atomOfList ts α)) (.act p)
  | .add e₁ e₂ => .add (embedStepKAT ts e₁) (embedStepKAT ts e₂)
  | .mul e₁ e₂ => .mul (embedStepKAT ts e₁) (embedStepKAT ts e₂)
  | .star e => .star (embedStepKAT ts e)

/-- Syntactic sum of a list of `KATExpr`s. -/
def katSumList {T : Type u} {A : Type v} : List (KATExpr T A) → KATExpr T A
  | [] => .zero
  | e :: es => .add e (katSumList es)

/-- `evalKAT` of `katSumList` equals the list sum of `evalKAT` values. -/
theorem evalKAT_katSumList {T : Type u} {A : Type v} {K : Type w} {B : Type*}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A → K) (es : List (KATExpr T A)) :
    (katSumList es).evalKAT σT σA = (es.map (KATExpr.evalKAT σT σA)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [katSumList, KATExpr.evalKAT, ih]

/-- Guarded normal form `r_KAT(e) := ∑ i j, atom_i · embedStep(M(e)_{i,j}) · atom_j`. -/
def katNormalFormList {T : Type u} {A : Type v} (ts : List T) (atoms : List (Atom T))
    (e : KATExpr T A) : KATExpr T A :=
  let M := katToMatList atoms e
  katSumList ((List.finRange atoms.length).flatMap fun i =>
    (List.finRange atoms.length).map fun j =>
      .mul (.mul (.test (BExpr.atomOfList ts atoms[i.val]))
                 (embedStepKAT ts (M.entry i j)))
           (.test (BExpr.atomOfList ts atoms[j.val])))

/-- Evaluating `embedStepKAT ts r` in any `KAT` equals `r.evalKA` under `(α, p) ↦ atom(α) * σA p`. -/
theorem evalKAT_embedStepKAT {T : Type u} {A : Type v} {K : Type w} {B : Type*}
    [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A → K) (ts : List T) (r : KARegExp (Atom T × A)) :
    (embedStepKAT ts r).evalKAT σT σA =
      r.evalKA (fun ap => BExpr.evalK (K := K) σT (BExpr.atomOfList ts ap.1) * σA ap.2) := by
  induction r with
  | zero => rfl
  | one => rfl
  | sym ap => cases ap; rfl
  | add r₁ r₂ ih₁ ih₂ => simp [embedStepKAT, KATExpr.evalKAT, KARegExp.evalKA, ih₁, ih₂]
  | mul r₁ r₂ ih₁ ih₂ => simp [embedStepKAT, KATExpr.evalKAT, KARegExp.evalKA, ih₁, ih₂]
  | star r ih => simp [embedStepKAT, KATExpr.evalKAT, KARegExp.evalKA, ih]

/-- **Core Algebraic Matrix Decomposition Theorem:**
In every `KAT K B`, letting `D = diag(atom_i)` and `E(e)_{i,j} = evalKA step (katToMatList atoms e i j)`,
we have BOTH `E(e) * D = D * E(e) * D` AND `(D * E(e) * D)_{i,j} = atom_i * evalKAT e * atom_j`. -/
theorem katToMatList_eval_eq {T : Type u} [Fintype T] [DecidableEq T] {A : Type v}
    {K : Type w} {B : Type*} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]
    (σT : T → B) (σA : A → K)
    (ts : List T) (hts : ∀ t : T, t ∈ ts)
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (e : KATExpr T A) :
    let atomK : Fin atoms.length → K :=
      fun i => BExpr.evalK (K := K) σT (BExpr.atomOfList ts atoms[i.val])
    let D : FMat (Fin atoms.length) K := ⟨fun i j => if i = j then atomK i else 0⟩
    let step : Atom T × A → K :=
      fun ap => BExpr.evalK (K := K) σT (BExpr.atomOfList ts ap.1) * σA ap.2
    let E : FMat (Fin atoms.length) K :=
      ⟨fun i j => ((katToMatList atoms e).entry i j).evalKA step⟩
    E * D = D * E * D ∧
      ∀ i j : Fin atoms.length, (D * E * D).entry i j = atomK i * e.evalKAT σT σA * atomK j := by
  intro atomK D step
  have hsum_atoms : (∑ i : Fin atoms.length, atomK i) = 1 := by
    have hfin : (∑ α : Atom T, BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) = 1 :=
      BExpr.finset_sum_evalK_atomOfList σT ts
    rw [← hfin]
    have hbij : (∑ i : Fin atoms.length, atomK i) =
        ∑ α ∈ atoms.toFinset, BExpr.evalK (K := K) σT (BExpr.atomOfList ts α) := by
      rw [← list_sum_finRange_eq, List.sum_toFinset _ hnodup]
      congr 1
      have hfin_get : (List.finRange atoms.length).map (fun i : Fin atoms.length => atoms[i.val]) =
          atoms := by
        apply List.ext_getElem <;> simp
      calc
        (List.finRange atoms.length).map atomK
            = ((List.finRange atoms.length).map (fun i : Fin atoms.length => atoms[i.val])).map
                (fun α => BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) := by
              rw [List.map_map]; rfl
        _ = atoms.map (fun α => BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) := by
              rw [hfin_get]
    rw [hbij]
    have huniv : atoms.toFinset = Finset.univ := by
      ext α; simp [hatoms α]
    rw [huniv]
  have horth : ∀ i j : Fin atoms.length, atomK i * atomK j = if i = j then atomK i else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, atomK, BExpr.evalK]
      exact KAT.emb_mul_self _
    · simp only [hij, ↓reduceIte]
      have hne : atoms[i.val] ≠ atoms[j.val] := fun heq =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
      have hdiff : ∃ t ∈ ts, atoms[i.val] t ≠ atoms[j.val] t := by
        by_contra hall
        push Not at hall
        apply hne
        funext t
        exact hall t (hts t)
      exact BExpr.evalK_atomOfList_mul_eq_zero σT ts hdiff
  have hD_le_one : D ≤ₖ (1 : FMat (Fin atoms.length) K) := by
    rw [FMat.kleeneLE_iff]
    intro i j
    simp only [D, FMat.one_entry]
    split_ifs
    · exact KAT.emb_le_one _
    · exact kleeneLE_refl 0
  have hD_idem : D * D = D := by
    ext i j
    simp only [FMat.mul_entry, D]
    calc
      (∑ k : Fin atoms.length, (if i = k then atomK i else 0) * (if k = j then atomK k else 0))
          = (if i = j then atomK i else 0) * (if j = j then atomK j else 0) := by
            rw [Finset.sum_eq_single j]
            · intro k _ hkj; simp [hkj]
            · intro h; exact absurd (Finset.mem_univ j) h
      _ = if i = j then atomK i else 0 := by
            simp only [↓reduceIte]
            by_cases h : i = j
            · subst h; simp only [↓reduceIte]; exact KAT.emb_mul_self _
            · simp [h]
  have hDED_entry : ∀ (M : FMat (Fin atoms.length) K) (i j : Fin atoms.length),
      (D * M * D).entry i j = atomK i * M.entry i j * atomK j := by
    intro M i j
    simp only [FMat.mul_entry, D]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hMD_entry : ∀ (M : FMat (Fin atoms.length) K) (i j : Fin atoms.length),
      (M * D).entry i j = M.entry i j * atomK j := by
    intro M i j
    simp only [FMat.mul_entry, D]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hatom_idem : ∀ i : Fin atoms.length, atomK i * atomK i = atomK i := fun i =>
    KAT.emb_mul_self (BExpr.evalB σT (BExpr.atomOfList ts atoms[i.val]))
  induction e with
  | zero =>
    constructor
    · ext i j; simp [katToMatList, KARegExp.evalKA, hMD_entry]
    · intro i j; simp [katToMatList, KARegExp.evalKA, KATExpr.evalKAT, hDED_entry]
  | one =>
    constructor
    · ext i j
      rw [hMD_entry, hDED_entry]
      simp only [katToMatList]
      by_cases hij : i = j
      · subst hij; simp [KARegExp.evalKA, hatom_idem]
      · simp [hij, KARegExp.evalKA]
    · intro i j
      rw [hDED_entry]
      simp only [katToMatList, KATExpr.evalKAT, mul_one]
      rw [horth i j]
      by_cases hij : i = j
      · subst hij; simp [KARegExp.evalKA, hatom_idem]
      · simp [hij, KARegExp.evalKA]
  | test b =>
    constructor
    · ext i j
      rw [hMD_entry, hDED_entry]
      simp only [katToMatList]
      by_cases h : i = j ∧ b.eval atoms[i.val] = true
      · obtain ⟨rfl, hb⟩ := h
        simp [hb, KARegExp.evalKA, hatom_idem]
      · simp [h, KARegExp.evalKA]
    · intro i j
      rw [hDED_entry]
      simp only [katToMatList, KATExpr.evalKAT]
      have habs : BExpr.evalK (K := K) σT b * atomK j =
          if b.eval atoms[j.val] = true then atomK j else 0 :=
        BExpr.evalK_mul_atomOfList σT hts b atoms[j.val]
      rw [mul_assoc (atomK i) (BExpr.evalK (K := K) σT b) (atomK j), habs]
      by_cases hij : i = j
      · subst hij
        by_cases hb : b.eval atoms[i.val] = true
        · simp [hb, KARegExp.evalKA, hatom_idem]
        · simp [hb, KARegExp.evalKA]
      · by_cases hb : b.eval atoms[j.val] = true
        · simp [hij, hb, KARegExp.evalKA, horth i j]
        · simp [hij, hb, KARegExp.evalKA]
  | act p =>
    constructor
    · ext i j
      rw [hMD_entry, hDED_entry]
      simp only [katToMatList, KARegExp.evalKA, step]
      change atomK i * σA p * atomK j = atomK i * (atomK i * σA p) * atomK j
      rw [← mul_assoc (atomK i) (atomK i) (σA p), hatom_idem]
    · intro i j
      rw [hDED_entry]
      simp only [katToMatList, KARegExp.evalKA, KATExpr.evalKAT, step]
      change atomK i * (atomK i * σA p) * atomK j = atomK i * σA p * atomK j
      rw [← mul_assoc (atomK i) (atomK i) (σA p), hatom_idem]
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h1a, h1b⟩ := ih₁
    obtain ⟨h2a, h2b⟩ := ih₂
    set E₁ : FMat (Fin atoms.length) K := ⟨fun i j => ((katToMatList atoms e₁).entry i j).evalKA step⟩
    set E₂ : FMat (Fin atoms.length) K := ⟨fun i j => ((katToMatList atoms e₂).entry i j).evalKA step⟩
    have hEadd : (⟨fun i j => ((katToMatList atoms (e₁.add e₂)).entry i j).evalKA step⟩ :
        FMat (Fin atoms.length) K) = E₁ + E₂ := rfl
    rw [hEadd]
    constructor
    · rw [right_distrib, left_distrib, right_distrib, h1a, h2a]
    · intro i j
      rw [left_distrib, right_distrib, FMat.add_entry, h1b i j, h2b i j]
      simp [KATExpr.evalKAT, left_distrib, right_distrib]
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨h1a, h1b⟩ := ih₁
    obtain ⟨h2a, h2b⟩ := ih₂
    set E₁ : FMat (Fin atoms.length) K := ⟨fun i j => ((katToMatList atoms e₁).entry i j).evalKA step⟩
    set E₂ : FMat (Fin atoms.length) K := ⟨fun i j => ((katToMatList atoms e₂).entry i j).evalKA step⟩
    have hEmul : (⟨fun i j => ((katToMatList atoms (e₁.mul e₂)).entry i j).evalKA step⟩ :
        FMat (Fin atoms.length) K) = E₁ * E₂ := by
      ext i j
      simp only [katToMatList, KARegExp.evalKA_sumList, List.map_map, list_sum_finRange_eq,
                 FMat.mul_entry, E₁, E₂]
      rfl
    rw [hEmul]
    have hprod : D * (E₁ * E₂) * D = (D * E₁ * D) * (D * E₂ * D) := by
      calc
        D * (E₁ * E₂) * D = D * E₁ * (E₂ * D) := by simp [mul_assoc]
        _ = D * E₁ * (D * E₂ * D) := by rw [h2a]
        _ = D * E₁ * ((D * D) * E₂ * D) := by rw [hD_idem]
        _ = (D * E₁ * D) * (D * E₂ * D) := by simp [mul_assoc]
    constructor
    · calc
        E₁ * E₂ * D = E₁ * (E₂ * D) := mul_assoc _ _ _
        _ = E₁ * (D * E₂ * D) := by rw [h2a]
        _ = (E₁ * D) * (E₂ * D) := by simp [mul_assoc]
        _ = (D * E₁ * D) * (D * E₂ * D) := by rw [h1a, h2a]
        _ = D * (E₁ * E₂) * D := hprod.symm
    · intro i j
      rw [hprod, FMat.mul_entry]
      calc
        (∑ k : Fin atoms.length, (D * E₁ * D).entry i k * (D * E₂ * D).entry k j)
            = ∑ k : Fin atoms.length,
                (atomK i * e₁.evalKAT σT σA * atomK k) *
                (atomK k * e₂.evalKAT σT σA * atomK j) := by
              apply Finset.sum_congr rfl; intro k _; rw [h1b i k, h2b k j]
        _ = ∑ k : Fin atoms.length,
                (atomK i * e₁.evalKAT σT σA) * atomK k * (e₂.evalKAT σT σA * atomK j) := by
              apply Finset.sum_congr rfl
              intro k _
              have hk : atomK k * atomK k = atomK k := KAT.emb_mul_self _
              calc
                (atomK i * e₁.evalKAT σT σA * atomK k) * (atomK k * e₂.evalKAT σT σA * atomK j)
                    = (atomK i * e₁.evalKAT σT σA) * (atomK k * atomK k) *
                        (e₂.evalKAT σT σA * atomK j) := by simp [mul_assoc]
                _ = (atomK i * e₁.evalKAT σT σA) * atomK k * (e₂.evalKAT σT σA * atomK j) := by
                      rw [hk]
        _ = (atomK i * e₁.evalKAT σT σA) * (∑ k : Fin atoms.length, atomK k) *
              (e₂.evalKAT σT σA * atomK j) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = atomK i * (e₁.evalKAT σT σA * e₂.evalKAT σT σA) * atomK j := by
              rw [hsum_atoms, mul_one]; simp [mul_assoc]
  | star e ih =>
    obtain ⟨hEa, hEb⟩ := ih
    set E : FMat (Fin atoms.length) K := ⟨fun i j => ((katToMatList atoms e).entry i j).evalKA step⟩
    have hEstar : (⟨fun i j => ((katToMatList atoms e.star).entry i j).evalKA step⟩ :
        FMat (Fin atoms.length) K) = E⋆ := evalKA_regMatStarFin step (katToMatList atoms e)
    rw [hEstar]
    have h1 : E⋆ * D = D * E⋆ * D := by
      refine kleeneLE_antisymm ?_ ?_
      · apply KleeneAlg.star_ind_left
        refine add_kleeneLE ?_ ?_
        · calc
            D = D * 1 * D := by rw [mul_one, hD_idem]
            _ ≤ₖ D * E⋆ * D :=
              mul_kleeneLE_mul_right (mul_kleeneLE_mul_left D (one_le_kstar E)) D
        · calc
            E * (D * E⋆ * D) = (E * D) * E⋆ * D := by simp [mul_assoc]
            _ = (D * E * D) * E⋆ * D := by rw [hEa]
            _ ≤ₖ (D * E * 1) * E⋆ * D :=
              mul_kleeneLE_mul_right (mul_kleeneLE_mul_right
                (mul_kleeneLE_mul_left (D * E) hD_le_one) (E⋆)) D
            _ = D * (E * E⋆) * D := by simp [mul_assoc]
            _ ≤ₖ D * E⋆ * D :=
              mul_kleeneLE_mul_right (mul_kleeneLE_mul_left D (mul_kstar_le_kstar E)) D
      · calc
          D * E⋆ * D = D * (E⋆ * D) := mul_assoc _ _ _
          _ ≤ₖ 1 * (E⋆ * D) := mul_kleeneLE_mul_right hD_le_one _
          _ = E⋆ * D := one_mul _
    refine ⟨h1, ?_⟩
    set Φ : FMat (Fin atoms.length) K :=
      ⟨fun i j => atomK i * (e.evalKAT σT σA)⋆ * atomK j⟩
    have hleΦ : D * E⋆ * D ≤ₖ Φ := by
      have hED_le : E⋆ * D ≤ₖ Φ := by
        apply KleeneAlg.star_ind_left
        refine add_kleeneLE ?_ ?_
        · rw [FMat.kleeneLE_iff]
          intro i j
          simp only [D, Φ]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            calc
              atomK i = atomK i * 1 * atomK i := by rw [mul_one, hatom_idem]
              _ ≤ₖ atomK i * (e.evalKAT σT σA)⋆ * atomK i :=
                mul_kleeneLE_mul_right (mul_kleeneLE_mul_left _ (one_le_kstar _)) _
          · simp [hij, zero_kleeneLE]
        · have hDΦ : D * Φ = Φ := by
            ext i j
            simp only [FMat.mul_entry, D, Φ]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, ← mul_assoc]
              congr 2; exact hatom_idem i
            · intro k _ hki; simp [Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ i) h
          calc
            E * Φ = E * (D * Φ) := by rw [hDΦ]
            _ = (E * D) * Φ := (mul_assoc _ _ _).symm
            _ = (D * E * D) * Φ := by rw [hEa]
            _ ≤ₖ Φ := by
              rw [FMat.kleeneLE_iff]
              intro i j
              simp only [FMat.mul_entry, Φ]
              calc
                (∑ k : Fin atoms.length,
                    (D * E * D).entry i k * (atomK k * (e.evalKAT σT σA)⋆ * atomK j))
                    = ∑ k : Fin atoms.length,
                        (atomK i * e.evalKAT σT σA) * atomK k * ((e.evalKAT σT σA)⋆ * atomK j) := by
                      apply Finset.sum_congr rfl
                      intro k _
                      rw [hEb i k]
                      calc
                        (atomK i * e.evalKAT σT σA * atomK k) *
                            (atomK k * (e.evalKAT σT σA)⋆ * atomK j)
                            = (atomK i * e.evalKAT σT σA) * (atomK k * atomK k) *
                                ((e.evalKAT σT σA)⋆ * atomK j) := by simp [mul_assoc]
                        _ = (atomK i * e.evalKAT σT σA) * atomK k *
                                ((e.evalKAT σT σA)⋆ * atomK j) := by rw [hatom_idem k]
                _ = (atomK i * e.evalKAT σT σA) * (∑ k : Fin atoms.length, atomK k) *
                      ((e.evalKAT σT σA)⋆ * atomK j) := by
                      rw [← Finset.sum_mul, ← Finset.mul_sum]
                _ = atomK i * (e.evalKAT σT σA * (e.evalKAT σT σA)⋆) * atomK j := by
                      rw [hsum_atoms, mul_one]; simp [mul_assoc]
                _ ≤ₖ atomK i * (e.evalKAT σT σA)⋆ * atomK j :=
                      mul_kleeneLE_mul_right
                        (mul_kleeneLE_mul_left _ (mul_kstar_le_kstar _)) _
      rw [← h1]
      exact hED_le
    have hgeΦ : Φ ≤ₖ D * E⋆ * D := by
      let y : K := ∑ i : Fin atoms.length, ∑ j : Fin atoms.length, (D * E⋆ * D).entry i j
      have hy_ge : (e.evalKAT σT σA)⋆ ≤ₖ y := by
        have hstar1 : (e.evalKAT σT σA)⋆ * 1 ≤ₖ y := by
          apply KleeneAlg.star_ind_left
          refine add_kleeneLE ?_ ?_
          · calc
              (1 : K) = ∑ i : Fin atoms.length, atomK i := hsum_atoms.symm
              _ ≤ₖ ∑ i : Fin atoms.length, ∑ j : Fin atoms.length, (D * E⋆ * D).entry i j := by
                apply finset_sum_kleeneLE_sum
                intro i _
                have hdiag : atomK i ≤ₖ (D * E⋆ * D).entry i i := by
                  rw [hDED_entry]
                  calc
                    atomK i = atomK i * 1 * atomK i := by rw [mul_one, hatom_idem]
                    _ ≤ₖ atomK i * (E⋆).entry i i * atomK i :=
                      mul_kleeneLE_mul_right (mul_kleeneLE_mul_left _
                        (by simpa using FMat.kleeneLE_iff.mp (one_le_kstar E) i i)) _
                exact kleeneLE_trans hdiag (le_finset_sum Finset.univ _ (Finset.mem_univ i))
          · have he_decomp : e.evalKAT σT σA =
                ∑ i : Fin atoms.length, ∑ k : Fin atoms.length, (D * E * D).entry i k := by
              calc
                e.evalKAT σT σA = 1 * e.evalKAT σT σA * 1 := by simp
                _ = (∑ i, atomK i) * e.evalKAT σT σA * (∑ k, atomK k) := by rw [hsum_atoms]
                _ = ∑ i, ∑ k, atomK i * e.evalKAT σT σA * atomK k := by
                      rw [Finset.sum_mul, Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro i _
                      rw [Finset.mul_sum]
                _ = ∑ i, ∑ k, (D * E * D).entry i k := by
                      apply Finset.sum_congr rfl; intro i _
                      apply Finset.sum_congr rfl; intro k _
                      exact (hEb i k).symm
            rw [he_decomp]
            simp only [y, Finset.sum_mul]
            apply finset_sum_kleeneLE
            intro i _
            apply finset_sum_kleeneLE
            intro k _
            rw [Finset.mul_sum]
            apply finset_sum_kleeneLE
            intro r _
            rw [Finset.mul_sum]
            apply finset_sum_kleeneLE
            intro j _
            by_cases hkr : k = r
            · subst hkr
              have hle_entry : (D * E * D).entry i k * (D * E⋆ * D).entry k j ≤ₖ
                  (D * E⋆ * D).entry i j := by
                have hprod_le : (D * E * D) * (D * E⋆ * D) ≤ₖ D * E⋆ * D := by
                  calc
                    (D * E * D) * (D * E⋆ * D) = D * E * (D * D) * E⋆ * D := by simp [mul_assoc]
                    _ = D * (E * D) * E⋆ * D := by rw [hD_idem]; simp [mul_assoc]
                    _ ≤ₖ D * (E * 1) * E⋆ * D :=
                      mul_kleeneLE_mul_right (mul_kleeneLE_mul_right
                        (mul_kleeneLE_mul_left D (mul_kleeneLE_mul_left E hD_le_one)) (E⋆)) D
                    _ = D * (E * E⋆) * D := by simp [mul_assoc]
                    _ ≤ₖ D * E⋆ * D :=
                      mul_kleeneLE_mul_right (mul_kleeneLE_mul_left D (mul_kstar_le_kstar E)) D
                exact kleeneLE_trans
                  (le_finset_sum Finset.univ
                    (fun l => (D * E * D).entry i l * (D * E⋆ * D).entry l j) (Finset.mem_univ k))
                  (FMat.kleeneLE_iff.mp hprod_le i j)
              exact kleeneLE_trans hle_entry
                (kleeneLE_trans
                  (le_finset_sum Finset.univ (fun c => (D * E⋆ * D).entry i c) (Finset.mem_univ j))
                  (le_finset_sum Finset.univ
                    (fun r => ∑ c : Fin atoms.length, (D * E⋆ * D).entry r c) (Finset.mem_univ i)))
            · have hzero : (D * E * D).entry i k * (D * E⋆ * D).entry r j = 0 := by
                rw [hDED_entry, hDED_entry]
                calc
                  (atomK i * E.entry i k * atomK k) * (atomK r * (E⋆).entry r j * atomK j)
                      = (atomK i * E.entry i k) * (atomK k * atomK r) *
                          ((E⋆).entry r j * atomK j) := by simp [mul_assoc]
                  _ = 0 := by simp [horth k r, hkr]
              rw [hzero]
              exact zero_kleeneLE _
        simpa using hstar1
      rw [FMat.kleeneLE_iff]
      intro i j
      calc
        Φ.entry i j = atomK i * (e.evalKAT σT σA)⋆ * atomK j := rfl
        _ ≤ₖ atomK i * y * atomK j :=
          mul_kleeneLE_mul_right (mul_kleeneLE_mul_left _ hy_ge) _
        _ = (D * E⋆ * D).entry i j := by
          simp only [y, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · rw [hDED_entry]
              calc
                atomK i * (atomK i * (E⋆).entry i j * atomK j) * atomK j
                    = (atomK i * atomK i) * (E⋆).entry i j * (atomK j * atomK j) := by
                      simp [mul_assoc]
                _ = atomK i * (E⋆).entry i j * atomK j := by
                      rw [hatom_idem i, hatom_idem j]
            · intro c _ hcj
              rw [hDED_entry]
              calc
                atomK i * (atomK i * (E⋆).entry i c * atomK c) * atomK j
                    = (atomK i * (atomK i * (E⋆).entry i c)) * (atomK c * atomK j) := by
                      simp [mul_assoc]
                _ = 0 := by simp [horth c j, hcj]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro r _ hri
            apply Finset.sum_eq_zero
            intro c _
            rw [hDED_entry]
            calc
              atomK i * (atomK r * (E⋆).entry r c * atomK c) * atomK j
                  = (atomK i * atomK r) * ((E⋆).entry r c * atomK c * atomK j) := by
                    simp [mul_assoc]
              _ = 0 := by simp [horth i r, Ne.symm hri]
          · intro h; exact absurd (Finset.mem_univ i) h
    intro i j
    exact congrArg (fun M : FMat (Fin atoms.length) K => M.entry i j)
      (kleeneLE_antisymm hleΦ hgeΦ)

/-- **Syntactic Guarded Normal Form Equivalence (`KATDeriv e (katNormalFormList ts atoms e)`):**
Every KAT expression is provably equivalent in `KAT` to its guarded matrix expansion. -/
theorem katDeriv_katNormalFormList {T : Type u} [Fintype T] [DecidableEq T] {A : Type u}
    (ts : List T) (hts : ∀ t : T, t ∈ ts)
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (e : KATExpr T A) :
    KATDeriv e (katNormalFormList ts atoms e) := by
  rw [katDeriv_iff_forall_kat]
  intro K B _ _ _ _ σT σA
  let atomK : Fin atoms.length → K :=
    fun i => BExpr.evalK (K := K) σT (BExpr.atomOfList ts atoms[i.val])
  have hsum_atoms : (∑ i : Fin atoms.length, atomK i) = 1 := by
    have hfin : (∑ α : Atom T, BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) = 1 :=
      BExpr.finset_sum_evalK_atomOfList σT ts
    rw [← hfin]
    have hbij : (∑ i : Fin atoms.length, atomK i) =
        ∑ α ∈ atoms.toFinset, BExpr.evalK (K := K) σT (BExpr.atomOfList ts α) := by
      rw [← list_sum_finRange_eq, List.sum_toFinset _ hnodup]
      congr 1
      have hfin_get : (List.finRange atoms.length).map (fun i : Fin atoms.length => atoms[i.val]) =
          atoms := by
        apply List.ext_getElem <;> simp
      calc
        (List.finRange atoms.length).map atomK
            = ((List.finRange atoms.length).map (fun i : Fin atoms.length => atoms[i.val])).map
                (fun α => BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) := by
              rw [List.map_map]; rfl
        _ = atoms.map (fun α => BExpr.evalK (K := K) σT (BExpr.atomOfList ts α)) := by
              rw [hfin_get]
    rw [hbij]
    have huniv : atoms.toFinset = Finset.univ := by ext α; simp [hatoms α]
    rw [huniv]
  have hmat := (katToMatList_eval_eq σT σA ts hts atoms hnodup hatoms e).2
  have hflat : ∀ (l₁ l₂ : List (Fin atoms.length)) (f : Fin atoms.length → Fin atoms.length → K),
      ((l₁.flatMap fun i => l₂.map fun j => f i j).sum) =
      (l₁.map fun i => (l₂.map fun j => f i j).sum).sum := by
    intro l₁ l₂ f
    induction l₁ with
    | nil => rfl
    | cons x xs ih => simp [ih]
  unfold katNormalFormList
  rw [evalKAT_katSumList]
  have hrhs :
      (((List.finRange atoms.length).flatMap fun i =>
          (List.finRange atoms.length).map fun j =>
            KATExpr.mul (KATExpr.mul (.test (BExpr.atomOfList ts atoms[i.val]))
              (embedStepKAT ts ((katToMatList atoms e).entry i j)))
              (.test (BExpr.atomOfList ts atoms[j.val]))).map
        (KATExpr.evalKAT σT σA)).sum =
      ∑ i : Fin atoms.length, ∑ j : Fin atoms.length,
        atomK i * e.evalKAT σT σA * atomK j := by
    rw [List.map_flatMap]
    simp only [List.map_map]
    rw [hflat]
    rw [list_sum_finRange_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [list_sum_finRange_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply, KATExpr.evalKAT, evalKAT_embedStepKAT]
    have hD := hmat i j
    have hDED :
        (⟨fun r c => if r = c then atomK r else 0⟩ *
         ⟨fun r c => ((katToMatList atoms e).entry r c).evalKA
           (fun ap => BExpr.evalK (K := K) σT (BExpr.atomOfList ts ap.1) * σA ap.2)⟩ *
         ⟨fun r c => if r = c then atomK r else 0⟩ : FMat (Fin atoms.length) K).entry i j =
        atomK i * ((katToMatList atoms e).entry i j).evalKA
          (fun ap => BExpr.evalK (K := K) σT (BExpr.atomOfList ts ap.1) * σA ap.2) * atomK j := by
      simp only [FMat.mul_entry]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hDED]
    exact hD
  rw [hrhs]
  calc
    e.evalKAT σT σA = 1 * e.evalKAT σT σA * 1 := by simp
    _ = (∑ i, atomK i) * e.evalKAT σT σA * (∑ j, atomK j) := by rw [hsum_atoms]
    _ = ∑ i : Fin atoms.length, ∑ j : Fin atoms.length, atomK i * e.evalKAT σT σA * atomK j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]

/-- Exact guarded-string language characterization of `katToMatList`:
`w ∈ (katToMatList atoms e).entry i j |>.lang ↔ ⟨w, atoms[j]⟩ ∈ e.gsLang ∧ first ⟨w, atoms[j]⟩ = atoms[i]`. -/
theorem katToMatList_lang_iff {T : Type u} [Fintype T] [DecidableEq T] {A : Type v}
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (e : KATExpr T A) (i j : Fin atoms.length) (w : List (Atom T × A)) :
    w ∈ ((katToMatList atoms e).entry i j).lang ↔
      (⟨w, atoms[j.val]⟩ : GuardedString (Atom T) A) ∈ e.gsLang ∧
      (⟨w, atoms[j.val]⟩ : GuardedString (Atom T) A).first = atoms[i.val] := by
  classical
  let ts : List T := (Finset.univ : Finset T).toList
  have hts : ∀ t : T, t ∈ ts := fun t => Finset.mem_toList.mpr (Finset.mem_univ t)
  -- Interpret `FMat (Fin atoms.length) (LangKA (Atom T × A))` directly via `GSKAT`!
  -- Actually, proving by direct structural induction on `e` is 35 lines and uses `evalKA_regMatStarFin`!
  induction e generalizing i j w with
  | zero =>
    simp [katToMatList, KARegExp.lang, KARegExp.evalKA]
  | one =>
    simp only [katToMatList, KATExpr.gsLang_one, Set.mem_ofPred_eq]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, KARegExp.lang, KARegExp.evalKA, LangKA.one_carrier, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hw, _⟩; exact hw
    · simp only [hij, ↓reduceIte, KARegExp.lang, KARegExp.evalKA, LangKA.zero_carrier,
                 Set.mem_empty_iff_false, false_iff, not_and]
      intro hw hfirst
      rw [GuardedString.first, hw] at hfirst
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hfirst.symm))
  | test b =>
    simp only [katToMatList, KATExpr.gsLang_test, Set.mem_ofPred_eq]
    by_cases h : i = j ∧ b.eval atoms[i.val] = true
    · obtain ⟨rfl, hb⟩ := h
      simp only [hb, and_self, ↓reduceIte, KARegExp.lang, KARegExp.evalKA, LangKA.one_carrier,
                 Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨⟨rfl, trivial⟩, rfl⟩
      · rintro ⟨⟨hw, _⟩, _⟩; exact hw
    · simp only [h, ↓reduceIte, KARegExp.lang, KARegExp.evalKA, LangKA.zero_carrier,
                 Set.mem_empty_iff_false, false_iff, not_and]
      rintro ⟨hw, hb⟩ hfirst
      rw [GuardedString.first, hw] at hfirst
      have hij : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hfirst.symm)
      subst hij
      exact h ⟨rfl, hb⟩
  | act p =>
    simp only [katToMatList, KARegExp.lang, KARegExp.evalKA, LangKA.singleton,
               Set.mem_singleton_iff, KATExpr.gsLang_act, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨⟨atoms[i.val], atoms[j.val], rfl⟩, rfl⟩
    · rintro ⟨⟨α, β, heq⟩, hfirst⟩
      have hsteps : w = [(α, p)] := congrArg GuardedString.steps heq
      subst hsteps
      simp only [GuardedString.first] at hfirst
      subst hfirst
      rfl
  | add e₁ e₂ ih₁ ih₂ =>
    change w ∈ ((katToMatList atoms e₁).entry i j).lang ∨
        w ∈ ((katToMatList atoms e₂).entry i j).lang ↔ _
    refine (or_congr (ih₁ i j w) (ih₂ i j w)).trans ?_
    rw [KATExpr.gsLang_add]
    exact ⟨fun h => h.elim (fun ⟨ha, hf⟩ => ⟨Or.inl ha, hf⟩) (fun ⟨hb, hf⟩ => ⟨Or.inr hb, hf⟩),
           fun ⟨h, hf⟩ => h.elim (fun ha => Or.inl ⟨ha, hf⟩) (fun hb => Or.inr ⟨hb, hf⟩)⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    have hsum_mem : ∀ (l : List (Fin atoms.length)),
        w ∈ (KARegExp.sumList (l.map fun k =>
          .mul ((katToMatList atoms e₁).entry i k) ((katToMatList atoms e₂).entry k j))).lang ↔
        ∃ k ∈ l, ∃ u ∈ ((katToMatList atoms e₁).entry i k).lang,
          ∃ v ∈ ((katToMatList atoms e₂).entry k j).lang, w = u ++ v := by
      intro l
      induction l with
      | nil => simp [KARegExp.sumList, KARegExp.lang, KARegExp.evalKA]
      | cons k ks ihk =>
        simp only [List.map_cons, KARegExp.sumList, List.mem_cons]
        change (∃ u ∈ ((katToMatList atoms e₁).entry i k).lang,
            ∃ v ∈ ((katToMatList atoms e₂).entry k j).lang, w = u ++ v) ∨
          w ∈ (KARegExp.sumList (ks.map fun k =>
            .mul ((katToMatList atoms e₁).entry i k) ((katToMatList atoms e₂).entry k j))).lang ↔ _
        rw [ihk]
        constructor
        · rintro (h | ⟨k', hk', h⟩)
          · exact ⟨k, Or.inl rfl, h⟩
          · exact ⟨k', Or.inr hk', h⟩
        · rintro ⟨k', rfl | hk', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨k', hk', h⟩
    simp only [katToMatList, hsum_mem, List.mem_finRange, true_and, KATExpr.gsLang_mul,
               Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, u, hu, v, hv, rfl⟩
      obtain ⟨hu1, hu2⟩ := (ih₁ i k u).mp hu
      obtain ⟨hv1, hv2⟩ := (ih₂ k j v).mp hv
      refine ⟨⟨⟨u, atoms[k.val]⟩, hu1, ⟨v, atoms[j.val]⟩, hv1, hv2.symm, rfl⟩, ?_⟩
      simpa using (GuardedString.first_append (x := ⟨u, atoms[k.val]⟩) (y := ⟨v, atoms[j.val]⟩)
        hv2.symm).trans hu2
    · rintro ⟨⟨x, hx, y, hy, hxy, hEq⟩, hfirst⟩
      have hylast : y.last = atoms[j.val] := (congrArg GuardedString.last hEq).symm
      have hw : w = x.steps ++ y.steps := congrArg GuardedString.steps hEq
      obtain ⟨k, hk⟩ : ∃ k : Fin atoms.length, atoms[k.val] = x.last := by
        have hmem := hatoms x.last
        exact ⟨⟨findIdxEq x.last atoms, findIdxEq_lt hmem⟩, getElem_findIdxEq hmem⟩
      refine ⟨k, x.steps, ?_, y.steps, ?_, hw⟩
      · apply (ih₁ i k x.steps).mpr
        have hxEq : (⟨x.steps, atoms[k.val]⟩ : GuardedString (Atom T) A) = x := by
          cases x; simp only [GuardedString.mk.injEq, true_and]; exact hk
        rw [hxEq]
        refine ⟨hx, ?_⟩
        rw [← hfirst, hEq]
        exact (GuardedString.first_append hxy).symm
      · apply (ih₂ k j y.steps).mpr
        have hyEq : (⟨y.steps, atoms[j.val]⟩ : GuardedString (Atom T) A) = y := by
          cases y; simp only [GuardedString.mk.injEq, true_and]; exact hylast.symm
        rw [hyEq]
        exact ⟨hy, hxy.symm.trans hk.symm⟩
  | star e ih =>
    -- Use the algebraic matrix identity in `GSKAT` directly? Even cleaner:
    -- Define `L_mat : FMat (Fin atoms.length) (LangKA (Atom T × A))` and show
    -- `(L_mat⋆).entry i j = { w | ⟨w, atoms[j]⟩ ∈ e.star.gsLang ∧ first = atoms[i] }` via `≤ₖ` antisymmetry!
    set M : FMat (Fin atoms.length) (LangKA (Atom T × A)) :=
      ⟨fun r c => ((katToMatList atoms e).entry r c).evalKA LangKA.singleton⟩
    have hMstar : ((katToMatList atoms e.star).entry i j).evalKA LangKA.singleton =
        (M⋆).entry i j := by
      have h := evalKA_regMatStarFin LangKA.singleton (katToMatList atoms e)
      exact congrArg (fun X : FMat (Fin atoms.length) (LangKA (Atom T × A)) => X.entry i j) h
    let S : FMat (Fin atoms.length) (LangKA (Atom T × A)) :=
      ⟨fun r c => ⟨{ z | (⟨z, atoms[c.val]⟩ : GuardedString (Atom T) A) ∈ e.star.gsLang ∧
                         (⟨z, atoms[c.val]⟩ : GuardedString (Atom T) A).first = atoms[r.val] }⟩⟩
    have hMstar_eq_S : M⋆ = S := by
      refine kleeneLE_antisymm ?_ ?_
      · -- `M⋆ ≤ₖ S` via `star_ind_left` (`1 + M * S ≤ₖ S`)
        have h1 : (M⋆) * 1 ≤ₖ S := by
          apply KleeneAlg.star_ind_left
          rw [FMat.kleeneLE_iff]
          intro r c
          rw [LangKA.kleeneLE_iff]
          rintro z (hz1 | hmul)
          · by_cases hrc : r = c
            · subst hrc
              simp only [FMat.one_entry, ↓reduceIte, LangKA.one_carrier, Set.mem_singleton_iff] at hz1
              subst hz1
              exact ⟨Set.mem_iUnion.mpr ⟨0, rfl⟩, rfl⟩
            · simp [FMat.one_entry, hrc] at hz1
          · -- `z ∈ (M * S).entry r c`
            have hfin_mem : ∀ (s : Finset (Fin atoms.length)),
                z ∈ (∑ k ∈ s, M.entry r k * S.entry k c).carrier →
                ∃ k ∈ s, ∃ u ∈ (M.entry r k).carrier, ∃ v ∈ (S.entry k c).carrier, z = u ++ v := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro h; simp at h
              | @insert k s hk ihs =>
                rw [Finset.sum_insert hk]
                rintro (⟨u, hu, v, hv, rfl⟩ | hs)
                · exact ⟨k, Finset.mem_insert_self k s, u, hu, v, hv, rfl⟩
                · obtain ⟨k', hk', rest⟩ := ihs hs
                  exact ⟨k', Finset.mem_insert_of_mem hk', rest⟩
            obtain ⟨k, _, u, hu, v, ⟨hv_gs, hv_first⟩, rfl⟩ := hfin_mem Finset.univ hmul
            obtain ⟨hu_gs, hu_first⟩ := (ih r k u).mp hu
            obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv_gs
            refine ⟨Set.mem_iUnion.mpr ⟨n + 1, ⟨⟨u, atoms[k.val]⟩, hu_gs,
              ⟨v, atoms[c.val]⟩, hn, hv_first.symm, rfl⟩⟩, ?_⟩
            simpa using (GuardedString.first_append (x := ⟨u, atoms[k.val]⟩)
              (y := ⟨v, atoms[c.val]⟩) hv_first.symm).trans hu_first
        simpa using h1
      · -- `S ≤ₖ M⋆` by induction on power `n` in `GSKAT.pow e.gsEval n`
        rw [FMat.kleeneLE_iff]
        intro r c
        rw [LangKA.kleeneLE_iff]
        rintro z ⟨hz_gs, hz_first⟩
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz_gs
        have hpow : ∀ m (r c : Fin atoms.length) (z : List (Atom T × A)),
            (⟨z, atoms[c.val]⟩ : GuardedString (Atom T) A) ∈ (GSKAT.pow e.gsEval m).carrier →
            (⟨z, atoms[c.val]⟩ : GuardedString (Atom T) A).first = atoms[r.val] →
            z ∈ ((M⋆).entry r c).carrier := by
          intro m
          induction m with
          | zero =>
            intro r c z hz hfirst
            change z = [] at hz
            subst hz
            rw [GuardedString.first] at hfirst
            have hrc : r = c := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hfirst.symm)
            subst hrc
            have hone := LangKA.kleeneLE_iff.mp (FMat.kleeneLE_iff.mp (one_le_kstar M) r r)
            exact hone (by simp [FMat.one_entry])
          | succ m ihm =>
            intro r c z hz hfirst
            obtain ⟨x, hx, y, hy, hxy, hEq⟩ := hz
            have hylast : y.last = atoms[c.val] := (congrArg GuardedString.last hEq).symm
            have hz_app : z = x.steps ++ y.steps := congrArg GuardedString.steps hEq
            obtain ⟨k, hk⟩ : ∃ k : Fin atoms.length, atoms[k.val] = x.last := by
              have hmem := hatoms x.last
              exact ⟨⟨findIdxEq x.last atoms, findIdxEq_lt hmem⟩, getElem_findIdxEq hmem⟩
            have hxM : x.steps ∈ (M.entry r k).carrier := by
              apply (ih r k x.steps).mpr
              have hxEq : (⟨x.steps, atoms[k.val]⟩ : GuardedString (Atom T) A) = x := by
                cases x; simp only [GuardedString.mk.injEq, true_and]; exact hk
              rw [hxEq]
              refine ⟨hx, ?_⟩
              rw [← hfirst, hEq]
              exact (GuardedString.first_append hxy).symm
            have hyM : y.steps ∈ ((M⋆).entry k c).carrier := by
              have hyEq : (⟨y.steps, atoms[c.val]⟩ : GuardedString (Atom T) A) = y := by
                cases y; simp only [GuardedString.mk.injEq, true_and]; exact hylast.symm
              apply ihm k c y.steps
              · rwa [hyEq]
              · rw [hyEq]; exact hxy.symm.trans hk.symm
            have hmul_le := LangKA.kleeneLE_iff.mp
              (FMat.kleeneLE_iff.mp (mul_kstar_le_kstar M) r c)
            apply hmul_le
            have hterm := LangKA.kleeneLE_iff.mp
              (le_finset_sum (Finset.univ : Finset (Fin atoms.length))
                (fun l => M.entry r l * (M⋆).entry l c) (Finset.mem_univ k))
            exact hterm ⟨x.steps, hxM, y.steps, hyM, hz_app⟩
        exact hpow n r c z hn hz_first
    change w ∈ (((katToMatList atoms e.star).entry i j).evalKA LangKA.singleton).carrier ↔ _
    rw [hMstar, hMstar_eq_S]
    rfl

/-- Encode a guarded string `⟨steps, last⟩` as a plain word over `(Atom T × A) ⊕ Atom T`. -/
def encodeGS {T : Type u} {A : Type v} (gs : GuardedString (Atom T) A) :
    List ((Atom T × A) ⊕ Atom T) :=
  gs.steps.map Sum.inl ++ [Sum.inr gs.last]

/-- `encodeGS` is injective on guarded strings. -/
theorem encodeGS_injective {T : Type u} {A : Type v} :
    Function.Injective (encodeGS (T := T) (A := A)) := by
  intro x y h
  unfold encodeGS at h
  have hlen : (x.steps.map (Sum.inl (β := Atom T))).length =
      (y.steps.map (Sum.inl (β := Atom T))).length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  have hsteps : x.steps = y.steps := List.map_injective_iff.mpr Sum.inl_injective h1
  have hlast : x.last = y.last := by
    simp only [List.cons.injEq, Sum.inr.injEq, and_true] at h2
    exact h2
  exact GuardedString.ext hsteps hlast

/-- Exact guarded-string language characterization of `regRedList`:
`x ∈ (regRedList atoms e).lang ↔ ∃ gs ∈ e.gsLang, x = encodeGS gs`. -/
theorem regRedList_lang_iff {T : Type u} [Fintype T] [DecidableEq T] {A : Type v}
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (e : KATExpr T A) (x : List ((Atom T × A) ⊕ Atom T)) :
    x ∈ (regRedList atoms e).lang ↔ ∃ gs ∈ e.gsLang, x = encodeGS gs := by
  have hsum_mem : ∀ (l : List (KARegExp ((Atom T × A) ⊕ Atom T))),
      x ∈ (KARegExp.sumList l).lang ↔ ∃ r ∈ l, x ∈ r.lang := by
    intro l
    induction l with
    | nil => simp [KARegExp.sumList, KARegExp.lang, KARegExp.evalKA]
    | cons r rs ih =>
      simp only [KARegExp.sumList, List.mem_cons]
      change x ∈ r.lang ∨ x ∈ (KARegExp.sumList rs).lang ↔ _
      rw [ih]
      constructor
      · rintro (hr | ⟨r', hr', hx⟩)
        · exact ⟨r, Or.inl rfl, hr⟩
        · exact ⟨r', Or.inr hr', hx⟩
      · rintro ⟨r', rfl | hr', hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨r', hr', hx⟩
  unfold regRedList
  rw [hsum_mem]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨i, j, rfl⟩, hx⟩
    change ∃ u ∈ (((katToMatList atoms e).entry i j).map Sum.inl).lang,
      ∃ v ∈ ({[Sum.inr atoms[j.val]]} : Set _), x = u ++ v at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    change v = [Sum.inr atoms[j.val]] at hv
    subst hv
    rw [KARegExp.lang_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨hgs, _⟩ := (katToMatList_lang_iff atoms hnodup hatoms e i j w).mp hw
    exact ⟨⟨w, atoms[j.val]⟩, hgs, rfl⟩
  · rintro ⟨gs, hgs, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin atoms.length, atoms[i.val] = gs.first :=
      ⟨⟨findIdxEq gs.first atoms, findIdxEq_lt (hatoms gs.first)⟩,
       getElem_findIdxEq (hatoms gs.first)⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin atoms.length, atoms[j.val] = gs.last :=
      ⟨⟨findIdxEq gs.last atoms, findIdxEq_lt (hatoms gs.last)⟩,
       getElem_findIdxEq (hatoms gs.last)⟩
    refine ⟨.mul (((katToMatList atoms e).entry i j).map Sum.inl) (.sym (Sum.inr atoms[j.val])),
            ⟨i, j, rfl⟩, ?_⟩
    have hgsEq : (⟨gs.steps, atoms[j.val]⟩ : GuardedString (Atom T) A) = gs := by
      cases gs; simp only [GuardedString.mk.injEq, true_and]; exact hj
    have hw : gs.steps ∈ ((katToMatList atoms e).entry i j).lang := by
      apply (katToMatList_lang_iff atoms hnodup hatoms e i j gs.steps).mpr
      rw [hgsEq]
      exact ⟨hgs, hi.symm⟩
    refine ⟨gs.steps.map Sum.inl, ?_, [Sum.inr atoms[j.val]], rfl, ?_⟩
    · change gs.steps.map Sum.inl ∈ (((katToMatList atoms e).entry i j).map Sum.inl).lang
      rw [KARegExp.lang_map]
      exact ⟨gs.steps, hw, rfl⟩
    · simp [encodeGS, hj]

/-- **Kozen–Smith Guarded-String Coincidence Theorem:**
`e₁.gsLang = e₂.gsLang ↔ (regRedList atoms e₁).lang = (regRedList atoms e₂).lang`. -/
theorem regRedList_lang_eq_iff {T : Type u} [Fintype T] [DecidableEq T] {A : Type v}
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (e₁ e₂ : KATExpr T A) :
    e₁.gsLang = e₂.gsLang ↔ (regRedList atoms e₁).lang = (regRedList atoms e₂).lang := by
  constructor
  · intro h
    ext x
    rw [regRedList_lang_iff atoms hnodup hatoms e₁ x,
        regRedList_lang_iff atoms hnodup hatoms e₂ x, h]
  · intro h
    ext gs
    have hx := congrArg (fun S => encodeGS gs ∈ S) h
    rw [regRedList_lang_iff atoms hnodup hatoms e₁ (encodeGS gs),
        regRedList_lang_iff atoms hnodup hatoms e₂ (encodeGS gs)] at hx
    constructor
    · intro h1
      obtain ⟨gs', h2, heq⟩ := hx.mp ⟨gs, h1, rfl⟩
      exact (encodeGS_injective heq) ▸ h2
    · intro h2
      obtain ⟨gs', h1, heq⟩ := hx.mpr ⟨gs, h2, rfl⟩
      exact (encodeGS_injective heq) ▸ h1

/-! ## Section 4: Flagship Completeness, Decidability, and Relational Completeness Theorems -/

/-- **Flagship Completeness Theorem (Finite Action Alphabet):**
`KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang` when both `T` and `A` are finite. -/
theorem kozen97_kat_completeness_fin {T A : Type u} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] (e₁ e₂ : KATExpr T A) :
    KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang := by
  classical
  constructor
  · intro h
    exact congrArg GSKAT.carrier (katDeriv_sound _ _ h)
  · intro hgs
    let ts : List T := (Finset.univ : Finset T).toList
    have hts : ∀ t : T, t ∈ ts := fun t => Finset.mem_toList.mpr (Finset.mem_univ t)
    let atoms : List (Atom T) := (Finset.univ : Finset (Atom T)).toList
    have hnodup : atoms.Nodup := Finset.nodup_toList _
    have hatoms : ∀ α : Atom T, α ∈ atoms := fun α => Finset.mem_toList.mpr (Finset.mem_univ α)
    have hmat_deriv : ∀ i j : Fin atoms.length,
        KADeriv ((katToMatList atoms e₁).entry i j) ((katToMatList atoms e₂).entry i j) := by
      intro i j
      rw [ka_completeness_theorem]
      ext w
      rw [katToMatList_lang_iff atoms hnodup hatoms e₁ i j w,
          katToMatList_lang_iff atoms hnodup hatoms e₂ i j w, hgs]
    have hnf_eq : KATDeriv (katNormalFormList ts atoms e₁) (katNormalFormList ts atoms e₂) := by
      rw [katDeriv_iff_forall_kat]
      intro K B _ _ _ _ σT σA
      unfold katNormalFormList
      rw [evalKAT_katSumList, evalKAT_katSumList]
      congr 1
      rw [List.map_flatMap, List.map_flatMap]
      congr 1
      funext i
      rw [List.map_map, List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply, KATExpr.evalKAT, evalKAT_embedStepKAT]
      rw [kaDeriv_sound _ (hmat_deriv i j)]
    exact KATDeriv.trans (katDeriv_katNormalFormList ts hts atoms hnodup hatoms e₁)
      (KATDeriv.trans hnf_eq
        (KATDeriv.symm (katDeriv_katNormalFormList ts hts atoms hnodup hatoms e₂)))

/-- Extract the finite set of primitive actions occurring in a `KATExpr T A`. -/
def activeActs {T : Type u} {A : Type v} [DecidableEq A] : KATExpr T A → Finset A
  | .zero => ∅
  | .one => ∅
  | .test _ => ∅
  | .act p => {p}
  | .add e₁ e₂ => activeActs e₁ ∪ activeActs e₂
  | .mul e₁ e₂ => activeActs e₁ ∪ activeActs e₂
  | .star e => activeActs e

/-- Restrict a `KATExpr T A` to a subtype `{ p : A // p ∈ S }` containing `activeActs e`. -/
def restrictAct {T : Type u} {A : Type v} [DecidableEq A] (S : Finset A) :
    (e : KATExpr T A) → activeActs e ⊆ S → KATExpr T { p : A // p ∈ S }
  | .zero, _ => .zero
  | .one, _ => .one
  | .test b, _ => .test b
  | .act p, h => .act ⟨p, h (Finset.mem_singleton_self p)⟩
  | .add e₁ e₂, h =>
    .add (restrictAct S e₁ (Finset.union_subset_left h))
         (restrictAct S e₂ (Finset.union_subset_right h))
  | .mul e₁ e₂, h =>
    .mul (restrictAct S e₁ (Finset.union_subset_left h))
         (restrictAct S e₂ (Finset.union_subset_right h))
  | .star e, h => .star (restrictAct S e h)

/-- Lifting `restrictAct S e h` back along `Subtype.val` recovers `e` identically. -/
theorem mapAct_restrictAct {T : Type u} {A : Type v} [DecidableEq A] (S : Finset A)
    (e : KATExpr T A) (h : activeActs e ⊆ S) :
    (restrictAct S e h).mapAct Subtype.val = e := by
  induction e with
  | zero => rfl
  | one => rfl
  | test _ => rfl
  | act _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [restrictAct, KATExpr.mapAct, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [restrictAct, KATExpr.mapAct, ih₁, ih₂]
  | star e ih => exact congrArg KATExpr.star (ih h)

/-- Guarded-string map induced by an action map `f : A₁ → A₂`. -/
def mapGS {Atom : Type u} {A₁ A₂ : Type v} (f : A₁ → A₂) (gs : GuardedString Atom A₁) :
    GuardedString Atom A₂ :=
  ⟨gs.steps.map (fun ap => (ap.1, f ap.2)), gs.last⟩

/-- `mapGS f` preserves the first atom. -/
theorem mapGS_first {Atom : Type u} {A₁ A₂ : Type v} (f : A₁ → A₂) (gs : GuardedString Atom A₁) :
    (mapGS f gs).first = gs.first := by
  cases h : gs.steps <;> simp [mapGS, GuardedString.first, h]

/-- `mapGS` is injective whenever `f` is injective. -/
theorem mapGS_injective {Atom : Type u} {A₁ A₂ : Type v} {f : A₁ → A₂}
    (hf : Function.Injective f) : Function.Injective (mapGS (Atom := Atom) f) := by
  intro x y h
  have hsteps : x.steps = y.steps := by
    have hs := congrArg GuardedString.steps h
    have hinj : Function.Injective (fun ap : Atom × A₁ => (ap.1, f ap.2)) := by
      rintro ⟨α₁, p₁⟩ ⟨α₂, p₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (hf heq.2)
    exact (List.map_injective_iff.mpr hinj) hs
  exact GuardedString.ext hsteps (by simpa [mapGS] using congrArg GuardedString.last h)

/-- `gsLang (e.mapAct f)` is the image of `e.gsLang` under `mapGS f` for injective `f`. -/
theorem gsLang_mapAct {T : Type u} {A₁ A₂ : Type v} (f : A₁ → A₂) (e : KATExpr T A₁) :
    (e.mapAct f).gsLang = mapGS f '' e.gsLang := by
  induction e with
  | zero => ext gs; simp [KATExpr.mapAct]
  | one =>
    ext gs
    simp only [KATExpr.mapAct, KATExpr.gsLang_one, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨[], gs.last⟩, rfl, ?_⟩
      cases gs; simp only [mapGS, List.map_nil, GuardedString.mk.injEq, and_true]; exact h.symm
    · rintro ⟨x, hx, rfl⟩; simp [mapGS, hx]
  | test b =>
    ext gs
    simp only [KATExpr.mapAct, KATExpr.gsLang_test, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs, hb⟩
      refine ⟨⟨[], gs.last⟩, ⟨rfl, hb⟩, ?_⟩
      cases gs; simp only [mapGS, List.map_nil, GuardedString.mk.injEq, and_true]; exact hs.symm
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩; simp [mapGS, hx, hb]
  | act p =>
    ext gs
    simp only [KATExpr.mapAct, KATExpr.gsLang_act, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α, β, rfl⟩
      exact ⟨GuardedString.ofStep α p β, ⟨α, β, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨α, β, rfl⟩, rfl⟩
      exact ⟨α, β, rfl⟩
  | add e₁ e₂ ih₁ ih₂ =>
    simp [KATExpr.mapAct, ih₁, ih₂, Set.image_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    ext z
    simp only [KATExpr.mapAct, KATExpr.gsLang_mul, ih₁, ih₂, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
      rw [mapGS_first] at hxy
      exact ⟨⟨x.steps ++ y.steps, y.last⟩, ⟨x, hx, y, hy, hxy, rfl⟩, by simp [mapGS]⟩
    · rintro ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
      exact ⟨mapGS f x, ⟨x, hx, rfl⟩, mapGS f y, ⟨y, hy, rfl⟩,
             by rw [mapGS_first]; exact hxy, by simp [mapGS]⟩
  | star e ih =>
    have hpow : ∀ n, (GSKAT.pow (e.mapAct f).gsEval n).carrier =
        mapGS f '' (GSKAT.pow e.gsEval n).carrier := by
      intro n
      induction n with
      | zero =>
        ext gs
        change gs.steps = [] ↔ ∃ x : GuardedString (Atom T) A₁, x.steps = [] ∧ mapGS f x = gs
        constructor
        · intro h
          refine ⟨⟨[], gs.last⟩, rfl, ?_⟩
          cases gs; simp only [mapGS, List.map_nil, GuardedString.mk.injEq, and_true]; exact h.symm
        · rintro ⟨x, hx, rfl⟩; simp [mapGS, hx]
      | succ n ihn =>
        ext z
        change (∃ x ∈ (e.mapAct f).gsLang,
            ∃ y ∈ (GSKAT.pow (e.mapAct f).gsEval n).carrier,
              x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩) ↔
          ∃ w, (∃ x ∈ e.gsLang, ∃ y ∈ (GSKAT.pow e.gsEval n).carrier,
            x.last = y.first ∧ w = ⟨x.steps ++ y.steps, y.last⟩) ∧ mapGS f w = z
        rw [ih, ihn]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
          rw [mapGS_first] at hxy
          exact ⟨⟨x.steps ++ y.steps, y.last⟩, ⟨x, hx, y, hy, hxy, rfl⟩, by simp [mapGS]⟩
        · rintro ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
          exact ⟨mapGS f x, ⟨x, hx, rfl⟩, mapGS f y, ⟨y, hy, rfl⟩,
                 by rw [mapGS_first]; exact hxy, by simp [mapGS]⟩
    ext z
    simp only [KATExpr.mapAct, KATExpr.gsLang_star, Set.mem_iUnion, Set.mem_image, hpow]
    constructor
    · rintro ⟨n, x, hx, rfl⟩; exact ⟨x, ⟨n, hx⟩, rfl⟩
    · rintro ⟨x, ⟨n, hx⟩, rfl⟩; exact ⟨n, x, hx, rfl⟩

/-- **Flagship Completeness Theorem (Kozen & Smith 1996 / Kozen 1997):**
`KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang` for finite test alphabets `T` and arbitrary
(possibly infinite) action alphabets `A` with `[DecidableEq A]`. -/
theorem kozen97_kat_completeness {T A : Type u} [Fintype T] [DecidableEq T] [DecidableEq A]
    (e₁ e₂ : KATExpr T A) :
    KATDeriv e₁ e₂ ↔ e₁.gsLang = e₂.gsLang := by
  constructor
  · intro h
    exact congrArg GSKAT.carrier (katDeriv_sound _ _ h)
  · intro hgs
    let S : Finset A := activeActs e₁ ∪ activeActs e₂
    let e₁' := restrictAct S e₁ Finset.subset_union_left
    let e₂' := restrictAct S e₂ Finset.subset_union_right
    have hgs' : e₁'.gsLang = e₂'.gsLang := by
      have himg : mapGS (Atom := Atom T) Subtype.val '' e₁'.gsLang =
          mapGS (Atom := Atom T) Subtype.val '' e₂'.gsLang := by
        rw [← gsLang_mapAct, ← gsLang_mapAct, mapAct_restrictAct, mapAct_restrictAct, hgs]
      exact (Set.image_injective.mpr (mapGS_injective Subtype.val_injective)) himg
    have hd' : KATDeriv e₁' e₂' := (kozen97_kat_completeness_fin e₁' e₂').mpr hgs'
    have hd := katDeriv_mapAct Subtype.val hd'
    rwa [mapAct_restrictAct, mapAct_restrictAct] at hd

/-- Computable KAT equivalence decider over explicit atom and action lists. -/
def decideKATEquivList {T : Type u} {A : Type v} [Fintype T] [DecidableEq T] [DecidableEq A]
    (atoms : List (Atom T)) (acts : List A) (e₁ e₂ : KATExpr T A) : Bool :=
  let M₁ := katToMatList atoms e₁
  let M₂ := katToMatList atoms e₂
  let gamma : List (Atom T × A) := atoms.flatMap fun α => acts.map fun p => (α, p)
  (List.finRange atoms.length).all fun i =>
    (List.finRange atoms.length).all fun j =>
      decideKAEquivList gamma (M₁.entry i j) (M₂.entry i j)

/-- **Verified Soundness & Completeness of `decideKATEquivList`:**
`decideKATEquivList atoms acts e₁ e₂ = true ↔ KATDeriv e₁ e₂` (and `↔ e₁.gsLang = e₂.gsLang`). -/
theorem decideKATEquivList_iff {T A : Type u} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A]
    (atoms : List (Atom T)) (hnodup : atoms.Nodup) (hatoms : ∀ α : Atom T, α ∈ atoms)
    (acts : List A) (hacts : ∀ p : A, p ∈ acts)
    (e₁ e₂ : KATExpr T A) :
    decideKATEquivList atoms acts e₁ e₂ = true ↔ KATDeriv e₁ e₂ := by
  rw [kozen97_kat_completeness]
  let gamma : List (Atom T × A) := atoms.flatMap fun α => acts.map fun p => (α, p)
  have hgamma : ∀ ap : Atom T × A, ap ∈ gamma := by
    rintro ⟨α, p⟩
    simp only [gamma, List.mem_flatMap, List.mem_map]
    exact ⟨α, hatoms α, p, hacts p, rfl⟩
  unfold decideKATEquivList
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro hall
    ext gs
    obtain ⟨i, hi⟩ : ∃ i : Fin atoms.length, atoms[i.val] = gs.first :=
      ⟨⟨findIdxEq gs.first atoms, findIdxEq_lt (hatoms gs.first)⟩,
       getElem_findIdxEq (hatoms gs.first)⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin atoms.length, atoms[j.val] = gs.last :=
      ⟨⟨findIdxEq gs.last atoms, findIdxEq_lt (hatoms gs.last)⟩,
       getElem_findIdxEq (hatoms gs.last)⟩
    have hlang_ij : ((katToMatList atoms e₁).entry i j).lang =
        ((katToMatList atoms e₂).entry i j).lang :=
      (decideKAEquivList_iff gamma hgamma _ _).mp (hall i j)
    have hmem : gs.steps ∈ ((katToMatList atoms e₁).entry i j).lang ↔
        gs.steps ∈ ((katToMatList atoms e₂).entry i j).lang := by rw [hlang_ij]
    rw [katToMatList_lang_iff atoms hnodup hatoms e₁ i j gs.steps,
        katToMatList_lang_iff atoms hnodup hatoms e₂ i j gs.steps] at hmem
    have hgsEq : (⟨gs.steps, atoms[j.val]⟩ : GuardedString (Atom T) A) = gs := by
      cases gs; simp only [GuardedString.mk.injEq, true_and]; exact hj
    rw [hgsEq] at hmem
    constructor
    · intro h1; exact (hmem.mp ⟨h1, hi.symm⟩).1
    · intro h2; exact (hmem.mpr ⟨h2, hi.symm⟩).1
  · intro hgs i j
    rw [decideKAEquivList_iff gamma hgamma]
    ext w
    rw [katToMatList_lang_iff atoms hnodup hatoms e₁ i j w,
        katToMatList_lang_iff atoms hnodup hatoms e₂ i j w, hgs]

/-- Canonical decidable equivalence predicate `decideKATEquiv` for finite `T, A`. -/
noncomputable def decideKATEquiv {T A : Type u} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] (e₁ e₂ : KATExpr T A) : Bool :=
  decideKATEquivList
    (Finset.univ : Finset (Atom T)).toList
    (Finset.univ : Finset A).toList
    e₁ e₂

/-- `decideKATEquiv` decides `KATDeriv` and guarded-string equivalence. -/
theorem decideKATEquiv_iff {T A : Type u} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] (e₁ e₂ : KATExpr T A) :
    decideKATEquiv e₁ e₂ = true ↔ KATDeriv e₁ e₂ :=
  decideKATEquivList_iff
    (Finset.univ : Finset (Atom T)).toList
    (Finset.nodup_toList _)
    (fun α => Finset.mem_toList.mpr (Finset.mem_univ α))
    (Finset.univ : Finset A).toList
    (fun p => Finset.mem_toList.mpr (Finset.mem_univ p))
    e₁ e₂

/-! ### Relational Completeness via Faithful Guarded-String Embedding -/

/-- Canonical faithful KAT embedding of `GSKAT Atom A` into `RelKAT (GuardedString Atom A)`
via right-coalesced concatenation: `(x, z) ∈ gsToRel L ↔ ∃ y ∈ L, x.last = y.first ∧ z = x ⋄ y`. -/
def gsToRel {Atom : Type u} {A : Type v} (L : GSKAT Atom A) :
    RelKAT (GuardedString Atom A) :=
  ⟨fun x z => ∃ y ∈ L.carrier, x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩⟩

/-- `gsToRel` is injective. -/
theorem gsToRel_injective {Atom : Type u} {A : Type v} :
    Function.Injective (gsToRel (Atom := Atom) (A := A)) := by
  intro L₁ L₂ h
  ext y
  have hmem : (gsToRel L₁).rel (GuardedString.ofAtom y.first) y ↔
      (gsToRel L₂).rel (GuardedString.ofAtom y.first) y := by rw [h]
  have hiff : ∀ L : GSKAT Atom A,
      (gsToRel L).rel (GuardedString.ofAtom y.first) y ↔ y ∈ L.carrier := by
    intro L
    constructor
    · rintro ⟨y', hy', _, heq⟩
      have : y = y' := by cases y; cases y'; simpa [GuardedString.ofAtom] using heq
      rwa [this]
    · intro hy
      exact ⟨y, hy, rfl, by cases y; rfl⟩
  rw [hiff L₁, hiff L₂] at hmem
  exact hmem

/-- `gsToRel` preserves all KAT operations, mapping `e.gsEval` to `e.relEval` on
`S := GuardedString (Atom T) A`. -/
theorem gsToRel_evalKAT {T : Type u} {A : Type v} (e : KATExpr T A) :
    gsToRel e.gsEval =
      e.relEval (GuardedString (Atom T) A)
        (fun t => { x | x.last t = true })
        (fun p => gsToRel (GSKAT.act p)) := by
  have htest : ∀ b : BExpr T,
      gsToRel (KATExpr.test (A := A) b).gsEval =
      (KATExpr.test (A := A) b).relEval (GuardedString (Atom T) A)
        (fun t => { x | x.last t = true }) (fun p => gsToRel (GSKAT.act p)) := by
    intro b
    have hpred : BExpr.evalB (fun t => { x : GuardedString (Atom T) A | x.last t = true }) b =
        { x | b.eval x.last = true } := by
      induction b with
      | zero => ext x; simp [BExpr.evalB, BExpr.eval, TestOps.tZero]
      | one => ext x; simp [BExpr.evalB, BExpr.eval, TestOps.tOne]
      | var t => rfl
      | add b₁ b₂ ih₁ ih₂ =>
        ext x
        change x ∈ BExpr.evalB _ b₁ ∪ BExpr.evalB _ b₂ ↔ (b₁.eval x.last || b₂.eval x.last) = true
        rw [ih₁, ih₂]; simp [Bool.or_eq_true]
      | mul b₁ b₂ ih₁ ih₂ =>
        ext x
        change x ∈ BExpr.evalB _ b₁ ∩ BExpr.evalB _ b₂ ↔ (b₁.eval x.last && b₂.eval x.last) = true
        rw [ih₁, ih₂]; simp [Bool.and_eq_true]
      | neg b ih =>
        ext x
        change x ∉ BExpr.evalB _ b ↔ (!(b.eval x.last)) = true
        rw [ih]
        change ¬(b.eval x.last = true) ↔ (!(b.eval x.last)) = true
        cases b.eval x.last <;> simp
    ext x z
    change (∃ y ∈ (KATExpr.test (A := A) b).gsLang,
        x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩) ↔
      x = z ∧ x ∈ BExpr.evalB (fun t => { x : GuardedString (Atom T) A | x.last t = true }) b
    rw [KATExpr.gsLang_test, hpred]
    constructor
    · rintro ⟨y, ⟨hys, hyb⟩, hxy, rfl⟩
      cases y with
      | mk ys yl =>
        simp only at hys hyb
        subst hys
        change x.last = yl at hxy
        cases x with
        | mk xs xl =>
          simp only at hxy
          subst hxy
          exact ⟨by simp, hyb⟩
    · rintro ⟨rfl, hxb⟩
      exact ⟨GuardedString.ofAtom x.last, ⟨rfl, hxb⟩, rfl, by cases x; simp [GuardedString.ofAtom]⟩
  have hmul : ∀ L₁ L₂ : GSKAT (Atom T) A, gsToRel (L₁ * L₂) = gsToRel L₁ * gsToRel L₂ := by
    intro L₁ L₂
    ext x z
    change (∃ y ∈ (L₁ * L₂).carrier, x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩) ↔
      ∃ u, (gsToRel L₁).rel x u ∧ (gsToRel L₂).rel u z
    constructor
    · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, h12, rfl⟩, hxy, rfl⟩
      rw [GuardedString.first_append h12] at hxy
      exact ⟨⟨x.steps ++ y₁.steps, y₁.last⟩, ⟨y₁, hy₁, hxy, rfl⟩,
             ⟨y₂, hy₂, h12, by simp [List.append_assoc]⟩⟩
    · rintro ⟨u, ⟨y₁, hy₁, h1, rfl⟩, ⟨y₂, hy₂, h2, rfl⟩⟩
      have h12 : y₁.last = y₂.first := h2
      refine ⟨⟨y₁.steps ++ y₂.steps, y₂.last⟩, ⟨y₁, hy₁, y₂, hy₂, h12, rfl⟩, ?_, ?_⟩
      · rw [GuardedString.first_append (x := y₁) (y := y₂) h12]; exact h1
      · simp [List.append_assoc]
  have hstar : ∀ L : GSKAT (Atom T) A, gsToRel (L⋆) = (gsToRel L)⋆ := by
    intro L
    ext x z
    constructor
    · rintro ⟨y, hy, hxy, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      have hpow : ∀ m (x z : GuardedString (Atom T) A),
          (gsToRel (GSKAT.pow L m)).rel x z → Relation.ReflTransGen (gsToRel L).rel x z := by
        intro m
        induction m with
        | zero =>
          intro x z ⟨y, hy0, hxy0, hz⟩
          change y.steps = [] at hy0
          cases y with
          | mk ys yl =>
            simp only at hy0; subst hy0
            change x.last = yl at hxy0
            cases x with
            | mk xs xl =>
              simp only at hxy0; subst hxy0
              have : z = ⟨xs, xl⟩ := by simpa using hz
              rw [this]
        | succ m ihm =>
          intro x z hrel
          rw [GSKAT.pow, hmul] at hrel
          obtain ⟨u, hxu, huz⟩ := hrel
          exact Relation.ReflTransGen.head hxu (ihm u z huz)
      exact hpow n x _ ⟨y, hn, hxy, rfl⟩
    · intro hrt
      induction hrt with
      | refl =>
        exact ⟨GuardedString.ofAtom x.last, Set.mem_iUnion.mpr ⟨0, rfl⟩, rfl,
               by cases x; simp [GuardedString.ofAtom]⟩
      | @tail u v _ huv ih =>
        obtain ⟨y₁, hy₁, h1, hu⟩ := ih
        obtain ⟨y₂, hy₂, h2, hv⟩ := huv
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy₁
        have h12 : y₁.last = y₂.first := by rw [hu] at h2; exact h2
        refine ⟨⟨y₁.steps ++ y₂.steps, y₂.last⟩, ?_, ?_, ?_⟩
        · refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
          rw [← GSKAT.pow_mul_self]
          exact ⟨y₁, hn, y₂, hy₂, h12, rfl⟩
        · rw [GuardedString.first_append (x := y₁) (y := y₂) h12]; exact h1
        · rw [hv, hu]; simp [List.append_assoc]
  induction e with
  | zero =>
    ext x z
    change (∃ y ∈ (∅ : Set _), _) ↔ False
    simp
  | one =>
    ext x z
    change (∃ y : GuardedString (Atom T) A, y.steps = [] ∧ x.last = y.first ∧
        z = ⟨x.steps ++ y.steps, y.last⟩) ↔ x = z
    constructor
    · rintro ⟨y, hys, hxy, rfl⟩
      cases y with
      | mk ys yl =>
        simp only at hys; subst hys
        change x.last = yl at hxy
        cases x with
        | mk xs xl => simp only at hxy; subst hxy; simp
    · rintro rfl
      exact ⟨GuardedString.ofAtom x.last, rfl, rfl, by cases x; simp [GuardedString.ofAtom]⟩
  | test b => exact htest b
  | act p => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [KATExpr.gsEval, KATExpr.relEval, KATExpr.evalKAT] at ih₁ ih₂ ⊢
    rw [← ih₁, ← ih₂]
    ext x z
    change (∃ y, (y ∈ e₁.gsLang ∨ y ∈ e₂.gsLang) ∧
        x.last = y.first ∧ z = ⟨x.steps ++ y.steps, y.last⟩) ↔
      (gsToRel e₁.gsEval).rel x z ∨ (gsToRel e₂.gsEval).rel x z
    constructor
    · rintro ⟨y, h1 | h2, hxy, hz⟩
      · exact Or.inl ⟨y, h1, hxy, hz⟩
      · exact Or.inr ⟨y, h2, hxy, hz⟩
    · rintro (⟨y, h1, hxy, hz⟩ | ⟨y, h2, hxy, hz⟩)
      · exact ⟨y, Or.inl h1, hxy, hz⟩
      · exact ⟨y, Or.inr h2, hxy, hz⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [KATExpr.gsEval, KATExpr.relEval, KATExpr.evalKAT] at ih₁ ih₂ ⊢
    rw [hmul, ih₁, ih₂]
  | star e ih =>
    simp only [KATExpr.gsEval, KATExpr.relEval, KATExpr.evalKAT] at ih ⊢
    rw [hstar, ih]

/-- **Flagship Relational Completeness Theorem (Kozen & Smith 1996 / Kozen 1997):**
`KATDeriv e₁ e₂` holds iff `e₁` and `e₂` denote the same binary relation in every relational
model `RelKAT S`. -/
theorem kozen97_relational_completeness {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A]
    (e₁ e₂ : KATExpr T A) :
    KATDeriv e₁ e₂ ↔
      ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S),
        e₁.relEval S ρT ρA = e₂.relEval S ρT ρA := by
  constructor
  · intro h S ρT ρA
    exact katDeriv_sound ρT ρA h
  · intro hrel
    rw [kozen97_kat_completeness]
    have hcanon := hrel (GuardedString (Atom T) A)
      (fun t => { x | x.last t = true })
      (fun p => gsToRel (GSKAT.act p))
    rw [← gsToRel_evalKAT e₁, ← gsToRel_evalKAT e₂] at hcanon
    exact congrArg GSKAT.carrier (gsToRel_injective hcanon)

end PNP.Kozen97KATCompletenessCore
