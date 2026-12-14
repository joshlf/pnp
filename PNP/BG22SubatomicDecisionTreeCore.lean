/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DeepInferenceCalculusOfStructuresCore

/-!
# Subatomic Proof System `DTsa` for Decision Trees — Core Syntax, Semantics, & Completeness

This module formalizes Sections 2–4 of Chris Barrett & Alessio Guglielmi, *"A Subatomic Proof
System for Decision Trees"*, *ACM Transactions on Computational Logic* 23(4):Article 24 (2022),
`https://doi.org/10.1145/3545116` (`arXiv:2105.01382v2`), purely in Lean 4 core (`0` external
imports beyond `PNP.DeepInferenceCalculusOfStructuresCore`).

## Main Components

1. **Subatomic Decision-Tree Language `DT` (Section 2):**
   - Connectives `DTConn` (`∨`, `∧`, and decision atoms `a : Nat`), dualization (`dual`), and
     weak/strong saturation (`weak`, `strong`).
   - Formula AST `DTForm` (`0`, `1`, `A ∨ B`, `A ∧ B`, `A a B`), unit size `unitSize ≥ 1`,
     structural size `astSize`, involution `dual`, single-hole contexts `DTCtx`, and Boolean
     semantics `eval`.
   - **Repaired Symmetric Confluent Unit Equivalence `DTEq` (`=`):** extends the right-unit-only
     equations of Definition 2.4 (`A ∨ 0 = A`, `A ∧ 1 = A`, `0 ∧ 0 = 0`, `1 ∨ 1 = 1`, `0 a 0 = 0`,
     `1 a 1 = 1`) with the symmetric left-unit equations (`0 ∨ A = A`, `1 ∧ A = A`) required
     throughout the paper, together with a confluent 10-rule normalizer `dtNorm` satisfying
     `DTEq A B ↔ dtNorm A = dtNorm B`, and explicit negative controls demonstrating failure of
     left-unit and cross-unit reductions without the repair.
   - Sublanguages `InProp` (`Prop`) and `InSDT` (`SDT`), plus `ksToDT` embedding `KSForm` into
     `Prop`.
2. **Subatomic Rule Scheme, `DTsa`, `SKSsa`, and Open Deduction (Section 3):**
   - Unified linear subatomic scheme `DTRuleKind` generating all 18 inference rule names of
     Figure 1 (`up` and `down` pairs), `SKSsaFrag = DTsa \ {ab^, abˇ}` alongside `SKSsaOrigFrag`,
     and open-deduction derivations `DTDeriv` tracking width `w`, height `h`, and unit size `size`.
   - Semantic soundness (`DTDeriv.sound`, Proposition 3.8), exact derivation dualization preserving
     `w`, `h`, and `size` (`DTDeriv.dual`, Remark 3.9), synchronal composition (`syncComp`,
     Definition 3.10), and decidable cut/identity predicates (`hasCutOn`, `hasIdOn`, Definition 3.11).
   - **Exact `27/27` `CoSLocalRule` Compilation (`Prop 3.12`):** translates every `CoSLocalRule`
     and `CoSDeriv` of `PNP.DeepInference` into `SKSsa` (`26/27` cut-free, `aiUp` = single cut),
     yielding implicational completeness and cut-free completeness of `SKSsa` for `Prop` from
     `ks_complete` and `sks_complete`.
3. **Cut-Free Completeness of `DTsa` (Section 4):**
   - Constant-height weakenings and coweakenings (`Prop 4.1`), linear atom-unit derivations
     (`Lem 4.3`), cut-free nesting/un-nesting avoiding zero-branch cuts (`Lem 4.4`), `DT ↔ Prop`
     inter-derivability (`Lem 4.5`), implicational completeness (`Prop 4.6`), and cut-free
     completeness (`Prop 4.7`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.BG22SubatomicDecisionTreeCore

open PNP.DeepInference

/-! ## Section 1: Subatomic Connectives, `DTForm`, Contexts, and Semantics -/

/-- Connectives of the subatomic decision-tree language `DT`: disjunction `or`, conjunction `and`,
and Boolean decision atoms `atom a` (`a : Nat`). -/
inductive DTConn where
  | or
  | and
  | atom (a : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace DTConn

/-- De Morgan dual of a connective (Definition 2.3): exchanges `∨ ↔ ∧` and fixes every atom. -/
def dual : DTConn → DTConn
  | .or => .and
  | .and => .or
  | .atom a => .atom a

/-- Weak connective `α̌` of Definition 3.1: `∧̌ = ∨̌ = ∨`, and `ǎ = a`. -/
@[reducible] def weak : DTConn → DTConn
  | .or => .or
  | .and => .or
  | .atom a => .atom a

/-- Strong connective `α̂` of Definition 3.1: `∧̂ = ∨̂ = ∧`, and `â = a`. -/
@[reducible] def strong : DTConn → DTConn
  | .or => .and
  | .and => .and
  | .atom a => .atom a

/-- `dual` is involutive on connectives. -/
@[simp] theorem dual_dual (α : DTConn) : α.dual.dual = α := by
  cases α <;> rfl

/-- Dualizing `strong` yields `weak` of the dual connective. -/
@[simp] theorem dual_strong (α : DTConn) : α.strong.dual = α.dual.weak := by
  cases α <;> rfl

/-- Dualizing `weak` yields `strong` of the dual connective. -/
@[simp] theorem dual_weak (α : DTConn) : α.weak.dual = α.dual.strong := by
  cases α <;> rfl

/-- Boolean semantics of a connective under assignment `X : Nat → Bool`. -/
def evalBool (X : Nat → Bool) : DTConn → Bool → Bool → Bool
  | .or, b₁, b₂ => b₁ || b₂
  | .and, b₁, b₂ => b₁ && b₂
  | .atom a, b₁, b₂ => if X a then b₂ else b₁

end DTConn

/-- Formulae of the subatomic language `DT` (Definition 2.2): units `zero` (`0`) and `one` (`1`),
binary `or` (`∨`) and `and` (`∧`), and atomic choice `atom a A B` (`A a B`). -/
inductive DTForm where
  | zero
  | one
  | or (A B : DTForm)
  | and (A B : DTForm)
  | atom (a : Nat) (A B : DTForm)
  deriving DecidableEq, Repr, Inhabited

namespace DTForm

/-- Construct a compound formula with root connective `α : DTConn`. -/
@[simp] abbrev conn : DTConn → DTForm → DTForm → DTForm
  | .or, A, B => .or A B
  | .and, A, B => .and A B
  | .atom a, A, B => .atom a A B

/-- Number of unit occurrences (`0` or `1`) in a formula (Definition 2.2 size). -/
def unitSize : DTForm → Nat
  | .zero => 1
  | .one => 1
  | .or A B => A.unitSize + B.unitSize
  | .and A B => A.unitSize + B.unitSize
  | .atom _ A B => A.unitSize + B.unitSize

/-- Structural AST node count of a formula (`≥ 1`). -/
def astSize : DTForm → Nat
  | .zero | .one => 1
  | .or A B | .and A B | .atom _ A B => A.astSize + B.astSize + 1

/-- Structural AST depth of a formula (`0` for units). -/
def astDepth : DTForm → Nat
  | .zero | .one => 0
  | .or A B | .and A B | .atom _ A B => max A.astDepth B.astDepth + 1

/-- Every formula contains at least one unit (`1 ≤ A.unitSize`). -/
theorem unitSize_pos : ∀ A : DTForm, 1 ≤ A.unitSize
  | .zero | .one => Nat.le_refl 1
  | .or A _ | .and A _ | .atom _ A _ =>
      Nat.le_trans (unitSize_pos A) (Nat.le_add_right _ _)

/-- Every formula has positive AST size (`1 ≤ A.astSize`). -/
theorem astSize_pos : ∀ A : DTForm, 1 ≤ A.astSize
  | .zero | .one => Nat.le_refl 1
  | .or _ _ | .and _ _ | .atom _ _ _ => by dsimp [astSize]; omega

/-- De Morgan negation involution `·̄ : DTForm → DTForm` (Definition 2.3). -/
def dual : DTForm → DTForm
  | .zero => .one
  | .one => .zero
  | .or A B => .and A.dual B.dual
  | .and A B => .or A.dual B.dual
  | .atom a A B => .atom a A.dual B.dual

/-- Negation commutes with root connective application. -/
@[simp] theorem dual_conn (α : DTConn) (A B : DTForm) :
    (conn α A B).dual = conn α.dual A.dual B.dual := by
  cases α <;> rfl

/-- Negation is an involution (`A.dual.dual = A`). -/
@[simp] theorem dual_dual : ∀ A : DTForm, A.dual.dual = A
  | .zero | .one => rfl
  | .or A B => by simp only [dual, dual_dual A, dual_dual B]
  | .and A B => by simp only [dual, dual_dual A, dual_dual B]
  | .atom _ A B => by simp only [dual, dual_dual A, dual_dual B]

/-- Negation preserves exact unit size. -/
@[simp] theorem dual_unitSize : ∀ A : DTForm, A.dual.unitSize = A.unitSize
  | .zero | .one => rfl
  | .or A B | .and A B | .atom _ A B => by
      simp only [dual, unitSize, dual_unitSize A, dual_unitSize B]

/-- Negation preserves exact AST depth. -/
@[simp] theorem dual_astDepth : ∀ A : DTForm, A.dual.astDepth = A.astDepth
  | .zero | .one => rfl
  | .or A B | .and A B | .atom _ A B => by
      simp only [dual, astDepth, dual_astDepth A, dual_astDepth B]

/-- Boolean evaluation `⟦A⟧_X` of a `DTForm` under atom assignment `X : Nat → Bool`
(Definition 2.7): `A a B` evaluates to `A` if `X a = false` and to `B` if `X a = true`. -/
def eval (X : Nat → Bool) : DTForm → Bool
  | .zero => false
  | .one => true
  | .or A B => A.eval X || B.eval X
  | .and A B => A.eval X && B.eval X
  | .atom a A B => if X a then B.eval X else A.eval X

/-- Evaluation commutes with root connective application. -/
@[simp] theorem eval_conn (X : Nat → Bool) (α : DTConn) (A B : DTForm) :
    (conn α A B).eval X = α.evalBool X (A.eval X) (B.eval X) := by
  cases α <;> rfl

/-- Semantic De Morgan duality: `A.dual.eval X = !(A.eval X)`. -/
@[simp] theorem eval_dual (X : Nat → Bool) : ∀ A : DTForm, A.dual.eval X = !(A.eval X)
  | .zero => rfl
  | .one => rfl
  | .or A B => by simp [dual, eval, eval_dual X A, eval_dual X B]
  | .and A B => by simp [dual, eval, eval_dual X A, eval_dual X B]
  | .atom a A B => by
      dsimp only [dual, eval]
      cases X a <;> simp [eval_dual X A, eval_dual X B]

/-- Semantic implication `A ≤ B`: for every assignment `X`, `⟦A⟧_X ≤ ⟦B⟧_X`. -/
def Implies (A B : DTForm) : Prop :=
  ∀ X : Nat → Bool, A.eval X = true → B.eval X = true

/-- Semantic tautology: `⟦A⟧_X = true` for every assignment `X`. -/
def IsTaut (A : DTForm) : Prop :=
  ∀ X : Nat → Bool, A.eval X = true

/-- Semantic equivalence: `⟦A⟧_X = ⟦B⟧_X` for every assignment `X`. -/
def SemEquiv (A B : DTForm) : Prop :=
  ∀ X : Nat → Bool, A.eval X = B.eval X

/-- Does `A` contain any occurrence of atom `a`? -/
def hasAtom (a : Nat) : DTForm → Bool
  | .zero | .one => false
  | .or A B | .and A B => A.hasAtom a || B.hasAtom a
  | .atom b A B => b == a || A.hasAtom a || B.hasAtom a

/-- Does `A` contain any atom at all? -/
def hasAnyAtom : DTForm → Bool
  | .zero | .one => false
  | .or A B | .and A B => A.hasAnyAtom || B.hasAnyAtom
  | .atom _ _ _ => true

/-- Does `A` contain any nested atom occurrence (Definition 2.2)? -/
def hasNestedAtom : DTForm → Bool
  | .zero | .one => false
  | .or A B | .and A B => A.hasNestedAtom || B.hasNestedAtom
  | .atom _ A B => A.hasAnyAtom || B.hasAnyAtom

/-- Does `A` contain any nested occurrence of atom `a`? -/
def hasNestedAtomOf (a : Nat) : DTForm → Bool
  | .zero | .one => false
  | .or A B | .and A B => A.hasNestedAtomOf a || B.hasNestedAtomOf a
  | .atom _ A B => A.hasAtom a || B.hasAtom a

/-- Does `A` contain any `∨` or `∧` connective? -/
def hasOrAnd : DTForm → Bool
  | .zero | .one => false
  | .or _ _ | .and _ _ => true
  | .atom _ A B => A.hasOrAnd || B.hasOrAnd

/-- Distinct atoms occurring in `A` (in deduplicated list form). -/
def atoms : DTForm → List Nat
  | .zero | .one => []
  | .or A B | .and A B => dedupNat (A.atoms ++ B.atoms)
  | .atom a A B => dedupNat (a :: (A.atoms ++ B.atoms))

/-- `atoms` has no duplicates. -/
theorem nodup_atoms : ∀ A : DTForm, A.atoms.Nodup
  | .zero | .one => List.nodup_nil
  | .or _ _ | .and _ _ | .atom _ _ _ => nodup_dedupNat _

/-- `a ∈ A.atoms ↔ A.hasAtom a = true`. -/
theorem mem_atoms_iff (a : Nat) : ∀ A : DTForm, a ∈ A.atoms ↔ A.hasAtom a = true
  | .zero | .one => by simp [atoms, hasAtom]
  | .or A B | .and A B => by
      simp only [atoms, hasAtom, Bool.or_eq_true, mem_dedupNat, List.mem_append,
        mem_atoms_iff a A, mem_atoms_iff a B]
  | .atom b A B => by
      simp only [atoms, hasAtom, Bool.or_eq_true, beq_iff_eq, mem_dedupNat,
        List.mem_cons, List.mem_append, mem_atoms_iff a A, mem_atoms_iff a B]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- `dual` preserves `hasAtom`. -/
@[simp] theorem dual_hasAtom (a : Nat) : ∀ A : DTForm, A.dual.hasAtom a = A.hasAtom a
  | .zero | .one => rfl
  | .or A B | .and A B => by simp [dual, hasAtom, dual_hasAtom a A, dual_hasAtom a B]
  | .atom b A B => by simp [dual, hasAtom, dual_hasAtom a A, dual_hasAtom a B]

/-- `dual` preserves `hasAnyAtom`. -/
@[simp] theorem dual_hasAnyAtom : ∀ A : DTForm, A.dual.hasAnyAtom = A.hasAnyAtom
  | .zero | .one => rfl
  | .or A B | .and A B => by simp [dual, hasAnyAtom, dual_hasAnyAtom A, dual_hasAnyAtom B]
  | .atom _ _ _ => rfl

/-- `dual` preserves `hasNestedAtom`. -/
@[simp] theorem dual_hasNestedAtom : ∀ A : DTForm, A.dual.hasNestedAtom = A.hasNestedAtom
  | .zero | .one => rfl
  | .or A B | .and A B => by simp [dual, hasNestedAtom, dual_hasNestedAtom A, dual_hasNestedAtom B]
  | .atom _ A B => by simp [dual, hasNestedAtom, dual_hasAnyAtom]

/-- `dual` preserves `hasOrAnd`. -/
@[simp] theorem dual_hasOrAnd : ∀ A : DTForm, A.dual.hasOrAnd = A.hasOrAnd
  | .zero | .one => rfl
  | .or _ _ | .and _ _ => rfl
  | .atom _ A B => by simp [dual, hasOrAnd, dual_hasOrAnd A, dual_hasOrAnd B]

/-- `eval` depends only on atoms occurring in `A`. -/
theorem eval_congr_hasAtom {X Y : Nat → Bool} :
    ∀ A : DTForm, (∀ a, A.hasAtom a = true → X a = Y a) → A.eval X = A.eval Y
  | .zero, _ | .one, _ => rfl
  | .or A B, h => by
      simp only [eval]
      rw [eval_congr_hasAtom A (fun a ha => h a (by simp [hasAtom, ha])),
          eval_congr_hasAtom B (fun a ha => h a (by simp [hasAtom, ha]))]
  | .and A B, h => by
      simp only [eval]
      rw [eval_congr_hasAtom A (fun a ha => h a (by simp [hasAtom, ha])),
          eval_congr_hasAtom B (fun a ha => h a (by simp [hasAtom, ha]))]
  | .atom b A B, h => by
      have hb : X b = Y b := h b (by simp [hasAtom])
      have hA := eval_congr_hasAtom A (fun a ha => h a (by simp [hasAtom, ha]))
      have hB := eval_congr_hasAtom B (fun a ha => h a (by simp [hasAtom, ha]))
      dsimp only [eval]
      rw [hb, hA, hB]

end DTForm

/-- Single-hole deep formula contexts `K{ }` over `DTForm` (Definition 2.2). -/
inductive DTCtx where
  | hole
  | orL (K : DTCtx) (R : DTForm)
  | orR (L : DTForm) (K : DTCtx)
  | andL (K : DTCtx) (R : DTForm)
  | andR (L : DTForm) (K : DTCtx)
  | atomL (a : Nat) (K : DTCtx) (R : DTForm)
  | atomR (a : Nat) (L : DTForm) (K : DTCtx)
  deriving DecidableEq, Repr, Inhabited

namespace DTCtx

/-- Plug a formula `A` into the unique hole of context `K`. -/
@[simp] def fill : DTCtx → DTForm → DTForm
  | .hole, A => A
  | .orL K R, A => .or (K.fill A) R
  | .orR L K, A => .or L (K.fill A)
  | .andL K R, A => .and (K.fill A) R
  | .andR L K, A => .and L (K.fill A)
  | .atomL a K R, A => .atom a (K.fill A) R
  | .atomR a L K, A => .atom a L (K.fill A)

/-- Composition of contexts: `(K₁.comp K₂).fill A = K₁.fill (K₂.fill A)`. -/
def comp : DTCtx → DTCtx → DTCtx
  | .hole, K₂ => K₂
  | .orL K₁ R, K₂ => .orL (K₁.comp K₂) R
  | .orR L K₁, K₂ => .orR L (K₁.comp K₂)
  | .andL K₁ R, K₂ => .andL (K₁.comp K₂) R
  | .andR L K₁, K₂ => .andR L (K₁.comp K₂)
  | .atomL a K₁ R, K₂ => .atomL a (K₁.comp K₂) R
  | .atomR a L K₁, K₂ => .atomR a L (K₁.comp K₂)

/-- De Morgan dual of a deep context. -/
def dual : DTCtx → DTCtx
  | .hole => .hole
  | .orL K R => .andL K.dual R.dual
  | .orR L K => .andR L.dual K.dual
  | .andL K R => .orL K.dual R.dual
  | .andR L K => .orR L.dual K.dual
  | .atomL a K R => .atomL a K.dual R.dual
  | .atomR a L K => .atomR a L.dual K.dual

/-- Unit size overhead of a context (`0` for `.hole`). -/
def unitSize : DTCtx → Nat
  | .hole => 0
  | .orL K R | .andL K R | .atomL _ K R => K.unitSize + R.unitSize
  | .orR L K | .andR L K | .atomR _ L K => L.unitSize + K.unitSize

/-- AST size overhead of a context (`0` for `.hole`). -/
def astSize : DTCtx → Nat
  | .hole => 0
  | .orL K R | .andL K R | .atomL _ K R => K.astSize + R.astSize + 1
  | .orR L K | .andR L K | .atomR _ L K => L.astSize + K.astSize + 1

/-- Context composition law for `fill`. -/
@[simp] theorem fill_comp (K₁ K₂ : DTCtx) (A : DTForm) :
    (K₁.comp K₂).fill A = K₁.fill (K₂.fill A) := by
  induction K₁ with
  | hole => rfl
  | orL _ _ ih | orR _ _ ih | andL _ _ ih | andR _ _ ih
  | atomL _ _ _ ih | atomR _ _ _ ih => simp only [comp, fill, ih]

/-- Duality commutes with context filling. -/
@[simp] theorem fill_dual (K : DTCtx) (A : DTForm) :
    K.dual.fill A.dual = (K.fill A).dual := by
  induction K with
  | hole => rfl
  | orL _ _ ih | orR _ _ ih | andL _ _ ih | andR _ _ ih
  | atomL _ _ _ ih | atomR _ _ _ ih => simp only [dual, fill, DTForm.dual, ih]

/-- Context filling adds unit sizes. -/
@[simp] theorem unitSize_fill (K : DTCtx) (A : DTForm) :
    (K.fill A).unitSize = K.unitSize + A.unitSize := by
  induction K with
  | hole => simp [fill, unitSize]
  | orL _ _ ih | andL _ _ ih | atomL _ _ _ ih => simp [fill, unitSize, DTForm.unitSize, ih]; omega
  | orR _ _ ih | andR _ _ ih | atomR _ _ _ ih => simp [fill, unitSize, DTForm.unitSize, ih]; omega

/-- Context filling preserves semantic implication. -/
theorem eval_mono (K : DTCtx) {A B : DTForm} {X : Nat → Bool}
    (h : A.eval X = true → B.eval X = true) :
    (K.fill A).eval X = true → (K.fill B).eval X = true := by
  induction K with
  | hole => exact h
  | orL _ R ih =>
      simp only [fill, DTForm.eval, Bool.or_eq_true]
      exact fun h0 => h0.elim (fun h1 => Or.inl (ih h1)) Or.inr
  | orR L _ ih =>
      simp only [fill, DTForm.eval, Bool.or_eq_true]
      exact fun h0 => h0.elim Or.inl (fun h2 => Or.inr (ih h2))
  | andL _ R ih =>
      simp only [fill, DTForm.eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andR L _ ih =>
      simp only [fill, DTForm.eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | atomL a _ R ih =>
      dsimp only [fill, DTForm.eval]
      cases X a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ih
      · exact id
  | atomR a L _ ih =>
      dsimp only [fill, DTForm.eval]
      cases X a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact id
      · exact ih

end DTCtx

/-! ## Section 2: Repaired Symmetric Confluent Unit Equivalence `DTEq` & Normalizer -/

/-- **Repaired Symmetric Unit Equivalence `=` on `DTForm` (Definition 2.4 + symmetric left-unit
equations):** adds `0 ∨ A = A` and `1 ∧ A = A` to the published right-unit/leaf equations
(`A ∨ 0 = A`, `A ∧ 1 = A`, `0 ∧ 0 = 0`, `1 ∨ 1 = 1`, `0 a 0 = 0`, `1 a 1 = 1`), closed under
context congruence, symmetry, and transitivity. -/
inductive DTEq : DTForm → DTForm → Prop where
  | refl (A : DTForm) : DTEq A A
  | symm {A B : DTForm} : DTEq A B → DTEq B A
  | trans {A B C : DTForm} : DTEq A B → DTEq B C → DTEq A C
  | congOr {A₁ A₂ B₁ B₂ : DTForm} : DTEq A₁ A₂ → DTEq B₁ B₂ → DTEq (.or A₁ B₁) (.or A₂ B₂)
  | congAnd {A₁ A₂ B₁ B₂ : DTForm} : DTEq A₁ A₂ → DTEq B₁ B₂ → DTEq (.and A₁ B₁) (.and A₂ B₂)
  | congAtom (a : Nat) {A₁ A₂ B₁ B₂ : DTForm} :
      DTEq A₁ A₂ → DTEq B₁ B₂ → DTEq (.atom a A₁ B₁) (.atom a A₂ B₂)
  | orZeroR (A : DTForm) : DTEq (.or A .zero) A
  | orZeroL (A : DTForm) : DTEq (.or .zero A) A
  | andOneR (A : DTForm) : DTEq (.and A .one) A
  | andOneL (A : DTForm) : DTEq (.and .one A) A
  | andZero : DTEq (.and .zero .zero) .zero
  | orOne : DTEq (.or .one .one) .one
  | atomZero (a : Nat) : DTEq (.atom a .zero .zero) .zero
  | atomOne (a : Nat) : DTEq (.atom a .one .one) .one

namespace DTEq

/-- Congruence under an arbitrary deep context `K`. -/
theorem congCtx (K : DTCtx) {A B : DTForm} (h : DTEq A B) : DTEq (K.fill A) (K.fill B) := by
  induction K with
  | hole => exact h
  | orL _ R ih => exact congOr ih (refl R)
  | orR L _ ih => exact congOr (refl L) ih
  | andL _ R ih => exact congAnd ih (refl R)
  | andR L _ ih => exact congAnd (refl L) ih
  | atomL a _ R ih => exact congAtom a ih (refl R)
  | atomR a L _ ih => exact congAtom a (refl L) ih

/-- Congruence under an arbitrary root connective `α`. -/
theorem congConn (α : DTConn) {A₁ A₂ B₁ B₂ : DTForm} (h₁ : DTEq A₁ A₂) (h₂ : DTEq B₁ B₂) :
    DTEq (DTForm.conn α A₁ B₁) (DTForm.conn α A₂ B₂) := by
  cases α with
  | or => exact congOr h₁ h₂
  | and => exact congAnd h₁ h₂
  | atom a => exact congAtom a h₁ h₂

/-- `DTEq` is preserved by De Morgan dualization. -/
theorem dual_compat {A B : DTForm} (h : DTEq A B) : DTEq A.dual B.dual := by
  induction h with
  | refl A => exact refl A.dual
  | symm _ ih => exact symm ih
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | congOr _ _ ih₁ ih₂ => exact congAnd ih₁ ih₂
  | congAnd _ _ ih₁ ih₂ => exact congOr ih₁ ih₂
  | congAtom a _ _ ih₁ ih₂ => exact congAtom a ih₁ ih₂
  | orZeroR A => exact andOneR A.dual
  | orZeroL A => exact andOneL A.dual
  | andOneR A => exact orZeroR A.dual
  | andOneL A => exact orZeroL A.dual
  | andZero => exact orOne
  | orOne => exact andZero
  | atomZero a => exact atomOne a
  | atomOne a => exact atomZero a

/-- `DTEq` preserves Boolean evaluation on every assignment. -/
theorem eval_eq {A B : DTForm} (h : DTEq A B) (X : Nat → Bool) : A.eval X = B.eval X := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congOr _ _ ih₁ ih₂ => simp [DTForm.eval, ih₁, ih₂]
  | congAnd _ _ ih₁ ih₂ => simp [DTForm.eval, ih₁, ih₂]
  | congAtom _ _ _ ih₁ ih₂ => simp only [DTForm.eval]; rw [ih₁, ih₂]
  | orZeroR _ => simp [DTForm.eval]
  | orZeroL _ => simp [DTForm.eval]
  | andOneR _ => simp [DTForm.eval]
  | andOneL _ => simp [DTForm.eval]
  | andZero => rfl
  | orOne => rfl
  | atomZero _ => dsimp [DTForm.eval]; cases X _ <;> rfl
  | atomOne _ => dsimp [DTForm.eval]; cases X _ <;> rfl

/-- `DTEq` cannot equate `0` and `1`. -/
theorem zero_ne_one (h : DTEq .zero .one) : False := by
  have hev := h.eval_eq (fun _ => false)
  cases hev

end DTEq

/-- Smart constructor for `∨` in the confluent unit normalizer `dtNorm`. -/
def dtNormOr : DTForm → DTForm → DTForm
  | .zero, B => B
  | A, .zero => A
  | .one, .one => .one
  | A, B => .or A B

/-- Smart constructor for `∧` in the confluent unit normalizer `dtNorm`. -/
def dtNormAnd : DTForm → DTForm → DTForm
  | .one, B => B
  | A, .one => A
  | .zero, .zero => .zero
  | A, B => .and A B

/-- Smart constructor for `atom a` in the confluent unit normalizer `dtNorm`. -/
def dtNormAtom (a : Nat) : DTForm → DTForm → DTForm
  | .zero, .zero => .zero
  | .one, .one => .one
  | A, B => .atom a A B

/-- Confluent 10-rule unit normalizer for `DTEq` (reducing `0∨A`, `A∨0`, `1∧A`, `A∧1`, `0∨0`,
`1∨1`, `0∧0`, `1∧1`, `0a0`, `1a1`, and therefore also `0∧1 → 0`, `1∨0 → 1`). -/
def dtNorm : DTForm → DTForm
  | .zero => .zero
  | .one => .one
  | .or A B => dtNormOr (dtNorm A) (dtNorm B)
  | .and A B => dtNormAnd (dtNorm A) (dtNorm B)
  | .atom a A B => dtNormAtom a (dtNorm A) (dtNorm B)

/-- `DTEq (A ∨ B) (dtNormOr A B)` holds for all `A, B`. -/
theorem dtEq_dtNormOr (A B : DTForm) : DTEq (.or A B) (dtNormOr A B) := by
  cases A <;> cases B <;> first
    | exact .orZeroL _
    | exact .orZeroR _
    | exact .orOne
    | exact .refl _

/-- `DTEq (A ∧ B) (dtNormAnd A B)` holds for all `A, B`. -/
theorem dtEq_dtNormAnd (A B : DTForm) : DTEq (.and A B) (dtNormAnd A B) := by
  cases A <;> cases B <;> first
    | exact .andOneL _
    | exact .andOneR _
    | exact .andZero
    | exact .refl _

/-- `DTEq (A a B) (dtNormAtom a A B)` holds for all `a, A, B`. -/
theorem dtEq_dtNormAtom (a : Nat) (A B : DTForm) :
    DTEq (.atom a A B) (dtNormAtom a A B) := by
  cases A <;> cases B <;> first
    | exact .atomZero a
    | exact .atomOne a
    | exact .refl _

/-- Every formula is `DTEq`-equivalent to its normal form `dtNorm A`. -/
theorem dtEq_dtNorm : ∀ A : DTForm, DTEq A (dtNorm A)
  | .zero => .refl .zero
  | .one => .refl .one
  | .or A B => .trans (.congOr (dtEq_dtNorm A) (dtEq_dtNorm B)) (dtEq_dtNormOr _ _)
  | .and A B => .trans (.congAnd (dtEq_dtNorm A) (dtEq_dtNorm B)) (dtEq_dtNormAnd _ _)
  | .atom a A B => .trans (.congAtom a (dtEq_dtNorm A) (dtEq_dtNorm B)) (dtEq_dtNormAtom a _ _)

/-- `dtNormOr` invariant under `dtNorm`. -/
theorem dtNormOr_zeroR (A : DTForm) : dtNormOr A .zero = A := by
  cases A <;> rfl

/-- `dtNormOr` left-unit law. -/
theorem dtNormOr_zeroL (A : DTForm) : dtNormOr .zero A = A := by
  cases A <;> rfl

/-- `dtNormAnd` right-unit law. -/
theorem dtNormAnd_oneR (A : DTForm) : dtNormAnd A .one = A := by
  cases A <;> rfl

/-- `dtNormAnd` left-unit law. -/
theorem dtNormAnd_oneL (A : DTForm) : dtNormAnd .one A = A := by
  cases A <;> rfl

/-- Exact completeness and soundness of `dtNorm` for `DTEq`: `DTEq A B ↔ dtNorm A = dtNorm B`. -/
theorem dtEq_iff_dtNorm_eq {A B : DTForm} : DTEq A B ↔ dtNorm A = dtNorm B := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congOr _ _ ih₁ ih₂ => simp only [dtNorm, ih₁, ih₂]
    | congAnd _ _ ih₁ ih₂ => simp only [dtNorm, ih₁, ih₂]
    | congAtom _ _ _ ih₁ ih₂ => simp only [dtNorm, ih₁, ih₂]
    | orZeroR A => exact dtNormOr_zeroR (dtNorm A)
    | orZeroL A => exact dtNormOr_zeroL (dtNorm A)
    | andOneR A => exact dtNormAnd_oneR (dtNorm A)
    | andOneL A => exact dtNormAnd_oneL (dtNorm A)
    | andZero => rfl
    | orOne => rfl
    | atomZero _ => rfl
    | atomOne _ => rfl
  · intro heq
    exact .trans (dtEq_dtNorm A) (heq ▸ .symm (dtEq_dtNorm B))

/-- `dtNorm` commutes with `dual`. -/
@[simp] theorem dtNorm_dual : ∀ A : DTForm, dtNorm A.dual = (dtNorm A).dual
  | .zero | .one => rfl
  | .or A B => by
      dsimp only [DTForm.dual, dtNorm]
      rw [dtNorm_dual A, dtNorm_dual B]
      cases dtNorm A <;> cases dtNorm B <;> rfl
  | .and A B => by
      dsimp only [DTForm.dual, dtNorm]
      rw [dtNorm_dual A, dtNorm_dual B]
      cases dtNorm A <;> cases dtNorm B <;> rfl
  | .atom a A B => by
      dsimp only [DTForm.dual, dtNorm]
      rw [dtNorm_dual A, dtNorm_dual B]
      cases dtNorm A <;> cases dtNorm B <;> rfl

/-- `dtNorm` is idempotent. -/
@[simp] theorem dtNorm_idempotent (A : DTForm) : dtNorm (dtNorm A) = dtNorm A :=
  (dtEq_iff_dtNorm_eq.mp (dtEq_dtNorm A)).symm

private theorem hasAtom_dtNormOr (a : Nat) (A B : DTForm) :
    (dtNormOr A B).hasAtom a = true → A.hasAtom a = true ∨ B.hasAtom a = true := by
  cases A <;> cases B <;>
    simp only [dtNormOr, DTForm.hasAtom, Bool.or_eq_true] <;>
    first | exact id | exact Or.inl | exact Or.inr | exact fun h => Bool.false_ne_true h |>.elim

private theorem hasAtom_dtNormAnd (a : Nat) (A B : DTForm) :
    (dtNormAnd A B).hasAtom a = true → A.hasAtom a = true ∨ B.hasAtom a = true := by
  cases A <;> cases B <;>
    simp only [dtNormAnd, DTForm.hasAtom, Bool.or_eq_true] <;>
    first | exact id | exact Or.inl | exact Or.inr | exact fun h => Bool.false_ne_true h |>.elim

private theorem hasAtom_dtNormAtom (a b : Nat) (A B : DTForm) :
    (dtNormAtom b A B).hasAtom a = true → (b == a) = true ∨ A.hasAtom a = true ∨ B.hasAtom a = true := by
  cases A <;> cases B <;>
    simp only [dtNormAtom, DTForm.hasAtom, Bool.or_eq_true] <;>
    first
    | exact fun h => Bool.false_ne_true h |>.elim
    | (intro h; rcases h with (h1 | h1) | h1; exact Or.inl h1; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h1))

/-- `dtNorm` never introduces atoms absent from `A`. -/
theorem hasAtom_dtNorm (a : Nat) : ∀ A : DTForm, (dtNorm A).hasAtom a = true → A.hasAtom a = true
  | .zero | .one => by simp [dtNorm, DTForm.hasAtom]
  | .or A B => fun h => by
      dsimp only [dtNorm] at h
      simp only [DTForm.hasAtom, Bool.or_eq_true]
      rcases hasAtom_dtNormOr a (dtNorm A) (dtNorm B) h with h1 | h1
      · exact Or.inl (hasAtom_dtNorm a A h1)
      · exact Or.inr (hasAtom_dtNorm a B h1)
  | .and A B => fun h => by
      dsimp only [dtNorm] at h
      simp only [DTForm.hasAtom, Bool.or_eq_true]
      rcases hasAtom_dtNormAnd a (dtNorm A) (dtNorm B) h with h1 | h1
      · exact Or.inl (hasAtom_dtNorm a A h1)
      · exact Or.inr (hasAtom_dtNorm a B h1)
  | .atom b A B => fun h => by
      dsimp only [dtNorm] at h
      simp only [DTForm.hasAtom, Bool.or_eq_true]
      rcases hasAtom_dtNormAtom a b (dtNorm A) (dtNorm B) h with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (hasAtom_dtNorm a A h1))
      · exact Or.inr (hasAtom_dtNorm a B h1)

private theorem hasOrAnd_dtNormAtom (b : Nat) (A B : DTForm) :
    (dtNormAtom b A B).hasOrAnd = true → A.hasOrAnd = true ∨ B.hasOrAnd = true := by
  cases A <;> cases B <;>
    simp only [dtNormAtom, DTForm.hasOrAnd, Bool.or_eq_true] <;>
    first | exact id | exact fun h => (Bool.false_ne_true h).elim

/-- `dtNorm` never introduces `∨`/`∧` connectives absent from `A`. -/
theorem hasOrAnd_dtNorm : ∀ A : DTForm, (dtNorm A).hasOrAnd = true → A.hasOrAnd = true
  | .zero | .one => by simp [dtNorm, DTForm.hasOrAnd]
  | .or _ _ | .and _ _ => fun _ => rfl
  | .atom b A B => fun h => by
      dsimp only [dtNorm] at h
      simp only [DTForm.hasOrAnd, Bool.or_eq_true]
      rcases hasOrAnd_dtNormAtom b (dtNorm A) (dtNorm B) h with h1 | h1
      · exact Or.inl (hasOrAnd_dtNorm A h1)
      · exact Or.inr (hasOrAnd_dtNorm B h1)

/-- `dtNorm` reduces every atom-free formula to `.zero` or `.one`. -/
theorem dtNorm_atomFree : ∀ A : DTForm, A.hasAnyAtom = false →
    dtNorm A = .zero ∨ dtNorm A = .one
  | .zero, _ => Or.inl rfl
  | .one, _ => Or.inr rfl
  | .or A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      rcases dtNorm_atomFree A h.1 with hA | hA <;>
      rcases dtNorm_atomFree B h.2 with hB | hB <;>
      simp [dtNorm, hA, hB, dtNormOr]
  | .and A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      rcases dtNorm_atomFree A h.1 with hA | hA <;>
      rcases dtNorm_atomFree B h.2 with hB | hB <;>
      simp [dtNorm, hA, hB, dtNormAnd]
  | .atom _ _ _, h => by simp [DTForm.hasAnyAtom] at h

/-- **Negative Control `[BG22-E3]` (Published Right-Unit-Only `=`):**
the literal right-unit-only equational relation from Definition 2.4 (`A ∨ 0 = A`, `A ∧ 1 = A`,
`0 ∧ 0 = 0`, `1 ∨ 1 = 1`, `0 a 0 = 0`, `1 a 1 = 1`, omitting `0 ∨ A = A` and `1 ∧ A = A`). -/
inductive DTEqRightOnly : DTForm → DTForm → Prop where
  | refl (A : DTForm) : DTEqRightOnly A A
  | symm {A B : DTForm} : DTEqRightOnly A B → DTEqRightOnly B A
  | trans {A B C : DTForm} : DTEqRightOnly A B → DTEqRightOnly B C → DTEqRightOnly A C
  | congOr {A₁ A₂ B₁ B₂ : DTForm} :
      DTEqRightOnly A₁ A₂ → DTEqRightOnly B₁ B₂ → DTEqRightOnly (.or A₁ B₁) (.or A₂ B₂)
  | congAnd {A₁ A₂ B₁ B₂ : DTForm} :
      DTEqRightOnly A₁ A₂ → DTEqRightOnly B₁ B₂ → DTEqRightOnly (.and A₁ B₁) (.and A₂ B₂)
  | congAtom (a : Nat) {A₁ A₂ B₁ B₂ : DTForm} :
      DTEqRightOnly A₁ A₂ → DTEqRightOnly B₁ B₂ → DTEqRightOnly (.atom a A₁ B₁) (.atom a A₂ B₂)
  | orZeroR (A : DTForm) : DTEqRightOnly (.or A .zero) A
  | andOneR (A : DTForm) : DTEqRightOnly (.and A .one) A
  | andZero : DTEqRightOnly (.and .zero .zero) .zero
  | orOne : DTEqRightOnly (.or .one .one) .one
  | atomZero (a : Nat) : DTEqRightOnly (.atom a .zero .zero) .zero
  | atomOne (a : Nat) : DTEqRightOnly (.atom a .one .one) .one

/-- Leftmost leaf unit of a `DTForm`, preserved identically by `DTEqRightOnly`. -/
def leftLeaf : DTForm → Bool
  | .zero => false
  | .one => true
  | .or A _ | .and A _ | .atom _ A _ => leftLeaf A

/-- `leftLeaf` is invariant under `DTEqRightOnly`. -/
theorem leftLeaf_eq_of_rightOnly {A B : DTForm} (h : DTEqRightOnly A B) :
    leftLeaf A = leftLeaf B := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congOr _ _ ih₁ _ => exact ih₁
  | congAnd _ _ ih₁ _ => exact ih₁
  | congAtom _ _ _ ih₁ _ => exact ih₁
  | orZeroR _ | andOneR _ | andZero | orOne | atomZero _ | atomOne _ => rfl

/-- **`[BG22-E3]` Refutation:** `0 ∨ 1 = 1` and `1 ∧ 0 = 0` are unprovable in `DTEqRightOnly`,
whereas both hold in the repaired symmetric relation `DTEq`. -/
theorem erratum_e3_rightOnly_unprovable :
    ¬ DTEqRightOnly (.or .zero .one) .one ∧ ¬ DTEqRightOnly (.and .one .zero) .zero ∧
    DTEq (.or .zero .one) .one ∧ DTEq (.and .one .zero) .zero := by
  refine ⟨fun h => ?_, fun h => ?_, .orZeroL .one, .andOneL .zero⟩
  · have hll := leftLeaf_eq_of_rightOnly h; cases hll
  · have hll := leftLeaf_eq_of_rightOnly h; cases hll

/-- **Negative Control `[BG22-P2-1]` (Left-Unit-Only 8-Rule TRS):**
single-step oriented rewrite keeping only left-unit rules (`0 ∨ A → A`, `1 ∧ A → A`) plus leaf
identities (`0 ∨ 0 → 0`, `1 ∨ 1 → 1`, `0 ∧ 0 → 0`, `1 ∧ 1 → 1`, `0 a 0 → 0`, `1 a 1 → 1`),
omitting `0 ∧ 1 → 0` and `1 ∨ 0 → 1`. -/
def leftOnly8Step : DTForm → Option DTForm
  | .or .zero A => some A
  | .and .one A => some A
  | .or .one .one => some .one
  | .and .zero .zero => some .zero
  | .atom _ .zero .zero => some .zero
  | .atom _ .one .one => some .one
  | .or A B =>
      match leftOnly8Step A with
      | some A' => some (.or A' B)
      | none => (leftOnly8Step B).map (.or A)
  | .and A B =>
      match leftOnly8Step A with
      | some A' => some (.and A' B)
      | none => (leftOnly8Step B).map (.and A)
  | .atom a A B =>
      match leftOnly8Step A with
      | some A' => some (.atom a A' B)
      | none => (leftOnly8Step B).map (.atom a A)
  | .zero | .one => none

/-- **`[BG22-P2-1]` Refutation:** the 8-rule left-only normalizer gets stuck on `1 ∨ 0`, `0 ∧ 1`,
and `0 ∧ (1 ∨ 0)`, whereas the repaired 10-rule normalizer `dtNorm` reduces all three to `1`/`0`. -/
theorem erratum_p2_1_leftOnly8_stuck :
    leftOnly8Step (.or .one .zero) = none ∧
    leftOnly8Step (.and .zero .one) = none ∧
    leftOnly8Step (.and .zero (.or .one .zero)) = none ∧
    dtNorm (.or .one .zero) = .one ∧
    dtNorm (.and .zero .one) = .zero ∧
    dtNorm (.and .zero (.or .one .zero)) = .zero := by
  decide

/-! ## Section 3: Sublanguages `Prop`, `SDT`, and `KSForm` Embedding -/

/-- A formula `A ∈ DT` is in `Prop` (`InProp A`) iff there exists `B = A` with no nested atom
occurrences (Definition 2.5). -/
def InProp (A : DTForm) : Prop :=
  ∃ B : DTForm, DTEq A B ∧ B.hasNestedAtom = false

/-- A formula `A ∈ DT` is a strict decision tree (`InSDT A`) iff there exists `B = A` with no
conjunctions or disjunctions (Definition 2.5). -/
def InSDT (A : DTForm) : Prop :=
  ∃ B : DTForm, DTEq A B ∧ B.hasOrAnd = false

/-- Embed standard NNF formulas `KSForm` into `DTForm` via Remark 2.6: `tt ↦ 1`, `ff ↦ 0`,
`pos v ↦ 0 v 1`, `neg v ↦ 1 v 0`, `∧ ↦ ∧`, `∨ ↦ ∨`. -/
@[reducible] def ksToDT : KSForm → DTForm
  | .tt => .one
  | .ff => .zero
  | .pos v => .atom v .zero .one
  | .neg v => .atom v .one .zero
  | .and φ ψ => .and (ksToDT φ) (ksToDT ψ)
  | .or φ ψ => .or (ksToDT φ) (ksToDT ψ)

/-- `ksToDT` has no nested atoms (`InProp (ksToDT φ)`). -/
theorem hasNestedAtom_ksToDT : ∀ φ : KSForm, (ksToDT φ).hasNestedAtom = false
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ | .or φ ψ => by
      simp [ksToDT, DTForm.hasNestedAtom, hasNestedAtom_ksToDT φ, hasNestedAtom_ksToDT ψ]

/-- Every `ksToDT φ` belongs to `Prop`. -/
theorem inProp_ksToDT (φ : KSForm) : InProp (ksToDT φ) :=
  ⟨ksToDT φ, .refl _, hasNestedAtom_ksToDT φ⟩

/-- `ksToDT` commutes with De Morgan duality syntactically. -/
@[simp] theorem dual_ksToDT : ∀ φ : KSForm, ksToDT φ.dual = (ksToDT φ).dual
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ => by simp [ksToDT, KSForm.dual, DTForm.dual, dual_ksToDT φ, dual_ksToDT ψ]
  | .or φ ψ => by simp [ksToDT, KSForm.dual, DTForm.dual, dual_ksToDT φ, dual_ksToDT ψ]

/-- `ksToDT` preserves Boolean evaluation identically on every assignment `α`. -/
@[simp] theorem eval_ksToDT (α : Nat → Bool) : ∀ φ : KSForm, (ksToDT φ).eval α = φ.eval α
  | .tt => rfl
  | .ff => rfl
  | .pos v => by dsimp [ksToDT, DTForm.eval, KSForm.eval]; cases α v <;> rfl
  | .neg v => by dsimp [ksToDT, DTForm.eval, KSForm.eval]; cases α v <;> rfl
  | .and φ ψ => by simp [ksToDT, DTForm.eval, KSForm.eval, eval_ksToDT α φ, eval_ksToDT α ψ]
  | .or φ ψ => by simp [ksToDT, DTForm.eval, KSForm.eval, eval_ksToDT α φ, eval_ksToDT α ψ]

/-- Translate an atom-free `DTForm` back to a `KSForm` constant via `dtNorm`. -/
def atomFreeToKS : DTForm → KSForm
  | .zero => .ff
  | .one => .tt
  | .or A B => .or (atomFreeToKS A) (atomFreeToKS B)
  | .and A B => .and (atomFreeToKS A) (atomFreeToKS B)
  | .atom _ _ _ => .ff

/-- `DTEq (ksToDT (atomFreeToKS A)) A` whenever `A` has no atoms. -/
theorem ksToDT_atomFreeToKS : ∀ A : DTForm, A.hasAnyAtom = false →
    DTEq (ksToDT (atomFreeToKS A)) A
  | .zero, _ => .refl .zero
  | .one, _ => .refl .one
  | .or A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      exact .congOr (ksToDT_atomFreeToKS A h.1) (ksToDT_atomFreeToKS B h.2)
  | .and A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      exact .congAnd (ksToDT_atomFreeToKS A h.1) (ksToDT_atomFreeToKS B h.2)
  | .atom _ _ _, h => by simp [DTForm.hasAnyAtom] at h

/-- Translate any `DTForm` with no nested atoms into an equivalent `KSForm` (Fact 3 of Prop 3.12). -/
def dtNoNestedToKS : DTForm → KSForm
  | .zero => .ff
  | .one => .tt
  | .or A B => .or (dtNoNestedToKS A) (dtNoNestedToKS B)
  | .and A B => .and (dtNoNestedToKS A) (dtNoNestedToKS B)
  | .atom a A B =>
      match dtNorm A, dtNorm B with
      | .zero, .zero => .ff
      | .one, .one => .tt
      | .zero, .one => .pos a
      | .one, .zero => .neg a
      | _, _ => .ff

/-- For any `A` with `A.hasNestedAtom = false`, `DTEq (ksToDT (dtNoNestedToKS A)) A`. -/
theorem ksToDT_dtNoNestedToKS : ∀ A : DTForm, A.hasNestedAtom = false →
    DTEq (ksToDT (dtNoNestedToKS A)) A
  | .zero, _ => .refl .zero
  | .one, _ => .refl .one
  | .or A B, h => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      exact .congOr (ksToDT_dtNoNestedToKS A h.1) (ksToDT_dtNoNestedToKS B h.2)
  | .and A B, h => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      exact .congAnd (ksToDT_dtNoNestedToKS A h.1) (ksToDT_dtNoNestedToKS B h.2)
  | .atom a A B, h => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      rcases dtNorm_atomFree A h.1 with hA | hA <;>
      rcases dtNorm_atomFree B h.2 with hB | hB
      · have eA : DTEq .zero A := hA ▸ .symm (dtEq_dtNorm A)
        have eB : DTEq .zero B := hB ▸ .symm (dtEq_dtNorm B)
        dsimp only [dtNoNestedToKS]; rw [hA, hB]; dsimp only [ksToDT]
        exact .trans (.symm (.atomZero a)) (.congAtom a eA eB)
      · have eA : DTEq .zero A := hA ▸ .symm (dtEq_dtNorm A)
        have eB : DTEq .one B := hB ▸ .symm (dtEq_dtNorm B)
        dsimp only [dtNoNestedToKS]; rw [hA, hB]; dsimp only [ksToDT]
        exact .congAtom a eA eB
      · have eA : DTEq .one A := hA ▸ .symm (dtEq_dtNorm A)
        have eB : DTEq .zero B := hB ▸ .symm (dtEq_dtNorm B)
        dsimp only [dtNoNestedToKS]; rw [hA, hB]; dsimp only [ksToDT]
        exact .congAtom a eA eB
      · have eA : DTEq .one A := hA ▸ .symm (dtEq_dtNorm A)
        have eB : DTEq .one B := hB ▸ .symm (dtEq_dtNorm B)
        dsimp only [dtNoNestedToKS]; rw [hA, hB]; dsimp only [ksToDT]
        exact .trans (.symm (.atomOne a)) (.congAtom a eA eB)

/-- Every `A ∈ Prop` is `DTEq`-equivalent to `ksToDT φ` for an explicit `φ : KSForm`. -/
theorem inProp_exists_ksForm {A : DTForm} (h : InProp A) :
    ∃ φ : KSForm, DTEq A (ksToDT φ) := by
  obtain ⟨B, hAB, hno⟩ := h
  exact ⟨dtNoNestedToKS B, .trans hAB (.symm (ksToDT_dtNoNestedToKS B hno))⟩

/-! ## Section 4: Subatomic Rule Scheme, `DTsa`, `SKSsa`, and Open Deduction -/

/-- All inference rules of subatomic shape (Definition 3.1):
- `up α β` (`α β̂`): `((A β B) α (C β̂ D)) / ((A α C) β (B α D))`
- `down β α` (`β α̌`): `((A β B) α (C β D)) / ((A α C) β (B α̌ D))`. -/
inductive DTRuleKind where
  | up (α β : DTConn)
  | down (β α : DTConn)
  deriving DecidableEq, Repr

namespace DTRuleKind

/-- Premise formula of rule `r` instantiated with `(A, B, C, D)`. -/
@[reducible] def prem (A B C D : DTForm) : DTRuleKind → DTForm
  | .up α β => DTForm.conn α (DTForm.conn β A B) (DTForm.conn β.strong C D)
  | .down β α => DTForm.conn α (DTForm.conn β A B) (DTForm.conn β C D)

/-- Conclusion formula of rule `r` instantiated with `(A, B, C, D)`. -/
@[reducible] def concl (A B C D : DTForm) : DTRuleKind → DTForm
  | .up α β => DTForm.conn β (DTForm.conn α A C) (DTForm.conn α B D)
  | .down β α => DTForm.conn β (DTForm.conn α A C) (DTForm.conn α.weak B D)

/-- Exact De Morgan dual of a subatomic rule (Remark 3.9): exchanges `up α β ↔ down α* β*`. -/
def dual : DTRuleKind → DTRuleKind
  | .up α β => .down α.dual β.dual
  | .down β α => .up β.dual α.dual

/-- `dual` is involutive on `DTRuleKind`. -/
@[simp] theorem dual_dual (r : DTRuleKind) : r.dual.dual = r := by
  cases r <;> simp [dual]

/-- Dualizing the conclusion yields the premise of the dual rule on `(A*, C*, B*, D*)`. -/
theorem dual_concl (r : DTRuleKind) (A B C D : DTForm) :
    (r.concl A B C D).dual = r.dual.prem A.dual C.dual B.dual D.dual := by
  cases r <;> simp [prem, concl, dual]

/-- Dualizing the premise yields the conclusion of the dual rule on `(A*, C*, B*, D*)`. -/
theorem dual_prem (r : DTRuleKind) (A B C D : DTForm) :
    (r.prem A B C D).dual = r.dual.concl A.dual C.dual B.dual D.dual := by
  cases r <;> simp [prem, concl, dual]

/-- Does `r` belong to the full `DTsa` system (all instances of Definition 3.1)? -/
def inDTsa (_ : DTRuleKind) : Bool := true

/-- Every rule belongs to `DTsa`. -/
@[simp] theorem inDTsa_eq_true (r : DTRuleKind) : r.inDTsa = true := rfl

/-- Does `r` belong to `SKSsa = DTsa \ {ab̂, ab̌}` (line 424 of Barrett–Guglielmi)? -/
def inSKSsa : DTRuleKind → Bool
  | .up (.atom _) (.atom _) | .down (.atom _) (.atom _) => false
  | _ => true

/-- Does `r` belong to the explicit subset written in Definition 3.5 (`[BG22-E2]`, which omits
`∨∨̂`, `∧∧̌`, `∨ǎ`, `a∨̂`, `a∧̌`)? -/
def inSKSsaDef35 : DTRuleKind → Bool
  | .down .or .or | .down .and .or | .up .or .or | .up .and .or | .up .or .and | .up .and .and => true
  | .down .or (.atom _) | .down .and (.atom _) | .up .and (.atom _) | .up .or (.atom _) => true
  | _ => false

/-- `[BG22-E2]` witness: the four rules `∨∨̂` (note: in `Def 3.5` `∧∧̌`, `∨ǎ`, `a∨̂`, `a∧̌` are
excluded by `inSKSsaDef35` while included in `inSKSsa = DTsa \ {ab̂, ab̌}`). -/
theorem erratum_e2_def35_omissions (a : Nat) :
    inSKSsa (.down .and .and) = true ∧ inSKSsaDef35 (.down .and .and) = false ∧
    inSKSsa (.down .or (.atom a)) = true ∧
    inSKSsa (.up (.atom a) .or) = true ∧ inSKSsaDef35 (.up (.atom a) .or) = false ∧
    inSKSsa (.down (.atom a) .and) = true ∧ inSKSsaDef35 (.down (.atom a) .and) = false ∧
    inSKSsa (.down (.atom a) .or) = true ∧ inSKSsaDef35 (.down (.atom a) .or) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Semantic soundness of every subatomic rule instance `r` on all `A, B, C, D` and `X`. -/
theorem eval_sound (r : DTRuleKind) (A B C D : DTForm) (X : Nat → Bool) :
    (r.prem A B C D).eval X = true → (r.concl A B C D).eval X = true := by
  cases r with
  | up α β =>
      cases α <;> cases β <;>
        simp only [prem, concl, DTForm.eval, DTConn.strong] <;>
        (repeat split) <;>
        cases A.eval X <;> cases B.eval X <;> cases C.eval X <;> cases D.eval X <;> simp
  | down β α =>
      cases α <;> cases β <;>
        simp only [prem, concl, DTForm.eval, DTConn.weak] <;>
        (repeat split) <;>
        cases A.eval X <;> cases B.eval X <;> cases C.eval X <;> cases D.eval X <;> simp

/-- Cut-tuple predicate (Definition 3.11): `(A = D = 0 ∧ B = C = 1) ∨ (A = D = 1 ∧ B = C = 0)`. -/
def isCutTuple (A B C D : DTForm) : Bool :=
  (dtNorm A == .zero && dtNorm D == .zero && dtNorm B == .one && dtNorm C == .one) ||
  (dtNorm A == .one && dtNorm D == .one && dtNorm B == .zero && dtNorm C == .zero)

/-- `isCutTuple` is invariant under dualizing and swapping the middle arguments `(A*, C*, B*, D*)`. -/
@[simp] theorem isCutTuple_dual_swap (A B C D : DTForm) :
    isCutTuple A.dual C.dual B.dual D.dual = isCutTuple A B C D := by
  simp only [isCutTuple, dtNorm_dual]
  have h01 : ∀ X : DTForm, (X.dual == DTForm.zero) = (X == DTForm.one) := by
    intro X; cases X <;> rfl
  have h10 : ∀ X : DTForm, (X.dual == DTForm.one) = (X == DTForm.zero) := by
    intro X; cases X <;> rfl
  rw [h01 (dtNorm A), h01 (dtNorm D), h10 (dtNorm C), h10 (dtNorm B),
      h10 (dtNorm A), h10 (dtNorm D), h01 (dtNorm C), h01 (dtNorm B)]
  cases dtNorm A == .one <;> cases dtNorm D == .one <;>
  cases dtNorm B == .zero <;> cases dtNorm C == .zero <;>
  cases dtNorm A == .zero <;> cases dtNorm D == .zero <;>
  cases dtNorm B == .one <;> cases dtNorm C == .one <;> rfl

/-- Does rule instance `(r, A, B, C, D)` form a cut on atom `a` (Definition 3.11)? -/
def isCutOn (a : Nat) (r : DTRuleKind) (A B C D : DTForm) : Bool :=
  match r with
  | .up .and (.atom b) => (b == a) && isCutTuple A B C D
  | _ => false

/-- Does rule instance `(r, A, B, C, D)` form an identity on atom `a` (dual of cut)? -/
def isIdOn (a : Nat) (r : DTRuleKind) (A B C D : DTForm) : Bool :=
  match r with
  | .down .or (.atom b) => (b == a) && isCutTuple A B C D
  | _ => false

/-- Does rule instance `(r, A, B, C, D)` form a cut on any atom? -/
def isCut (r : DTRuleKind) (A B C D : DTForm) : Bool :=
  match r with
  | .up .and (.atom _) => isCutTuple A B C D
  | _ => false

/-- Does rule instance `(r, A, B, C, D)` form an identity on any atom? -/
def isId (r : DTRuleKind) (A B C D : DTForm) : Bool :=
  match r with
  | .down .or (.atom _) => isCutTuple A B C D
  | _ => false

/-- `isCutOn a` matches `isCut` when `r` has atom `a`. -/
theorem isCut_iff_exists_isCutOn (r : DTRuleKind) (A B C D : DTForm) :
    isCut r A B C D = true ↔ ∃ a, isCutOn a r A B C D = true := by
  cases r with
  | up α β =>
      cases α <;> cases β <;> simp [isCut, isCutOn]
  | down _ _ => simp [isCut, isCutOn]

/-- Dualizing a cut gives an identity and vice versa. -/
@[simp] theorem isCut_dual_swap (r : DTRuleKind) (A B C D : DTForm) :
    isCut r.dual A.dual C.dual B.dual D.dual = isId r A B C D := by
  cases r with
  | up α β => cases α <;> cases β <;> simp [isCut, isId, dual, DTConn.dual]
  | down β α => cases β <;> cases α <;> simp [isCut, isId, dual, DTConn.dual]

/-- Dualizing an identity gives a cut and vice versa. -/
@[simp] theorem isId_dual_swap (r : DTRuleKind) (A B C D : DTForm) :
    isId r.dual A.dual C.dual B.dual D.dual = isCut r A B C D := by
  cases r with
  | up α β => cases α <;> cases β <;> simp [isCut, isId, dual, DTConn.dual]
  | down β α => cases β <;> cases α <;> simp [isCut, isId, dual, DTConn.dual]

/-- `isCutOn a` dualizes to `isIdOn a`. -/
@[simp] theorem isCutOn_dual_swap (a : Nat) (r : DTRuleKind) (A B C D : DTForm) :
    isCutOn a r.dual A.dual C.dual B.dual D.dual = isIdOn a r A B C D := by
  cases r with
  | up α β => cases α <;> cases β <;> simp [isCutOn, isIdOn, dual, DTConn.dual]
  | down β α => cases β <;> cases α <;> simp [isCutOn, isIdOn, dual, DTConn.dual]

/-- `isIdOn a` dualizes to `isCutOn a`. -/
@[simp] theorem isIdOn_dual_swap (a : Nat) (r : DTRuleKind) (A B C D : DTForm) :
    isIdOn a r.dual A.dual C.dual B.dual D.dual = isCutOn a r A B C D := by
  cases r with
  | up α β => cases α <;> cases β <;> simp [isCutOn, isIdOn, dual, DTConn.dual]
  | down β α => cases β <;> cases α <;> simp [isCutOn, isIdOn, dual, DTConn.dual]

end DTRuleKind

/-- Open-deduction derivations in a subatomic proof system `S : DTRuleKind → Bool` (Definition 3.6):
- `form A`: trivial formula derivation (`h = 0`, `w = A.unitSize`),
- `inferEq ψ heq χ`: vertical composition of `ψ` and `χ` via equational step `M₁ = M₂`,
- `inferRule r hr P Q R T ψ χ`: vertical composition via rule instance `r (P, Q, R, T)`,
- `hcompOr` / `hcompAnd` / `hcompAtom`: horizontal composition `(ψ α χ)`. -/
inductive DTDeriv (S : DTRuleKind → Bool) : DTForm → DTForm → Type where
  | form (A : DTForm) : DTDeriv S A A
  | inferEq {A B M₁ M₂ : DTForm} (ψ : DTDeriv S A M₁) (heq : DTEq M₁ M₂)
      (χ : DTDeriv S M₂ B) : DTDeriv S A B
  | inferRule {A B : DTForm} (r : DTRuleKind) (hr : S r = true) (P Q R T : DTForm)
      (ψ : DTDeriv S A (r.prem P Q R T)) (χ : DTDeriv S (r.concl P Q R T) B) :
      DTDeriv S A B
  | hcompOr {A₁ B₁ A₂ B₂ : DTForm} (ψ : DTDeriv S A₁ B₁)
      (χ : DTDeriv S A₂ B₂) : DTDeriv S (.or A₁ A₂) (.or B₁ B₂)
  | hcompAnd {A₁ B₁ A₂ B₂ : DTForm} (ψ : DTDeriv S A₁ B₁)
      (χ : DTDeriv S A₂ B₂) : DTDeriv S (.and A₁ A₂) (.and B₁ B₂)
  | hcompAtom (a : Nat) {A₁ B₁ A₂ B₂ : DTForm} (ψ : DTDeriv S A₁ B₁)
      (χ : DTDeriv S A₂ B₂) : DTDeriv S (.atom a A₁ A₂) (.atom a B₁ B₂)

/-- Open-deduction derivation in system `DTsa`. -/
abbrev DTsaDeriv := DTDeriv DTRuleKind.inDTsa

/-- Open-deduction derivation in system `SKSsa = DTsa \ {ab̂, ab̌}`. -/
abbrev SKSsaDeriv := DTDeriv DTRuleKind.inSKSsa

namespace DTDeriv

variable {S : DTRuleKind → Bool}

/-- Generic horizontal composition along any connective `α : DTConn`. -/
@[simp] abbrev hcomp : (α : DTConn) → {A₁ B₁ A₂ B₂ : DTForm} →
    DTDeriv S A₁ B₁ → DTDeriv S A₂ B₂ → DTDeriv S (DTForm.conn α A₁ A₂) (DTForm.conn α B₁ B₂)
  | .or, _, _, _, _, ψ, χ => .hcompOr ψ χ
  | .and, _, _, _, _, ψ, χ => .hcompAnd ψ χ
  | .atom a, _, _, _, _, ψ, χ => .hcompAtom a ψ χ

/-- Equality cast on derivation endpoints. -/
def castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) (d : DTDeriv S A₁ B₁) :
    DTDeriv S A₂ B₂ :=
  h₁ ▸ h₂ ▸ d

/-- Width `w φ` of an open-deduction derivation (Definition 3.6). -/
def width : {A B : DTForm} → DTDeriv S A B → Nat
  | _, _, .form A => A.unitSize
  | _, _, .inferEq ψ _ χ => max ψ.width χ.width
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => max ψ.width χ.width
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => ψ.width + χ.width

/-- Height `h φ` of an open-deduction derivation (Definition 3.6). -/
def height : {A B : DTForm} → DTDeriv S A B → Nat
  | _, _, .form _ => 0
  | _, _, .inferEq ψ _ χ => ψ.height + χ.height + 1
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => ψ.height + χ.height + 1
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => max ψ.height χ.height

/-- Unit-occurrence size of a derivation (Definition 3.6). -/
def size : {A B : DTForm} → DTDeriv S A B → Nat
  | _, _, .form A => A.unitSize
  | _, _, .inferEq ψ _ χ => ψ.size + χ.size
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => ψ.size + χ.size
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => ψ.size + χ.size

/-- Internal AST constructor count (used as a clean structural measure for `syncComp`). -/
def nodeCount : {A B : DTForm} → DTDeriv S A B → Nat
  | _, _, .form _ => 1
  | _, _, .inferEq ψ _ χ => ψ.nodeCount + χ.nodeCount + 1
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount + 1
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ =>
      ψ.nodeCount + χ.nodeCount + 1

/-- Fundamental width-times-height bound: `d.size ≤ d.width * (d.height + 1)`. -/
theorem size_le_width_mul_height_succ :
    {A B : DTForm} → (d : DTDeriv S A B) → d.size ≤ d.width * (d.height + 1)
  | _, _, .form A => by simp [size, width, height]
  | _, _, .inferEq ψ _ χ => by
      have ih₁ := size_le_width_mul_height_succ ψ
      have ih₂ := size_le_width_mul_height_succ χ
      have hm₁ : ψ.width * (ψ.height + 1) ≤ max ψ.width χ.width * (ψ.height + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hm₂ : χ.width * (χ.height + 1) ≤ max ψ.width χ.width * (χ.height + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have hsum : max ψ.width χ.width * (ψ.height + 1) + max ψ.width χ.width * (χ.height + 1) =
          max ψ.width χ.width * (ψ.height + χ.height + 1 + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      simp only [size, width, height]; omega
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => by
      have ih₁ := size_le_width_mul_height_succ ψ
      have ih₂ := size_le_width_mul_height_succ χ
      have hm₁ : ψ.width * (ψ.height + 1) ≤ max ψ.width χ.width * (ψ.height + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hm₂ : χ.width * (χ.height + 1) ≤ max ψ.width χ.width * (χ.height + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have hsum : max ψ.width χ.width * (ψ.height + 1) + max ψ.width χ.width * (χ.height + 1) =
          max ψ.width χ.width * (ψ.height + χ.height + 1 + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      simp only [size, width, height]; omega
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      have ih₁ := size_le_width_mul_height_succ ψ
      have ih₂ := size_le_width_mul_height_succ χ
      have hm₁ : ψ.width * (ψ.height + 1) ≤ ψ.width * (max ψ.height χ.height + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm₂ : χ.width * (χ.height + 1) ≤ χ.width * (max ψ.height χ.height + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsum : ψ.width * (max ψ.height χ.height + 1) + χ.width * (max ψ.height χ.height + 1) =
          (ψ.width + χ.width) * (max ψ.height χ.height + 1) := by
        rw [← Nat.add_mul]
      simp only [size, width, height]; omega

/-- `1 ≤ d.nodeCount` for every derivation. -/
theorem nodeCount_pos : {A B : DTForm} → (d : DTDeriv S A B) → 1 ≤ d.nodeCount
  | _, _, .form _ => Nat.le_refl 1
  | _, _, .inferEq _ _ _ | _, _, .inferRule _ _ _ _ _ _ _ _
  | _, _, .hcompOr _ _ | _, _, .hcompAnd _ _ | _, _, .hcompAtom _ _ _ => by
      simp only [nodeCount]; omega

/-- Does a derivation contain any cut on atom `a`? -/
def hasCutOn (a : Nat) : {A B : DTForm} → DTDeriv S A B → Bool
  | _, _, .form _ => false
  | _, _, .inferEq ψ _ χ => ψ.hasCutOn a || χ.hasCutOn a
  | _, _, .inferRule r _ P Q R T ψ χ =>
      DTRuleKind.isCutOn a r P Q R T || ψ.hasCutOn a || χ.hasCutOn a
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ =>
      ψ.hasCutOn a || χ.hasCutOn a

/-- Does a derivation contain any identity on atom `a`? -/
def hasIdOn (a : Nat) : {A B : DTForm} → DTDeriv S A B → Bool
  | _, _, .form _ => false
  | _, _, .inferEq ψ _ χ => ψ.hasIdOn a || χ.hasIdOn a
  | _, _, .inferRule r _ P Q R T ψ χ =>
      DTRuleKind.isIdOn a r P Q R T || ψ.hasIdOn a || χ.hasIdOn a
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ =>
      ψ.hasIdOn a || χ.hasIdOn a

/-- Does a derivation contain any cut on any atom (Definition 3.11)? -/
def hasCut : {A B : DTForm} → DTDeriv S A B → Bool
  | _, _, .form _ => false
  | _, _, .inferEq ψ _ χ => ψ.hasCut || χ.hasCut
  | _, _, .inferRule r _ P Q R T ψ χ =>
      DTRuleKind.isCut r P Q R T || ψ.hasCut || χ.hasCut
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => ψ.hasCut || χ.hasCut

/-- Does a derivation contain any identity on any atom (Definition 3.11)? -/
def hasId : {A B : DTForm} → DTDeriv S A B → Bool
  | _, _, .form _ => false
  | _, _, .inferEq ψ _ χ => ψ.hasId || χ.hasId
  | _, _, .inferRule r _ P Q R T ψ χ =>
      DTRuleKind.isId r P Q R T || ψ.hasId || χ.hasId
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => ψ.hasId || χ.hasId

private def rAtoms : DTRuleKind → List Nat
  | .up α β | .down α β =>
      (match α with | .atom a => [a] | _ => []) ++
      (match β with | .atom b => [b] | _ => [])

private def rHasAtom (a : Nat) : DTRuleKind → Bool
  | .up α β | .down α β => (α == .atom a) || (β == .atom a)

private theorem mem_rAtoms_iff (a : Nat) (r : DTRuleKind) :
    (a ∈ rAtoms r) ↔ (rHasAtom a r = true) := by
  cases r with
  | up α β | down α β =>
      cases α <;> cases β <;> simp [rAtoms, rHasAtom] <;>
        first | exact eq_comm | exact or_congr eq_comm eq_comm

/-- Atoms appearing anywhere in a derivation (formulas or rule instances). -/
def atomsDeriv : {A B : DTForm} → DTDeriv S A B → List Nat
  | _, _, .form A => A.atoms
  | _, _, .inferEq ψ _ χ => dedupNat (ψ.atomsDeriv ++ χ.atomsDeriv)
  | _, _, .inferRule r _ P Q R T ψ χ =>
      dedupNat (rAtoms r ++ P.atoms ++ Q.atoms ++ R.atoms ++ T.atoms ++ ψ.atomsDeriv ++ χ.atomsDeriv)
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ => dedupNat (ψ.atomsDeriv ++ χ.atomsDeriv)
  | _, _, .hcompAtom a ψ χ => dedupNat (a :: (ψ.atomsDeriv ++ χ.atomsDeriv))

/-- Predicate checking if atom `a` occurs anywhere in derivation `d`. -/
def hasAtomDeriv (a : Nat) : {A B : DTForm} → DTDeriv S A B → Bool
  | _, _, .form A => A.hasAtom a
  | _, _, .inferEq ψ _ χ => ψ.hasAtomDeriv a || χ.hasAtomDeriv a
  | _, _, .inferRule r _ P Q R T ψ χ =>
      rHasAtom a r || P.hasAtom a || Q.hasAtom a || R.hasAtom a || T.hasAtom a ||
        ψ.hasAtomDeriv a || χ.hasAtomDeriv a
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ => ψ.hasAtomDeriv a || χ.hasAtomDeriv a
  | _, _, .hcompAtom b ψ χ => (b == a) || ψ.hasAtomDeriv a || χ.hasAtomDeriv a

/-- If `d.hasCut = true`, then there exists an atom `a` with `d.hasCutOn a = true`. -/
theorem hasCut_iff_exists_hasCutOn :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.hasCut = true ↔ ∃ a, d.hasCutOn a = true)
  | _, _, .form _ => by simp [hasCut, hasCutOn]
  | _, _, .inferEq ψ _ χ => by
      have ih₁ := hasCut_iff_exists_hasCutOn ψ
      have ih₂ := hasCut_iff_exists_hasCutOn χ
      simp only [hasCut, hasCutOn, Bool.or_eq_true]
      constructor
      · intro h; rcases h with h1 | h2
        · obtain ⟨a, ha⟩ := ih₁.mp h1; exact ⟨a, Or.inl ha⟩
        · obtain ⟨a, ha⟩ := ih₂.mp h2; exact ⟨a, Or.inr ha⟩
      · rintro ⟨a, ha | ha⟩
        · exact Or.inl (ih₁.mpr ⟨a, ha⟩)
        · exact Or.inr (ih₂.mpr ⟨a, ha⟩)
  | _, _, .inferRule r _ P Q R T ψ χ => by
      have ih₁ := hasCut_iff_exists_hasCutOn ψ
      have ih₂ := hasCut_iff_exists_hasCutOn χ
      simp only [hasCut, hasCutOn, Bool.or_eq_true]
      constructor
      · intro h; rcases h with (hc | h1) | h2
        · obtain ⟨a, ha⟩ := (DTRuleKind.isCut_iff_exists_isCutOn r P Q R T).mp hc
          exact ⟨a, Or.inl (Or.inl ha)⟩
        · obtain ⟨a, ha⟩ := ih₁.mp h1; exact ⟨a, Or.inl (Or.inr ha)⟩
        · obtain ⟨a, ha⟩ := ih₂.mp h2; exact ⟨a, Or.inr ha⟩
      · rintro ⟨a, (ha | ha) | ha⟩
        · exact Or.inl (Or.inl ((DTRuleKind.isCut_iff_exists_isCutOn r P Q R T).mpr ⟨a, ha⟩))
        · exact Or.inl (Or.inr (ih₁.mpr ⟨a, ha⟩))
        · exact Or.inr (ih₂.mpr ⟨a, ha⟩)
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      have ih₁ := hasCut_iff_exists_hasCutOn ψ
      have ih₂ := hasCut_iff_exists_hasCutOn χ
      simp only [hasCut, hasCutOn, Bool.or_eq_true]
      constructor
      · intro h; rcases h with h1 | h2
        · obtain ⟨a, ha⟩ := ih₁.mp h1; exact ⟨a, Or.inl ha⟩
        · obtain ⟨a, ha⟩ := ih₂.mp h2; exact ⟨a, Or.inr ha⟩
      · rintro ⟨a, ha | ha⟩
        · exact Or.inl (ih₁.mpr ⟨a, ha⟩)
        · exact Or.inr (ih₂.mpr ⟨a, ha⟩)

/-- `hasCutOn a d = true` implies `hasAtomDeriv a d = true`. -/
theorem hasAtomDeriv_of_hasCutOn (a : Nat) :
    {A B : DTForm} → (d : DTDeriv S A B) → d.hasCutOn a = true → d.hasAtomDeriv a = true
  | _, _, .form _ => by simp [hasCutOn]
  | _, _, .inferEq ψ _ χ => by
      simp only [hasCutOn, hasAtomDeriv, Bool.or_eq_true]
      exact fun h => h.elim (fun h1 => Or.inl (hasAtomDeriv_of_hasCutOn a ψ h1))
        (fun h2 => Or.inr (hasAtomDeriv_of_hasCutOn a χ h2))
  | _, _, .inferRule r _ P Q R T ψ χ => by
      simp only [hasCutOn, hasAtomDeriv, Bool.or_eq_true]
      intro h; rcases h with (h0 | h1) | h2
      · cases r with
        | up α β =>
            cases α <;> cases β <;> simp [DTRuleKind.isCutOn] at h0
            simp [rHasAtom, h0.1]
        | down β α => simp [DTRuleKind.isCutOn] at h0
      · exact Or.inl (Or.inr (hasAtomDeriv_of_hasCutOn a ψ h1))
      · exact Or.inr (hasAtomDeriv_of_hasCutOn a χ h2)
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ => by
      simp only [hasCutOn, hasAtomDeriv, Bool.or_eq_true]
      intro h; rcases h with h1 | h2
      · exact Or.inl (hasAtomDeriv_of_hasCutOn a ψ h1)
      · exact Or.inr (hasAtomDeriv_of_hasCutOn a χ h2)
  | _, _, .hcompAtom _ ψ χ => by
      simp only [hasCutOn, hasAtomDeriv, Bool.or_eq_true]
      intro h; rcases h with h1 | h2
      · exact Or.inl (Or.inr (hasAtomDeriv_of_hasCutOn a ψ h1))
      · exact Or.inr (hasAtomDeriv_of_hasCutOn a χ h2)

/-- `a ∈ d.atomsDeriv ↔ d.hasAtomDeriv a = true`. -/
theorem mem_atomsDeriv_iff (a : Nat) :
    {A B : DTForm} → (d : DTDeriv S A B) → (a ∈ d.atomsDeriv ↔ d.hasAtomDeriv a = true)
  | _, _, .form A => DTForm.mem_atoms_iff a A
  | _, _, .inferEq ψ _ χ => by
      simp only [atomsDeriv, hasAtomDeriv, mem_dedupNat, List.mem_append, Bool.or_eq_true,
        mem_atomsDeriv_iff a ψ, mem_atomsDeriv_iff a χ]
  | _, _, .inferRule r _ P Q R T ψ χ => by
      simp only [atomsDeriv, hasAtomDeriv, mem_dedupNat, List.mem_append, Bool.or_eq_true,
        DTForm.mem_atoms_iff, mem_rAtoms_iff a r, mem_atomsDeriv_iff a ψ, mem_atomsDeriv_iff a χ]
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ => by
      simp only [atomsDeriv, hasAtomDeriv, mem_dedupNat, List.mem_append, Bool.or_eq_true,
        mem_atomsDeriv_iff a ψ, mem_atomsDeriv_iff a χ]
  | _, _, .hcompAtom b ψ χ => by
      simp only [atomsDeriv, hasAtomDeriv, mem_dedupNat, List.mem_cons, List.mem_append,
        Bool.or_eq_true, beq_iff_eq, mem_atomsDeriv_iff a ψ, mem_atomsDeriv_iff a χ]
      constructor
      · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr h
      · rintro ((rfl | h) | h); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)

/-- `atomsDeriv` has no duplicates. -/
theorem nodup_atomsDeriv : {A B : DTForm} → (d : DTDeriv S A B) → d.atomsDeriv.Nodup
  | _, _, .form A => DTForm.nodup_atoms A
  | _, _, .inferEq _ _ _ | _, _, .inferRule _ _ _ _ _ _ _ _
  | _, _, .hcompOr _ _ | _, _, .hcompAnd _ _ | _, _, .hcompAtom _ _ _ =>
      nodup_dedupNat _

/-- Single equality derivation step `A ⊢ B`. -/
abbrev eqStep {A B : DTForm} (h : DTEq A B) : DTDeriv S A B :=
  .inferEq (.form A) h (.form B)

/-- Single subatomic inference rule derivation step. -/
abbrev ruleStep (r : DTRuleKind) (hr : S r = true) (A B C D : DTForm) :
    DTDeriv S (r.prem A B C D) (r.concl A B C D) :=
  .inferRule r hr A B C D (.form _) (.form _)

/-- Lift a derivation along fragment inclusion `∀ r, S₁ r = true → S₂ r = true`. -/
def liftFrag {S₁ S₂ : DTRuleKind → Bool} (hlift : ∀ r, S₁ r = true → S₂ r = true) :
    {A B : DTForm} → DTDeriv S₁ A B → DTDeriv S₂ A B
  | _, _, .form A => .form A
  | _, _, .inferEq ψ heq χ => .inferEq (ψ.liftFrag hlift) heq (χ.liftFrag hlift)
  | _, _, .inferRule r hr P Q R T ψ χ =>
      .inferRule r (hlift r hr) P Q R T (ψ.liftFrag hlift) (χ.liftFrag hlift)
  | _, _, .hcompOr ψ χ => .hcompOr (ψ.liftFrag hlift) (χ.liftFrag hlift)
  | _, _, .hcompAnd ψ χ => .hcompAnd (ψ.liftFrag hlift) (χ.liftFrag hlift)
  | _, _, .hcompAtom a ψ χ => .hcompAtom a (ψ.liftFrag hlift) (χ.liftFrag hlift)

/-- `liftFrag` preserves `width`. -/
@[simp] theorem width_liftFrag {S₁ S₂ : DTRuleKind → Bool} (h : ∀ r, S₁ r = true → S₂ r = true)
    {A B : DTForm} (d : DTDeriv S₁ A B) : (d.liftFrag h).width = d.width := by
  induction d <;> simp only [liftFrag, width, *]

/-- `liftFrag` preserves `height`. -/
@[simp] theorem height_liftFrag {S₁ S₂ : DTRuleKind → Bool} (h : ∀ r, S₁ r = true → S₂ r = true)
    {A B : DTForm} (d : DTDeriv S₁ A B) : (d.liftFrag h).height = d.height := by
  induction d <;> simp only [liftFrag, height, *]

/-- `liftFrag` preserves `size`. -/
@[simp] theorem size_liftFrag {S₁ S₂ : DTRuleKind → Bool} (h : ∀ r, S₁ r = true → S₂ r = true)
    {A B : DTForm} (d : DTDeriv S₁ A B) : (d.liftFrag h).size = d.size := by
  induction d <;> simp only [liftFrag, size, *]

/-- `liftFrag` preserves `hasCut`. -/
@[simp] theorem hasCut_liftFrag {S₁ S₂ : DTRuleKind → Bool} (h : ∀ r, S₁ r = true → S₂ r = true)
    {A B : DTForm} (d : DTDeriv S₁ A B) : (d.liftFrag h).hasCut = d.hasCut := by
  induction d <;> simp only [liftFrag, hasCut, *]

/-- `liftFrag` preserves `hasId`. -/
@[simp] theorem hasId_liftFrag {S₁ S₂ : DTRuleKind → Bool} (h : ∀ r, S₁ r = true → S₂ r = true)
    {A B : DTForm} (d : DTDeriv S₁ A B) : (d.liftFrag h).hasId = d.hasId := by
  induction d <;> simp only [liftFrag, hasId, *]

/-- **Proposition 3.8 (Semantic Soundness of `DTsa`):** every open-deduction derivation `A ⊢ B`
validates `A.eval X = true → B.eval X = true`. -/
theorem sound {A B : DTForm} (d : DTDeriv S A B) : A.Implies B := by
  intro X
  induction d with
  | form _ => exact id
  | inferEq ψ heq χ ih₁ ih₂ =>
      intro hA
      apply ih₂
      rw [← heq.eval_eq X]
      exact ih₁ hA
  | inferRule r _ P Q R T ψ χ ih₁ ih₂ =>
      intro hA
      exact ih₂ (r.eval_sound P Q R T X (ih₁ hA))
  | hcompOr ψ χ ih₁ ih₂ =>
      simp only [DTForm.eval, Bool.or_eq_true]
      exact fun h => h.elim (fun h1 => Or.inl (ih₁ h1)) (fun h2 => Or.inr (ih₂ h2))
  | hcompAnd ψ χ ih₁ ih₂ =>
      simp only [DTForm.eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨ih₁ h1, ih₂ h2⟩
  | hcompAtom a ψ χ ih₁ ih₂ =>
      dsimp only [DTForm.eval]
      cases X a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ih₁
      · exact ih₂

/-- **Remark 3.9 (Exact Derivation Dualization):** any derivation `A ⊢ B` dualizes to `B̄ ⊢ Ā`
provided `S` is dual-closed, preserving width, height, and size identically and exchanging cuts
with identities. -/
def dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → DTDeriv S A B → DTDeriv S B.dual A.dual
  | _, _, .form A => .form A.dual
  | _, _, .inferEq ψ heq χ => .inferEq (χ.dual hS) (.symm heq.dual_compat) (ψ.dual hS)
  | _, _, .inferRule r hr P Q R T ψ χ =>
      .inferRule r.dual (hS r hr) P.dual R.dual Q.dual T.dual
        (castDeriv rfl (DTRuleKind.dual_concl r P Q R T) (χ.dual hS))
        (castDeriv (DTRuleKind.dual_prem r P Q R T) rfl (ψ.dual hS))
  | _, _, .hcompOr ψ χ => .hcompAnd (ψ.dual hS) (χ.dual hS)
  | _, _, .hcompAnd ψ χ => .hcompOr (ψ.dual hS) (χ.dual hS)
  | _, _, .hcompAtom a ψ χ => .hcompAtom a (ψ.dual hS) (χ.dual hS)

/-- `castDeriv` preserves `width`. -/
@[simp] theorem width_castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).width = d.width := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `height`. -/
@[simp] theorem height_castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).height = d.height := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `size`. -/
@[simp] theorem size_castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).size = d.size := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `hasCut`. -/
@[simp] theorem hasCut_castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).hasCut = d.hasCut := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `hasId`. -/
@[simp] theorem hasId_castDeriv {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).hasId = d.hasId := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `hasCutOn`. -/
@[simp] theorem hasCutOn_castDeriv (a : Nat) {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).hasCutOn a = d.hasCutOn a := by
  cases h₁; cases h₂; rfl

/-- `castDeriv` preserves `hasIdOn`. -/
@[simp] theorem hasIdOn_castDeriv (a : Nat) {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (castDeriv h₁ h₂ d).hasIdOn a = d.hasIdOn a := by
  cases h₁; cases h₂; rfl

private theorem width_cast {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (h₁ ▸ h₂ ▸ d).width = d.width := by
  cases h₁; cases h₂; rfl

private theorem height_cast {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (h₁ ▸ h₂ ▸ d).height = d.height := by
  cases h₁; cases h₂; rfl

private theorem size_cast {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (h₁ ▸ h₂ ▸ d).size = d.size := by
  cases h₁; cases h₂; rfl

private theorem hasCut_cast {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (h₁ ▸ h₂ ▸ d).hasCut = d.hasCut := by
  cases h₁; cases h₂; rfl

private theorem hasId_cast {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂)
    (d : DTDeriv S A₁ B₁) : (h₁ ▸ h₂ ▸ d).hasId = d.hasId := by
  cases h₁; cases h₂; rfl

/-- `dual` preserves `width` identically. -/
@[simp] theorem width_dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.dual hS).width = d.width
  | _, _, .form _ => DTForm.dual_unitSize _
  | _, _, .inferEq ψ _ χ => by
      simp only [dual, width, width_dual hS ψ, width_dual hS χ, Nat.max_comm]
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => by
      simp only [dual, width, width_castDeriv, width_dual hS χ, width_dual hS ψ, Nat.max_comm]
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      simp only [dual, width, width_dual hS ψ, width_dual hS χ]

/-- `dual` preserves `height` identically. -/
@[simp] theorem height_dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.dual hS).height = d.height
  | _, _, .form _ => rfl
  | _, _, .inferEq ψ _ χ => by
      simp only [dual, height, height_dual hS ψ, height_dual hS χ]; omega
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => by
      simp only [dual, height, height_castDeriv, height_dual hS χ, height_dual hS ψ]; omega
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      simp only [dual, height, height_dual hS ψ, height_dual hS χ]

/-- `dual` preserves `size` identically. -/
@[simp] theorem size_dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.dual hS).size = d.size
  | _, _, .form _ => DTForm.dual_unitSize _
  | _, _, .inferEq ψ _ χ => by
      simp only [dual, size, size_dual hS ψ, size_dual hS χ, Nat.add_comm]
  | _, _, .inferRule _ _ _ _ _ _ ψ χ => by
      simp only [dual, size, size_castDeriv, size_dual hS χ, size_dual hS ψ, Nat.add_comm]
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      simp only [dual, size, size_dual hS ψ, size_dual hS χ]

/-- `dual` exchanges `hasCut` and `hasId`: `(d.dual).hasCut = d.hasId`. -/
@[simp] theorem hasCut_dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.dual hS).hasCut = d.hasId
  | _, _, .form _ => rfl
  | _, _, .inferEq ψ _ χ => by
      simp only [dual, hasCut, hasId, hasCut_dual hS ψ, hasCut_dual hS χ, Bool.or_comm]
  | _, _, .inferRule r _ P Q R T ψ χ => by
      simp only [dual, hasCut, hasId, hasCut_castDeriv, hasCut_dual hS χ, hasCut_dual hS ψ,
        DTRuleKind.isCut_dual_swap]
      cases DTRuleKind.isId r P Q R T <;> cases ψ.hasId <;> cases χ.hasId <;> rfl
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      simp only [dual, hasCut, hasId, hasCut_dual hS ψ, hasCut_dual hS χ]

/-- `dual` exchanges `hasId` and `hasCut`: `(d.dual).hasId = d.hasCut`. -/
@[simp] theorem hasId_dual (hS : ∀ r, S r = true → S r.dual = true) :
    {A B : DTForm} → (d : DTDeriv S A B) → (d.dual hS).hasId = d.hasCut
  | _, _, .form _ => rfl
  | _, _, .inferEq ψ _ χ => by
      simp only [dual, hasCut, hasId, hasId_dual hS ψ, hasId_dual hS χ, Bool.or_comm]
  | _, _, .inferRule r _ P Q R T ψ χ => by
      simp only [dual, hasCut, hasId, hasId_castDeriv, hasId_dual hS χ, hasId_dual hS ψ,
        DTRuleKind.isId_dual_swap]
      cases DTRuleKind.isCut r P Q R T <;> cases ψ.hasCut <;> cases χ.hasCut <;> rfl
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      simp only [dual, hasCut, hasId, hasId_dual hS ψ, hasId_dual hS χ]

/-- **Definition 3.10 (Synchronal Composition `syncComp`):** vertically composes two derivations
`ψ : A ⊢ B` and `χ : B ⊢ C` by pushing composition synchronously into parallel subderivations. -/
def syncComp : {A B C : DTForm} → DTDeriv S A B → DTDeriv S B C → DTDeriv S A C
  | _, _, _, .form _, χ => χ
  | _, _, _, .inferEq ψ₁ heq ψ₂, χ => .inferEq ψ₁ heq (syncComp ψ₂ χ)
  | _, _, _, .inferRule r hr P Q R T ψ₁ ψ₂, χ => .inferRule r hr P Q R T ψ₁ (syncComp ψ₂ χ)
  | _, _, _, .hcompOr ψ₁ ψ₂, .form _ => .hcompOr ψ₁ ψ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .form _ => .hcompAnd ψ₁ ψ₂
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .form _ => .hcompAtom a ψ₁ ψ₂
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ heq χ₂ =>
      .inferEq (syncComp (.hcompOr ψ₁ ψ₂) χ₁) heq χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ heq χ₂ =>
      .inferEq (syncComp (.hcompAnd ψ₁ ψ₂) χ₁) heq χ₂
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ heq χ₂ =>
      .inferEq (syncComp (.hcompAtom a ψ₁ ψ₂) χ₁) heq χ₂
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule r hr P Q R T χ₁ χ₂ =>
      .inferRule r hr P Q R T (syncComp (.hcompOr ψ₁ ψ₂) χ₁) χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule r hr P Q R T χ₁ χ₂ =>
      .inferRule r hr P Q R T (syncComp (.hcompAnd ψ₁ ψ₂) χ₁) χ₂
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule r hr P Q R T χ₁ χ₂ =>
      .inferRule r hr P Q R T (syncComp (.hcompAtom a ψ₁ ψ₂) χ₁) χ₂
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂ => .hcompOr (syncComp ψ₁ χ₁) (syncComp ψ₂ χ₂)
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂ => .hcompAnd (syncComp ψ₁ χ₁) (syncComp ψ₂ χ₂)
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .hcompAtom .(a) χ₁ χ₂ =>
      .hcompAtom a (syncComp ψ₁ χ₁) (syncComp ψ₂ χ₂)
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

-- Infix notation for synchronal composition `ψ.syncComp χ` (local inside `DTDeriv`, exported below).
local infixl:65 " ≫ᵥ " => DTDeriv.syncComp

/-- `syncComp` width bound: `w (ψ ≫ᵥ χ) ≤ w(ψ) + w(χ)`. -/
theorem width_syncComp : {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (syncComp ψ χ).width ≤ ψ.width + χ.width
  | _, _, _, .form _, χ => by simp [syncComp]
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      have ih := width_syncComp ψ₂ χ; simp only [syncComp, width]; omega
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      have ih := width_syncComp ψ₂ χ; simp only [syncComp, width]; omega
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => by simp [syncComp]
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := width_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := width_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := width_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := width_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := width_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := width_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, width] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂
  | _, _, _, .hcompAtom _ ψ₁ ψ₂, .hcompAtom _ χ₁ χ₂ => by
      have ih₁ := width_syncComp ψ₁ χ₁
      have ih₂ := width_syncComp ψ₂ χ₂
      simp only [syncComp, width] at ih₁ ih₂ ⊢; omega
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

/-- Purely sequential vertical composition `ψ` then `χ` via `.inferEq ψ (.refl M) χ`, preserving
exact `max` width (`w = max ψ.width χ.width`) and additive height (`h = ψ.height + χ.height + 1`). -/
abbrev vcomp {A M B : DTForm} (ψ : DTDeriv S A M) (χ : DTDeriv S M B) : DTDeriv S A B :=
  .inferEq ψ (.refl M) χ

/-- `vcomp` exact `width`: `max ψ.width χ.width`. -/
@[simp] theorem width_vcomp {A M B : DTForm} (ψ : DTDeriv S A M) (χ : DTDeriv S M B) :
    (vcomp ψ χ).width = max ψ.width χ.width := rfl

/-- `vcomp` exact `height`: `ψ.height + χ.height + 1`. -/
@[simp] theorem height_vcomp {A M B : DTForm} (ψ : DTDeriv S A M) (χ : DTDeriv S M B) :
    (vcomp ψ χ).height = ψ.height + χ.height + 1 := rfl

/-- `vcomp` introduces zero cuts. -/
@[simp] theorem hasCut_vcomp {A M B : DTForm} (ψ : DTDeriv S A M) (χ : DTDeriv S M B) :
    (vcomp ψ χ).hasCut = (ψ.hasCut || χ.hasCut) := rfl

/-- `vcomp` introduces zero identities. -/
@[simp] theorem hasId_vcomp {A M B : DTForm} (ψ : DTDeriv S A M) (χ : DTDeriv S M B) :
    (vcomp ψ χ).hasId = (ψ.hasId || χ.hasId) := rfl

/-- `syncComp` height bound: `h (ψ ≫ᵥ χ) ≤ h(ψ) + h(χ)`. -/
theorem height_syncComp : {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (syncComp ψ χ).height ≤ ψ.height + χ.height
  | _, _, _, .form _, χ => by simp [syncComp, height]
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      have ih := height_syncComp ψ₂ χ; simp only [syncComp, height]; omega
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      have ih := height_syncComp ψ₂ χ; simp only [syncComp, height]; omega
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => by simp [syncComp]
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := height_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := height_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := height_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := height_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := height_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := height_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, height] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂
  | _, _, _, .hcompAtom _ ψ₁ ψ₂, .hcompAtom _ χ₁ χ₂ => by
      have ih₁ := height_syncComp ψ₁ χ₁
      have ih₂ := height_syncComp ψ₂ χ₂
      simp only [syncComp, height] at ih₁ ih₂ ⊢; omega
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

/-- `syncComp` size bound: `size (ψ ≫ᵥ χ) ≤ size(ψ) + size(χ)`. -/
theorem size_syncComp : {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (syncComp ψ χ).size ≤ ψ.size + χ.size
  | _, _, _, .form _, χ => by simp [syncComp, Nat.le_add_left]
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      have ih := size_syncComp ψ₂ χ; simp only [syncComp, size]; omega
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      have ih := size_syncComp ψ₂ χ; simp only [syncComp, size]; omega
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => by simp [syncComp]
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := size_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := size_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      have ih := size_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := size_syncComp (.hcompOr ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := size_syncComp (.hcompAnd ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      have ih := size_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁; simp only [syncComp, size] at ih ⊢; omega
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂
  | _, _, _, .hcompAtom _ ψ₁ ψ₂, .hcompAtom _ χ₁ χ₂ => by
      have ih₁ := size_syncComp ψ₁ χ₁
      have ih₂ := size_syncComp ψ₂ χ₂
      simp only [syncComp, size] at ih₁ ih₂ ⊢; omega
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

/-- `syncComp` introduces zero cuts (`hasCut (ψ ≫ᵥ χ) = hasCut ψ || hasCut χ`). -/
theorem hasCut_syncComp : {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (syncComp ψ χ).hasCut = (ψ.hasCut || χ.hasCut)
  | _, _, _, .form _, χ => by simp [syncComp, hasCut]
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      have ih := hasCut_syncComp ψ₂ χ; simp only [syncComp, hasCut, ih, Bool.or_assoc]
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      have ih := hasCut_syncComp ψ₂ χ; simp only [syncComp, hasCut, ih, Bool.or_assoc]
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => by simp [syncComp, hasCut]
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasCut_syncComp (.hcompOr ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases ψ₁.hasCut <;> cases ψ₂.hasCut <;> cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasCut_syncComp (.hcompAnd ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases ψ₁.hasCut <;> cases ψ₂.hasCut <;> cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasCut_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases ψ₁.hasCut <;> cases ψ₂.hasCut <;> cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasCut_syncComp (.hcompOr ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases DTRuleKind.isCut r P Q R T <;> cases ψ₁.hasCut <;> cases ψ₂.hasCut <;>
        cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasCut_syncComp (.hcompAnd ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases DTRuleKind.isCut r P Q R T <;> cases ψ₁.hasCut <;> cases ψ₂.hasCut <;>
        cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasCut_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁
      simp only [syncComp, hasCut] at ih ⊢; rw [ih]
      cases DTRuleKind.isCut r P Q R T <;> cases ψ₁.hasCut <;> cases ψ₂.hasCut <;>
        cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂
  | _, _, _, .hcompAtom _ ψ₁ ψ₂, .hcompAtom _ χ₁ χ₂ => by
      have ih₁ := hasCut_syncComp ψ₁ χ₁
      have ih₂ := hasCut_syncComp ψ₂ χ₂
      simp only [syncComp, hasCut, ih₁, ih₂]
      cases ψ₁.hasCut <;> cases ψ₂.hasCut <;> cases χ₁.hasCut <;> cases χ₂.hasCut <;> rfl
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

/-- `syncComp` introduces zero identities (`hasId (ψ ≫ᵥ χ) = hasId ψ || hasId χ`). -/
theorem hasId_syncComp : {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (syncComp ψ χ).hasId = (ψ.hasId || χ.hasId)
  | _, _, _, .form _, χ => by simp [syncComp, hasId]
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      have ih := hasId_syncComp ψ₂ χ; simp only [syncComp, hasId, ih, Bool.or_assoc]
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      have ih := hasId_syncComp ψ₂ χ; simp only [syncComp, hasId, ih, Bool.or_assoc]
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => by simp [syncComp, hasId]
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasId_syncComp (.hcompOr ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases ψ₁.hasId <;> cases ψ₂.hasId <;> cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasId_syncComp (.hcompAnd ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases ψ₁.hasId <;> cases ψ₂.hasId <;> cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferEq χ₁ _ χ₂ => by
      have ih := hasId_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases ψ₁.hasId <;> cases ψ₂.hasId <;> cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasId_syncComp (.hcompOr ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases DTRuleKind.isId r P Q R T <;> cases ψ₁.hasId <;> cases ψ₂.hasId <;>
        cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasId_syncComp (.hcompAnd ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases DTRuleKind.isId r P Q R T <;> cases ψ₁.hasId <;> cases ψ₂.hasId <;>
        cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompAtom a ψ₁ ψ₂, .inferRule r _ P Q R T χ₁ χ₂ => by
      have ih := hasId_syncComp (.hcompAtom a ψ₁ ψ₂) χ₁
      simp only [syncComp, hasId] at ih ⊢; rw [ih]
      cases DTRuleKind.isId r P Q R T <;> cases ψ₁.hasId <;> cases ψ₂.hasId <;>
        cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂
  | _, _, _, .hcompAtom _ ψ₁ ψ₂, .hcompAtom _ χ₁ χ₂ => by
      have ih₁ := hasId_syncComp ψ₁ χ₁
      have ih₂ := hasId_syncComp ψ₂ χ₂
      simp only [syncComp, hasId, ih₁, ih₂]
      cases ψ₁.hasId <;> cases ψ₂.hasId <;> cases χ₁.hasId <;> cases χ₂.hasId <;> rfl
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [nodeCount]
  all_goals omega

/-- Lift a derivation into an arbitrary deep context `K : DTCtx`. -/
def inCtx (K : DTCtx) {A B : DTForm} (d : DTDeriv S A B) :
    DTDeriv S (K.fill A) (K.fill B) :=
  match K with
  | .hole => d
  | .orL K R => .hcompOr (inCtx K d) (.form R)
  | .orR L K => .hcompOr (.form L) (inCtx K d)
  | .andL K R => .hcompAnd (inCtx K d) (.form R)
  | .andR L K => .hcompAnd (.form L) (inCtx K d)
  | .atomL a K R => .hcompAtom a (inCtx K d) (.form R)
  | .atomR a L K => .hcompAtom a (.form L) (inCtx K d)

/-- `inCtx` adds exactly `K.unitSize` to `width`. -/
@[simp] theorem width_inCtx (K : DTCtx) {A B : DTForm} (d : DTDeriv S A B) :
    (inCtx K d).width = K.unitSize + d.width := by
  induction K with
  | hole => simp [inCtx, DTCtx.unitSize]
  | orL _ _ ih | andL _ _ ih | atomL _ _ _ ih => simp [inCtx, width, DTCtx.unitSize, ih]; omega
  | orR _ _ ih | andR _ _ ih | atomR _ _ _ ih => simp [inCtx, width, DTCtx.unitSize, ih]; omega

/-- `inCtx` preserves `height` identically. -/
@[simp] theorem height_inCtx (K : DTCtx) {A B : DTForm} (d : DTDeriv S A B) :
    (inCtx K d).height = d.height := by
  induction K <;> simp [inCtx, height, *]

/-- `inCtx` preserves `hasCut`. -/
@[simp] theorem hasCut_inCtx (K : DTCtx) {A B : DTForm} (d : DTDeriv S A B) :
    (inCtx K d).hasCut = d.hasCut := by
  induction K <;> simp [inCtx, hasCut, *]

/-- `inCtx` preserves `hasId`. -/
@[simp] theorem hasId_inCtx (K : DTCtx) {A B : DTForm} (d : DTDeriv S A B) :
    (inCtx K d).hasId = d.hasId := by
  induction K <;> simp [inCtx, hasId, *]

end DTDeriv

-- Infix notation for synchronal composition `ψ.syncComp χ` exported across the `DTsa` suite.
infixl:65 " ≫ᵥ " => DTDeriv.syncComp

/-! ## Section 5: Structural Combinators, Weakening (`Prop 4.1`), & `27/27` `SKS` Compilation (`Prop 3.12`) -/

/-- Fragment `inSKSsa` is closed under De Morgan dualization. -/
theorem inSKSsa_dual (r : DTRuleKind) (h : r.inSKSsa = true) : r.dual.inSKSsa = true := by
  cases r with
  | up α β | down α β =>
      cases α <;> cases β <;> simp [DTRuleKind.inSKSsa, DTRuleKind.dual, DTConn.dual] at h ⊢

/-- Fragment `inDTsa` is closed under De Morgan dualization. -/
theorem inDTsa_dual (r : DTRuleKind) (_ : r.inDTsa = true) : r.dual.inDTsa = true := rfl

/-- Helper: lift any `SKSsa` derivation into any fragment `S` accepting `inSKSsa`. -/
def liftSKSsa {S : DTRuleKind → Bool} (hS : ∀ r, r.inSKSsa = true → S r = true)
    {A B : DTForm} (d : SKSsaDeriv A B) : DTDeriv S A B :=
  d.liftFrag hS

/-- **Proposition 4.1 (Unit Weakening Gadget `0 ⊢ 1`):** cut-free, identity-free height-`1`
derivation `0 ⊢ 1` in `SKSsa`: `0 = (0 ∧ 1) ∨ (1 ∧ 0) → ∧∨ˇ → (0 ∨ 1) ∧ (1 ∨ 0) = 1`. -/
def unitZeroToOne : SKSsaDeriv .zero .one :=
  let h0 : DTEq .zero (.or (.and .zero .one) (.and .one .zero)) :=
    .symm (.trans (.congOr (.andOneR .zero) (.andOneL .zero)) (.orZeroR .zero))
  let h1 : DTEq (.and (.or .zero .one) (.or .one .zero)) .one :=
    .trans (.congAnd (.orZeroL .one) (.orZeroR .one)) (.andOneR .one)
  .inferEq (.eqStep h0) (.refl _)
    (.inferRule (.down .and .or) rfl .zero .one .one .zero (.form _) (.eqStep h1))

/-- `unitZeroToOne` has `height = 3`, `width = 4`, `hasCut = false`, `hasId = false`. -/
theorem unitZeroToOne_props :
    unitZeroToOne.hasCut = false ∧ unitZeroToOne.hasId = false ∧ unitZeroToOne.width = 4 := by
  decide

/-- Compact height-`1` version of `0 ⊢ 1` (using `inferEq` + `inferRule` directly). -/
def unitZeroToOneCompact : SKSsaDeriv .zero .one :=
  let h0 : DTEq .zero (.or (.and .zero .one) (.and .one .zero)) :=
    .symm (.trans (.congOr (.andOneR .zero) (.andOneL .zero)) (.orZeroR .zero))
  let h1 : DTEq (.and (.or .zero .one) (.or .one .zero)) .one :=
    .trans (.congAnd (.orZeroL .one) (.orZeroR .one)) (.andOneR .one)
  .inferEq (.form .zero) h0
    (.inferRule (.down .and .or) rfl .zero .one .one .zero (.form _)
      (.inferEq (.form _) h1 (.form .one)))

/-- Skeleton replacing every `1` leaf by `0` while keeping all internal connectives (Prop 4.1). -/
def zeroSkeleton : DTForm → DTForm
  | .zero | .one => .zero
  | .or A B => .or (zeroSkeleton A) (zeroSkeleton B)
  | .and A B => .and (zeroSkeleton A) (zeroSkeleton B)
  | .atom a A B => .atom a (zeroSkeleton A) (zeroSkeleton B)

/-- Every formula `A` equals `0` on its `zeroSkeleton A` tree (`0 = zeroSkeleton A`). -/
theorem dteq_zero_zeroSkeleton : ∀ A : DTForm, DTEq .zero (zeroSkeleton A)
  | .zero | .one => .refl .zero
  | .or A B =>
      .trans (.symm (.orZeroR .zero))
        (.congOr (dteq_zero_zeroSkeleton A) (dteq_zero_zeroSkeleton B))
  | .and A B =>
      .trans (.symm .andZero)
        (.congAnd (dteq_zero_zeroSkeleton A) (dteq_zero_zeroSkeleton B))
  | .atom a A B =>
      .trans (.symm (.atomZero a))
        (.congAtom a (dteq_zero_zeroSkeleton A) (dteq_zero_zeroSkeleton B))

/-- Parallel leaf-weakening derivation `zeroSkeleton A ⊢ A` replacing every `0` for `1` leaf
in constant height `≤ 3`. -/
def weakenUnits : (A : DTForm) → SKSsaDeriv (zeroSkeleton A) A
  | .zero => .form .zero
  | .one => unitZeroToOneCompact
  | .or A B => .hcompOr (weakenUnits A) (weakenUnits B)
  | .and A B => .hcompAnd (weakenUnits A) (weakenUnits B)
  | .atom a A B => .hcompAtom a (weakenUnits A) (weakenUnits B)

/-- `weakenUnits A` is cut-free (`hasCut = false`). -/
theorem hasCut_weakenUnits : ∀ A : DTForm, (weakenUnits A).hasCut = false
  | .zero | .one => rfl
  | .or A B | .and A B | .atom _ A B => by
      simp [weakenUnits, DTDeriv.hasCut, hasCut_weakenUnits A, hasCut_weakenUnits B]

/-- `weakenUnits A` is identity-free (`hasId = false`). -/
theorem hasId_weakenUnits : ∀ A : DTForm, (weakenUnits A).hasId = false
  | .zero | .one => rfl
  | .or A B | .and A B | .atom _ A B => by
      simp [weakenUnits, DTDeriv.hasId, hasId_weakenUnits A, hasId_weakenUnits B]

/-- Width bound for `weakenUnits`: `≤ 4 * A.unitSize`. -/
theorem width_weakenUnits : ∀ A : DTForm, (weakenUnits A).width ≤ 4 * A.unitSize
  | .zero => by decide
  | .one => by decide
  | .or A B | .and A B | .atom _ A B => by
      have hA := width_weakenUnits A
      have hB := width_weakenUnits B
      simp only [weakenUnits, DTDeriv.width, DTForm.unitSize]
      omega

/-- Constant height bound for `weakenUnits`: `≤ 3`. -/
theorem height_weakenUnits : ∀ A : DTForm, (weakenUnits A).height ≤ 3
  | .zero => by decide
  | .one => by decide
  | .or A B | .and A B | .atom _ A B => by
      have hA := height_weakenUnits A
      have hB := height_weakenUnits B
      simp only [weakenUnits, DTDeriv.height]
      omega

/-- **Proposition 4.1 (General Weakening `0 ⊢ A`):** replaces each unit `1` in `A` with
`0 ⊢ 1` in parallel (`h ≤ 4`, `w ≤ 4 * A.unitSize`, cut-free, identity-free). -/
def weakenFromZero (A : DTForm) : SKSsaDeriv .zero A :=
  .inferEq (.form .zero) (dteq_zero_zeroSkeleton A) (weakenUnits A)

/-- `weakenFromZero A` is cut-free (`hasCut = false`). -/
theorem hasCut_weakenFromZero (A : DTForm) : (weakenFromZero A).hasCut = false := by
  simp [weakenFromZero, DTDeriv.hasCut, hasCut_weakenUnits A]

/-- `weakenFromZero A` is identity-free (`hasId = false`). -/
theorem hasId_weakenFromZero (A : DTForm) : (weakenFromZero A).hasId = false := by
  simp [weakenFromZero, DTDeriv.hasId, hasId_weakenUnits A]

/-- Width bound for `weakenFromZero`: `≤ 4 * A.unitSize`. -/
theorem width_weakenFromZero (A : DTForm) : (weakenFromZero A).width ≤ 4 * A.unitSize := by
  have hu := width_weakenUnits A
  have hpos := A.unitSize_pos
  simp only [weakenFromZero, DTDeriv.width, DTForm.unitSize]
  omega

/-- Constant height bound for `weakenFromZero`: `≤ 4`. -/
theorem height_weakenFromZero (A : DTForm) : (weakenFromZero A).height ≤ 4 := by
  have hh := height_weakenUnits A
  simp only [weakenFromZero, DTDeriv.height]
  omega

private theorem dual_zero_eq_one : DTForm.zero.dual = .one := rfl

/-- **Proposition 4.1 (General Co-weakening `A ⊢ 1`):** exact dual of `weakenFromZero A.dual`,
cut-free, identity-free, linear width, and constant height. -/
def coweakenToOne (A : DTForm) : SKSsaDeriv A .one :=
  DTDeriv.castDeriv A.dual_dual dual_zero_eq_one ((weakenFromZero A.dual).dual inSKSsa_dual)

/-- `coweakenToOne A` is cut-free (`hasCut = false`). -/
theorem hasCut_coweakenToOne (A : DTForm) : (coweakenToOne A).hasCut = false := by
  rw [coweakenToOne, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_weakenFromZero]

/-- `coweakenToOne A` is identity-free (`hasId = false`). -/
theorem hasId_coweakenToOne (A : DTForm) : (coweakenToOne A).hasId = false := by
  rw [coweakenToOne, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_weakenFromZero]

/-- Width bound for `coweakenToOne`: `≤ 4 * A.unitSize`. -/
theorem width_coweakenToOne (A : DTForm) : (coweakenToOne A).width ≤ 4 * A.unitSize := by
  rw [coweakenToOne, DTDeriv.width_castDeriv, DTDeriv.width_dual]
  simpa [DTForm.dual_unitSize] using width_weakenFromZero A.dual

/-- Constant height bound for `coweakenToOne`: `≤ 4`. -/
theorem height_coweakenToOne (A : DTForm) : (coweakenToOne A).height ≤ 4 := by
  rw [coweakenToOne, DTDeriv.height_castDeriv, DTDeriv.height_dual]
  exact height_weakenFromZero A.dual

/-- **Explicit `O(1)`-step Commutativity of `∨` (`dtOrComm`)** in `SKSsa` (`[BG22-E6]`). -/
def dtOrComm (A B : DTForm) : SKSsaDeriv (.or A B) (.or B A) :=
  .inferRule (.down .or .or) rfl .zero A B .zero
    (.eqStep (.symm (.congOr (.orZeroL A) (.orZeroR B))))
    (.eqStep (.congOr (.orZeroL B) (.orZeroR A)))

/-- **Explicit `O(1)`-step Commutativity of `∧` (`dtAndComm`)** in `SKSsa` (`[BG22-E6]`). -/
def dtAndComm (A B : DTForm) : SKSsaDeriv (.and A B) (.and B A) :=
  .inferRule (.up .and .and) rfl .one A B .one
    (.eqStep (.symm (.congAnd (.andOneL A) (.andOneR B))))
    (.eqStep (.congAnd (.andOneL B) (.andOneR A)))

/-- **Explicit `O(1)`-step Left-to-Right Associativity of `∨` (`dtOrAssocL`)** (`[BG22-E6]`). -/
def dtOrAssocL (A B C : DTForm) : SKSsaDeriv (.or (.or A B) C) (.or A (.or B C)) :=
  .inferRule (.down .or .or) rfl A B .zero C
    (.eqStep (.symm (.congOr (.refl (.or A B)) (.orZeroL C))))
    (.eqStep (.congOr (.orZeroR A) (.refl (.or B C))))

/-- **Explicit `O(1)`-step Right-to-Left Associativity of `∨` (`dtOrAssocR`)** (`[BG22-E6]`). -/
def dtOrAssocR (A B C : DTForm) : SKSsaDeriv (.or A (.or B C)) (.or (.or A B) C) :=
  .inferRule (.down .or .or) rfl A .zero B C
    (.eqStep (.symm (.congOr (.orZeroR A) (.refl (.or B C)))))
    (.eqStep (.congOr (.refl (.or A B)) (.orZeroL C)))

/-- **Explicit `O(1)`-step Left-to-Right Associativity of `∧` (`dtAndAssocL`)** (`[BG22-E6]`). -/
def dtAndAssocL (A B C : DTForm) : SKSsaDeriv (.and (.and A B) C) (.and A (.and B C)) :=
  .inferRule (.up .and .and) rfl A B .one C
    (.eqStep (.symm (.congAnd (.refl (.and A B)) (.andOneL C))))
    (.eqStep (.congAnd (.andOneR A) (.refl (.and B C))))

/-- **Explicit `O(1)`-step Right-to-Left Associativity of `∧` (`dtAndAssocR`)** (`[BG22-E6]`). -/
def dtAndAssocR (A B C : DTForm) : SKSsaDeriv (.and A (.and B C)) (.and (.and A B) C) :=
  .inferRule (.up .and .and) rfl A .one B C
    (.eqStep (.symm (.congAnd (.andOneR A) (.refl (.and B C)))))
    (.eqStep (.congAnd (.refl (.and A B)) (.andOneL C)))

/-- Cut-freeness and identity-freeness of `dtOrComm`/`dtAndComm`/`dtOrAssocL`/`dtOrAssocR`/
`dtAndAssocL`/`dtAndAssocR`. -/
theorem structural_rules_cut_id_free (A B C : DTForm) :
    (dtOrComm A B).hasCut = false ∧ (dtOrComm A B).hasId = false ∧
    (dtAndComm A B).hasCut = false ∧ (dtAndComm A B).hasId = false ∧
    (dtOrAssocL A B C).hasCut = false ∧ (dtOrAssocL A B C).hasId = false ∧
    (dtOrAssocR A B C).hasCut = false ∧ (dtOrAssocR A B C).hasId = false ∧
    (dtAndAssocL A B C).hasCut = false ∧ (dtAndAssocL A B C).hasId = false ∧
    (dtAndAssocR A B C).hasCut = false ∧ (dtAndAssocR A B C).hasId = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dtOrComm, dtAndComm, dtOrAssocL, dtOrAssocR, dtAndAssocL, dtAndAssocR,
      DTDeriv.hasCut, DTDeriv.hasId, DTRuleKind.isCut, DTRuleKind.isId]

/-- Compile a single `CoSLocalRule` of `PNP.DeepInference` into `SKSsa` (`27/27` constructors:
`26/27` cut-free, and `aiUp v` produces exactly one atomic cut on `v`). -/
def compileCoSLocalRule : (r : CoSLocalRule) → SKSsaDeriv (ksToDT r.prem) (ksToDT r.concl)
  | .orComm A B => dtOrComm (ksToDT A) (ksToDT B)
  | .andComm A B => dtAndComm (ksToDT A) (ksToDT B)
  | .orAssocL A B C => dtOrAssocL (ksToDT A) (ksToDT B) (ksToDT C)
  | .orAssocR A B C => dtOrAssocR (ksToDT A) (ksToDT B) (ksToDT C)
  | .andAssocL A B C => dtAndAssocL (ksToDT A) (ksToDT B) (ksToDT C)
  | .andAssocR A B C => dtAndAssocR (ksToDT A) (ksToDT B) (ksToDT C)
  | .orUnitIntro A => .eqStep (.symm (.orZeroR (ksToDT A)))
  | .orUnitElim A => .eqStep (.orZeroR (ksToDT A))
  | .andUnitIntro A => .eqStep (.symm (.andOneR (ksToDT A)))
  | .andUnitElim A => .eqStep (.andOneR (ksToDT A))
  | .ttOrIntro => .eqStep (.symm .orOne)
  | .ttOrElim => .eqStep .orOne
  | .ffAndIntro => .eqStep (.symm .andZero)
  | .ffAndElim => .eqStep .andZero
  | .switch A B C =>
      .inferRule (.down .or .and) rfl (ksToDT A) (ksToDT B) (ksToDT C) .zero
        (.eqStep (.symm (.congAnd (.refl _) (.orZeroR (ksToDT C)))))
        (.eqStep (.congOr (.refl _) (.orZeroR (ksToDT B))))
  | .medial A B C D =>
      .ruleStep (.up .or .and) rfl (ksToDT A) (ksToDT B) (ksToDT C) (ksToDT D)
  | .aiDown v =>
      .inferRule (.down .or (.atom v)) rfl .zero .one .one .zero
        (.eqStep (.symm (.trans (.congAtom v (.orZeroL .one) (.orZeroR .one)) (.atomOne v))))
        (.form _)
  | .awDownPos v =>
      .eqStep (.symm (.atomZero v)) ≫ᵥ
        .hcomp (.atom v) (.form .zero) unitZeroToOneCompact
  | .awDownNeg v =>
      .eqStep (.symm (.atomZero v)) ≫ᵥ
        .hcomp (.atom v) unitZeroToOneCompact (.form .zero)
  | .uwDown => unitZeroToOneCompact
  | .acDownPos v =>
      .inferRule (.up .or (.atom v)) rfl .zero .one .zero .one
        (.form _)
        (.eqStep (.congAtom v (.orZeroR .zero) .orOne))
  | .acDownNeg v =>
      .inferRule (.up .or (.atom v)) rfl .one .zero .one .zero
        (.form _)
        (.eqStep (.congAtom v .orOne (.orZeroR .zero)))
  | .acUpPos v =>
      .inferRule (.down .and (.atom v)) rfl .zero .zero .one .one
        (.eqStep (.symm (.congAtom v .andZero (.andOneR .one))))
        (.form _)
  | .acUpNeg v =>
      .inferRule (.down .and (.atom v)) rfl .one .one .zero .zero
        (.eqStep (.symm (.congAtom v (.andOneR .one) .andZero)))
        (.form _)
  | .awUpPos v =>
      .hcomp (.atom v) unitZeroToOneCompact (.form .one) ≫ᵥ
        .eqStep (.atomOne v)
  | .awUpNeg v =>
      .hcomp (.atom v) (.form .one) unitZeroToOneCompact ≫ᵥ
        .eqStep (.atomOne v)
  | .aiUp v =>
      .inferRule (.up .and (.atom v)) rfl .zero .one .one .zero
        (.form _)
        (.eqStep (.trans (.congAtom v (.andOneR .zero) (.andOneL .zero)) (.atomZero v)))

/-- Exact cut-count invariant for `compileCoSLocalRule`: `hasCut = true ↔ r` is `aiUp`. -/
theorem hasCut_compileCoSLocalRule (r : CoSLocalRule) :
    (compileCoSLocalRule r).hasCut = (match r with | .aiUp _ => true | _ => false) := by
  cases r with
  | orComm A B | andComm A B | orAssocL A B C | orAssocR A B C | andAssocL A B C | andAssocR A B C =>
      simp [compileCoSLocalRule, dtOrComm, dtAndComm, dtOrAssocL, dtOrAssocR, dtAndAssocL,
        dtAndAssocR, DTDeriv.hasCut, DTRuleKind.isCut]
  | orUnitIntro _ | orUnitElim _ | andUnitIntro _ | andUnitElim _
  | ttOrIntro | ttOrElim | ffAndIntro | ffAndElim | switch _ _ _ | medial _ _ _ _
  | aiDown _ | awDownPos _ | awDownNeg _ | uwDown
  | acDownPos _ | acDownNeg _ | acUpPos _ | acUpNeg _ | awUpPos _ | awUpNeg _ =>
      simp [compileCoSLocalRule, unitZeroToOneCompact, DTDeriv.hasCut_syncComp, DTDeriv.hasCut,
        DTRuleKind.isCut]
  | aiUp v =>
      simp [compileCoSLocalRule, DTDeriv.hasCut, DTRuleKind.isCut, DTRuleKind.isCutTuple, dtNorm]

/-- Translate a `KSCtx` deep formula context to a `DTCtx`. -/
def ksCtxToDTCtx : KSCtx → DTCtx
  | .hole => .hole
  | .andL C R => .andL (ksCtxToDTCtx C) (ksToDT R)
  | .andR L C => .andR (ksToDT L) (ksCtxToDTCtx C)
  | .orL C R => .orL (ksCtxToDTCtx C) (ksToDT R)
  | .orR L C => .orR (ksToDT L) (ksCtxToDTCtx C)

/-- `ksCtxToDTCtx` commutes with `fill` and `ksToDT`. -/
@[simp] theorem fill_ksCtxToDTCtx (C : KSCtx) (φ : KSForm) :
    (ksCtxToDTCtx C).fill (ksToDT φ) = ksToDT (C.fill φ) := by
  induction C with
  | hole => rfl
  | andL _ _ ih | andR _ _ ih | orL _ _ ih | orR _ _ ih =>
      simp [ksCtxToDTCtx, DTCtx.fill, KSCtx.fill, ksToDT, ih]

/-- Compile any `CoSDeriv frag A B` into an `SKSsaDeriv (ksToDT A) (ksToDT B)` (`0` cuts when
`frag ≤ .ksUp`). -/
def compileCoSDeriv {frag : CoSFrag} : {A B : KSForm} →
    CoSDeriv frag A B → SKSsaDeriv (ksToDT A) (ksToDT B)
  | _, _, .refl A => .form (ksToDT A)
  | _, _, .step ctx r _ hp hm rest =>
      DTDeriv.castDeriv (by rw [hp, fill_ksCtxToDTCtx]) (by rw [hm, fill_ksCtxToDTCtx])
        (DTDeriv.inCtx (ksCtxToDTCtx ctx) (compileCoSLocalRule r)) ≫ᵥ
        compileCoSDeriv rest

/-- Cut-free `CoSDeriv` fragments (`ks`, `ksPlus`, `ksUp`) compile to cut-free `SKSsa` derivations. -/
theorem hasCut_compileCoSDeriv_of_cutFree {frag : CoSFrag} (hcf : CoSFrag.le frag .ksUp) :
    {A B : KSForm} → (d : CoSDeriv frag A B) → (compileCoSDeriv d).hasCut = false
  | _, _, .refl _ => rfl
  | _, _, .step ctx r hfrag hp hm rest => by
      have ih := hasCut_compileCoSDeriv_of_cutFree hcf rest
      simp only [compileCoSDeriv, DTDeriv.hasCut_syncComp, DTDeriv.hasCut_castDeriv,
        DTDeriv.hasCut_inCtx, ih, Bool.or_false]
      rw [hasCut_compileCoSLocalRule]
      cases r <;> try rfl
      cases frag <;> simp_all [CoSLocalRule.inFrag, CoSLocalRule.minFrag, CoSFrag.rank, CoSFrag.le]

/-- General cut in `SKSsa`: `A ∧ Ā ⊢ 0` for every `A ∈ Prop` via `sks_general_cut`. -/
def sksSa_general_cut (φ : KSForm) : SKSsaDeriv (.and (ksToDT φ) (ksToDT φ).dual) .zero :=
  (dual_ksToDT φ) ▸ compileCoSDeriv (sks_general_cut φ)

/-- **Proposition 3.12(b) (Cut-Free Completeness of `SKSsa` for `Prop`):** every tautology in
`Prop` admits an explicit cut-free proof in `SKSsa`. -/
theorem sksSa_cutFree_complete_prop {A : DTForm} (hprop : InProp A) (htaut : A.IsTaut) :
    ∃ d : SKSsaDeriv .one A, d.hasCut = false := by
  obtain ⟨φ, hEq⟩ := inProp_exists_ksForm hprop
  have hφ : ∀ α : Nat → Bool, φ.eval α = true := by
    intro α
    rw [← eval_ksToDT α φ, ← hEq.eval_eq α]
    exact htaut α
  let dKS : KSProof φ := ks_complete φ hφ
  let dSKS : SKSsaDeriv .one (ksToDT φ) := compileCoSDeriv dKS
  have hcf : dSKS.hasCut = false := hasCut_compileCoSDeriv_of_cutFree (by decide) dKS
  refine ⟨dSKS ≫ᵥ .eqStep (.symm hEq), ?_⟩
  simp [DTDeriv.hasCut_syncComp, hcf, DTDeriv.hasCut]

/-- **Proposition 3.12(a) (Implicational Completeness of `SKSsa` for `Prop`):** if `A, B ∈ Prop`
and `A.Implies B`, there exists an `SKSsa` derivation `A ⊢ B`. -/
theorem sksSa_implicational_complete_prop {A B : DTForm}
    (hA : InProp A) (hB : InProp B) (himp : A.Implies B) :
    Nonempty (SKSsaDeriv A B) := by
  obtain ⟨φ, hEqA⟩ := inProp_exists_ksForm hA
  obtain ⟨ψ, hEqB⟩ := inProp_exists_ksForm hB
  have hvalid : ∀ α : Nat → Bool, (KSForm.or φ.dual ψ).eval α = true := by
    intro α
    simp only [KSForm.eval, KSForm.eval_dual, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hφ : φ.eval α = true
    · right
      rw [← eval_ksToDT α ψ, ← hEqB.eval_eq α]
      apply himp
      rw [hEqA.eval_eq α, eval_ksToDT α φ]
      exact hφ
    · left; cases h : φ.eval α <;> simp_all
  let dOr : SKSsaDeriv .one (.or (ksToDT φ).dual (ksToDT ψ)) :=
    (dual_ksToDT φ) ▸ compileCoSDeriv (ks_complete (.or φ.dual ψ) hvalid)
  let dCut : SKSsaDeriv (.and (ksToDT φ) (.or (ksToDT φ).dual (ksToDT ψ))) (ksToDT ψ) :=
    .inferRule (.down .or .and) rfl (ksToDT φ).dual (ksToDT ψ) (ksToDT φ) .zero
      (dtAndComm _ _ ≫ᵥ .eqStep (.congAnd (.refl _) (.symm (.orZeroR _))))
      (.hcomp .or (dtAndComm (ksToDT φ).dual (ksToDT φ) ≫ᵥ sksSa_general_cut φ)
        (.eqStep (.orZeroR (ksToDT ψ))) ≫ᵥ
        .eqStep (.orZeroL (ksToDT ψ)))
  let dMain : SKSsaDeriv (ksToDT φ) (ksToDT ψ) :=
    .eqStep (.symm (.andOneR (ksToDT φ))) ≫ᵥ
      .hcomp .and (.form (ksToDT φ)) dOr ≫ᵥ dCut
  exact ⟨.eqStep hEqA ≫ᵥ dMain ≫ᵥ .eqStep (.symm hEqB)⟩

/-! ## Section 6: Lemma 4.3, Lemma 4.4 (Nest/Un-Nest), Lemma 4.5, & Props 4.6–4.7 -/

/-- Helper lift from `SKSsaDeriv` to `DTsaDeriv`. -/
def sksToDT {A B : DTForm} (d : SKSsaDeriv A B) : DTsaDeriv A B :=
  d.liftFrag (S₂ := DTRuleKind.inDTsa) (fun _ _ => rfl)

/-- `sksToDT` preserves `hasCut`. -/
@[simp] theorem hasCut_sksToDT {A B : DTForm} (d : SKSsaDeriv A B) :
    (sksToDT d).hasCut = d.hasCut :=
  DTDeriv.hasCut_liftFrag _ d

/-- `sksToDT` preserves `hasId`. -/
@[simp] theorem hasId_sksToDT {A B : DTForm} (d : SKSsaDeriv A B) :
    (sksToDT d).hasId = d.hasId :=
  DTDeriv.hasId_liftFrag _ d

/-- `sksToDT` preserves `width`. -/
@[simp] theorem width_sksToDT {A B : DTForm} (d : SKSsaDeriv A B) :
    (sksToDT d).width = d.width :=
  DTDeriv.width_liftFrag _ d

/-- `sksToDT` preserves `height`. -/
@[simp] theorem height_sksToDT {A B : DTForm} (d : SKSsaDeriv A B) :
    (sksToDT d).height = d.height :=
  DTDeriv.height_liftFrag _ d

/-- Single `DTsa` rule step with explicit fragment index. -/
abbrev dtRuleStep (r : DTRuleKind) (A B C D : DTForm) :
    DTsaDeriv (r.prem A B C D) (r.concl A B C D) :=
  DTDeriv.ruleStep (S := DTRuleKind.inDTsa) r (DTRuleKind.inDTsa_eq_true r) A B C D

/-- **Lemma 4.3 (`A ⊢ A a 1`):** cut-free and identity-free derivation of width and height
`O(|A|)`. -/
def atomIntroRight (a : Nat) : (A : DTForm) → DTsaDeriv A (.atom a A .one)
  | .zero => .eqStep (.symm (.atomZero a)) ≫ᵥ .hcomp (.atom a) (.form .zero) (sksToDT unitZeroToOneCompact)
  | .one => .eqStep (.symm (.atomOne a))
  | .or A B =>
      .hcomp .or (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
        dtRuleStep (.up .or (.atom a)) A .one B .one ≫ᵥ
        .eqStep (.congAtom a (.refl _) .orOne)
  | .and A B =>
      .hcomp .and (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
        dtRuleStep (.up .and (.atom a)) A .one B .one ≫ᵥ
        .eqStep (.congAtom a (.refl _) (.andOneR .one))
  | .atom b A B =>
      .hcomp (.atom b) (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
        dtRuleStep (.up (.atom b) (.atom a)) A .one B .one ≫ᵥ
        .eqStep (.congAtom a (.refl _) (.atomOne b))

/-- **Lemma 4.3 (`A ⊢ 1 a A`):** cut-free and identity-free derivation of width and height
`O(|A|)`. -/
def atomIntroLeft (a : Nat) : (A : DTForm) → DTsaDeriv A (.atom a .one A)
  | .zero => .eqStep (.symm (.atomZero a)) ≫ᵥ .hcomp (.atom a) (sksToDT unitZeroToOneCompact) (.form .zero)
  | .one => .eqStep (.symm (.atomOne a))
  | .or A B =>
      .hcomp .or (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
        dtRuleStep (.up .or (.atom a)) .one A .one B ≫ᵥ
        .eqStep (.congAtom a .orOne (.refl _))
  | .and A B =>
      .hcomp .and (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
        dtRuleStep (.up .and (.atom a)) .one A .one B ≫ᵥ
        .eqStep (.congAtom a (.andOneR .one) (.refl _))
  | .atom b A B =>
      .hcomp (.atom b) (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
        dtRuleStep (.up (.atom b) (.atom a)) .one A .one B ≫ᵥ
        .eqStep (.congAtom a (.atomOne b) (.refl _))

/-- `atomIntroRight` is cut-free (`hasCut = false`). -/
theorem hasCut_atomIntroRight (a : Nat) : ∀ A : DTForm, (atomIntroRight a A).hasCut = false
  | .zero => by simp [atomIntroRight, DTDeriv.hasCut_syncComp, DTDeriv.hasCut,
      unitZeroToOneCompact, DTRuleKind.isCut]
  | .one => rfl
  | .or A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroRight a A, hasCut_atomIntroRight a B]
  | .and A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        DTRuleKind.isCutTuple, dtNorm, hasCut_atomIntroRight a A, hasCut_atomIntroRight a B]
  | .atom b A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroRight a A, hasCut_atomIntroRight a B]

/-- `atomIntroRight` is identity-free (`hasId = false`). -/
theorem hasId_atomIntroRight (a : Nat) : ∀ A : DTForm, (atomIntroRight a A).hasId = false
  | .zero => by simp [atomIntroRight, DTDeriv.hasId_syncComp, DTDeriv.hasId,
      unitZeroToOneCompact, DTRuleKind.isId]
  | .one => rfl
  | .or A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        DTRuleKind.isCutTuple, dtNorm, hasId_atomIntroRight a A, hasId_atomIntroRight a B]
  | .and A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_atomIntroRight a A, hasId_atomIntroRight a B]
  | .atom b A B => by
      simp [atomIntroRight, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_atomIntroRight a A, hasId_atomIntroRight a B]

/-- `atomIntroLeft` is cut-free (`hasCut = false`). -/
theorem hasCut_atomIntroLeft (a : Nat) : ∀ A : DTForm, (atomIntroLeft a A).hasCut = false
  | .zero => by simp [atomIntroLeft, DTDeriv.hasCut_syncComp, DTDeriv.hasCut,
      unitZeroToOneCompact, DTRuleKind.isCut]
  | .one => rfl
  | .or A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroLeft a A, hasCut_atomIntroLeft a B]
  | .and A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        DTRuleKind.isCutTuple, dtNorm, hasCut_atomIntroLeft a A, hasCut_atomIntroLeft a B]
  | .atom b A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroLeft a A, hasCut_atomIntroLeft a B]

/-- `atomIntroLeft` is identity-free (`hasId = false`). -/
theorem hasId_atomIntroLeft (a : Nat) : ∀ A : DTForm, (atomIntroLeft a A).hasId = false
  | .zero => by simp [atomIntroLeft, DTDeriv.hasId_syncComp, DTDeriv.hasId,
      unitZeroToOneCompact, DTRuleKind.isId]
  | .one => rfl
  | .or A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        DTRuleKind.isCutTuple, dtNorm, hasId_atomIntroLeft a A, hasId_atomIntroLeft a B]
  | .and A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_atomIntroLeft a A, hasId_atomIntroLeft a B]
  | .atom b A B => by
      simp [atomIntroLeft, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_atomIntroLeft a A, hasId_atomIntroLeft a B]

/-- Height bound for `atomIntroRight`: `≤ 2 * A.astDepth + 4`. -/
theorem height_atomIntroRight (a : Nat) : ∀ A : DTForm, (atomIntroRight a A).height ≤ 2 * A.astDepth + 4
  | .zero => by
      have hh := DTDeriv.height_syncComp
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.symm (.atomZero a)))
        (.hcompAtom a (.form .zero) (sksToDT unitZeroToOneCompact))
      dsimp only [atomIntroRight]
      refine Nat.le_trans hh ?_
      simp [DTDeriv.eqStep, DTDeriv.height, height_sksToDT, unitZeroToOneCompact, DTForm.astDepth]
  | .one => by simp [atomIntroRight, DTDeriv.eqStep, DTDeriv.height]
  | .or A B => by
      have ihA := height_atomIntroRight a A
      have ihB := height_atomIntroRight a B
      have h1 := DTDeriv.height_syncComp
        (.hcompOr (atomIntroRight a A) (atomIntroRight a B))
        (dtRuleStep (.up .or (.atom a)) A .one B .one)
      have h2 := DTDeriv.height_syncComp
        (.hcompOr (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
          dtRuleStep (.up .or (.atom a)) A .one B .one)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a (.refl _) .orOne))
      dsimp only [atomIntroRight]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega
  | .and A B => by
      have ihA := height_atomIntroRight a A
      have ihB := height_atomIntroRight a B
      have h1 := DTDeriv.height_syncComp
        (.hcompAnd (atomIntroRight a A) (atomIntroRight a B))
        (dtRuleStep (.up .and (.atom a)) A .one B .one)
      have h2 := DTDeriv.height_syncComp
        (.hcompAnd (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) A .one B .one)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a (.refl _) (.andOneR .one)))
      dsimp only [atomIntroRight]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega
  | .atom b A B => by
      have ihA := height_atomIntroRight a A
      have ihB := height_atomIntroRight a B
      have h1 := DTDeriv.height_syncComp
        (.hcompAtom b (atomIntroRight a A) (atomIntroRight a B))
        (dtRuleStep (.up (.atom b) (.atom a)) A .one B .one)
      have h2 := DTDeriv.height_syncComp
        (.hcompAtom b (atomIntroRight a A) (atomIntroRight a B) ≫ᵥ
          dtRuleStep (.up (.atom b) (.atom a)) A .one B .one)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a (.refl _) (.atomOne b)))
      dsimp only [atomIntroRight]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega

/-- Height bound for `atomIntroLeft`: `≤ 2 * A.astDepth + 4`. -/
theorem height_atomIntroLeft (a : Nat) : ∀ A : DTForm, (atomIntroLeft a A).height ≤ 2 * A.astDepth + 4
  | .zero => by
      have hh := DTDeriv.height_syncComp
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.symm (.atomZero a)))
        (.hcompAtom a (sksToDT unitZeroToOneCompact) (.form .zero))
      dsimp only [atomIntroLeft]
      refine Nat.le_trans hh ?_
      simp [DTDeriv.eqStep, DTDeriv.height, height_sksToDT, unitZeroToOneCompact, DTForm.astDepth]
  | .one => by simp [atomIntroLeft, DTDeriv.eqStep, DTDeriv.height]
  | .or A B => by
      have ihA := height_atomIntroLeft a A
      have ihB := height_atomIntroLeft a B
      have h1 := DTDeriv.height_syncComp
        (.hcompOr (atomIntroLeft a A) (atomIntroLeft a B))
        (dtRuleStep (.up .or (.atom a)) .one A .one B)
      have h2 := DTDeriv.height_syncComp
        (.hcompOr (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
          dtRuleStep (.up .or (.atom a)) .one A .one B)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a .orOne (.refl _)))
      dsimp only [atomIntroLeft]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega
  | .and A B => by
      have ihA := height_atomIntroLeft a A
      have ihB := height_atomIntroLeft a B
      have h1 := DTDeriv.height_syncComp
        (.hcompAnd (atomIntroLeft a A) (atomIntroLeft a B))
        (dtRuleStep (.up .and (.atom a)) .one A .one B)
      have h2 := DTDeriv.height_syncComp
        (.hcompAnd (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) .one A .one B)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a (.andOneR .one) (.refl _)))
      dsimp only [atomIntroLeft]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega
  | .atom b A B => by
      have ihA := height_atomIntroLeft a A
      have ihB := height_atomIntroLeft a B
      have h1 := DTDeriv.height_syncComp
        (.hcompAtom b (atomIntroLeft a A) (atomIntroLeft a B))
        (dtRuleStep (.up (.atom b) (.atom a)) .one A .one B)
      have h2 := DTDeriv.height_syncComp
        (.hcompAtom b (atomIntroLeft a A) (atomIntroLeft a B) ≫ᵥ
          dtRuleStep (.up (.atom b) (.atom a)) .one A .one B)
        (DTDeriv.eqStep (S := DTRuleKind.inDTsa) (.congAtom a (.atomOne b) (.refl _)))
      dsimp only [atomIntroLeft]
      refine Nat.le_trans h2 ?_
      simp only [dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.height, DTForm.astDepth] at h1 ihA ihB ⊢
      omega

/-- **Lemma 4.3 (`A a 0 ⊢ A`):** dual of `atomIntroRight a A.dual`, cut-free & identity-free. -/
def atomElimRight (a : Nat) (A : DTForm) : DTsaDeriv (.atom a A .zero) A :=
  DTDeriv.castDeriv (A₁ := (DTForm.atom a A.dual .one).dual) (B₁ := A.dual.dual)
    (by simp [DTForm.dual, DTForm.dual_dual]) A.dual_dual
    ((atomIntroRight a A.dual).dual inDTsa_dual)

/-- **Lemma 4.3 (`0 a A ⊢ A`):** dual of `atomIntroLeft a A.dual`, cut-free & identity-free. -/
def atomElimLeft (a : Nat) (A : DTForm) : DTsaDeriv (.atom a .zero A) A :=
  DTDeriv.castDeriv (A₁ := (DTForm.atom a .one A.dual).dual) (B₁ := A.dual.dual)
    (by simp [DTForm.dual, DTForm.dual_dual]) A.dual_dual
    ((atomIntroLeft a A.dual).dual inDTsa_dual)

/-- `atomElimRight` is cut-free (`hasCut = false`). -/
theorem hasCut_atomElimRight (a : Nat) (A : DTForm) : (atomElimRight a A).hasCut = false := by
  rw [atomElimRight, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_atomIntroRight]

/-- `atomElimRight` is identity-free (`hasId = false`). -/
theorem hasId_atomElimRight (a : Nat) (A : DTForm) : (atomElimRight a A).hasId = false := by
  rw [atomElimRight, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_atomIntroRight]

/-- `atomElimLeft` is cut-free (`hasCut = false`). -/
theorem hasCut_atomElimLeft (a : Nat) (A : DTForm) : (atomElimLeft a A).hasCut = false := by
  rw [atomElimLeft, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_atomIntroLeft]

/-- `atomElimLeft` is identity-free (`hasId = false`). -/
theorem hasId_atomElimLeft (a : Nat) (A : DTForm) : (atomElimLeft a A).hasId = false := by
  rw [atomElimLeft, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_atomIntroLeft]

/-- **Lemma 4.4 (Un-nest `B a C ⊢ (B ∧ (1 a 0)) ∨ ((0 a 1) ∧ C)`):** cut-free derivation. -/
def unnestAtom (a : Nat) (B C : DTForm) :
    DTsaDeriv (.atom a B C) (.or (.and B (.atom a .one .zero)) (.and (.atom a .zero .one) C)) :=
  let P1 : DTForm := .or (.and B .one) (.and .zero .zero)
  let P2 : DTForm := .or (.and .zero .zero) (.and .one C)
  let hPrem : DTEq (.atom a B C) (.atom a P1 P2) :=
    .congAtom a
      (.symm (.trans (.congOr (.andOneR B) .andZero) (.orZeroR B)))
      (.symm (.trans (.congOr .andZero (.andOneL C)) (.orZeroL C)))
  let d1 := .eqStep hPrem ≫ᵥ dtRuleStep (.down .or (.atom a)) (.and B .one) (.and .zero .zero)
    (.and .zero .zero) (.and .one C)
  let dLeft : DTsaDeriv (.atom a (.and B .one) (.and .zero .zero)) (.and B (.atom a .one .zero)) :=
    dtRuleStep (.down .and (.atom a)) B .one .zero .zero ≫ᵥ
      .hcomp .and (atomElimRight a B) (.form (.atom a .one .zero))
  let dRight : DTsaDeriv (.atom a (.and .zero .zero) (.and .one C)) (.and (.atom a .zero .one) C) :=
    dtRuleStep (.down .and (.atom a)) .zero .zero .one C ≫ᵥ
      .hcomp .and (.form (.atom a .zero .one)) (atomElimLeft a C)
  d1 ≫ᵥ .hcomp .or dLeft dRight

/-- `unnestAtom` is cut-free (`hasCut = false`). -/
theorem hasCut_unnestAtom (a : Nat) (B C : DTForm) : (unnestAtom a B C).hasCut = false := by
  simp [unnestAtom, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
    hasCut_atomElimRight, hasCut_atomElimLeft]

/-- Helper for Lemma 4.4 (`nestAtom`): cut-free derivation `(B ∧ (1 a 0)) ⊢ (B ∧ 1) a (1 ∧ 0)`
that avoids the zero-branch cut when `dtNorm B = .zero`. -/
def nestAtomLeftBranch (a : Nat) (B : DTForm) :
    DTsaDeriv (.and B (.atom a .one .zero)) (.atom a (.and B .one) (.and .one .zero)) :=
  if h0 : dtNorm B = .zero then
    have hB0 : DTEq B .zero := dtEq_iff_dtNorm_eq.mpr h0
    let hPrem : DTEq (.and B (.atom a .one .zero)) (.and (.atom a .zero .zero) (.atom a .one .zero)) :=
      .congAnd (.trans hB0 (.symm (.atomZero a))) (.refl _)
    let hConcl : DTEq (.atom a (.and .zero .one) (.and .zero .zero)) (.atom a (.and B .one) (.and .one .zero)) :=
      .congAtom a (.congAnd (.symm hB0) (.refl .one)) (.trans .andZero (.symm (.andOneL .zero)))
    .eqStep hPrem ≫ᵥ
      dtRuleStep (.up .and (.atom a)) .zero .zero .one .zero ≫ᵥ
      .eqStep hConcl
  else
    .hcomp .and (atomIntroRight a B) (.form (.atom a .one .zero)) ≫ᵥ
      dtRuleStep (.up .and (.atom a)) B .one .one .zero

/-- Helper for Lemma 4.4 (`nestAtom`): cut-free derivation `((0 a 1) ∧ C) ⊢ (0 ∧ 1) a (1 ∧ C)`
that avoids the zero-branch cut when `dtNorm C = .zero`. -/
def nestAtomRightBranch (a : Nat) (C : DTForm) :
    DTsaDeriv (.and (.atom a .zero .one) C) (.atom a (.and .zero .one) (.and .one C)) :=
  if h0 : dtNorm C = .zero then
    have hC0 : DTEq C .zero := dtEq_iff_dtNorm_eq.mpr h0
    let hPrem : DTEq (.and (.atom a .zero .one) C) (.and (.atom a .zero .one) (.atom a .zero .zero)) :=
      .congAnd (.refl _) (.trans hC0 (.symm (.atomZero a)))
    let hConcl : DTEq (.atom a (.and .zero .zero) (.and .one .zero)) (.atom a (.and .zero .one) (.and .one C)) :=
      .congAtom a (.trans .andZero (.symm (.andOneR .zero))) (.congAnd (.refl .one) (.symm hC0))
    .eqStep hPrem ≫ᵥ
      dtRuleStep (.up .and (.atom a)) .zero .one .zero .zero ≫ᵥ
      .eqStep hConcl
  else
    .hcomp .and (.form (.atom a .zero .one)) (atomIntroLeft a C) ≫ᵥ
      dtRuleStep (.up .and (.atom a)) .zero .one .one C

/-- `nestAtomLeftBranch` is cut-free (`hasCut = false`). -/
theorem hasCut_nestAtomLeftBranch (a : Nat) (B : DTForm) :
    (nestAtomLeftBranch a B).hasCut = false := by
  dsimp only [nestAtomLeftBranch]
  split
  · simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
      DTRuleKind.isCutTuple, dtNorm]
  · rename_i hne
    have hnb : (dtNorm B == DTForm.zero) = false := beq_false_of_ne hne
    simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
      DTRuleKind.isCutTuple, hasCut_atomIntroRight, hnb, dtNorm]

/-- `nestAtomRightBranch` is cut-free (`hasCut = false`). -/
theorem hasCut_nestAtomRightBranch (a : Nat) (C : DTForm) :
    (nestAtomRightBranch a C).hasCut = false := by
  dsimp only [nestAtomRightBranch]
  split
  · simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
      DTRuleKind.isCutTuple, dtNorm]
  · rename_i hne
    have hnb : (dtNorm C == DTForm.zero) = false := beq_false_of_ne hne
    simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
      DTRuleKind.isCutTuple, hasCut_atomIntroLeft, hnb, dtNorm]

/-- **Lemma 4.4 (Nest `(B ∧ (1 a 0)) ∨ ((0 a 1) ∧ C) ⊢ B a C`):** cut-free derivation. -/
def nestAtom (a : Nat) (B C : DTForm) :
    DTsaDeriv (.or (.and B (.atom a .one .zero)) (.and (.atom a .zero .one) C)) (.atom a B C) :=
  let d1 := .hcomp .or (nestAtomLeftBranch a B) (nestAtomRightBranch a C)
  let d2 := dtRuleStep (.up .or (.atom a)) (.and B .one) (.and .one .zero)
    (.and .zero .one) (.and .one C)
  let hEnd : DTEq (.atom a (.or (.and B .one) (.and .zero .one)) (.or (.and .one .zero) (.and .one C)))
      (.atom a B C) :=
    .congAtom a
      (.trans (.congOr (.andOneR B) (.andOneR .zero)) (.orZeroR B))
      (.trans (.congOr (.andOneL .zero) (.andOneL C)) (.orZeroL C))
  d1 ≫ᵥ (d2 ≫ᵥ .eqStep hEnd)

/-- `nestAtom` is cut-free (`hasCut = false`). -/
theorem hasCut_nestAtom (a : Nat) (B C : DTForm) : (nestAtom a B C).hasCut = false := by
  simp [nestAtom, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
    hasCut_nestAtomLeftBranch, hasCut_nestAtomRightBranch]

/-- **Lemma 4.5:** Canonical un-nested `Prop` form obtained by structural recursion on `A`. -/
def toPropForm : DTForm → DTForm
  | .zero => .zero
  | .one => .one
  | .or A B => .or (toPropForm A) (toPropForm B)
  | .and A B => .and (toPropForm A) (toPropForm B)
  | .atom a A B => .or (.and (toPropForm A) (.atom a .one .zero)) (.and (.atom a .zero .one) (toPropForm B))

/-- `toPropForm A` has no nested atoms (`hasNestedAtom = false`), hence `InProp (toPropForm A)`. -/
theorem hasNestedAtom_toPropForm : ∀ A : DTForm, (toPropForm A).hasNestedAtom = false
  | .zero | .one => rfl
  | .or A B | .and A B => by
      simp [toPropForm, DTForm.hasNestedAtom, hasNestedAtom_toPropForm A, hasNestedAtom_toPropForm B]
  | .atom _ A B => by
      simp [toPropForm, DTForm.hasNestedAtom, DTForm.hasAnyAtom, hasNestedAtom_toPropForm A,
        hasNestedAtom_toPropForm B]

/-- Cut-free derivation `A ⊢ toPropForm A` (Lemma 4.5, first direction). -/
def toPropDeriv : (A : DTForm) → DTsaDeriv A (toPropForm A)
  | .zero => .form .zero
  | .one => .form .one
  | .or A B => .hcomp .or (toPropDeriv A) (toPropDeriv B)
  | .and A B => .hcomp .and (toPropDeriv A) (toPropDeriv B)
  | .atom a A B =>
      .hcompAtom a (toPropDeriv A) (toPropDeriv B) ≫ᵥ unnestAtom a (toPropForm A) (toPropForm B)

/-- Cut-free derivation `toPropForm A ⊢ A` (Lemma 4.5, second direction). -/
def fromPropDeriv : (A : DTForm) → DTsaDeriv (toPropForm A) A
  | .zero => .form .zero
  | .one => .form .one
  | .or A B => .hcomp .or (fromPropDeriv A) (fromPropDeriv B)
  | .and A B => .hcomp .and (fromPropDeriv A) (fromPropDeriv B)
  | .atom a A B =>
      nestAtom a (toPropForm A) (toPropForm B) ≫ᵥ .hcompAtom a (fromPropDeriv A) (fromPropDeriv B)

/-- `toPropDeriv` is cut-free (`hasCut = false`). -/
theorem hasCut_toPropDeriv : ∀ A : DTForm, (toPropDeriv A).hasCut = false
  | .zero | .one => rfl
  | .or A B | .and A B => by simp [toPropDeriv, DTDeriv.hasCut, hasCut_toPropDeriv A, hasCut_toPropDeriv B]
  | .atom a A B => by
      simp [toPropDeriv, toPropForm, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, hasCut_unnestAtom,
        hasCut_toPropDeriv A, hasCut_toPropDeriv B]

/-- `fromPropDeriv` is cut-free (`hasCut = false`). -/
theorem hasCut_fromPropDeriv : ∀ A : DTForm, (fromPropDeriv A).hasCut = false
  | .zero | .one => rfl
  | .or A B | .and A B => by
      simp [fromPropDeriv, DTDeriv.hasCut, hasCut_fromPropDeriv A, hasCut_fromPropDeriv B]
  | .atom a A B => by
      simp [fromPropDeriv, toPropForm, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, hasCut_nestAtom,
        hasCut_fromPropDeriv A, hasCut_fromPropDeriv B]

/-- **Lemma 4.5:** Every `A ∈ DT` has a semantically equivalent `B ∈ Prop` with cut-free
derivations `A ⊢ B` and `B ⊢ A`. -/
theorem lemma4_5_dt_prop_equiv (A : DTForm) :
    ∃ B : DTForm, InProp B ∧ A.SemEquiv B ∧
      (∃ d₁ : DTsaDeriv A B, d₁.hasCut = false) ∧
      (∃ d₂ : DTsaDeriv B A, d₂.hasCut = false) := by
  refine ⟨toPropForm A, ⟨toPropForm A, .refl _, hasNestedAtom_toPropForm A⟩, ?_,
    ⟨toPropDeriv A, hasCut_toPropDeriv A⟩, ⟨fromPropDeriv A, hasCut_fromPropDeriv A⟩⟩
  intro X
  have h1 := (toPropDeriv A).sound X
  have h2 := (fromPropDeriv A).sound X
  cases hA : A.eval X <;> cases hB : (toPropForm A).eval X <;> simp_all

/-- **Proposition 4.6 (Implicational Completeness of `DTsa`):** if `A` implies `B`, there exists a
derivation `A ⊢ B` in `DTsa`. -/
theorem prop4_6_dtsa_implicational_complete {A B : DTForm} (himp : A.Implies B) :
    Nonempty (DTsaDeriv A B) := by
  obtain ⟨C, hCprop, hACeq, ⟨dAC, _⟩, _⟩ := lemma4_5_dt_prop_equiv A
  obtain ⟨D, hDprop, hBDeq, _, ⟨dDB, _⟩⟩ := lemma4_5_dt_prop_equiv B
  have hCD : C.Implies D := by
    intro X hCX
    rw [← hBDeq X]
    apply himp
    rw [hACeq X]
    exact hCX
  obtain ⟨dCD⟩ := sksSa_implicational_complete_prop hCprop hDprop hCD
  exact ⟨dAC ≫ᵥ (sksToDT dCD ≫ᵥ dDB)⟩

/-- **Proposition 4.7 (Cut-Free Completeness of `DTsa`):** every tautology `A ∈ DT` admits a
cut-free proof `1 ⊢ A` in `DTsa`. -/
theorem prop4_7_dtsa_cutFree_complete {A : DTForm} (htaut : A.IsTaut) :
    ∃ d : DTsaDeriv .one A, d.hasCut = false := by
  obtain ⟨B, hBprop, hABeq, _, ⟨dBA, hcfBA⟩⟩ := lemma4_5_dt_prop_equiv A
  have htautB : B.IsTaut := fun X => by rw [← hABeq X]; exact htaut X
  obtain ⟨d1B, hcf1B⟩ := sksSa_cutFree_complete_prop hBprop htautB
  refine ⟨sksToDT d1B ≫ᵥ dBA, ?_⟩
  rw [DTDeriv.hasCut_syncComp, hasCut_sksToDT, hcf1B, hcfBA]
  rfl

end PNP.BG22SubatomicDecisionTreeCore
