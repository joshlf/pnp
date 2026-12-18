/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Subatomic Proof Systems: Syntax, Polarity, Equations, and Splittable Systems

This module formalizes Section 2 and Definitions 3.1, 3.5, and 3.6 of
Andrea Aler Tubella and Alessio Guglielmi, *"Subatomic Proof Systems: Splittable Systems"*,
*ACM Transactions on Computational Logic* 19(1), Article 4 (2018), `doi:10.1145/3173544`
(`arXiv:1703.10258v2`), purely in Lean 4 core with zero external imports.

## Main Components

1. **Subatomic Formulae (`SAForm`), Single-Hole Contexts (`SACtx`), and Negation (`Def. 2.1, 2.8`):**
   - `SAForm U R` freely composes constants `U` by binary connectives `R`, with involutive De Morgan
     negation `SAForm.dual` and contexts `SACtx U R` supporting `fill`, `comp`, `dual`,
     `nonPlusScope`, and `hasScopePred`.
2. **Polarity Assignment (`SAPolarity`, `Def. 2.14`):**
   - Assigns strong (`strongOf`) and weak (`weakOf`) connectives to each dual pair `{alpha, negR
     alpha}`, with self-dual connectives both strong and weak.
3. **Equational Theories `=` (`SAEq`) and `=+` (`SAPlusEq`) (`Def. 2.8, 3.5`):**
   - Parameterized `EqSpec U R` supporting the five schema shapes of Definition 2.8 (associativity,
     commutativity, unit, constant assignment, and constant identification), dual closure
     `DualClosedEqSpec`, propositional `SAEq` / `SAPlusEq`, and constructive derivation witness
     `SAPlusDeriv` with choice-free `SAPlusDeriv` summand-cancellation and root-inversion lemmas.
4. **Subatomic Rules, Open Deduction (`SADeriv`), Sequential CoS Form (`SeqDeriv`), and `|phi|_+`:**
   - `SARule U R` encodes down-rules, up-rules, and equality rules (`Def. 2.15`); `SADeriv`
     encodes open deduction (`Def. 2.17`); `SeqDeriv` encodes snoc-normalized sequential
     derivations modulo `=+` (`Def. 2.21, 2.26`); `toSeq` and `toSADeriv` translate constructively
     while preserving `plusLen` (`|phi|_+`, `Def. 3.6`).
5. **Splittable Systems (`SplittableSystem`, `Def. 3.1`) and Concrete Systems (`Ex. 2.7-2.15`):**
   - `SplittableSystem U R` and instantiated splittable systems `SAKS`, `SAMLLS`, `SABVU`, and
     `SABV`, including the repaired Example 2.7 (`(A \/ B) \/ C = A \/ (B \/ C)`) and a negative
     control proving unsoundness of the published typo `(A \/ B) \/ C = A /\ (B \/ C)`.
-/

set_option autoImplicit false

namespace PNP.AlerTubellaG17

/-! ## Section 1: Subatomic Formulae, Single-Hole Contexts, and Negation -/

/-- Subatomic formulae (`SAForm U R`, Definition 2.1) built freely from constants in `U` and
binary connectives in `R`. -/
inductive SAForm (U R : Type) where
  | const (u : U)
  | bin (r : R) (lhs rhs : SAForm U R)
  deriving DecidableEq, Repr, Inhabited

namespace SAForm

/-- Structural AST node count of a subatomic formula (`>= 1`). -/
def size {U R : Type} : SAForm U R -> Nat
  | .const _ => 1
  | .bin _ A B => A.size + B.size + 1

/-- Every subatomic formula has positive size (`1 <= A.size`). -/
theorem size_pos {U R : Type} : forall A : SAForm U R, 1 <= A.size
  | .const _ => Nat.le_refl 1
  | .bin _ A _ => Nat.le_trans (size_pos A) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))

/-- De Morgan negation involution on subatomic formulae (Definition 2.8):
`dual (const u) = const (negU u)` and `dual (bin r A B) = bin (negR r) (dual A) (dual B)`. -/
def dual {U R : Type} (negU : U -> U) (negR : R -> R) : SAForm U R -> SAForm U R
  | .const u => .const (negU u)
  | .bin r A B => .bin (negR r) (A.dual negU negR) (B.dual negU negR)

/-- `dual` is an involution whenever `negU` and `negR` are involutive. -/
theorem dual_dual {U R : Type} {negU : U -> U} {negR : R -> R}
    (hU : forall u : U, negU (negU u) = u) (hR : forall r : R, negR (negR r) = r) :
    forall A : SAForm U R, (A.dual negU negR).dual negU negR = A
  | .const u => congrArg SAForm.const (hU u)
  | .bin r A B => by simp only [dual, hR r, dual_dual hU hR A, dual_dual hU hR B]

/-- `dual` preserves formula size identically. -/
@[simp] theorem dual_size {U R : Type} (negU : U -> U) (negR : R -> R) :
    forall A : SAForm U R, (A.dual negU negR).size = A.size
  | .const _ => rfl
  | .bin _ A B => by simp only [dual, size, dual_size negU negR A, dual_size negU negR B]

end SAForm

/-- Single-hole deep formula contexts `SACtx U R` (Definition 2.1). -/
inductive SACtx (U R : Type) where
  | hole
  | binL (r : R) (ctx : SACtx U R) (rhs : SAForm U R)
  | binR (r : R) (lhs : SAForm U R) (ctx : SACtx U R)
  deriving DecidableEq, Repr, Inhabited

namespace SACtx

/-- Plug a formula `A` into the unique hole of context `K`. -/
@[reducible, simp] def fill {U R : Type} : SACtx U R -> SAForm U R -> SAForm U R
  | .hole, A => A
  | .binL r K B, A => .bin r (K.fill A) B
  | .binR r B K, A => .bin r B (K.fill A)

/-- Composition of two contexts: `(K1.comp K2).fill A = K1.fill (K2.fill A)`. -/
def comp {U R : Type} : SACtx U R -> SACtx U R -> SACtx U R
  | .hole, K2 => K2
  | .binL r K1 B, K2 => .binL r (K1.comp K2) B
  | .binR r B K1, K2 => .binR r B (K1.comp K2)

/-- `fill` distributes over `comp`. -/
@[simp] theorem fill_comp {U R : Type} (K1 K2 : SACtx U R) (A : SAForm U R) :
    (K1.comp K2).fill A = K1.fill (K2.fill A) := by
  induction K1 with | hole => rfl | binL _ _ _ ih | binR _ _ _ ih => simp only [comp, fill, ih]

/-- De Morgan dual of a single-hole context. -/
def dual {U R : Type} (negU : U -> U) (negR : R -> R) : SACtx U R -> SACtx U R
  | .hole => .hole
  | .binL r K B => .binL (negR r) (K.dual negU negR) (B.dual negU negR)
  | .binR r B K => .binR (negR r) (B.dual negU negR) (K.dual negU negR)

/-- `dual` commutes with context filling. -/
@[simp] theorem fill_dual {U R : Type} (negU : U -> U) (negR : R -> R)
    (K : SACtx U R) (A : SAForm U R) :
    (K.dual negU negR).fill (A.dual negU negR) = (K.fill A).dual negU negR := by
  induction K with
  | hole => rfl
  | binL _ _ _ ih | binR _ _ _ ih => simp only [dual, fill, SAForm.dual, ih]

/-- Number of non-minimal connectives `r != plus` whose scope contains the hole (`|S|_+` in
Theorem 3.10). -/
def nonPlusScope {U R : Type} [DecidableEq R] (plus : R) : SACtx U R -> Nat
  | .hole => 0
  | .binL r K _ | .binR r _ K =>
      K.nonPlusScope plus + (if r = plus then 0 else 1)

/-- Whether every connective strictly above the hole equals `plus`. -/
def isPurePlus {U R : Type} [DecidableEq R] (plus : R) : SACtx U R -> Bool
  | .hole => true
  | .binL r K _ | .binR r _ K => (r == plus) && K.isPurePlus plus

/-- `nonPlusScope plus K = 0` iff `K.isPurePlus plus = true`. -/
theorem nonPlusScope_eq_zero_iff {U R : Type} [DecidableEq R] (plus : R) (K : SACtx U R) :
    K.nonPlusScope plus = 0 <-> K.isPurePlus plus = true := by
  induction K with
  | hole => simp [nonPlusScope, isPurePlus]
  | binL r K _ ih | binR r _ K ih =>
      dsimp only [nonPlusScope, isPurePlus]
      cases h : (r == plus) with
      | true =>
          have heq : r = plus := beq_iff_eq.mp h
          subst heq
          simp only [ite_true, Nat.add_zero, Bool.true_and, ih]
      | false =>
          have hne : Ne r plus := fun eq => by subst eq; simp at h
          simp only [hne, ite_false, Bool.false_and]
          constructor
          . intro h0; cases h0
          . intro hf; cases hf

/-- Whether the hole lies strictly inside the scope of some connective satisfying `p`. -/
def hasScopePred {U R : Type} (p : R -> Bool) : SACtx U R -> Bool
  | .hole => false
  | .binL r K _ | .binR r _ K => p r || K.hasScopePred p

/-- `hasScopePred p (K1.comp K2) = K1.hasScopePred p || K2.hasScopePred p`. -/
@[simp] theorem hasScopePred_comp {U R : Type} (p : R -> Bool) (K1 K2 : SACtx U R) :
    (K1.comp K2).hasScopePred p = (K1.hasScopePred p || K2.hasScopePred p) := by
  induction K1 with
  | hole => rfl
  | binL _ _ _ ih | binR _ _ _ ih => simp only [comp, hasScopePred, ih, Bool.or_assoc]

/-- Whether a formula contains any connective satisfying `p` anywhere. -/
def hasFormPred {U R : Type} (p : R -> Bool) : SAForm U R -> Bool
  | .const _ => false
  | .bin r A B => p r || hasFormPred p A || hasFormPred p B

end SACtx

/-! ## Section 2: Connective Polarity Assignment (`Def. 2.14`) -/

/-- Polarity assignment on connectives `R` (Definition 2.14): every dual pair `{alpha, negR alpha}`
has a strong representative and a weak representative, while self-dual connectives (`negR alpha =
alpha`) are both strong and weak. -/
structure SAPolarity (R : Type) where
  -- Involutive connective negation.
  negR : R -> R
  -- Predicate selecting strong connectives (`alpha = alpha^M`).
  isStrong : R -> Bool
  -- Predicate selecting weak connectives (`alpha = alpha^m`).
  isWeak : R -> Bool
  -- Connective negation is involutive.
  negR_invol : forall r : R, negR (negR r) = r
  -- Weak polarity of `r` coincides with strong polarity of `negR r`.
  weak_eq_strong_neg : forall r : R, isWeak r = isStrong (negR r)
  -- Every connective is strong or weak.
  strong_or_weak : forall r : R, isStrong r = true \/ isWeak r = true
  -- A connective that is both strong and weak is self-dual (`negR r = r`).
  selfDual_of_both : forall r : R, isStrong r = true -> isWeak r = true -> negR r = r

namespace SAPolarity

/-- Strong representative `alpha^M` of the dual pair `{alpha, negR alpha}` (Definition 2.14). -/
@[reducible] def strongOf {R : Type} (pol : SAPolarity R) (r : R) : R :=
  if pol.isStrong r then r else pol.negR r

/-- Weak representative `alpha^m` of the dual pair `{alpha, negR alpha}` (Definition 2.14). -/
@[reducible] def weakOf {R : Type} (pol : SAPolarity R) (r : R) : R :=
  if pol.isWeak r then r else pol.negR r

/-- If `negR r != r`, then `isStrong r != isWeak r`. -/
theorem strict_of_ne {R : Type} (pol : SAPolarity R) {r : R} (hne : Ne (pol.negR r) r) :
    Ne (pol.isStrong r) (pol.isWeak r) := by
  intro heq
  cases hs : pol.isStrong r with
  | true =>
      have hw : pol.isWeak r = true := heq.symm.trans hs
      exact hne (pol.selfDual_of_both r hs hw)
  | false =>
      have hw : pol.isWeak r = false := heq.symm.trans hs
      rcases pol.strong_or_weak r with h | h
      . rw [h] at hs; cases hs
      . rw [h] at hw; cases hw

/-- `strongOf r` is always strong. -/
@[simp] theorem isStrong_strongOf {R : Type} (pol : SAPolarity R) (r : R) :
    pol.isStrong (pol.strongOf r) = true := by
  dsimp only [strongOf]
  cases hs : pol.isStrong r with
  | true => exact hs
  | false =>
      have hw : pol.isWeak r = true := by
        rcases pol.strong_or_weak r with h | h
        . rw [h] at hs; cases hs
        . exact h
      rw [pol.weak_eq_strong_neg] at hw
      simpa using hw

/-- `weakOf r` is always weak. -/
@[simp] theorem isWeak_weakOf {R : Type} (pol : SAPolarity R) (r : R) :
    pol.isWeak (pol.weakOf r) = true := by
  dsimp only [weakOf]
  cases hw : pol.isWeak r with
  | true => exact hw
  | false =>
      have hs : pol.isStrong r = true := by
        rcases pol.strong_or_weak r with h | h
        . exact h
        . rw [h] at hw; cases hw
      simp only [Bool.false_eq_true, ite_false, pol.weak_eq_strong_neg, pol.negR_invol, hs]

/-- Negating `strongOf r` yields `weakOf r`. -/
@[simp] theorem negR_strongOf {R : Type} (pol : SAPolarity R) (r : R) :
    pol.negR (pol.strongOf r) = pol.weakOf r := by
  dsimp only [strongOf, weakOf]
  cases hs : pol.isStrong r with
  | true =>
      cases hw : pol.isWeak r with
      | true => simpa using pol.selfDual_of_both r hs hw
      | false => rfl
  | false =>
      cases hw : pol.isWeak r with
      | true => simpa using pol.negR_invol r
      | false =>
          exfalso
          rcases pol.strong_or_weak r with h | h
          . rw [h] at hs; cases hs
          . rw [h] at hw; cases hw

/-- Negating `weakOf r` yields `strongOf r`. -/
@[simp] theorem negR_weakOf {R : Type} (pol : SAPolarity R) (r : R) :
    pol.negR (pol.weakOf r) = pol.strongOf r := by
  rw [<- pol.negR_strongOf r, pol.negR_invol]

/-- `strongOf` is invariant under negation: `(negR r)^M = r^M`. -/
@[simp] theorem strongOf_negR {R : Type} (pol : SAPolarity R) (r : R) :
    pol.strongOf (pol.negR r) = pol.strongOf r := by
  dsimp only [strongOf]
  rw [<- pol.weak_eq_strong_neg r, pol.negR_invol]
  cases hs : pol.isStrong r with
  | true =>
      cases hw : pol.isWeak r with
      | true => simpa using pol.selfDual_of_both r hs hw
      | false => rfl
  | false =>
      cases hw : pol.isWeak r with
      | true => rfl
      | false =>
          exfalso
          rcases pol.strong_or_weak r with h | h
          . rw [h] at hs; cases hs
          . rw [h] at hw; cases hw

/-- `weakOf` is invariant under negation: `(negR r)^m = r^m`. -/
@[simp] theorem weakOf_negR {R : Type} (pol : SAPolarity R) (r : R) :
    pol.weakOf (pol.negR r) = pol.weakOf r := by
  rw [<- pol.negR_strongOf (pol.negR r), pol.strongOf_negR, pol.negR_strongOf]

/-- If `r` is strong, then `strongOf r = r` and `weakOf r = negR r`. -/
theorem strong_eval {R : Type} (pol : SAPolarity R) {r : R} (hs : pol.isStrong r = true) :
    pol.strongOf r = r /\ pol.weakOf r = pol.negR r := by
  refine And.intro (by simp [strongOf, hs]) ?_
  rw [<- pol.negR_strongOf r, show pol.strongOf r = r by simp [strongOf, hs]]

/-- If `r` is weak, then `weakOf r = r` and `strongOf r = negR r`. -/
theorem weak_eval {R : Type} (pol : SAPolarity R) {r : R} (hw : pol.isWeak r = true) :
    pol.weakOf r = r /\ pol.strongOf r = pol.negR r := by
  refine And.intro (by simp [weakOf, hw]) ?_
  rw [<- pol.negR_weakOf r, show pol.weakOf r = r by simp [weakOf, hw]]

/-- If `r` is not strong, then `r` is weak and `strongOf r = negR r`. -/
theorem isWeak_of_not_isStrong {R : Type} (pol : SAPolarity R) {r : R}
    (hs : pol.isStrong r = false) :
    pol.isWeak r = true /\ pol.strongOf r = pol.negR r /\ pol.weakOf r = r := by
  have hw : pol.isWeak r = true := by
    rcases pol.strong_or_weak r with h | h
    . rw [h] at hs; cases hs
    . exact h
  exact And.intro hw (And.intro (pol.weak_eval hw).2 (pol.weak_eval hw).1)

/-- If `r` is not weak, then `r` is strong and `weakOf r = negR r`. -/
theorem isStrong_of_not_isWeak {R : Type} (pol : SAPolarity R) {r : R}
    (hw : pol.isWeak r = false) :
    pol.isStrong r = true /\ pol.weakOf r = pol.negR r /\ pol.strongOf r = r := by
  have hs : pol.isStrong r = true := by
    rcases pol.strong_or_weak r with h | h
    . exact h
    . rw [h] at hw; cases hw
  exact And.intro hs (And.intro (pol.strong_eval hs).2 (pol.strong_eval hs).1)

/-- `isStrong (negR r) = isWeak r`. -/
@[simp] theorem isStrong_negR {R : Type} (pol : SAPolarity R) (r : R) :
    pol.isStrong (pol.negR r) = pol.isWeak r :=
  (pol.weak_eq_strong_neg r).symm

/-- `isWeak (negR r) = isStrong r`. -/
@[simp] theorem isWeak_negR {R : Type} (pol : SAPolarity R) (r : R) :
    pol.isWeak (pol.negR r) = pol.isStrong r := by
  rw [pol.weak_eq_strong_neg, pol.negR_invol]

end SAPolarity

/-! ## Section 3: Equational Theories `=` (`SAEq`) and `=+` (`SAPlusEq`) -/

/-- Parameterization of the five defining equation schemas of Definition 2.8:
(1) associativity, (2) commutativity, (3) left/right unit, (4) constant assignment `v r w = u`,
and (5) constant identification `u = v`. -/
structure EqSpec (U R : Type) where
  -- Connectives satisfying associativity `(A r B) r C = A r (B r C)`.
  isAssoc : R -> Bool
  -- Connectives satisfying commutativity `A r B = B r A`.
  isComm : R -> Bool
  -- Unitary connectives mapped to their unit `u_r`.
  unitOf : R -> Option U
  -- Constant assignments `v r w = u`.
  constAssign : U -> R -> U -> U -> Bool
  -- Constant identifications `u = v`.
  constId : U -> U -> Bool

/-- Dual closure of an `EqSpec` under `negU` and `pol.negR` (Definition 2.8). -/
structure DualClosedEqSpec {U R : Type} (negU : U -> U) (pol : SAPolarity R)
    (sp : EqSpec U R) : Prop where
  -- Associativity is closed under connective negation.
  assoc_dual : forall r : R, sp.isAssoc r = true -> sp.isAssoc (pol.negR r) = true
  -- Commutativity is closed under connective negation.
  comm_dual : forall r : R, sp.isComm r = true -> sp.isComm (pol.negR r) = true
  -- Units dualize to negated units (`unitOf (negR r) = some (negU u)`).
  unit_dual : forall (r : R) (u : U),
    sp.unitOf r = some u -> sp.unitOf (pol.negR r) = some (negU u)
  -- Constant assignments dualize under `(negU, negR)`.
  constAssign_dual : forall (v : U) (r : R) (w u : U),
    sp.constAssign v r w u = true -> sp.constAssign (negU v) (pol.negR r) (negU w) (negU u) = true
  -- Constant identifications dualize under `negU`.
  constId_dual : forall u v : U, sp.constId u v = true -> sp.constId (negU u) (negU v) = true

/-- Propositional equational theory `=` on `SAForm U R` generated by `sp` (Definition 2.8). -/
inductive SAEq {U R : Type} (sp : EqSpec U R) (negU : U -> U) (negR : R -> R) :
    SAForm U R -> SAForm U R -> Prop where
  | refl (A : SAForm U R) : SAEq sp negU negR A A
  | symm {A B : SAForm U R} : SAEq sp negU negR A B -> SAEq sp negU negR B A
  | trans {A B C : SAForm U R} :
      SAEq sp negU negR A B -> SAEq sp negU negR B C -> SAEq sp negU negR A C
  | binCong (r : R) {A1 A2 B1 B2 : SAForm U R} :
      SAEq sp negU negR A1 A2 -> SAEq sp negU negR B1 B2 ->
      SAEq sp negU negR (.bin r A1 B1) (.bin r A2 B2)
  | dualCong {A B : SAForm U R} :
      SAEq sp negU negR A B -> SAEq sp negU negR (A.dual negU negR) (B.dual negU negR)
  | assoc (r : R) (h : sp.isAssoc r = true) (A B C : SAForm U R) :
      SAEq sp negU negR (.bin r (.bin r A B) C) (.bin r A (.bin r B C))
  | comm (r : R) (h : sp.isComm r = true) (A B : SAForm U R) :
      SAEq sp negU negR (.bin r A B) (.bin r B A)
  | unitR (r : R) (u : U) (h : sp.unitOf r = some u) (A : SAForm U R) :
      SAEq sp negU negR (.bin r A (.const u)) A
  | unitL (r : R) (u : U) (h : sp.unitOf r = some u) (A : SAForm U R) :
      SAEq sp negU negR (.bin r (.const u) A) A
  | constAssign (v : U) (r : R) (w u : U) (h : sp.constAssign v r w u = true) :
      SAEq sp negU negR (.bin r (.const v) (.const w)) (.const u)
  | constId (u v : U) (h : sp.constId u v = true) :
      SAEq sp negU negR (.const u) (.const v)

namespace SAEq

/-- `SAEq` is closed under arbitrary single-hole context plugging `K.fill`. -/
theorem inCtx {U R : Type} {sp : EqSpec U R} {negU : U -> U} {negR : R -> R}
    (K : SACtx U R) {A B : SAForm U R} (h : SAEq sp negU negR A B) :
    SAEq sp negU negR (K.fill A) (K.fill B) := by
  induction K with
  | hole => exact h
  | binL r K R0 ih => exact .binCong r ih (.refl R0)
  | binR r L0 K ih => exact .binCong r (.refl L0) ih

end SAEq

/-- Constructive `=+` derivation type (`Type`-valued witness of Definition 3.5) restricting `=`
to associativity, commutativity, unit, and constant assignments for `plus` with unit `zero`. -/
inductive SAPlusDeriv {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U) :
    SAForm U R -> SAForm U R -> Type where
  | refl (A : SAForm U R) : SAPlusDeriv sp plus zero A A
  | symm {A B : SAForm U R} : SAPlusDeriv sp plus zero A B -> SAPlusDeriv sp plus zero B A
  | trans {A B C : SAForm U R} :
      SAPlusDeriv sp plus zero A B -> SAPlusDeriv sp plus zero B C -> SAPlusDeriv sp plus zero A C
  | binCong (r : R) {A1 A2 B1 B2 : SAForm U R} :
      SAPlusDeriv sp plus zero A1 A2 -> SAPlusDeriv sp plus zero B1 B2 ->
      SAPlusDeriv sp plus zero (.bin r A1 B1) (.bin r A2 B2)
  | assoc (h : sp.isAssoc plus = true) (A B C : SAForm U R) :
      SAPlusDeriv sp plus zero (.bin plus (.bin plus A B) C) (.bin plus A (.bin plus B C))
  | comm (h : sp.isComm plus = true) (A B : SAForm U R) :
      SAPlusDeriv sp plus zero (.bin plus A B) (.bin plus B A)
  | unitR (h : sp.unitOf plus = some zero) (A : SAForm U R) :
      SAPlusDeriv sp plus zero (.bin plus A (.const zero)) A
  | unitL (h : sp.unitOf plus = some zero) (A : SAForm U R) :
      SAPlusDeriv sp plus zero (.bin plus (.const zero) A) A
  | constAssign (v w u : U) (h : sp.constAssign v plus w u = true) :
      SAPlusDeriv sp plus zero (.bin plus (.const v) (.const w)) (.const u)

/-- Propositional `=+` equivalence relation on `SAForm U R` (Definition 3.5). -/
def SAPlusEq {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U) (A B : SAForm U R) : Prop :=
  Nonempty (SAPlusDeriv sp plus zero A B)

namespace SAPlusDeriv

/-- Every `SAPlusDeriv` yields an `SAEq` proof. -/
theorem toSAEq {U R : Type} {sp : EqSpec U R} {negU : U -> U} {negR : R -> R}
    {plus : R} {zero : U} {A B : SAForm U R} (d : SAPlusDeriv sp plus zero A B) :
    SAEq sp negU negR A B := by
  induction d with
  | refl A => exact .refl A
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | binCong r _ _ ih1 ih2 => exact .binCong r ih1 ih2
  | assoc h A B C => exact .assoc plus h A B C
  | comm h A B => exact .comm plus h A B
  | unitR h A => exact .unitR plus zero h A
  | unitL h A => exact .unitL plus zero h A
  | constAssign v w u h => exact .constAssign v plus w u h

/-- Every `SAPlusDeriv` yields a propositional `SAPlusEq`. -/
theorem toProp {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U} {A B : SAForm U R}
    (d : SAPlusDeriv sp plus zero A B) : SAPlusEq sp plus zero A B :=
  Nonempty.intro d

/-- Lift an `SAPlusDeriv` into any single-hole context `K`. -/
def inCtx {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (K : SACtx U R) {A B : SAForm U R} (d : SAPlusDeriv sp plus zero A B) :
    SAPlusDeriv sp plus zero (K.fill A) (K.fill B) :=
  match K with
  | .hole => d
  | .binL r K R0 => .binCong r (inCtx K d) (.refl R0)
  | .binR r L0 K => .binCong r (.refl L0) (inCtx K d)

/-- Cast the source and target endpoints of an `SAPlusDeriv` along equalities. -/
def cast {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U} {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (d : SAPlusDeriv sp plus zero A1 B1) :
    SAPlusDeriv sp plus zero A2 B2 := by
  subst h1; subst h2; exact d

/-- Four-way exchange `((A + B) + (C + D)) =_+ ((A + C) + (B + D))` for associative commutative
`plus`. -/
def fourSwap {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (ha : sp.isAssoc plus = true) (hc : sp.isComm plus = true)
    (A B C D : SAForm U R) :
    SAPlusDeriv sp plus zero
      (.bin plus (.bin plus A B) (.bin plus C D))
      (.bin plus (.bin plus A C) (.bin plus B D)) :=
  .trans (.assoc ha A B (.bin plus C D))
    (.trans (.binCong plus (.refl A)
      (.trans (.symm (.assoc ha B C D))
        (.trans (.binCong plus (.comm hc B C) (.refl D))
          (.assoc ha C B D))))
      (.symm (.assoc ha A C (.bin plus B D))))

end SAPlusDeriv

/-! ## Section 4: Constructive `SAPlusDeriv` Decomposition, Root Inversion, and Cancellation -/

/-- Flattened list of top-level non-`plus`, non-constant summands of a formula. -/
def nonPlusSummands {U R : Type} [DecidableEq R] (plus : R) : SAForm U R -> List (SAForm U R)
  | .const _ => []
  | .bin r A B =>
      if r = plus then nonPlusSummands plus A ++ nonPlusSummands plus B
      else [.bin r A B]

/-- Constant residual obtained by replacing every non-`plus` top-level compound subformula by
`zero`. -/
def plusConstPart {U R : Type} [DecidableEq R] (plus : R) (zero : U) :
    SAForm U R -> SAForm U R
  | .const u => .const u
  | .bin r A B =>
      if r = plus then .bin plus (plusConstPart plus zero A) (plusConstPart plus zero B)
      else .const zero

/-- Right-associated `+`-sum of a list of formulae (`[] |-> const zero`). -/
def sumPlus {U R : Type} (plus : R) (zero : U) : List (SAForm U R) -> SAForm U R
  | [] => .const zero
  | x :: xs => .bin plus x (sumPlus plus zero xs)

/-- Two non-`plus` binary formulae related at their root (`gamma = alpha != plus`) with
`SAPlusDeriv`-equivalent children. -/
structure SameNonPlusRoot {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U)
    (X Y : SAForm U R) : Type where
  -- Common root connective.
  conn : R
  -- Left child of `X`.
  xL : SAForm U R
  -- Right child of `X`.
  xR : SAForm U R
  -- Left child of `Y`.
  yL : SAForm U R
  -- Right child of `Y`.
  yR : SAForm U R
  -- `conn` differs from `plus`.
  hNe : Ne conn plus
  -- Shape of `X`.
  hx : X = .bin conn xL xR
  -- Shape of `Y`.
  hy : Y = .bin conn yL yR
  -- `=+` equivalence of left children.
  dL : SAPlusDeriv sp plus zero xL yL
  -- `=+` equivalence of right children.
  dR : SAPlusDeriv sp plus zero xR yR

namespace SameNonPlusRoot

/-- Symmetry of `SameNonPlusRoot`. -/
def symm {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U} {X Y : SAForm U R}
    (s : SameNonPlusRoot sp plus zero X Y) : SameNonPlusRoot sp plus zero Y X :=
  SameNonPlusRoot.mk s.conn s.yL s.yR s.xL s.xR s.hNe s.hy s.hx (.symm s.dL) (.symm s.dR)

/-- Transitivity of `SameNonPlusRoot`. -/
def trans {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U} {X Y Z : SAForm U R}
    (s1 : SameNonPlusRoot sp plus zero X Y) (s2 : SameNonPlusRoot sp plus zero Y Z) :
    SameNonPlusRoot sp plus zero X Z := by
  cases s1 with
  | mk c1 xL1 xR1 yL1 yR1 hNe1 hx1 hy1 dL1 dR1 =>
      cases s2 with
      | mk c2 xL2 xR2 yL2 yR2 _ hx2 hy2 dL2 dR2 =>
          have hyEq : SAForm.bin c1 yL1 yR1 = SAForm.bin c2 xL2 xR2 := hy1.symm.trans hx2
          injection hyEq with hConn hL hR
          subst hConn; subst hL; subst hR
          exact SameNonPlusRoot.mk c1 xL1 xR1 yL2 yR2 hNe1 hx1 hy2
            (.trans dL1 dL2) (.trans dR1 dR2)

/-- Extracting an `SAPlusDeriv` from `SameNonPlusRoot`. -/
def toPlusDeriv {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U} {X Y : SAForm U R}
    (s : SameNonPlusRoot sp plus zero X Y) : SAPlusDeriv sp plus zero X Y := by
  cases s with
  | mk c xL xR yL yR _ hx hy dL dR =>
      subst hx; subst hy
      exact .binCong c dL dR

end SameNonPlusRoot

/-- Constructive list-permutation relation modulo a `Type`-valued element relation `Rel`. -/
inductive ListPermData {alpha : Type} (Rel : alpha -> alpha -> Type) :
    List alpha -> List alpha -> Type where
  | nil : ListPermData Rel [] []
  | skip {x y : alpha} {xs ys : List alpha} :
      Rel x y -> ListPermData Rel xs ys -> ListPermData Rel (x :: xs) (y :: ys)
  | swap (x y : alpha) (xs : List alpha) :
      ListPermData Rel (x :: y :: xs) (y :: x :: xs)
  | trans {xs ys zs : List alpha} :
      ListPermData Rel xs ys -> ListPermData Rel ys zs -> ListPermData Rel xs zs

namespace ListPermData

/-- `ListPermData` preserves exact list length. -/
theorem length_eq {alpha : Type} {Rel : alpha -> alpha -> Type} {xs ys : List alpha}
    (p : ListPermData Rel xs ys) : xs.length = ys.length := by
  induction p with
  | nil => rfl
  | skip _ _ ih => simp only [List.length_cons, ih]
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Constructive reflexivity on lists whose elements each satisfy `Rel x x`. -/
def reflOf {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hAll : forall x : alpha, Rel x x) : (xs : List alpha) -> ListPermData Rel xs xs
  | [] => .nil
  | x :: xs => .skip (hAll x) (reflOf hAll xs)

end ListPermData

/-- Prepend a constant prefix list under `ListPermData`. -/
def listPermData_append_left {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x) {xs2 ys2 : List alpha} :
    (zs : List alpha) -> ListPermData Rel xs2 ys2 ->
    ListPermData Rel (zs ++ xs2) (zs ++ ys2)
  | [], p2 => p2
  | z :: zs, p2 => .skip (hRefl z) (listPermData_append_left hRefl zs p2)

/-- Append a constant suffix list under `ListPermData`. -/
def listPermData_append_right {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x) {xs1 ys1 : List alpha}
    (p1 : ListPermData Rel xs1 ys1) (zs : List alpha) :
    ListPermData Rel (xs1 ++ zs) (ys1 ++ zs) :=
  match p1 with
  | .nil => ListPermData.reflOf hRefl zs
  | .skip r p => .skip r (listPermData_append_right hRefl p zs)
  | .swap x y xs => .swap x y (xs ++ zs)
  | .trans pa pb =>
      .trans (listPermData_append_right hRefl pa zs) (listPermData_append_right hRefl pb zs)

/-- Constructive concatenation congruence for `ListPermData`. -/
def listPermData_append_of_refl {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x) {xs1 ys1 xs2 ys2 : List alpha}
    (p1 : ListPermData Rel xs1 ys1) (p2 : ListPermData Rel xs2 ys2) :
    ListPermData Rel (xs1 ++ xs2) (ys1 ++ ys2) :=
  .trans (listPermData_append_right hRefl p1 xs2) (listPermData_append_left hRefl ys1 p2)

/-- Constructive symmetry for `ListPermData` when `Rel` is symmetric. -/
def listPermData_symm {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hSymm : forall {x y : alpha}, Rel x y -> Rel y x) {xs ys : List alpha}
    (p : ListPermData Rel xs ys) : ListPermData Rel ys xs :=
  match p with
  | .nil => .nil
  | .skip r p => .skip (hSymm r) (listPermData_symm hSymm p)
  | .swap x y xs => .swap y x xs
  | .trans p1 p2 => .trans (listPermData_symm hSymm p2) (listPermData_symm hSymm p1)

/-- Moving a single element past a prefix list under `ListPermData`. -/
def listPermData_cons_append {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x) (x : alpha) (xs ys : List alpha) :
    ListPermData Rel (x :: (xs ++ ys)) (xs ++ x :: ys) :=
  match xs with
  | [] => ListPermData.reflOf hRefl (x :: ys)
  | a :: xs' =>
      .trans (.swap x a (xs' ++ ys))
        (.skip (hRefl a) (listPermData_cons_append hRefl x xs' ys))

/-- Constructive append commutativity `xs ++ ys ~ ys ++ xs` under `ListPermData`. -/
def listPermData_append_comm {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x) (xs ys : List alpha) :
    ListPermData Rel (xs ++ ys) (ys ++ xs) :=
  match xs with
  | [] => by simpa using ListPermData.reflOf hRefl ys
  | x :: xs' =>
      .trans (.skip (hRefl x) (listPermData_append_comm hRefl xs' ys))
        (listPermData_cons_append hRefl x ys xs')

/-- Return record for `listPermData_extractAt`. -/
structure PermExtractResult {alpha : Type} (Rel : alpha -> alpha -> Type)
    (m : alpha) (rest L : List alpha) where
  -- Prefix before the matched element in `L`.
  pre : List alpha
  -- Matched element in `L`.
  matched : alpha
  -- Suffix after the matched element in `L`.
  post : List alpha
  -- Decomposition proof `L = pre ++ matched :: post`.
  eqSplit : L = pre ++ matched :: post
  -- Element relation `Rel m matched`.
  rel : Rel m matched
  -- Residual permutation `ListPermData Rel rest (pre ++ post)`.
  permRest : ListPermData Rel rest (pre ++ post)

/-- Constructively extract the partner of `m` in `L` from `p : ListPermData Rel (M1 ++ m :: M2) L`. -/
def listPermData_extractAt {alpha : Type} {Rel : alpha -> alpha -> Type}
    (hRefl : forall x : alpha, Rel x x)
    (hTrans : forall {x y z : alpha}, Rel x y -> Rel y z -> Rel x z) :
    {M L : List alpha} -> ListPermData Rel M L ->
    (M1 : List alpha) -> (m : alpha) -> (M2 : List alpha) ->
    M = M1 ++ m :: M2 -> PermExtractResult Rel m (M1 ++ M2) L
  | _, _, .nil, M1, _, _, hM => by cases M1 <;> cases hM
  | _, _, .skip r p, [], m, M2, hM => by
      injection hM with hm hM2
      subst hm; subst hM2
      exact PermExtractResult.mk [] _ _ rfl r p
  | _, _, .skip (y := y) r p, _ :: M1', m, M2, hM => by
      injection hM with ha hrest
      subst ha
      cases listPermData_extractAt hRefl hTrans p M1' m M2 hrest with
      | mk pre matched post heq relm perm =>
          exact PermExtractResult.mk (y :: pre) matched post (congrArg (fun t => y :: t) heq)
            relm (.skip r perm)
  | _, _, .swap x y xs, [], m, M2, hM => by
      injection hM with hx hrest
      subst hx; subst hrest
      exact PermExtractResult.mk [y] x xs rfl (hRefl x) (ListPermData.reflOf hRefl (y :: xs))
  | _, _, .swap x y xs, [_], m, M2, hM => by
      injection hM with hx hrest
      injection hrest with hy hxs
      subst hx; subst hy; subst hxs
      exact PermExtractResult.mk [] y (x :: xs) rfl (hRefl y)
        (ListPermData.reflOf hRefl (x :: xs))
  | _, _, .swap x y xs, _ :: _ :: M1'', m, M2, hM => by
      injection hM with hx hrest
      injection hrest with hy hxs
      subst hx; subst hy
      exact PermExtractResult.mk (y :: x :: M1'') m M2 (by rw [hxs]; rfl) (hRefl m)
        (.swap x y (M1'' ++ M2))
  | _, _, .trans p1 p2, M1, m, M2, hM => by
      cases listPermData_extractAt hRefl hTrans p1 M1 m M2 hM with
      | mk pre1 matched1 post1 heq1 rel1 perm1 =>
          cases listPermData_extractAt hRefl hTrans p2 pre1 matched1 post1 heq1 with
          | mk pre2 matched2 post2 heq2 rel2 perm2 =>
              exact PermExtractResult.mk pre2 matched2 post2 heq2 (hTrans rel1 rel2)
                (.trans perm1 perm2)

/-- Guarded non-`plus` summand subtype so `SameNonPlusRoot` is unconditionally reflexive on elements
of `nonPlusElems`. -/
abbrev NonPlusElem (U R : Type) (plus : R) :=
  { T : SAForm U R // (forall u, Ne T (.const u)) /\ (forall X Y, Ne T (.bin plus X Y)) }

/-- Construct a `NonPlusElem` from `.bin r A B` and `r != plus`. -/
def mkNonPlusElem {U R : Type} (plus r : R) (A B : SAForm U R) (h : Ne r plus) :
    NonPlusElem U R plus :=
  Subtype.mk (.bin r A B)
    (And.intro (fun _ h0 => by cases h0) (fun _ _ hb => by cases hb; exact h rfl))

/-- Extract non-`plus` summands packaged with their root proof. -/
def nonPlusElems {U R : Type} [DecidableEq R] (plus : R) :
    (A : SAForm U R) -> List (NonPlusElem U R plus)
  | .const _ => []
  | .bin r A B =>
      if h : r = plus then nonPlusElems plus A ++ nonPlusElems plus B
      else [mkNonPlusElem plus r A B h]

/-- Underlying formula list of `nonPlusElems plus A` equals `nonPlusSummands plus A`. -/
theorem map_val_nonPlusElems {U R : Type} [DecidableEq R] (plus : R) :
    forall A : SAForm U R, (nonPlusElems plus A).map Subtype.val = nonPlusSummands plus A
  | .const _ => rfl
  | .bin r A B => by
      dsimp only [nonPlusElems, nonPlusSummands]
      cases (inferInstance : Decidable (r = plus)) with
      | isTrue heq =>
          subst r
          simp only [dite_true, ite_true, List.map_append, map_val_nonPlusElems plus A,
            map_val_nonPlusElems plus B]
      | isFalse hne =>
          simp only [hne, dite_false, ite_false, List.map_cons, List.map_nil, mkNonPlusElem]

/-- `SameNonPlusRoot` lifted to `NonPlusElem`. -/
abbrev NonPlusRel {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U)
    (e1 e2 : NonPlusElem U R plus) : Type :=
  SameNonPlusRoot sp plus zero e1.1 e2.1

private def nonPlusRel_refl {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (e : NonPlusElem U R plus) : NonPlusRel sp plus zero e e :=
  match he : e.1 with
  | .const u => absurd he (e.2.1 u)
  | .bin r A B =>
      SameNonPlusRoot.mk r A B A B
        (fun hr => e.2.2 A B (he.trans (congrArg (fun k => SAForm.bin k A B) hr)))
        he he (.refl A) (.refl B)

private def saPlusDeriv_to_nonPlusPerm {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U} {A B : SAForm U R}
    (d : SAPlusDeriv sp plus zero A B) :
    ListPermData (NonPlusRel sp plus zero) (nonPlusElems plus A) (nonPlusElems plus B) :=
  match d with
  | .refl A => ListPermData.reflOf nonPlusRel_refl (nonPlusElems plus A)
  | .symm d1 => listPermData_symm (fun h => h.symm) (saPlusDeriv_to_nonPlusPerm d1)
  | .trans d1 d2 => .trans (saPlusDeriv_to_nonPlusPerm d1) (saPlusDeriv_to_nonPlusPerm d2)
  | .binCong r (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2) d1 d2 =>
      if h : r = plus then
        let p1 := saPlusDeriv_to_nonPlusPerm d1
        let p2 := saPlusDeriv_to_nonPlusPerm d2
        by
          dsimp only [nonPlusElems]
          simp only [h, dite_true]
          exact listPermData_append_of_refl nonPlusRel_refl p1 p2
      else
        let hNe : Ne r plus := h
        by
          dsimp only [nonPlusElems]
          simp only [hNe, dite_false]
          exact .skip (SameNonPlusRoot.mk r A1 B1 A2 B2 hNe rfl rfl d1 d2) .nil
  | .assoc _ A B C => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.append_assoc]
      exact ListPermData.reflOf nonPlusRel_refl _
  | .comm _ A B => by
      dsimp only [nonPlusElems]
      simp only [dite_true]
      exact listPermData_append_comm nonPlusRel_refl _ _
  | .unitR _ A => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.append_nil]
      exact ListPermData.reflOf nonPlusRel_refl _
  | .unitL _ A => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.nil_append]
      exact ListPermData.reflOf nonPlusRel_refl _
  | .constAssign _ _ _ _ => by
      dsimp only [nonPlusElems]
      simp only [dite_true, List.nil_append]
      exact .nil

/-- `SAPlusDeriv` preserves the constant-only projection `plusConstPart`. -/
def saPlusDeriv_to_constPart {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U} {A B : SAForm U R}
    (d : SAPlusDeriv sp plus zero A B) :
    SAPlusDeriv sp plus zero (plusConstPart plus zero A) (plusConstPart plus zero B) :=
  match d with
  | .refl A => .refl (plusConstPart plus zero A)
  | .symm d1 => .symm (saPlusDeriv_to_constPart d1)
  | .trans d1 d2 => .trans (saPlusDeriv_to_constPart d1) (saPlusDeriv_to_constPart d2)
  | .binCong r (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2) d1 d2 =>
      if h : r = plus then
        by
          dsimp only [plusConstPart]
          simp only [h, ite_true]
          subst r
          exact .binCong plus (saPlusDeriv_to_constPart d1) (saPlusDeriv_to_constPart d2)
      else
        by
          dsimp only [plusConstPart]
          simp only [h, ite_false]
          exact .refl (.const zero)
  | .assoc ha A B C => by
      dsimp only [plusConstPart]
      simp only [ite_true]
      exact .assoc ha _ _ _
  | .comm hc A B => by
      dsimp only [plusConstPart]
      simp only [ite_true]
      exact .comm hc _ _
  | .unitR hu A => by
      dsimp only [plusConstPart]
      simp only [ite_true]
      exact .unitR hu _
  | .unitL hu A => by
      dsimp only [plusConstPart]
      simp only [ite_true]
      exact .unitL hu _
  | .constAssign v w u hca => by
      dsimp only [plusConstPart]
      simp only [ite_true]
      exact .constAssign v w u hca

/-- `sumPlus` distributes over list append modulo `SAPlusDeriv`. -/
def sumPlus_append {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (ha : sp.isAssoc plus = true) (hu : sp.unitOf plus = some zero) :
    (xs ys : List (SAForm U R)) ->
    SAPlusDeriv sp plus zero (sumPlus plus zero (xs ++ ys))
      (.bin plus (sumPlus plus zero xs) (sumPlus plus zero ys))
  | [], ys => .symm (.unitL hu (sumPlus plus zero ys))
  | x :: xs, ys =>
      .trans (.binCong plus (.refl x) (sumPlus_append ha hu xs ys))
        (.symm (.assoc ha x (sumPlus plus zero xs) (sumPlus plus zero ys)))

/-- Reassemble any formula from its `nonPlusSummands` and `plusConstPart` modulo `SAPlusDeriv`. -/
def saPlusDeriv_reassemble {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (ha : sp.isAssoc plus = true) (hc : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero) :
    (A : SAForm U R) ->
    SAPlusDeriv sp plus zero A
      (.bin plus (sumPlus plus zero (nonPlusSummands plus A)) (plusConstPart plus zero A))
  | .const u => .symm (.unitL hu (.const u))
  | .bin r A B =>
      if h : r = plus then
        let ihA := saPlusDeriv_reassemble ha hc hu A
        let ihB := saPlusDeriv_reassemble ha hc hu B
        let comb := SAPlusDeriv.trans (.binCong plus ihA ihB)
          (SAPlusDeriv.fourSwap ha hc
            (sumPlus plus zero (nonPlusSummands plus A)) (plusConstPart plus zero A)
            (sumPlus plus zero (nonPlusSummands plus B)) (plusConstPart plus zero B))
        let back : SAPlusDeriv sp plus zero
            (.bin plus
              (.bin plus (sumPlus plus zero (nonPlusSummands plus A))
                (sumPlus plus zero (nonPlusSummands plus B)))
              (.bin plus (plusConstPart plus zero A) (plusConstPart plus zero B)))
            (.bin plus
              (sumPlus plus zero (nonPlusSummands plus A ++ nonPlusSummands plus B))
              (.bin plus (plusConstPart plus zero A) (plusConstPart plus zero B))) :=
          SAPlusDeriv.binCong plus
            (.symm (sumPlus_append ha hu (nonPlusSummands plus A) (nonPlusSummands plus B)))
            (.refl (.bin plus (plusConstPart plus zero A) (plusConstPart plus zero B)))
        by
          dsimp only [nonPlusSummands, plusConstPart]
          simp only [h, ite_true]
          subst r
          exact .trans comb back
      else
        by
          dsimp only [nonPlusSummands, plusConstPart, sumPlus]
          simp only [h, ite_false]
          exact .symm (.trans (.binCong plus (.unitR hu (.bin r A B)) (.refl _))
            (.unitR hu (.bin r A B)))

/-- Convert a `ListPermData NonPlusRel` on `NonPlusElem` lists into an `SAPlusDeriv` on their
`sumPlus` sums. -/
def sumPlus_of_nonPlusPerm {U R : Type} {sp : EqSpec U R} {plus : R} {zero : U}
    (ha : sp.isAssoc plus = true) (hc : sp.isComm plus = true) :
    {xs ys : List (NonPlusElem U R plus)} ->
    ListPermData (NonPlusRel sp plus zero) xs ys ->
    SAPlusDeriv sp plus zero
      (sumPlus plus zero (xs.map Subtype.val))
      (sumPlus plus zero (ys.map Subtype.val))
  | _, _, .nil => .refl (.const zero)
  | _, _, .skip r p =>
      .binCong plus r.toPlusDeriv (sumPlus_of_nonPlusPerm ha hc p)
  | _, _, .swap x y xs =>
      let s := sumPlus plus zero (xs.map Subtype.val)
      .trans (.symm (.assoc ha x.1 y.1 s))
        (.trans (.binCong plus (.comm hc x.1 y.1) (.refl s))
          (.assoc ha y.1 x.1 s))
  | _, _, .trans p1 p2 =>
      .trans (sumPlus_of_nonPlusPerm ha hc p1) (sumPlus_of_nonPlusPerm ha hc p2)

/-- No constant `const u` can equal modulo `=+` a sum `(bin alpha A B) + C` with `alpha != plus`. -/
theorem saPlusDeriv_const_ne_bin_sum {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (u : U) {alpha : R} (hne : Ne alpha plus) (A B C : SAForm U R)
    (d : SAPlusDeriv sp plus zero (.const u) (.bin plus (.bin alpha A B) C)) : False := by
  have p := saPlusDeriv_to_nonPlusPerm d
  have hlen := p.length_eq
  dsimp only [nonPlusElems] at hlen
  simp only [dite_true, hne, dite_false] at hlen
  cases hlen

/-- Return record for `saPlusDeriv_bin_root_inv`. -/
structure BinRootInvResult {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U)
    (gamma alpha : R) (X1 X2 Y1 Y2 : SAForm U R) : Type where
  -- Proof that the two root connectives agree.
  hconn : gamma = alpha
  -- `=+` equivalence of left children.
  dL : SAPlusDeriv sp plus zero X1 Y1
  -- `=+` equivalence of right children.
  dR : SAPlusDeriv sp plus zero X2 Y2

/-- Root inversion modulo `=+` (`SAPlusDeriv`): if `bin gamma X1 X2 =_+ bin alpha Y1 Y2` with
`gamma != plus` and `alpha != plus`, then `gamma = alpha` and `X1 =_+ Y1`, `X2 =_+ Y2`. -/
def saPlusDeriv_bin_root_inv {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    {gamma alpha : R} (hg : Ne gamma plus) (ha : Ne alpha plus)
    {X1 X2 Y1 Y2 : SAForm U R}
    (d : SAPlusDeriv sp plus zero (.bin gamma X1 X2) (.bin alpha Y1 Y2)) :
    BinRootInvResult sp plus zero gamma alpha X1 X2 Y1 Y2 := by
  let p0 := saPlusDeriv_to_nonPlusPerm d
  let eG := mkNonPlusElem plus gamma X1 X2 hg
  let eA := mkNonPlusElem plus alpha Y1 Y2 ha
  let p : ListPermData (NonPlusRel sp plus zero) [eG] [eA] := by
    dsimp only [nonPlusElems] at p0
    simp only [hg, ha, dite_false] at p0
    exact p0
  cases listPermData_extractAt nonPlusRel_refl (fun h1 h2 => h1.trans h2) p [] eG [] rfl with
  | mk pre matched post hEq hrel _ =>
      have hL1 : pre = [] := by
        cases hpre : pre with
        | nil => rfl
        | cons _ zs =>
            exfalso
            rw [hpre] at hEq
            injection hEq with _ htail
            cases zs <;> cases htail
      have hMatch : matched.1 = .bin alpha Y1 Y2 := by
        rw [hL1] at hEq
        injection hEq with hhead _
        exact congrArg Subtype.val hhead.symm
      cases hrel with
      | mk c xL xR yL yR _ hx hy dL dR =>
          have hy' : matched.1 = SAForm.bin c yL yR := hy
          rw [hMatch] at hy'
          have hx' : SAForm.bin gamma X1 X2 = SAForm.bin c xL xR := hx
          injection hx' with hcg hxL hxR
          injection hy' with hca hyL hyR
          subst hcg; subst hca; subst hxL; subst hxR; subst hyL; subst hyR
          exact BinRootInvResult.mk rfl dL dR

/-- Return type of `saPlusDeriv_summand_cancel`. -/
inductive SummandCancelResult {U R : Type} (sp : EqSpec U R) (plus : R) (zero : U)
    (gamma alpha : R) (X Y Cout A B C : SAForm U R) : Type where
  | matched (hconn : gamma = alpha)
      (dL : SAPlusDeriv sp plus zero X A)
      (dR : SAPlusDeriv sp plus zero Y B)
      (dRest : SAPlusDeriv sp plus zero Cout C)
  | inResidual (Crem : SAForm U R)
      (dC : SAPlusDeriv sp plus zero C (.bin plus (.bin gamma X Y) Crem))
      (dCout : SAPlusDeriv sp plus zero Cout (.bin plus (.bin alpha A B) Crem))

/-- Constructive summand cancellation modulo `=+` (`SAPlusDeriv`):
from `(.bin gamma X Y) + Cout =_+ (.bin alpha A B) + C` (`gamma != plus`, `alpha != plus`),
either `(.bin gamma X Y)` matches `(.bin alpha A B)` and `Cout =_+ C`, or it extracts an
explicit residual `Crem` with `C =_+ (.bin gamma X Y) + Crem` and `Cout =_+ (.bin alpha A B) + Crem`.
-/
def saPlusDeriv_summand_cancel {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (hass : sp.isAssoc plus = true) (hcom : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero)
    {gamma alpha : R} (hg : Ne gamma plus) (ha : Ne alpha plus)
    (X Y Cout A B C : SAForm U R)
    (d : SAPlusDeriv sp plus zero
      (.bin plus (.bin gamma X Y) Cout)
      (.bin plus (.bin alpha A B) C)) :
    SummandCancelResult sp plus zero gamma alpha X Y Cout A B C := by
  let pc0 := saPlusDeriv_to_constPart d
  have pc : SAPlusDeriv sp plus zero (plusConstPart plus zero Cout) (plusConstPart plus zero C) := by
    dsimp only [plusConstPart] at pc0
    simp only [ite_true, hg, ha, ite_false] at pc0
    exact .trans (.symm (.unitL hu _)) (.trans pc0 (.unitL hu _))
  let p0 := saPlusDeriv_to_nonPlusPerm d
  let e0 := mkNonPlusElem plus gamma X Y hg
  let eA := mkNonPlusElem plus alpha A B ha
  let p : ListPermData (NonPlusRel sp plus zero)
      (e0 :: nonPlusElems plus Cout) (eA :: nonPlusElems plus C) := by
    dsimp only [nonPlusElems] at p0
    simp only [dite_true, hg, ha, dite_false] at p0
    exact p0
  cases listPermData_extractAt nonPlusRel_refl (fun h1 h2 => h1.trans h2)
      p [] e0 (nonPlusElems plus Cout) rfl with
  | mk pre matched post hEq hrel hperm =>
      cases hpre : pre with
      | nil =>
          rw [hpre] at hEq hperm
          injection hEq with hHead hTail
          subst hTail
          have hmVal : matched.1 = .bin alpha A B := congrArg Subtype.val hHead.symm
          cases hrel with
          | mk c xL xR yL yR _ hx hy dL dR =>
              have hx' : SAForm.bin gamma X Y = SAForm.bin c xL xR := hx
              have hy' : matched.1 = SAForm.bin c yL yR := hy
              rw [hmVal] at hy'
              injection hx' with hcg hxL hxR
              injection hy' with hca hyL hyR
              subst hcg; subst hca; subst hxL; subst hxR; subst hyL; subst hyR
              have dSums : SAPlusDeriv sp plus zero
                  (sumPlus plus zero (nonPlusSummands plus Cout))
                  (sumPlus plus zero (nonPlusSummands plus C)) := by
                rw [<- map_val_nonPlusElems plus Cout, <- map_val_nonPlusElems plus C]
                exact sumPlus_of_nonPlusPerm hass hcom hperm
              have dRest : SAPlusDeriv sp plus zero Cout C :=
                .trans (saPlusDeriv_reassemble hass hcom hu Cout)
                  (.trans (.binCong plus dSums pc) (.symm (saPlusDeriv_reassemble hass hcom hu C)))
              exact .matched rfl dL dR dRest
      | cons z pre' =>
          rw [hpre] at hEq hperm
          injection hEq with hHead hTail
          let restElems := pre' ++ post
          let Crem : SAForm U R := .bin plus
            (sumPlus plus zero (restElems.map Subtype.val))
            (plusConstPart plus zero C)
          have dCperm : ListPermData (NonPlusRel sp plus zero)
              (nonPlusElems plus C) (matched :: restElems) := by
            rw [hTail]
            exact listPermData_symm (fun h => h.symm)
              (listPermData_cons_append nonPlusRel_refl matched pre' post)
          have dCSum : SAPlusDeriv sp plus zero
              (sumPlus plus zero (nonPlusSummands plus C))
              (.bin plus matched.1 (sumPlus plus zero (restElems.map Subtype.val))) := by
            rw [<- map_val_nonPlusElems plus C]
            exact sumPlus_of_nonPlusPerm hass hcom dCperm
          have dMatch : SAPlusDeriv sp plus zero matched.1 (.bin gamma X Y) :=
            hrel.symm.toPlusDeriv
          have dC : SAPlusDeriv sp plus zero C (.bin plus (.bin gamma X Y) Crem) :=
            .trans (saPlusDeriv_reassemble hass hcom hu C)
              (.trans (.binCong plus (.trans dCSum (.binCong plus dMatch (.refl _))) (.refl _))
                (.assoc hass (.bin gamma X Y) _ _))
          have dCoutPerm : ListPermData (NonPlusRel sp plus zero)
              (nonPlusElems plus Cout) (eA :: restElems) := by
            rw [<- hHead] at hperm
            exact hperm
          have dCoutSum : SAPlusDeriv sp plus zero
              (sumPlus plus zero (nonPlusSummands plus Cout))
              (.bin plus (.bin alpha A B) (sumPlus plus zero (restElems.map Subtype.val))) := by
            rw [<- map_val_nonPlusElems plus Cout]
            exact sumPlus_of_nonPlusPerm hass hcom dCoutPerm
          have dCout : SAPlusDeriv sp plus zero Cout (.bin plus (.bin alpha A B) Crem) :=
            .trans (saPlusDeriv_reassemble hass hcom hu Cout)
              (.trans (.binCong plus dCoutSum pc) (.assoc hass (.bin alpha A B) _ _))
          exact .inResidual Crem dC dCout

/-- If `K` is pure-`plus`, then `K.fill Z =_+ Z + (K.fill (const zero))` uniformly in `Z`. -/
def saPlusDeriv_of_purePlusCtx {U R : Type} [DecidableEq R]
    {sp : EqSpec U R} {plus : R} {zero : U}
    (hass : sp.isAssoc plus = true) (hcom : sp.isComm plus = true)
    (hu : sp.unitOf plus = some zero) :
    (K : SACtx U R) -> K.isPurePlus plus = true -> (Z : SAForm U R) ->
    SAPlusDeriv sp plus zero (K.fill Z) (.bin plus Z (K.fill (.const zero)))
  | .hole, _, Z => .symm (.unitR hu Z)
  | .binL r K B, hk, Z => by
      dsimp only [SACtx.isPurePlus] at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have hr : r = plus := hk.1
      subst r
      have ih := saPlusDeriv_of_purePlusCtx hass hcom hu K hk.2 Z
      dsimp only [SACtx.fill]
      exact .trans (.binCong plus ih (.refl B))
        (.trans (.assoc hass Z (K.fill (.const zero)) B)
          (.binCong plus (.refl Z) (.refl _)))
  | .binR r A K, hk, Z => by
      dsimp only [SACtx.isPurePlus] at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have hr : r = plus := hk.1
      subst r
      have ih := saPlusDeriv_of_purePlusCtx hass hcom hu K hk.2 Z
      dsimp only [SACtx.fill]
      exact .trans (.binCong plus (.refl A) ih)
        (.trans (.symm (.assoc hass A Z (K.fill (.const zero))))
          (.trans (.binCong plus (.comm hcom A Z) (.refl _))
            (.assoc hass Z A (K.fill (.const zero)))))

/-- Outermost non-`plus` decomposition of a context `K` that is not pure-`plus`. -/
inductive OuterNonPlusDecomp {U R : Type} (plus : R) (K : SACtx U R) : Type where
  | left (outer : SACtx U R) (r : R) (hne : Ne r plus) (side : SAForm U R) (inner : SACtx U R)
      (hcomp : K = outer.comp (.binL r inner side))
      (hpure : forall [DecidableEq R], outer.isPurePlus plus = true)
  | right (outer : SACtx U R) (r : R) (hne : Ne r plus) (side : SAForm U R) (inner : SACtx U R)
      (hcomp : K = outer.comp (.binR r side inner))
      (hpure : forall [DecidableEq R], outer.isPurePlus plus = true)

/-- Constructively decompose any context `K` into either `isPurePlus` or `OuterNonPlusDecomp`. -/
def splitCtxNonPlus {U R : Type} [DecidableEq R] (plus : R) :
    (K : SACtx U R) -> PSum (K.isPurePlus plus = true) (OuterNonPlusDecomp plus K)
  | .hole => .inl rfl
  | .binL r K B =>
      if h : r = plus then
        match splitCtxNonPlus plus K with
        | .inl hk => .inl (by dsimp only [SACtx.isPurePlus]; simp [h, hk])
        | .inr (.left outer r0 hne side inner hc hp) =>
            .inr (.left (.binL plus outer B) r0 hne side inner
              (by rw [h, hc]; rfl) (fun [DecidableEq R] => by simp [SACtx.isPurePlus, hp]))
        | .inr (.right outer r0 hne side inner hc hp) =>
            .inr (.right (.binL plus outer B) r0 hne side inner
              (by rw [h, hc]; rfl) (fun [DecidableEq R] => by simp [SACtx.isPurePlus, hp]))
      else
        .inr (.left .hole r h B K rfl (fun [DecidableEq R] => rfl))
  | .binR r A K =>
      if h : r = plus then
        match splitCtxNonPlus plus K with
        | .inl hk => .inl (by dsimp only [SACtx.isPurePlus]; simp [h, hk])
        | .inr (.left outer r0 hne side inner hc hp) =>
            .inr (.left (.binR plus A outer) r0 hne side inner
              (by rw [h, hc]; rfl) (fun [DecidableEq R] => by simp [SACtx.isPurePlus, hp]))
        | .inr (.right outer r0 hne side inner hc hp) =>
            .inr (.right (.binR plus A outer) r0 hne side inner
              (by rw [h, hc]; rfl) (fun [DecidableEq R] => by simp [SACtx.isPurePlus, hp]))
      else
        .inr (.right .hole r h A K rfl (fun [DecidableEq R] => rfl))

/-! ## Section 5: Subatomic Rules, Open Deduction, Sequential CoS Form, and `|phi|_+` -/

/-- Atomic single-step equality rules corresponding to the five equation schemas of Definition 2.8.
-/
inductive SAEqStep (U R : Type) where
  | assocL (r : R) (A B C : SAForm U R)
  | assocR (r : R) (A B C : SAForm U R)
  | comm (r : R) (A B : SAForm U R)
  | unitIntroR (r : R) (u : U) (A : SAForm U R)
  | unitElimR (r : R) (u : U) (A : SAForm U R)
  | unitIntroL (r : R) (u : U) (A : SAForm U R)
  | unitElimL (r : R) (u : U) (A : SAForm U R)
  | constAssignFwd (v : U) (r : R) (w u : U)
  | constAssignBwd (v : U) (r : R) (w u : U)
  | constIdFwd (u v : U)
  | constIdBwd (u v : U)
  deriving DecidableEq, Repr

namespace SAEqStep

/-- Premise of an equality step. -/
@[reducible, simp] def prem {U R : Type} : SAEqStep U R -> SAForm U R
  | .assocL r A B C => .bin r (.bin r A B) C
  | .assocR r A B C => .bin r A (.bin r B C)
  | .comm r A B => .bin r A B
  | .unitIntroR _ _ A => A
  | .unitElimR r u A => .bin r A (.const u)
  | .unitIntroL _ _ A => A
  | .unitElimL r u A => .bin r (.const u) A
  | .constAssignFwd v r w _ => .bin r (.const v) (.const w)
  | .constAssignBwd _ _ _ u => .const u
  | .constIdFwd u _ => .const u
  | .constIdBwd _ v => .const v

/-- Conclusion of an equality step. -/
@[reducible, simp] def concl {U R : Type} : SAEqStep U R -> SAForm U R
  | .assocL r A B C => .bin r A (.bin r B C)
  | .assocR r A B C => .bin r (.bin r A B) C
  | .comm r A B => .bin r B A
  | .unitIntroR r u A => .bin r A (.const u)
  | .unitElimR _ _ A => A
  | .unitIntroL r u A => .bin r (.const u) A
  | .unitElimL _ _ A => A
  | .constAssignFwd _ _ _ u => .const u
  | .constAssignBwd v r w _ => .bin r (.const v) (.const w)
  | .constIdFwd _ v => .const v
  | .constIdBwd u _ => .const u

/-- Whether an equality step is licensed by `sp : EqSpec U R`. -/
def isValid {U R : Type} [DecidableEq U] (sp : EqSpec U R) : SAEqStep U R -> Bool
  | .assocL r _ _ _ | .assocR r _ _ _ => sp.isAssoc r
  | .comm r _ _ => sp.isComm r
  | .unitIntroR r u _ | .unitElimR r u _ | .unitIntroL r u _ | .unitElimL r u _ =>
      sp.unitOf r == some u
  | .constAssignFwd v r w u | .constAssignBwd v r w u => sp.constAssign v r w u
  | .constIdFwd u v | .constIdBwd u v => sp.constId u v

/-- Whether an equality step belongs to `=+` (associativity, commutativity, unit, and constant
assignments for `plus`, Definition 3.6). -/
def isPlusStep {U R : Type} [DecidableEq U] [DecidableEq R] (plus : R) (zero : U) :
    SAEqStep U R -> Bool
  | .assocL r _ _ _ | .assocR r _ _ _ | .comm r _ _ => r == plus
  | .unitIntroR r u _ | .unitElimR r u _ | .unitIntroL r u _ | .unitElimL r u _ =>
      (r == plus) && (u == zero)
  | .constAssignFwd _ r _ _ | .constAssignBwd _ r _ _ => r == plus
  | .constIdFwd _ _ | .constIdBwd _ _ => false

/-- Valid equality steps generate `SAEq` proofs. -/
theorem toSAEq {U R : Type} [DecidableEq U] {sp : EqSpec U R} {negU : U -> U} {negR : R -> R}
    (s : SAEqStep U R) (hv : s.isValid sp = true) :
    SAEq sp negU negR s.prem s.concl := by
  cases s with
  | assocL r A B C => exact .assoc r hv A B C
  | assocR r A B C => exact .symm (.assoc r hv A B C)
  | comm r A B => exact .comm r hv A B
  | unitIntroR r u A =>
      simp only [isValid, beq_iff_eq] at hv
      exact .symm (.unitR r u hv A)
  | unitElimR r u A =>
      simp only [isValid, beq_iff_eq] at hv
      exact .unitR r u hv A
  | unitIntroL r u A =>
      simp only [isValid, beq_iff_eq] at hv
      exact .symm (.unitL r u hv A)
  | unitElimL r u A =>
      simp only [isValid, beq_iff_eq] at hv
      exact .unitL r u hv A
  | constAssignFwd v r w u => exact .constAssign v r w u hv
  | constAssignBwd v r w u => exact .symm (.constAssign v r w u hv)
  | constIdFwd u v => exact .constId u v hv
  | constIdBwd u v => exact .symm (.constId u v hv)

/-- Construct an `SAPlusDeriv` from a valid `+`-equality step. -/
def toSAPlusDeriv {U R : Type} [DecidableEq U] [DecidableEq R] {sp : EqSpec U R}
    {plus : R} {zero : U} (s : SAEqStep U R)
    (hv : s.isValid sp = true) (hp : s.isPlusStep plus zero = true) :
    SAPlusDeriv sp plus zero s.prem s.concl := by
  cases s with
  | assocL r A B C =>
      have hr : r = plus := beq_iff_eq.mp hp
      subst hr; exact .assoc hv A B C
  | assocR r A B C =>
      have hr : r = plus := beq_iff_eq.mp hp
      subst hr; exact .symm (.assoc hv A B C)
  | comm r A B =>
      have hr : r = plus := beq_iff_eq.mp hp
      subst hr; exact .comm hv A B
  | unitIntroR r u A =>
      simp only [isValid, beq_iff_eq] at hv
      simp only [isPlusStep, Bool.and_eq_true, beq_iff_eq] at hp
      have hr := hp.1; have hu := hp.2; subst hr; subst hu
      exact .symm (.unitR hv A)
  | unitElimR r u A =>
      simp only [isValid, beq_iff_eq] at hv
      simp only [isPlusStep, Bool.and_eq_true, beq_iff_eq] at hp
      have hr := hp.1; have hu := hp.2; subst hr; subst hu
      exact .unitR hv A
  | unitIntroL r u A =>
      simp only [isValid, beq_iff_eq] at hv
      simp only [isPlusStep, Bool.and_eq_true, beq_iff_eq] at hp
      have hr := hp.1; have hu := hp.2; subst hr; subst hu
      exact .symm (.unitL hv A)
  | unitElimL r u A =>
      simp only [isValid, beq_iff_eq] at hv
      simp only [isPlusStep, Bool.and_eq_true, beq_iff_eq] at hp
      have hr := hp.1; have hu := hp.2; subst hr; subst hu
      exact .unitL hv A
  | constAssignFwd v r w u =>
      have hr : r = plus := beq_iff_eq.mp hp
      subst hr; exact .constAssign v w u hv
  | constAssignBwd v r w u =>
      have hr : r = plus := beq_iff_eq.mp hp
      subst hr; exact .symm (.constAssign v w u hv)
  | constIdFwd _ _ => cases hp
  | constIdBwd _ _ => cases hp

end SAEqStep

/-- Subatomic inference rules (Definition 2.15):
- `down alpha beta A B C D`: `((A beta B) alpha (C beta D)) -> ((A alpha C) beta (B alpha^m D))`
- `up alpha beta A B C D`: `((A beta B) alpha (C beta^M D)) -> ((A alpha C) beta (B alpha D))`
- `eq step`: equality step from the equational theory. -/
inductive SARule (U R : Type) where
  | down (alpha beta : R) (A B C D : SAForm U R)
  | up (alpha beta : R) (A B C D : SAForm U R)
  | eq (step : SAEqStep U R)
  deriving DecidableEq, Repr

namespace SARule

/-- Premise formula of an `SARule` under polarity `pol` (Definition 2.15). -/
@[reducible, simp] def prem {U R : Type} (pol : SAPolarity R) : SARule U R -> SAForm U R
  | .down alpha beta A B C D => .bin alpha (.bin beta A B) (.bin beta C D)
  | .up alpha beta A B C D => .bin alpha (.bin beta A B) (.bin (pol.strongOf beta) C D)
  | .eq step => step.prem

/-- Conclusion formula of an `SARule` under polarity `pol` (Definition 2.15). -/
@[reducible, simp] def concl {U R : Type} (pol : SAPolarity R) : SARule U R -> SAForm U R
  | .down alpha beta A B C D => .bin beta (.bin alpha A C) (.bin (pol.weakOf alpha) B D)
  | .up alpha beta A B C D => .bin beta (.bin alpha A C) (.bin alpha B D)
  | .eq step => step.concl

/-- Whether an `SARule` is a `=+` equality rule (excluded from `|phi|_+`, Definition 3.6). -/
@[reducible] def isPlusRule {U R : Type} [DecidableEq U] [DecidableEq R] (plus : R) (zero : U) :
    SARule U R -> Bool
  | .eq step => step.isPlusStep plus zero
  | _ => false

/-- Whether an `SARule` is an equality rule (used in Definition 4.9 tameness). -/
@[reducible] def isEq : {U R : Type} -> SARule U R -> Bool
  | _, _, .eq _ => true
  | _, _, _ => false

end SARule

/-- Subatomic proof system specification `SASystem U R` (Definition 2.15). -/
structure SASystem (U R : Type) where
  -- Involutive negation on constants.
  negU : U -> U
  -- Polarity assignment on connectives.
  pol : SAPolarity R
  -- Equational theory specification.
  eqSpec : EqSpec U R
  -- Distinguished truth unit `1`.
  unit1 : U
  -- Minimal connective `+` for length and splitting.
  plus : R
  -- Allowed down-rules `(alpha, beta)`.
  allowDown : R -> R -> Bool
  -- Allowed up-rules `(alpha, beta)`.
  allowUp : R -> R -> Bool

namespace SASystem

/-- Whether `SARule r` belongs to `sys`. -/
def allows {U R : Type} [DecidableEq U] (sys : SASystem U R) : SARule U R -> Bool
  | .down alpha beta _ _ _ _ => sys.allowDown alpha beta
  | .up alpha beta _ _ _ _ => sys.allowUp alpha beta
  | .eq step => step.isValid sys.eqSpec

end SASystem

/-- Open-deduction derivations `SADeriv sys A B` (Definition 2.17). -/
inductive SADeriv {U R : Type} [DecidableEq U] (sys : SASystem U R) :
    SAForm U R -> SAForm U R -> Type where
  | form (A : SAForm U R) : SADeriv sys A A
  | infer {A B : SAForm U R} (r : SARule U R) (hr : sys.allows r = true)
      (d1 : SADeriv sys A (r.prem sys.pol)) (d2 : SADeriv sys (r.concl sys.pol) B) :
      SADeriv sys A B
  | hcomp (r : R) {A1 B1 A2 B2 : SAForm U R}
      (d1 : SADeriv sys A1 B1) (d2 : SADeriv sys A2 B2) :
      SADeriv sys (.bin r A1 A2) (.bin r B1 B2)

/-- Open-deduction proof of `A` from the distinguished constant `sys.unit1` (Definition 2.28). -/
abbrev SAProof {U R : Type} [DecidableEq U] (sys : SASystem U R) (A : SAForm U R) :=
  SADeriv sys (.const sys.unit1) A

namespace SADeriv

/-- Cast endpoints of an `SADeriv` along equalities. -/
def cast {U R : Type} [DecidableEq U] {sys : SASystem U R} {A1 A2 B1 B2 : SAForm U R}
    (h1 : A1 = A2) (h2 : B1 = B2) (d : SADeriv sys A1 B1) : SADeriv sys A2 B2 := by
  subst h1; subst h2; exact d

/-- Vertical composition of two open-deduction derivations (Definition 2.19). -/
def comp {U R : Type} [DecidableEq U] {sys : SASystem U R} :
    {A B C : SAForm U R} -> SADeriv sys A B -> SADeriv sys B C -> SADeriv sys A C
  | _, _, _, .form _, d2 => d2
  | _, _, _, d1, .form _ => d1
  | _, _, _, .infer r hr p1 p2, d2 => .infer r hr p1 (comp p2 d2)
  | _, _, _, .hcomp r1 a1 a2, .infer r hr p1 p2 =>
      .infer r hr (comp (.hcomp r1 a1 a2) p1) p2
  | _, _, _, .hcomp r a1 a2, .hcomp _ b1 b2 => .hcomp r (comp a1 b1) (comp a2 b2)

/-- Lift a derivation into an arbitrary single-hole context `K` (Definition 2.20). -/
def inCtx {U R : Type} [DecidableEq U] {sys : SASystem U R}
    (K : SACtx U R) {A B : SAForm U R} (d : SADeriv sys A B) :
    SADeriv sys (K.fill A) (K.fill B) :=
  match K with
  | .hole => d
  | .binL r K R0 => .hcomp r (inCtx K d) (.form R0)
  | .binR r L0 K => .hcomp r (.form L0) (inCtx K d)

/-- Derivation `+`-length `|phi|_+` counting rules other than `=+` equality steps
(Definition 3.6). -/
def plusLen {U R : Type} [DecidableEq U] [DecidableEq R] {sys : SASystem U R}
    (zero : U) {A B : SAForm U R} (d : SADeriv sys A B) : Nat :=
  match d with
  | .form _ => 0
  | .infer r _ d1 d2 =>
      d1.plusLen zero + d2.plusLen zero + (if r.isPlusRule sys.plus zero then 0 else 1)
  | .hcomp _ d1 d2 => d1.plusLen zero + d2.plusLen zero

/-- Whether a derivation uses exclusively equality rules (no logical `down`/`up` rules). -/
def isEqOnly {U R : Type} [DecidableEq U] {sys : SASystem U R}
    {A B : SAForm U R} (d : SADeriv sys A B) : Bool :=
  match d with
  | .form _ => true
  | .infer r _ d1 d2 => r.isEq && d1.isEqOnly && d2.isEqOnly
  | .hcomp _ d1 d2 => d1.isEqOnly && d2.isEqOnly

end SADeriv

/-- Snoc-normalized sequential Calculus of Structures derivations modulo `=+` (Definitions 2.21,
2.26), keeping trailing `=+` equivalences absorbed at each non-`=+` step. -/
inductive SeqDeriv {U R : Type} [DecidableEq U] [DecidableEq R]
    (sys : SASystem U R) (zero : U) : SAForm U R -> SAForm U R -> Type where
  | base {A B : SAForm U R} (heq : SAPlusDeriv sys.eqSpec sys.plus zero A B) :
      SeqDeriv sys zero A B
  | snoc {A B C D : SAForm U R}
      (init : SeqDeriv sys zero A B)
      (ctx : SACtx U R)
      (r : SARule U R)
      (hr : sys.allows r = true)
      (hn : r.isPlusRule sys.plus zero = false)
      (hp : B = ctx.fill (r.prem sys.pol))
      (hc : C = ctx.fill (r.concl sys.pol))
      (heq : SAPlusDeriv sys.eqSpec sys.plus zero C D) :
      SeqDeriv sys zero A D

namespace SeqDeriv

/-- Exact `+`-length `|phi|_+` of a `SeqDeriv` (number of non-`=+` rule applications). -/
def plusLen {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B : SAForm U R} (s : SeqDeriv sys zero A B) : Nat :=
  match s with
  | .base _ => 0
  | .snoc init _ _ _ _ _ _ _ => init.plusLen + 1

/-- Whether every rule in a `SeqDeriv` is an equality rule. -/
def isEqOnly {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B : SAForm U R} (s : SeqDeriv sys zero A B) : Bool :=
  match s with
  | .base _ => true
  | .snoc init _ r _ _ _ _ _ => init.isEqOnly && r.isEq

/-- Append a trailing `=+` step to a `SeqDeriv` without changing `plusLen`. -/
def appendPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s : SeqDeriv sys zero A B) (h : SAPlusDeriv sys.eqSpec sys.plus zero B C) :
    SeqDeriv sys zero A C :=
  match s with
  | .base heq => .base (.trans heq h)
  | .snoc init ctx r hr hn hp hc heq => .snoc init ctx r hr hn hp hc (.trans heq h)

/-- `appendPlus` preserves `plusLen` identically. -/
@[simp] theorem plusLen_appendPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s : SeqDeriv sys zero A B) (h : SAPlusDeriv sys.eqSpec sys.plus zero B C) :
    (s.appendPlus h).plusLen = s.plusLen := by cases s <;> simp [appendPlus, plusLen]

/-- `appendPlus` preserves `isEqOnly` identically. -/
@[simp] theorem isEqOnly_appendPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s : SeqDeriv sys zero A B) (h : SAPlusDeriv sys.eqSpec sys.plus zero B C) :
    (s.appendPlus h).isEqOnly = s.isEqOnly := by cases s <;> simp [appendPlus, isEqOnly]

/-- Prepend a leading `=+` step to a `SeqDeriv` without changing `plusLen`. -/
def prependPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (h : SAPlusDeriv sys.eqSpec sys.plus zero A B) :
    SeqDeriv sys zero B C -> SeqDeriv sys zero A C
  | .base heq => .base (.trans h heq)
  | .snoc init ctx r hr hn hp hc heq => .snoc (prependPlus h init) ctx r hr hn hp hc heq

/-- `prependPlus` preserves `plusLen` identically. -/
@[simp] theorem plusLen_prependPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (h : SAPlusDeriv sys.eqSpec sys.plus zero A B) (s : SeqDeriv sys zero B C) :
    (prependPlus h s).plusLen = s.plusLen := by
  induction s with
  | base _ => simp [prependPlus, plusLen]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [prependPlus, plusLen, ih]

/-- `prependPlus` preserves `isEqOnly` identically. -/
@[simp] theorem isEqOnly_prependPlus {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (h : SAPlusDeriv sys.eqSpec sys.plus zero A B) (s : SeqDeriv sys zero B C) :
    (prependPlus h s).isEqOnly = s.isEqOnly := by
  induction s with
  | base _ => simp [prependPlus, isEqOnly]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [prependPlus, isEqOnly, ih]

/-- Sequential composition of two `SeqDeriv` derivations. -/
def append {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s1 : SeqDeriv sys zero A B) : SeqDeriv sys zero B C -> SeqDeriv sys zero A C
  | .base heq => s1.appendPlus heq
  | .snoc init ctx r hr hn hp hc heq => .snoc (s1.append init) ctx r hr hn hp hc heq

/-- `plusLen` is additive under `SeqDeriv.append`. -/
@[simp] theorem plusLen_append {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s1 : SeqDeriv sys zero A B) (s2 : SeqDeriv sys zero B C) :
    (s1.append s2).plusLen = s1.plusLen + s2.plusLen := by
  induction s2 with
  | base _ => simp [append, plusLen]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [append, plusLen, ih, Nat.add_assoc]

/-- `isEqOnly` is conjunctive under `SeqDeriv.append`. -/
@[simp] theorem isEqOnly_append {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} {A B C : SAForm U R}
    (s1 : SeqDeriv sys zero A B) (s2 : SeqDeriv sys zero B C) :
    (s1.append s2).isEqOnly = (s1.isEqOnly && s2.isEqOnly) := by
  induction s2 with
  | base _ => simp [append, isEqOnly]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [append, isEqOnly, ih, Bool.and_assoc]

/-- Lift a `SeqDeriv` into any single-hole context `K`. -/
def inCtx {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (K : SACtx U R) :
    {A B : SAForm U R} -> SeqDeriv sys zero A B -> SeqDeriv sys zero (K.fill A) (K.fill B)
  | _, _, .base heq => .base (heq.inCtx K)
  | _, _, .snoc init ctx r hr hn hp hc heq =>
      .snoc (inCtx K init) (K.comp ctx) r hr hn
        (by rw [hp, SACtx.fill_comp]) (by rw [hc, SACtx.fill_comp]) (heq.inCtx K)

/-- `inCtx` preserves `plusLen` identically. -/
@[simp] theorem plusLen_inCtx {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (K : SACtx U R) {A B : SAForm U R}
    (s : SeqDeriv sys zero A B) : (s.inCtx K).plusLen = s.plusLen := by
  induction s with
  | base _ => simp [inCtx, plusLen]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [inCtx, plusLen, ih]

/-- `inCtx` preserves `isEqOnly` identically. -/
@[simp] theorem isEqOnly_inCtx {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (K : SACtx U R) {A B : SAForm U R}
    (s : SeqDeriv sys zero A B) : (s.inCtx K).isEqOnly = s.isEqOnly := by
  induction s with
  | base _ => simp [inCtx, isEqOnly]
  | snoc _ _ _ _ _ _ _ _ ih => simp only [inCtx, isEqOnly, ih]

/-- Constructive pair translation of an `SAPlusDeriv` into forward and backward equality-only
`SADeriv`s of `plusLen = 0`. -/
def plusDerivToSADerivBoth {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (hass : sys.eqSpec.isAssoc sys.plus = true)
    (hcom : sys.eqSpec.isComm sys.plus = true)
    (hu : sys.eqSpec.unitOf sys.plus = some zero) :
    {A B : SAForm U R} -> SAPlusDeriv sys.eqSpec sys.plus zero A B ->
    Prod (SADeriv sys A B) (SADeriv sys B A)
  | _, _, .refl A => (.form A, .form A)
  | _, _, .symm d =>
      let p := plusDerivToSADerivBoth hass hcom hu d
      (p.2, p.1)
  | _, _, .trans d1 d2 =>
      let p1 := plusDerivToSADerivBoth hass hcom hu d1
      let p2 := plusDerivToSADerivBoth hass hcom hu d2
      (p1.1.comp p2.1, p2.2.comp p1.2)
  | _, _, .binCong r d1 d2 =>
      let p1 := plusDerivToSADerivBoth hass hcom hu d1
      let p2 := plusDerivToSADerivBoth hass hcom hu d2
      (.hcomp r p1.1 p2.1, .hcomp r p1.2 p2.2)
  | _, _, .assoc _ A B C =>
      (.infer (.eq (.assocL sys.plus A B C)) hass (.form _) (.form _),
       .infer (.eq (.assocR sys.plus A B C)) hass (.form _) (.form _))
  | _, _, .comm _ A B =>
      (.infer (.eq (.comm sys.plus A B)) hcom (.form _) (.form _),
       .infer (.eq (.comm sys.plus B A)) hcom (.form _) (.form _))
  | _, _, .unitR _ A =>
      let hv : (SAEqStep.unitElimR sys.plus zero A).isValid sys.eqSpec = true :=
        beq_iff_eq.mpr hu
      let hvi : (SAEqStep.unitIntroR sys.plus zero A).isValid sys.eqSpec = true :=
        beq_iff_eq.mpr hu
      (.infer (.eq (.unitElimR sys.plus zero A)) hv (.form _) (.form _),
       .infer (.eq (.unitIntroR sys.plus zero A)) hvi (.form _) (.form _))
  | _, _, .unitL _ A =>
      let hv : (SAEqStep.unitElimL sys.plus zero A).isValid sys.eqSpec = true :=
        beq_iff_eq.mpr hu
      let hvi : (SAEqStep.unitIntroL sys.plus zero A).isValid sys.eqSpec = true :=
        beq_iff_eq.mpr hu
      (.infer (.eq (.unitElimL sys.plus zero A)) hv (.form _) (.form _),
       .infer (.eq (.unitIntroL sys.plus zero A)) hvi (.form _) (.form _))
  | _, _, .constAssign v w u hca =>
      (.infer (.eq (.constAssignFwd v sys.plus w u)) hca (.form _) (.form _),
       .infer (.eq (.constAssignBwd v sys.plus w u)) hca (.form _) (.form _))

/-- Convert a `SeqDeriv` back into an open-deduction `SADeriv`. -/
def toSADeriv {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (hass : sys.eqSpec.isAssoc sys.plus = true)
    (hcom : sys.eqSpec.isComm sys.plus = true)
    (hu : sys.eqSpec.unitOf sys.plus = some zero) :
    {A B : SAForm U R} -> SeqDeriv sys zero A B -> SADeriv sys A B
  | _, _, .base heq => (plusDerivToSADerivBoth hass hcom hu heq).1
  | _, _, .snoc init ctx r hr _ hp hc heq =>
      let dInit := init.toSADeriv hass hcom hu
      let dStep : SADeriv sys (ctx.fill (r.prem sys.pol)) (ctx.fill (r.concl sys.pol)) :=
        SADeriv.inCtx ctx (.infer r hr (.form _) (.form _))
      let dTail := (plusDerivToSADerivBoth hass hcom hu heq).1
      (dInit.comp (dStep.cast hp.symm hc.symm)).comp dTail

/-- Lift a single non-`=+` rule into a 1-step `SeqDeriv`. -/
def singleRule {U R : Type} [DecidableEq U] [DecidableEq R] {sys : SASystem U R} {zero : U}
    (r : SARule U R) (hr : sys.allows r = true) (hp : r.isPlusRule sys.plus zero = false) :
    SeqDeriv sys zero (r.prem sys.pol) (r.concl sys.pol) :=
  .snoc (.base (.refl _)) .hole r hr hp rfl rfl (.refl _)

/-- `plusLen` of `singleRule` is `1`. -/
@[simp] theorem plusLen_singleRule {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (r : SARule U R) (hr : sys.allows r = true) (hp : r.isPlusRule sys.plus zero = false) :
    (singleRule (zero := zero) r hr hp).plusLen = 1 := rfl

/-- `isEqOnly` of `singleRule` equals `r.isEq`. -/
@[simp] theorem isEqOnly_singleRule {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U}
    (r : SARule U R) (hr : sys.allows r = true) (hp : r.isPlusRule sys.plus zero = false) :
    (singleRule (zero := zero) r hr hp).isEqOnly = r.isEq := rfl

/-- Horizontal composition of two `SeqDeriv` derivations across connective `c`. -/
def hcomp {U R : Type} [DecidableEq U] [DecidableEq R] {sys : SASystem U R} {zero : U} (c : R)
    {A1 B1 A2 B2 : SAForm U R} (s1 : SeqDeriv sys zero A1 B1) (s2 : SeqDeriv sys zero A2 B2) :
    SeqDeriv sys zero (.bin c A1 A2) (.bin c B1 B2) :=
  (s1.inCtx (.binL c .hole A2)).append (s2.inCtx (.binR c B1 .hole))

/-- `plusLen` is additive under `SeqDeriv.hcomp`. -/
@[simp] theorem plusLen_hcomp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (c : R) {A1 B1 A2 B2 : SAForm U R}
    (s1 : SeqDeriv sys zero A1 B1) (s2 : SeqDeriv sys zero A2 B2) :
    (hcomp c s1 s2).plusLen = s1.plusLen + s2.plusLen := by
  rw [hcomp, plusLen_append, plusLen_inCtx, plusLen_inCtx]

/-- `isEqOnly` is conjunctive under `SeqDeriv.hcomp`. -/
@[simp] theorem isEqOnly_hcomp {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (c : R) {A1 B1 A2 B2 : SAForm U R}
    (s1 : SeqDeriv sys zero A1 B1) (s2 : SeqDeriv sys zero A2 B2) :
    (hcomp c s1 s2).isEqOnly = (s1.isEqOnly && s2.isEqOnly) := by
  rw [hcomp, isEqOnly_append, isEqOnly_inCtx, isEqOnly_inCtx]

/-- Convert one equality rule `step` into a `SeqDeriv` gated by `b = step.isPlusStep plus zero`. -/
def ofEqStep {U R : Type} [DecidableEq U] [DecidableEq R] {sys : SASystem U R} {zero : U}
    (step : SAEqStep U R) (hr : sys.allows (.eq step) = true) :
    (b : Bool) -> step.isPlusStep sys.plus zero = b -> SeqDeriv sys zero step.prem step.concl
  | true, hp => .base (step.toSAPlusDeriv hr hp)
  | false, hp => singleRule (.eq step) hr hp

/-- `plusLen` of `ofEqStep` is `0` for `+`-steps and `1` for non-`+` steps. -/
@[simp] theorem plusLen_ofEqStep {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (step : SAEqStep U R) (hr : sys.allows (.eq step) = true)
    (b : Bool) (hb : step.isPlusStep sys.plus zero = b) :
    (ofEqStep step hr b hb).plusLen = if b = true then 0 else 1 := by
  cases b with
  | true => simp [ofEqStep, plusLen]
  | false => simp [ofEqStep, singleRule, plusLen]

/-- `ofEqStep` is always equality-only (`isEqOnly = true`). -/
@[simp] theorem isEqOnly_ofEqStep {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} {zero : U} (step : SAEqStep U R) (hr : sys.allows (.eq step) = true)
    (b : Bool) (hb : step.isPlusStep sys.plus zero = b) :
    (ofEqStep step hr b hb).isEqOnly = true := by
  cases b <;> simp [ofEqStep, singleRule, isEqOnly]

end SeqDeriv

/-- Sequentialize any open-deduction `SADeriv` into `SeqDeriv` (Definition 2.21). -/
def SADeriv.toSeq {U R : Type} [DecidableEq U] [DecidableEq R] {sys : SASystem U R} {zero : U}
    {A B : SAForm U R} (d : SADeriv sys A B) : SeqDeriv sys zero A B :=
  match d with
  | .form A => .base (.refl A)
  | .infer (.down a b A B C D) hr d1 d2 =>
      (d1.toSeq.append (SeqDeriv.singleRule (.down a b A B C D) hr rfl)).append d2.toSeq
  | .infer (.up a b A B C D) hr d1 d2 =>
      (d1.toSeq.append (SeqDeriv.singleRule (.up a b A B C D) hr rfl)).append d2.toSeq
  | .infer (.eq step) hr d1 d2 =>
      (d1.toSeq.append (SeqDeriv.ofEqStep step hr (step.isPlusStep sys.plus zero) rfl)).append
        d2.toSeq
  | .hcomp c d1 d2 => SeqDeriv.hcomp c d1.toSeq d2.toSeq

/-- Sequentialization preserves `|phi|_+` (`plusLen`) identically. -/
theorem SADeriv.plusLen_toSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} (zero : U) {A B : SAForm U R} (d : SADeriv sys A B) :
    (d.toSeq (zero := zero)).plusLen = d.plusLen zero := by
  match d with
  | .form _ => rfl
  | .infer (.down _ _ _ _ _ _) _ d1 d2 | .infer (.up _ _ _ _ _ _) _ d1 d2 =>
      have ih1 := SADeriv.plusLen_toSeq zero d1
      have ih2 := SADeriv.plusLen_toSeq zero d2
      dsimp only [SADeriv.toSeq, SADeriv.plusLen, SARule.isPlusRule]
      rw [SeqDeriv.plusLen_append, SeqDeriv.plusLen_append, SeqDeriv.plusLen_singleRule, ih1, ih2]
      simp only [Bool.false_eq_true, ite_false]
      exact Nat.add_right_comm _ 1 _
  | .infer (.eq step) _ d1 d2 =>
      have ih1 := SADeriv.plusLen_toSeq zero d1
      have ih2 := SADeriv.plusLen_toSeq zero d2
      dsimp only [SADeriv.toSeq, SADeriv.plusLen, SARule.isPlusRule]
      rw [SeqDeriv.plusLen_append, SeqDeriv.plusLen_append, SeqDeriv.plusLen_ofEqStep, ih1, ih2]
      exact Nat.add_right_comm _ _ _
  | .hcomp c d1 d2 =>
      have ih1 := SADeriv.plusLen_toSeq zero d1
      have ih2 := SADeriv.plusLen_toSeq zero d2
      dsimp only [SADeriv.toSeq, SADeriv.plusLen]
      rw [SeqDeriv.plusLen_hcomp, ih1, ih2]

/-- `SADeriv.toSeq` preserves equality-onlyness (`isEqOnly`). -/
theorem SADeriv.isEqOnly_toSeq {U R : Type} [DecidableEq U] [DecidableEq R]
    {sys : SASystem U R} (zero : U) {A B : SAForm U R} (d : SADeriv sys A B)
    (h : d.isEqOnly = true) : (d.toSeq (zero := zero)).isEqOnly = true := by
  match d with
  | .form _ => rfl
  | .infer (.down _ _ _ _ _ _) _ _ _ | .infer (.up _ _ _ _ _ _) _ _ _ =>
      simp only [SADeriv.isEqOnly, SARule.isEq, Bool.false_and] at h; cases h
  | .infer (.eq step) _ d1 d2 =>
      simp only [SADeriv.isEqOnly, Bool.and_eq_true] at h
      have ih1 := SADeriv.isEqOnly_toSeq zero d1 h.1.2
      have ih2 := SADeriv.isEqOnly_toSeq zero d2 h.2
      dsimp only [SADeriv.toSeq]
      rw [SeqDeriv.isEqOnly_append, SeqDeriv.isEqOnly_append, SeqDeriv.isEqOnly_ofEqStep,
        ih1, ih2]
      rfl
  | .hcomp c d1 d2 =>
      simp only [SADeriv.isEqOnly, Bool.and_eq_true] at h
      have ih1 := SADeriv.isEqOnly_toSeq zero d1 h.1
      have ih2 := SADeriv.isEqOnly_toSeq zero d2 h.2
      dsimp only [SADeriv.toSeq]
      rw [SeqDeriv.isEqOnly_hcomp, ih1, ih2]
      rfl

/-! ## Section 6: Splittable Systems (`Def. 3.1`) and Derived Properties -/

/-- A splittable subatomic proof system (Definition 3.1):
1. Strong `times` with unit `unit1`, dual `plus` with unit `unit0 = negU unit1`,
2. Only down-rules `alpha down` for every connective `alpha : R`,
3. Constant assignment `u + negU u = unit1` for every `u : U`,
4. `plus` is associative and commutative,
5. `unit1 (strongOf alpha) unit1 = unit1` for every `alpha : R` (via constant assignment or unit
   law when `strongOf alpha = times`). -/
structure SplittableSystem (U R : Type) where
  -- Involutive negation on constants.
  negU : U -> U
  -- Involution law for `negU`.
  negU_invol : forall u : U, negU (negU u) = u
  -- Polarity assignment on connectives.
  pol : SAPolarity R
  -- Equational theory specification.
  eqSpec : EqSpec U R
  -- Dual closure of `eqSpec` under `(negU, pol.negR)`.
  dualClosed : DualClosedEqSpec negU pol eqSpec
  -- Distinguished strong multiplicative connective `times`.
  times : R
  -- Distinguished weak additive connective `plus`.
  plus : R
  -- Distinguished truth unit `1`.
  unit1 : U
  -- Distinguished falsehood unit `0`.
  unit0 : U
  -- `times` is strong.
  times_strong : pol.isStrong times = true
  -- `plus` is the dual of `times`.
  times_dual : pol.negR times = plus
  -- `unit0 = negU unit1`.
  unit0_eq : unit0 = negU unit1
  -- `unit1` is the unit of `times`.
  unit1_of_times : eqSpec.unitOf times = some unit1
  -- Constant assignment `u + negU u = unit1` (Definition 3.1(3)).
  const_comp : forall u : U, eqSpec.constAssign u plus (negU u) unit1 = true
  -- `plus` is associative (Definition 3.1(4)).
  plus_assoc : eqSpec.isAssoc plus = true
  -- `plus` is commutative (Definition 3.1(4)).
  plus_comm : eqSpec.isComm plus = true
  -- Self-unit stability `1 (alpha^M) 1 = 1` (Definition 3.1(5)).
  unit1_strong_self : forall r : R,
    eqSpec.constAssign unit1 (pol.strongOf r) unit1 unit1 = true \/
    eqSpec.unitOf (pol.strongOf r) = some unit1

namespace SplittableSystem

/-- `plus = pol.negR times`, hence `pol.negR plus = times`. -/
theorem negR_plus {U R : Type} (S : SplittableSystem U R) : S.pol.negR S.plus = S.times := by
  rw [<- S.times_dual, S.pol.negR_invol]

/-- `unit0` is the unit of `plus` (by dual closure from `unit1_of_times`). -/
theorem unit0_of_plus {U R : Type} (S : SplittableSystem U R) :
    S.eqSpec.unitOf S.plus = some S.unit0 := by
  rw [<- S.times_dual, S.unit0_eq]
  exact S.dualClosed.unit_dual S.times S.unit1 S.unit1_of_times

/-- `times` is associative (Remark 3.2, by dual closure from `plus_assoc`). -/
theorem times_assoc {U R : Type} (S : SplittableSystem U R) : S.eqSpec.isAssoc S.times = true := by
  rw [<- S.negR_plus]; exact S.dualClosed.assoc_dual S.plus S.plus_assoc

/-- `times` is commutative (Remark 3.2, by dual closure from `plus_comm`). -/
theorem times_comm {U R : Type} (S : SplittableSystem U R) : S.eqSpec.isComm S.times = true := by
  rw [<- S.negR_plus]; exact S.dualClosed.comm_dual S.plus S.plus_comm

/-- Dual constant law `(negU u) times u = unit0` derived from `u + negU u = unit1`. -/
theorem const_comp_times {U R : Type} (S : SplittableSystem U R) (u : U) :
    S.eqSpec.constAssign (S.negU u) S.times u S.unit0 = true := by
  have h := S.dualClosed.constAssign_dual u S.plus (S.negU u) S.unit1 (S.const_comp u)
  rw [S.negU_invol, S.negR_plus, <- S.unit0_eq] at h
  exact h

/-- `times` has weak representative `plus` (`times^m = plus`). -/
theorem weakOf_times {U R : Type} (S : SplittableSystem U R) : S.pol.weakOf S.times = S.plus := by
  rw [(S.pol.strong_eval S.times_strong).2, S.times_dual]

/-- `plus` is weak (`pol.isWeak plus = true`). -/
theorem plus_weak {U R : Type} (S : SplittableSystem U R) : S.pol.isWeak S.plus = true := by
  rw [<- S.times_dual, S.pol.isWeak_negR, S.times_strong]

/-- `strongOf` never equals `plus` unless `times = plus`. -/
theorem strongOf_ne_plus_of_ne {U R : Type} (S : SplittableSystem U R)
    (htp : Ne S.times S.plus) (r : R) : Ne (S.pol.strongOf r) S.plus := by
  intro heq
  have hs : S.pol.isStrong S.plus = true := by rw [<- heq]; exact S.pol.isStrong_strongOf r
  have hsd : S.pol.negR S.plus = S.plus := S.pol.selfDual_of_both S.plus hs S.plus_weak
  rw [S.negR_plus] at hsd
  exact htp hsd

/-- Underlying `SASystem` induced by a `SplittableSystem` (Definition 3.1(2)): allows down-rules
`down alpha S.plus` for every connective `alpha : R`, zero up-rules, and all `S.eqSpec`
equality rules. -/
def toSASystem {U R : Type} [DecidableEq R] (S : SplittableSystem U R) : SASystem U R where
  negU := S.negU
  pol := S.pol
  eqSpec := S.eqSpec
  unit1 := S.unit1
  plus := S.plus
  allowDown := fun _ beta => decide (beta = S.plus)
  allowUp := fun _ _ => false

/-- Every valid `down alpha S.plus` rule is allowed in `S.toSASystem`. -/
@[simp] theorem allows_down {U R : Type} [DecidableEq R] [DecidableEq U]
    (S : SplittableSystem U R) (alpha : R) (A B C D : SAForm U R) :
    S.toSASystem.allows (.down alpha S.plus A B C D) = true := by simp [toSASystem, SASystem.allows]

/-- No `up` rule is allowed in `S.toSASystem`. -/
@[simp] theorem allows_up_false {U R : Type} [DecidableEq R] [DecidableEq U]
    (S : SplittableSystem U R) (alpha beta : R) (A B C D : SAForm U R) :
    S.toSASystem.allows (.up alpha beta A B C D) = false := rfl

/-- Constructive valid `SAEqStep` witnessing `1 (strongOf r) 1 -> 1` in `S`. -/
def unit1StrongStep {U R : Type} [DecidableEq U] (S : SplittableSystem U R) (r : R) :
    SAEqStep U R :=
  if S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 then
    .constAssignFwd S.unit1 (S.pol.strongOf r) S.unit1 S.unit1
  else .unitElimR (S.pol.strongOf r) S.unit1 (.const S.unit1)

/-- `unit1StrongStep` always has premise `1 (strongOf r) 1` and conclusion `1`. -/
theorem unit1StrongStep_endpoints {U R : Type} [DecidableEq U] (S : SplittableSystem U R) (r : R) :
    (S.unit1StrongStep r).prem = .bin (S.pol.strongOf r) (.const S.unit1) (.const S.unit1) /\
    (S.unit1StrongStep r).concl = .const S.unit1 := by
  dsimp only [unit1StrongStep]
  cases S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 <;>
    exact And.intro rfl rfl

/-- `unit1StrongStep` is valid in `S.eqSpec`. -/
theorem unit1StrongStep_valid {U R : Type} [DecidableEq U] (S : SplittableSystem U R) (r : R) :
    (S.unit1StrongStep r).isValid S.eqSpec = true := by
  dsimp only [unit1StrongStep]
  cases hca : S.eqSpec.constAssign S.unit1 (S.pol.strongOf r) S.unit1 S.unit1 with
  | true => exact hca
  | false =>
      rcases S.unit1_strong_self r with h1 | h2
      . rw [h1] at hca; cases hca
      . simp [SAEqStep.isValid, h2]

end SplittableSystem

/-! ## Section 7: Concrete Splittable Systems (`SAKS`, `SAMLLS`, `SABVU`, `SABV`) & `[ATG17-E3]` -/

/-- Connectives of subatomic classical logic `SAKS` (Examples 2.2 and 2.7). -/
inductive SAKSConn where
  | and
  | or
  | atom (a : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace SAKSConn

/-- De Morgan negation on `SAKSConn`: `and <-> or`, atoms self-dual. -/
def negR : SAKSConn -> SAKSConn | .and => .or | .or => .and | .atom a => .atom a

/-- Polarity assignment for `SAKS`: `and` strong, `or` weak, atoms both. -/
def polarity : SAPolarity SAKSConn where
  negR := negR
  isStrong := fun | .or => false | _ => true
  isWeak := fun | .and => false | _ => true
  negR_invol := fun r => by cases r <;> rfl
  weak_eq_strong_neg := fun r => by cases r <;> rfl
  strong_or_weak := fun r => by cases r <;> simp
  selfDual_of_both := fun r hs hw => by cases r <;> simp_all [negR]

/-- Repaired equational specification for `SAKS` (Example 2.7 with `[ATG17-E3]` fixed:
`(A \/ B) \/ C = A \/ (B \/ C)`). -/
def eqSpec : EqSpec Bool SAKSConn where
  isAssoc := fun | .and | .or => true | .atom _ => false
  isComm := fun | .and | .or => true | .atom _ => false
  unitOf := fun | .and => some true | .or => some false | .atom _ => none
  constAssign := fun v r w u =>
    match r, v, w, u with
    | .and, false, false, false | .and, false, true, false | .and, true, false, false => true
    | .or, true, true, true | .or, false, true, true | .or, true, false, true => true
    | .atom _, false, false, false | .atom _, true, true, true => true
    | _, _, _, _ => false
  constId := fun _ _ => false

/-- `SAKSConn.eqSpec` is dual-closed. -/
theorem dualClosed : DualClosedEqSpec not polarity eqSpec where
  assoc_dual := fun r h => by cases r <;> simp_all [eqSpec, polarity, negR]
  comm_dual := fun r h => by cases r <;> simp_all [eqSpec, polarity, negR]
  unit_dual := fun r u h => by cases r <;> cases u <;> simp_all [eqSpec, polarity, negR]
  constAssign_dual := fun v r w u h => by
    cases r <;> cases v <;> cases w <;> cases u <;> simp_all [eqSpec, polarity, negR]
  constId_dual := fun u v h => by cases h

/-- `SAKS` as a certified `SplittableSystem` (Example 3.3). -/
def splittable : SplittableSystem Bool SAKSConn where
  negU := not
  negU_invol := Bool.not_not
  pol := polarity
  eqSpec := eqSpec
  dualClosed := dualClosed
  times := .and
  plus := .or
  unit1 := true
  unit0 := false
  times_strong := rfl
  times_dual := rfl
  unit0_eq := rfl
  unit1_of_times := rfl
  const_comp := fun u => by cases u <;> rfl
  plus_assoc := rfl
  plus_comm := rfl
  unit1_strong_self := fun r => by
    cases r with
    | and | or => exact Or.inr rfl
    | atom _ => exact Or.inl rfl

/-- Standard Boolean evaluation on `SAKS` formulae under an atom valuation `val : Nat -> Bool`. -/
def evalBool (val : Nat -> Bool) : SAForm Bool SAKSConn -> Bool
  | .const b => b
  | .bin .and A B => evalBool val A && evalBool val B
  | .bin .or A B => evalBool val A || evalBool val B
  | .bin (.atom a) A B => if val a then evalBool val B else evalBool val A

/-- Every equation derivable in the repaired `SAKS` equational theory (`Example 2.7`) preserves
Boolean evaluation identically. -/
theorem saeq_sound_evalBool {A B : SAForm Bool SAKSConn}
    (h : SAEq eqSpec not negR A B) (val : Nat -> Bool) :
    evalBool val A = evalBool val B := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | binCong r _ _ ih1 ih2 =>
      cases r with
      | and | or => simp only [evalBool, ih1, ih2]
      | atom a => dsimp only [evalBool]; rw [ih1, ih2]
  | dualCong _ ih =>
      have heval : forall X : SAForm Bool SAKSConn,
          evalBool val (X.dual not negR) = !(evalBool val X) := by
        intro X
        induction X with
        | const u => rfl
        | bin r X1 X2 ihX1 ihX2 =>
            cases r with
            | and | or => simp [SAForm.dual, negR, evalBool, ihX1, ihX2]
            | atom a => dsimp only [SAForm.dual, negR, evalBool]; cases val a <;> simp [ihX1, ihX2]
      rw [heval, heval, ih]
  | assoc r h A B C =>
      cases r with
      | and => simp [evalBool, Bool.and_assoc]
      | or => simp [evalBool, Bool.or_assoc]
      | atom _ => cases h
  | comm r h A B =>
      cases r with
      | and => simp [evalBool, Bool.and_comm]
      | or => simp [evalBool, Bool.or_comm]
      | atom _ => cases h
  | unitR r u h A => cases r <;> cases u <;> simp_all [eqSpec, evalBool]
  | unitL r u h A => cases r <;> cases u <;> simp_all [eqSpec, evalBool]
  | constAssign v r w u h => cases r <;> cases v <;> cases w <;> cases u <;> simp_all [eqSpec, evalBool]
  | constId u v h => cases h

/-- **`[ATG17-E3]` Repair Witness & Negative Control (Example 2.7, p. 7):**
1. The repaired law `(A \/ B) \/ C = A \/ (B \/ C)` holds in `SAKS` and preserves `evalBool`.
2. The published typo `(A \/ B) \/ C = A /\ (B \/ C)` is refuted at `(false, true, true)`:
   the LHS evaluates to `true` while the RHS evaluates to `false`, so `SAKS` could never sound-
   validate it. -/
theorem erratum_e3_ex27_repair_and_nc (A B C : SAForm Bool SAKSConn) :
    SAEq eqSpec not negR (.bin .or (.bin .or A B) C) (.bin .or A (.bin .or B C)) /\
    (evalBool (fun _ => false) (.bin .or (.bin .or (.const false) (.const true)) (.const true)) =
       true /\
     evalBool (fun _ => false) (.bin .and (.const false) (.bin .or (.const true) (.const true))) =
       false) :=
  And.intro (.assoc .or rfl A B C) (And.intro rfl rfl)

end SAKSConn

/-- Connectives of subatomic multiplicative linear logic `SAMLLS` (Examples 2.3 and 2.8). -/
inductive MLLConn where
  | tensor
  | par
  | atom (a : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace MLLConn

/-- De Morgan negation on `MLLConn`: `tensor <-> par`, atoms self-dual. -/
def negR : MLLConn -> MLLConn | .tensor => .par | .par => .tensor | .atom a => .atom a

/-- Polarity assignment for `SAMLLS`: `tensor` strong, `par` weak, atoms both. -/
def polarity : SAPolarity MLLConn where
  negR := negR
  isStrong := fun | .par => false | _ => true
  isWeak := fun | .tensor => false | _ => true
  negR_invol := fun r => by cases r <;> rfl
  weak_eq_strong_neg := fun r => by cases r <;> rfl
  strong_or_weak := fun r => by cases r <;> simp
  selfDual_of_both := fun r hs hw => by cases r <;> simp_all [negR]

/-- Equational specification for `SAMLLS` (Example 2.8, extended with `u + negU u = 1` per
Definition 3.1(3) via `bot par one = one` / `one par bot = one`). -/
def eqSpec : EqSpec Bool MLLConn where
  isAssoc := fun | .tensor | .par => true | .atom _ => false
  isComm := fun | .tensor | .par => true | .atom _ => false
  unitOf := fun | .tensor => some true | .par => some false | .atom _ => none
  constAssign := fun v r w u =>
    match r, v, w, u with
    | .par, false, true, true | .par, true, false, true => true
    | .tensor, true, false, false | .tensor, false, true, false => true
    | .atom _, false, false, false | .atom _, true, true, true => true
    | _, _, _, _ => false
  constId := fun _ _ => false

/-- `MLLConn.eqSpec` is dual-closed. -/
theorem dualClosed : DualClosedEqSpec not polarity eqSpec where
  assoc_dual := fun r h => by cases r <;> simp_all [eqSpec, polarity, negR]
  comm_dual := fun r h => by cases r <;> simp_all [eqSpec, polarity, negR]
  unit_dual := fun r u h => by cases r <;> cases u <;> simp_all [eqSpec, polarity, negR]
  constAssign_dual := fun v r w u h => by
    cases r <;> cases v <;> cases w <;> cases u <;> simp_all [eqSpec, polarity, negR]
  constId_dual := fun u v h => by cases h

/-- `SAMLLS` as a certified `SplittableSystem` (Example 3.3). -/
def splittable : SplittableSystem Bool MLLConn where
  negU := not
  negU_invol := Bool.not_not
  pol := polarity
  eqSpec := eqSpec
  dualClosed := dualClosed
  times := .tensor
  plus := .par
  unit1 := true
  unit0 := false
  times_strong := rfl
  times_dual := rfl
  unit0_eq := rfl
  unit1_of_times := rfl
  const_comp := fun u => by cases u <;> rfl
  plus_assoc := rfl
  plus_comm := rfl
  unit1_strong_self := fun r => by
    cases r with
    | tensor | par => exact Or.inr rfl
    | atom _ => exact Or.inl rfl

end MLLConn

/-- Units of subatomic `BVU` and `BV` (Examples 2.4 and 2.9). -/
inductive BVUnit where
  | bot
  | circ
  | one
  deriving DecidableEq, Repr, Inhabited

namespace BVUnit

/-- Negation on `BVUnit`: `bot <-> one`, `circ` self-dual. -/
def negU : BVUnit -> BVUnit | .bot => .one | .circ => .circ | .one => .bot

/-- `negU` is involutive on `BVUnit`. -/
theorem negU_invol (u : BVUnit) : negU (negU u) = u := by cases u <;> rfl

end BVUnit

/-- Connectives of subatomic `BVU` and `BV` (Examples 2.4 and 2.9), including the self-dual
non-commutative sequential connective `seq` (`triangleleft`). -/
inductive BVConn where
  | tensor
  | par
  | seq
  | atom (a : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace BVConn

/-- Negation on `BVConn`: `tensor <-> par`, `seq` and atoms self-dual. -/
def negR : BVConn -> BVConn
  | .tensor => .par
  | .par => .tensor
  | .seq => .seq
  | .atom a => .atom a

/-- Polarity assignment for `SABVU`/`SABV`: `tensor` strong, `par` weak, `seq` and atoms both. -/
def polarity : SAPolarity BVConn where
  negR := negR
  isStrong := fun | .par => false | _ => true
  isWeak := fun | .tensor => false | _ => true
  negR_invol := fun r => by cases r <;> rfl
  weak_eq_strong_neg := fun r => by cases r <;> rfl
  strong_or_weak := fun r => by cases r <;> simp
  selfDual_of_both := fun r hs hw => by cases r <;> simp_all [negR]

/-- Shared equational base for `SABVU` and `SABV` parameterized by constant identification
`constIdFn` (Example 2.9). -/
def mkEqSpec (constIdFn : BVUnit -> BVUnit -> Bool) : EqSpec BVUnit BVConn where
  isAssoc := fun | .tensor | .par | .seq => true | .atom _ => false
  isComm := fun | .tensor | .par => true | .seq | .atom _ => false
  unitOf := fun
    | .tensor => some .one
    | .par => some .bot
    | .seq => some .circ
    | .atom _ => none
  constAssign := fun v r w u =>
    match r, v, w, u with
    | .par, .bot, .one, .one | .par, .one, .bot, .one | .par, .circ, .circ, .one => true
    | .tensor, .one, .bot, .bot | .tensor, .bot, .one, .bot | .tensor, .circ, .circ, .bot => true
    | .seq, .bot, .bot, .bot | .seq, .one, .one, .one => true
    | .atom _, .bot, .bot, .bot | .atom _, .one, .one, .one => true
    | _, _, _, _ => false
  constId := constIdFn

/-- Dual closure of `mkEqSpec` whenever `constIdFn` is dual-closed. -/
theorem dualClosed (constIdFn : BVUnit -> BVUnit -> Bool)
    (hid : forall u v, constIdFn u v = true -> constIdFn u.negU v.negU = true) :
    DualClosedEqSpec BVUnit.negU polarity (mkEqSpec constIdFn) where
  assoc_dual := fun r h => by cases r <;> simp_all [mkEqSpec, polarity, negR]
  comm_dual := fun r h => by cases r <;> simp_all [mkEqSpec, polarity, negR]
  unit_dual := fun r u h => by
    cases r <;> cases u <;> simp_all [mkEqSpec, polarity, negR, BVUnit.negU]
  constAssign_dual := fun v r w u h => by
    cases r <;> cases v <;> cases w <;> cases u <;>
      simp_all [mkEqSpec, polarity, negR, BVUnit.negU]
  constId_dual := hid

/-- Shared `SplittableSystem` constructor parameterized by `constIdFn` (Example 3.3). -/
def mkSplittable (constIdFn : BVUnit -> BVUnit -> Bool)
    (hid : forall u v, constIdFn u v = true -> constIdFn u.negU v.negU = true) :
    SplittableSystem BVUnit BVConn where
  negU := BVUnit.negU
  negU_invol := BVUnit.negU_invol
  pol := polarity
  eqSpec := mkEqSpec constIdFn
  dualClosed := dualClosed constIdFn hid
  times := .tensor
  plus := .par
  unit1 := .one
  unit0 := .bot
  times_strong := rfl
  times_dual := rfl
  unit0_eq := rfl
  unit1_of_times := rfl
  const_comp := fun u => by cases u <;> rfl
  plus_assoc := rfl
  plus_comm := rfl
  unit1_strong_self := fun r => by
    cases r with
    | tensor | par => exact Or.inr rfl
    | seq | atom _ => exact Or.inl rfl

/-- `SABVU` as a certified `SplittableSystem` (Example 3.3, distinct units). -/
def sabvuSplittable : SplittableSystem BVUnit BVConn :=
  mkSplittable (fun _ _ => false) (fun _ _ h => by cases h)

/-- Constant identification predicate for `SABV`: `one = circ` and `bot = circ`. -/
def sabvConstId : BVUnit -> BVUnit -> Bool
  | .one, .circ | .bot, .circ => true
  | _, _ => false

/-- `SABV` as a certified `SplittableSystem` (Example 3.3, all three units identified). -/
def sabvSplittable : SplittableSystem BVUnit BVConn :=
  mkSplittable sabvConstId (fun u v h => by
    cases u <;> cases v <;> simp_all [sabvConstId, BVUnit.negU])

end BVConn

end PNP.AlerTubellaG17
