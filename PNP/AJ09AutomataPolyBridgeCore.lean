/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Nisan91NonCommABPCore
import PNP.NonCommutativeFormulaAndABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.RazShpilkaDeterministicNCPIT
import PNP.RS59FiniteAutomataCore

/-!
# Arvind–Joglekar (2009) Core: Automata Quotienting, Intersection, and Commutative Lift

This module formalizes the foundational automata-polynomial bridge from Sections 1–2 of
V. Arvind and Pushkar S. Joglekar, *Arithmetic Circuit Size, Identity Testing, and Finite
Automata* (*FCT* 2009 / *ECCC* `TR09-026`, 2009):

1. **Polynomial Quotient & Intersection Operators (`Section 1`, Definition 1):**
   - Defines `polyFilter`, `polyDivDFA` (`f div A`), `polyModDFA` (`f mod A`), `polyDivNFA`,
     `polyModNFA`, and the state-transition split `polySplitDFA`.
   - Proves exact coefficient formulas, the split identity `polyDivDFA A f + polyModDFA A f = f`,
     and multiplicative convolution splitting `polySplitDFA A a b (f * g)`.
2. **DFA Quotienting & Intersection for Circuits and Monotone Circuits (`Section 2`, Theorem 1(1,2)):**
   - Constructs `circuitSplitDFA A C divMode : NCCircuit F n` of size `1 + 2 * C.size * s ^ 3 + s`
     computing `polyDivDFA A C.evalOut` (`divMode = true`) or `polyModDFA A C.evalOut`
     (`divMode = false`) over any semiring `F`, preserving monotonicity (`IsMonotoneCircuit`).
3. **DFA Quotienting & Intersection for ABPs & Arbitrary-Field PIT (`Section 2`, Theorem 1(3), Corollary 1(1)):**
   - Constructs `abpFilterDFA A P divMode : HomogNCABP R n d (W * s)` and
     `ncabpFilterDFA A B divMode : NCABP F n d` (`totalSize = B.totalSize * s`).
   - Chains `abpFilterDFA` onto `RazShpilkaDeterministicNCPIT.razShpilkaZeroTest` to decide
     `polyModDFA A P.evalFormal = 0` and `polyDivDFA A P.evalFormal = 0` over any field `F`.
4. **Commutative Automata & Commutative Lift (`Section 2`, Definition 3, Theorem 2):**
   - Defines `IsCommutativeDFA` (acceptance invariant under word permutations) and commutative
     filtration `mvPolyDivDFA` / `mvPolyModDFA` in `MvPolynomial (Fin n) F`.
   - Proves `abelianize` commutes with `polyDivDFA` and `polyModDFA` for every commutative DFA,
     lifting both circuit and ABP constructions to commutative circuits and ABPs.
-/

set_option autoImplicit false

namespace PNP.AJ09AutomataPolyBridgeCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Polynomial Quotient and Intersection by Finite Automata -/

section PolyFilter

/-- Filters the monomials of `f : NCPoly F n` by a decidable predicate `P : List (Fin n) → Prop`,
retaining `c_w · w` iff `P w` holds. -/
noncomputable def polyFilter {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (f : Nisan91NonCommABPCore.NCPoly F n) : Nisan91NonCommABPCore.NCPoly F n :=
  ∑ m ∈ f.coeff.support, if P m.toList then MonoidAlgebra.single m (f.coeff m) else 0

/-- Coefficient of word `w` in `polyFilter P f` equals `ncCoeff w f` when `P w` holds, else `0`. -/
@[simp]
theorem ncCoeff_polyFilter {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (f : Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (polyFilter P f) = if P w then ncCoeff w f else 0 := by
  classical
  unfold polyFilter
  rw [ncCoeff_sum]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · by_cases hP : P w
      · simp [ncCoeff, hP]
      · simp [ncCoeff, hP]
    · intro m _ hne
      by_cases hPm : P m.toList
      · simp [ncCoeff, hPm, Ne.symm hne]
      · simp [hPm]
    · intro hnot; exact absurd hmem hnot
  · have hzero : ncCoeff w f = 0 := by
      simpa [ncCoeff, Finsupp.mem_support_iff] using hmem
    rw [hzero]
    simp only [ite_self]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : m ≠ FreeMonoid.ofList w := by
      intro heq; subst heq; exact hmem hm
    by_cases hPm : P m.toList
    · simp [ncCoeff, hPm, Ne.symm hne]
    · simp [hPm]

/-- `polyFilter` is additive in the polynomial. -/
theorem polyFilter_add {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (f g : Nisan91NonCommABPCore.NCPoly F n) :
    polyFilter P (f + g) = polyFilter P f + polyFilter P g := by
  apply ncCoeff_ext
  intro w
  simp only [ncCoeff_add, ncCoeff_polyFilter]
  split_ifs <;> simp

/-- `polyFilter` sends `0` to `0`. -/
@[simp]
theorem polyFilter_zero {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P] :
    polyFilter P (0 : Nisan91NonCommABPCore.NCPoly F n) = 0 := by
  apply ncCoeff_ext
  intro w
  simp

/-- `polyFilter` commutes with scalar multiplication. -/
theorem polyFilter_smul {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (c : F) (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyFilter P (c • f) = c • polyFilter P f := by
  apply ncCoeff_ext
  intro w
  simp only [ncCoeff_smul, ncCoeff_polyFilter]
  split_ifs <;> simp

/-- `polyFilter` on a constant polynomial `ncConst c`. -/
theorem polyFilter_ncConst {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P] (c : F) :
    polyFilter P (ncConst c : Nisan91NonCommABPCore.NCPoly F n) =
      if P [] then ncConst c else 0 := by
  apply ncCoeff_ext
  intro w
  simp only [ncCoeff_polyFilter, ncCoeff_ncConst]
  by_cases hw : w = []
  · subst hw
    by_cases hP : P [] <;> simp [hP]
  · by_cases hP : P [] <;> simp [hP, hw]

/-- `polyFilter` on a variable `ncVar F i`. -/
theorem polyFilter_ncVar {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P] (i : Fin n) :
    polyFilter P (ncVar F i) = if P [i] then ncVar F i else 0 := by
  apply ncCoeff_ext
  intro w
  simp only [ncCoeff_polyFilter, ncCoeff_ncVar]
  by_cases hw : w = [i]
  · subst hw
    by_cases hP : P [i] <;> simp [hP]
  · by_cases hP : P [i] <;> simp [hP, hw]

/-- Complementary predicates partition `f` into two disjoint filtered parts. -/
theorem polyFilter_add_not {F : Type*} [Semiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyFilter P f + polyFilter (fun w => ¬ P w) f = f := by
  apply ncCoeff_ext
  intro w
  simp only [ncCoeff_add, ncCoeff_polyFilter]
  by_cases hP : P w <;> simp [hP]

/-- Polynomial intersection `f (div A)` with a DFA `A` (Definition 1). -/
noncomputable def polyDivDFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    Nisan91NonCommABPCore.NCPoly F n :=
  polyFilter A.accepts f

/-- Polynomial quotient `f (mod A)` by a DFA `A` (Definition 1). -/
noncomputable def polyModDFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    Nisan91NonCommABPCore.NCPoly F n :=
  polyFilter (fun w => ¬ A.accepts w) f

/-- Coefficient characterization of `polyDivDFA`. -/
@[simp]
theorem ncCoeff_polyDivDFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (polyDivDFA A f) = if A.accepts w then ncCoeff w f else 0 :=
  ncCoeff_polyFilter A.accepts f w

/-- Coefficient characterization of `polyModDFA`. -/
@[simp]
theorem ncCoeff_polyModDFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (polyModDFA A f) = if ¬ A.accepts w then ncCoeff w f else 0 :=
  ncCoeff_polyFilter (fun w => ¬ A.accepts w) f w

/-- Any DFA splits `f` as `f (div A) + f (mod A) = f` (Definition 1). -/
theorem polyDivDFA_add_polyModDFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyDivDFA A f + polyModDFA A f = f :=
  polyFilter_add_not A.accepts f

/-- Polynomial intersection `f (div N)` with an NFA `N` (Definition 1). -/
noncomputable def polyDivNFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (N : RS59NFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    Nisan91NonCommABPCore.NCPoly F n :=
  letI : DecidablePred N.accepts := Classical.decPred N.accepts
  polyFilter N.accepts f

/-- Polynomial quotient `f (mod N)` by an NFA `N` (Definition 1). -/
noncomputable def polyModNFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (N : RS59NFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    Nisan91NonCommABPCore.NCPoly F n :=
  letI : DecidablePred (fun w => ¬ N.accepts w) := Classical.decPred _
  polyFilter (fun w => ¬ N.accepts w) f

/-- Coefficient characterization of `polyDivNFA`. -/
@[simp]
theorem ncCoeff_polyDivNFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (N : RS59NFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (polyDivNFA N f) =
      letI : Decidable (N.accepts w) := Classical.propDecidable _
      if N.accepts w then ncCoeff w f else 0 := by
  classical
  unfold polyDivNFA
  convert ncCoeff_polyFilter N.accepts f w

/-- Coefficient characterization of `polyModNFA`. -/
@[simp]
theorem ncCoeff_polyModNFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (N : RS59NFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) (w : List (Fin n)) :
    ncCoeff w (polyModNFA N f) =
      letI : Decidable (N.accepts w) := Classical.propDecidable _
      if ¬ N.accepts w then ncCoeff w f else 0 := by
  classical
  unfold polyModNFA
  convert ncCoeff_polyFilter (fun w => ¬ N.accepts w) f w

/-- Any NFA splits `f` as `f (div N) + f (mod N) = f` (Definition 1). -/
theorem polyDivNFA_add_polyModNFA {F : Type*} {Q : Type} [Semiring F] {n : Nat}
    (N : RS59NFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyDivNFA N f + polyModNFA N f = f := by
  apply ncCoeff_ext
  intro w
  classical
  simp only [ncCoeff_add, ncCoeff_polyDivNFA, ncCoeff_polyModNFA]
  by_cases hN : N.accepts w <;> simp [hN]

/-- State-transition split `f^{a,b}` retaining terms of `f` on words sending `a` to `b` in `A`. -/
noncomputable def polySplitDFA {F : Type*} {Q : Type} [Semiring F] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (f : Nisan91NonCommABPCore.NCPoly F n) :
    Nisan91NonCommABPCore.NCPoly F n :=
  polyFilter (fun w => A.evalFrom a w = b) f

/-- Coefficient of `w` in `polySplitDFA A a b f`. -/
@[simp]
theorem ncCoeff_polySplitDFA {F : Type*} {Q : Type} [Semiring F] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (f : Nisan91NonCommABPCore.NCPoly F n)
    (w : List (Fin n)) :
    ncCoeff w (polySplitDFA A a b f) =
      if A.evalFrom a w = b then ncCoeff w f else 0 :=
  ncCoeff_polyFilter (fun w => A.evalFrom a w = b) f w

/-- `polySplitDFA` on `ncConst c`. -/
theorem polySplitDFA_ncConst {F : Type*} {Q : Type} [Semiring F] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (c : F) :
    polySplitDFA A a b (ncConst c : Nisan91NonCommABPCore.NCPoly F n) =
      if a = b then ncConst c else 0 := by
  unfold polySplitDFA
  rw [polyFilter_ncConst]
  by_cases h : a = b <;> simp [RS59DFA.evalFrom_nil, h]

/-- `polySplitDFA` on `ncVar F i`. -/
theorem polySplitDFA_ncVar {F : Type*} {Q : Type} [Semiring F] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (i : Fin n) :
    polySplitDFA A a b (ncVar F i) = if A.step a i = b then ncVar F i else 0 := by
  unfold polySplitDFA
  rw [polyFilter_ncVar]
  by_cases h : A.step a i = b <;> simp [RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, h]

/-- `polySplitDFA` distributes over addition. -/
theorem polySplitDFA_add {F : Type*} {Q : Type} [Semiring F] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (f g : Nisan91NonCommABPCore.NCPoly F n) :
    polySplitDFA A a b (f + g) = polySplitDFA A a b f + polySplitDFA A a b g :=
  polyFilter_add (fun w => A.evalFrom a w = b) f g

/-- `polySplitDFA` convolution identity at multiplication gates:
`(f * g)^{a, b} = ∑ c, f^{a, c} * g^{c, b}` (Arvind–Joglekar 2009, Theorem 1). -/
theorem polySplitDFA_mul {F : Type*} {Q : Type} [Semiring F] [Fintype Q] [DecidableEq Q] {n : Nat}
    (A : RS59DFA Q (Fin n)) (a b : Q) (f g : Nisan91NonCommABPCore.NCPoly F n) :
    polySplitDFA A a b (f * g) =
      ∑ c : Q, polySplitDFA A a c f * polySplitDFA A c b g := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_polySplitDFA, ncCoeff_sum, ncCoeff_mul]
  have hterm : ∀ c : Q,
      ncCoeff w (polySplitDFA A a c f * polySplitDFA A c b g) =
        ∑ k : Fin (w.length + 1),
          (if A.evalFrom a (w.take k.val) = c then ncCoeff (w.take k.val) f else 0) *
          (if A.evalFrom c (w.drop k.val) = b then ncCoeff (w.drop k.val) g else 0) := by
    intro c
    rw [ncCoeff_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ncCoeff_polySplitDFA]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  by_cases hw : A.evalFrom a w = b
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : A.evalFrom (A.evalFrom a (w.take k.val)) (w.drop k.val) = b := by
      rw [← RS59DFA.evalFrom_append, List.take_append_drop]
      exact hw
    rw [Finset.sum_eq_single (A.evalFrom a (w.take k.val))]
    · simp [hsplit]
    · intro c _ hc
      simp [Ne.symm hc]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hw, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc1 : A.evalFrom a (w.take k.val) = c
    · subst hc1
      have hne : A.evalFrom (A.evalFrom a (w.take k.val)) (w.drop k.val) ≠ b := by
        rw [← RS59DFA.evalFrom_append, List.take_append_drop]
        exact hw
      simp [hne]
    · simp [hc1]

/-- `f (div A)` is the sum of `polySplitDFA A A.start b f` over accepting states `b`. -/
theorem polyDivDFA_eq_sum_polySplitDFA {F : Type*} {Q : Type} [Semiring F] [Fintype Q] [DecidableEq Q]
    {n : Nat} (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyDivDFA A f = ∑ b : Q, if A.accept b then polySplitDFA A A.start b f else 0 := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_polyDivDFA, ncCoeff_sum]
  have hsingle : ∀ b : Q,
      ncCoeff w (if A.accept b then polySplitDFA A A.start b f else 0) =
        if A.accept b then if A.evalFrom A.start w = b then ncCoeff w f else 0 else 0 := by
    intro b
    by_cases hA : A.accept b <;> simp [hA]
  simp_rw [hsingle]
  rw [Finset.sum_eq_single (A.evalFrom A.start w)]
  · by_cases hacc : A.accept (A.evalFrom A.start w) = true
    · simp [RS59DFA.accepts, RS59DFA.eval, hacc]
    · simp [RS59DFA.accepts, RS59DFA.eval, hacc]
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `f (mod A)` is the sum of `polySplitDFA A A.start b f` over rejecting states `b`. -/
theorem polyModDFA_eq_sum_polySplitDFA {F : Type*} {Q : Type} [Semiring F] [Fintype Q] [DecidableEq Q]
    {n : Nat} (A : RS59DFA Q (Fin n)) (f : Nisan91NonCommABPCore.NCPoly F n) :
    polyModDFA A f = ∑ b : Q, if !A.accept b then polySplitDFA A A.start b f else 0 := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_polyModDFA, ncCoeff_sum]
  have hsingle : ∀ b : Q,
      ncCoeff w (if !A.accept b then polySplitDFA A A.start b f else 0) =
        if !A.accept b then if A.evalFrom A.start w = b then ncCoeff w f else 0 else 0 := by
    intro b
    by_cases hA : (!A.accept b) = true <;> simp [hA]
  simp_rw [hsingle]
  rw [Finset.sum_eq_single (A.evalFrom A.start w)]
  · by_cases hacc : A.accept (A.evalFrom A.start w) = true <;>
      simp [RS59DFA.accepts, RS59DFA.eval, hacc]
  · intro b _ hne
    simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end PolyFilter

/-! ## Section 2: DFA Circuit Splitting & Monotonicity Preservation (Theorem 1(1, 2)) -/

section CircuitSplit

/-- A circuit `C : NCCircuit F n` is monotone relative to an ordered semiring if every
constant leaf is nonnegative. -/
def IsMonotoneCircuit {F : Type*} [Preorder F] [Zero F] {n : Nat}
    (C : NCCircuit F n) : Prop :=
  ∀ v : Fin C.size, match C.gate v with
    | .const c => 0 ≤ c
    | _ => True

-- Slot width `2 * s` for each `(gate, a, b)` block in `circuitSplitDFA`.
private def splitSlotWidth (s : Nat) : Nat := 2 * s

-- Base gate index of `(v, a, b)` inside `circuitSplitDFA` (offset `1` reserves index `0` for `0`).
private def splitBase (s v a b : Nat) : Nat :=
  1 + (v * (s * s) + (a * s + b)) * splitSlotWidth s

-- Final output gate index of block `(v, a, b)` in `circuitSplitDFA`.
private def splitOutIdx (s v a b : Nat) : Nat :=
  splitBase s v a b + (2 * s - 1)

-- Product slot `c < s` inside block `(v, a, b)`.
private def splitProdIdx (s v a b c : Nat) : Nat :=
  splitBase s v a b + c

-- Running-sum slot `s + c` inside block `(v, a, b)`.
private def splitSumIdx (s v a b c : Nat) : Nat :=
  splitBase s v a b + (s + c)

-- Final accumulation gate index for accepting/rejecting states `b < s`.
private def splitFinalIdx {F : Type*} {n : Nat} (C : NCCircuit F n) (s b : Nat) : Nat :=
  1 + C.size * (s * s) * splitSlotWidth s + b

private theorem splitBase_lt_final {F : Type*} {n : Nat} (C : NCCircuit F n)
    {s v a b : Nat} (hv : v < C.size) (ha : a < s) (hb : b < s) :
    splitBase s v a b + splitSlotWidth s ≤ 1 + C.size * (s * s) * splitSlotWidth s := by
  have hab : a * s + b < s * s := by nlinarith
  have h1 : v * (s * s) + (a * s + b) + 1 ≤ C.size * (s * s) := by nlinarith
  unfold splitBase
  have h2 : (v * (s * s) + (a * s + b)) * splitSlotWidth s + splitSlotWidth s =
      (v * (s * s) + (a * s + b) + 1) * splitSlotWidth s := by ring
  have h3 : (v * (s * s) + (a * s + b) + 1) * splitSlotWidth s ≤
      C.size * (s * s) * splitSlotWidth s :=
    Nat.mul_le_mul_right _ h1
  omega

private theorem splitOutIdx_lt_splitBase_of_lt {s v₁ v₂ a₁ b₁ a₂ b₂ : Nat}
    (hv : v₁ < v₂) (ha₁ : a₁ < s) (hb₁ : b₁ < s) :
    splitOutIdx s v₁ a₁ b₁ < splitBase s v₂ a₂ b₂ := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hab₁ : a₁ * s + b₁ < s * s := by nlinarith
  have hvle : v₁ * (s * s) + (a₁ * s + b₁) + 1 ≤ v₂ * (s * s) + (a₂ * s + b₂) := by
    have h1 : v₁ * (s * s) + s * s ≤ v₂ * (s * s) := by nlinarith
    omega
  unfold splitOutIdx splitBase splitSlotWidth
  have hmul : (v₁ * (s * s) + (a₁ * s + b₁) + 1) * (2 * s) ≤
      (v₂ * (s * s) + (a₂ * s + b₂)) * (2 * s) :=
    Nat.mul_le_mul_right _ hvle
  have hadd : (v₁ * (s * s) + (a₁ * s + b₁)) * (2 * s) + 2 * s =
      (v₁ * (s * s) + (a₁ * s + b₁) + 1) * (2 * s) := by ring
  omega

private theorem splitOutIdx_lt_splitFinal {F : Type*} {n : Nat} (C : NCCircuit F n)
    {s v a b k : Nat} (hv : v < C.size) (ha : a < s) (hb : b < s) :
    splitOutIdx s v a b < splitFinalIdx C s k := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hle := splitBase_lt_final C hv ha hb
  unfold splitOutIdx splitFinalIdx splitSlotWidth at *
  omega

private theorem splitOutIdx_eq_splitSumIdx {s v a b : Nat} (hs : 0 < s) :
    splitOutIdx s v a b = splitSumIdx s v a b (s - 1) := by
  unfold splitOutIdx splitSumIdx
  omega

private def splitBodyGate {F : Type*} [Zero F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n)
    (v a b r idx : Nat) (hv : v < C.size) (ha : a < s) (hb : b < s)
    (hr_lt : r < splitSlotWidth s) (hidx_eq : splitBase s v a b + r = idx) :
    NCGate F n idx :=
  match C.gate ⟨v, hv⟩ with
  | .const c =>
      if r = 2 * s - 1 then .const (if a = b then c else 0) else .const 0
  | .var i =>
      if r = 2 * s - 1 then
        if (A.step ⟨a, ha⟩ i).val = b then .var i else .const 0
      else .const 0
  | .add g₁ g₂ =>
      if r = 2 * s - 1 then
        .add
          ⟨splitOutIdx s g₁.val a b, by
            have hlt := splitOutIdx_lt_splitBase_of_lt g₁.isLt ha hb (a₂ := a) (b₂ := b)
            exact Nat.lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
          ⟨splitOutIdx s g₂.val a b, by
            have hlt := splitOutIdx_lt_splitBase_of_lt g₂.isLt ha hb (a₂ := a) (b₂ := b)
            exact Nat.lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
      else .const 0
  | .mul g₁ g₂ =>
      if hrc : r < s then
        .mul
          ⟨splitOutIdx s g₁.val a r, by
            have hlt := splitOutIdx_lt_splitBase_of_lt g₁.isLt ha hrc (a₂ := a) (b₂ := b)
            exact Nat.lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
          ⟨splitOutIdx s g₂.val r b, by
            have hlt := splitOutIdx_lt_splitBase_of_lt g₂.isLt hrc hb (a₂ := a) (b₂ := b)
            exact Nat.lt_of_lt_of_le hlt (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
      else
        let c := r - s
        if hc0 : c = 0 then
          .add ⟨0, by rw [← hidx_eq]; unfold splitBase; omega⟩
            ⟨splitProdIdx s v a b 0, by
              have hc' : r = s := by dsimp only [c] at hc0; omega
              have hlt : splitProdIdx s v a b 0 < splitBase s v a b + r := by
                unfold splitProdIdx
                have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
                omega
              exact hlt.trans_eq hidx_eq⟩
        else
          .add
            ⟨splitSumIdx s v a b (c - 1), by
              have hlt_c : c < s := by
                dsimp only [c]; unfold splitSlotWidth at hr_lt; omega
              have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
              have hlt : splitSumIdx s v a b (c - 1) < splitBase s v a b + r := by
                unfold splitSumIdx
                have hrc : s + (c - 1) < r := by dsimp only [c] at *; omega
                exact Nat.add_lt_add_left hrc _
              exact hlt.trans_eq hidx_eq⟩
            ⟨splitProdIdx s v a b c, by
              have hlt_c : c < s := by
                dsimp only [c]; unfold splitSlotWidth at hr_lt; omega
              have hlt : splitProdIdx s v a b c < splitBase s v a b + r := by
                unfold splitProdIdx
                have hcr : c < r := by dsimp only [c] at *; omega
                exact Nat.add_lt_add_left hcr _
              exact hlt.trans_eq hidx_eq⟩

private theorem splitBodyGate_congr {F : Type*} [Zero F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n)
    {v₁ v₂ a₁ a₂ b₁ b₂ r₁ r₂ idx : Nat}
    (hv₁ : v₁ < C.size) (hv₂ : v₂ < C.size)
    (ha₁ : a₁ < s) (ha₂ : a₂ < s) (hb₁ : b₁ < s) (hb₂ : b₂ < s)
    (hr₁ : r₁ < splitSlotWidth s) (hr₂ : r₂ < splitSlotWidth s)
    (h₁ : splitBase s v₁ a₁ b₁ + r₁ = idx) (h₂ : splitBase s v₂ a₂ b₂ + r₂ = idx)
    (hv : v₁ = v₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (hr : r₁ = r₂) :
    splitBodyGate A C v₁ a₁ b₁ r₁ idx hv₁ ha₁ hb₁ hr₁ h₁ =
      splitBodyGate A C v₂ a₂ b₂ r₂ idx hv₂ ha₂ hb₂ hr₂ h₂ := by
  subst hv ha hb hr; rfl

/-- Constructive DFA intersection/quotient compiler `circuitSplitDFA` (Theorem 1(1, 2)):
given a finite DFA `A : RS59DFA (Fin s) (Fin n)` and circuit `C : NCCircuit F n`, builds a
circuit of size `1 + 2 * C.size * s ^ 3 + s` computing `polyDivDFA A C.evalOut` (`divMode = true`)
or `polyModDFA A C.evalOut` (`divMode = false`). -/
def circuitSplitDFA {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool) : NCCircuit F n where
  size := 1 + C.size * (s * s) * splitSlotWidth s + s
  gate := fun ⟨idx, hidx⟩ =>
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if h0 : idx = 0 then
      .const 0
    else if hbody : idx < 1 + C.size * (s * s) * splitSlotWidth s then
      let off := idx - 1
      let sw := splitSlotWidth s
      have hsw : 0 < sw := by dsimp only [sw]; unfold splitSlotWidth; omega
      let block := off / sw
      let r := off % sw
      let v := block / (s * s)
      let ab := block % (s * s)
      let a := ab / s
      let b := ab % s
      have hblock_lt : block < C.size * (s * s) := by
        have hoff : off < C.size * (s * s) * sw := by
          dsimp only [off, sw]; unfold splitSlotWidth at *; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff)
      have hv_lt : v < C.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hblock_lt)
      have hab_lt : ab < s * s := Nat.mod_lt _ (Nat.mul_pos hs hs)
      have ha_lt : a < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hab_lt)
      have hb_lt : b < s := Nat.mod_lt _ hs
      have hr_lt : r < sw := Nat.mod_lt _ hsw
      have hbase_eq : splitBase s v a b = 1 + block * sw := by
        unfold splitBase
        have h1 : a * s + b = ab := by
          have := Nat.div_add_mod ab s
          rw [Nat.mul_comm] at this
          exact this
        have h2 : v * (s * s) + ab = block := by
          have := Nat.div_add_mod block (s * s)
          rw [Nat.mul_comm] at this
          exact this
        rw [h1, h2]
      have hidx_eq : splitBase s v a b + r = idx := by
        rw [hbase_eq]
        have hdiv : block * sw + r = off := by
          have := Nat.div_add_mod off sw
          rw [Nat.mul_comm] at this
          exact this
        dsimp only [off] at hdiv
        omega
      splitBodyGate A C v a b r idx hv_lt ha_lt hb_lt hr_lt hidx_eq
    else
      let b := idx - (1 + C.size * (s * s) * splitSlotWidth s)
      have hb_lt : b < s := by dsimp only [b]; omega
      let termIdx : Nat :=
        if A.accept ⟨b, hb_lt⟩ == divMode then splitOutIdx s C.out.val A.start.val b else 0
      have hterm_lt : termIdx < idx := by
        dsimp only [termIdx]
        split_ifs
        · have h1 := splitOutIdx_lt_splitFinal C C.out.isLt (a := A.start.val) A.start.isLt hb_lt (k := b)
          unfold splitFinalIdx at h1
          have hb_le : 1 + C.size * (s * s) * splitSlotWidth s + b = idx := by
            dsimp only [b]; omega
          exact h1.trans_eq hb_le
        · exact Nat.pos_of_ne_zero h0
      if hb0 : b = 0 then
        .add ⟨0, Nat.pos_of_ne_zero h0⟩ ⟨termIdx, hterm_lt⟩
      else
        .add
          ⟨splitFinalIdx C s (b - 1), by
            unfold splitFinalIdx
            have hb_le : 1 + C.size * (s * s) * splitSlotWidth s + b = idx := by
              dsimp only [b]; omega
            have hblt : 1 + C.size * (s * s) * splitSlotWidth s + (b - 1) <
                1 + C.size * (s * s) * splitSlotWidth s + b := by
              have : 0 < b := Nat.pos_of_ne_zero hb0
              omega
            exact hblt.trans_eq hb_le⟩
          ⟨termIdx, hterm_lt⟩
  out := ⟨splitFinalIdx C s (s - 1), by
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    unfold splitFinalIdx; omega⟩

/-- Explicit size bound for `circuitSplitDFA`: `size ≤ 1 + 2 * C.size * s ^ 3 + s`. -/
theorem circuitSplitDFA_size_le {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool) :
    (circuitSplitDFA A C divMode).size ≤ 1 + 2 * C.size * s ^ 3 + s := by
  simp only [circuitSplitDFA, splitSlotWidth]
  have heq : C.size * (s * s) * (2 * s) = 2 * C.size * s ^ 3 := by ring
  omega

/-- `circuitSplitDFA` preserves monotonicity (`Theorem 1(2)`). -/
theorem circuitSplitDFA_monotone {F : Type*} [Semiring F] [Preorder F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool)
    (hmono : IsMonotoneCircuit C) :
    IsMonotoneCircuit (circuitSplitDFA A C divMode) := by
  intro ⟨idx, hidx⟩
  dsimp only [circuitSplitDFA]
  by_cases h0 : idx = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hbody : idx < 1 + C.size * (s * s) * splitSlotWidth s
    · simp only [hbody, ↓reduceDIte]
      unfold splitBodyGate
      have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
      have hsw : 0 < splitSlotWidth s := by unfold splitSlotWidth; omega
      have hoff : idx - 1 < C.size * (s * s) * splitSlotWidth s := by omega
      have hbl : (idx - 1) / splitSlotWidth s < C.size * (s * s) :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff)
      have hv_lt : ((idx - 1) / splitSlotWidth s) / (s * s) < C.size :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hbl)
      have hgate := hmono ⟨((idx - 1) / splitSlotWidth s) / (s * s), hv_lt⟩
      cases hg : C.gate ⟨((idx - 1) / splitSlotWidth s) / (s * s), hv_lt⟩ with
      | const c =>
          simp only [hg] at hgate
          dsimp only
          split_ifs
          · exact hgate
          · exact le_refl 0
          · exact le_refl 0
      | var i =>
          dsimp only
          split_ifs <;> first | exact le_refl 0 | exact True.intro
      | add g₁ g₂ =>
          dsimp only
          split_ifs <;> first | exact le_refl 0 | exact True.intro
      | mul g₁ g₂ =>
          dsimp only
          split_ifs <;> exact True.intro
    · simp only [hbody, ↓reduceDIte]
      split_ifs <;> exact True.intro

-- Helper evaluating gate `0` of `circuitSplitDFA`.
private theorem circuitSplitDFA_evalGate_zero {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool) :
    (circuitSplitDFA A C divMode).evalGate ⟨0, by simp only [circuitSplitDFA]; omega⟩ = 0 := by
  have hgate : (circuitSplitDFA A C divMode).gate
      ⟨0, by simp only [circuitSplitDFA]; omega⟩ = .const 0 := by
    simp [circuitSplitDFA]
  rw [NCCircuit.evalGate_const _ _ _ hgate, ncConst]
  apply ncCoeff_ext; simp

-- Decomposes a valid block-slot index `splitBase s v a b + r` back to `(v, a, b, r)`.
private theorem circuitSplitDFA_block_gate {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool)
    {v a b r : Nat} (hv : v < C.size) (ha : a < s) (hb : b < s) (hr : r < splitSlotWidth s) :
    let idx := splitBase s v a b + r
    have hidx : idx < (circuitSplitDFA A C divMode).size := by
      have hle := splitBase_lt_final C hv ha hb
      simp only [circuitSplitDFA]; omega
    (circuitSplitDFA A C divMode).gate ⟨idx, hidx⟩ =
      splitBodyGate A C v a b r idx hv ha hb hr rfl := by
  intro idx hidx
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  have h0 : idx ≠ 0 := by dsimp only [idx]; unfold splitBase; omega
  have hbody : idx < 1 + C.size * (s * s) * splitSlotWidth s := by
    have hle := splitBase_lt_final C hv ha hb
    dsimp only [idx]; omega
  have hoff : idx - 1 = (v * (s * s) + (a * s + b)) * splitSlotWidth s + r := by
    dsimp only [idx]; unfold splitBase; omega
  have hsw : 0 < splitSlotWidth s := by unfold splitSlotWidth; omega
  have hblock : (idx - 1) / splitSlotWidth s = v * (s * s) + (a * s + b) := by
    rw [hoff, Nat.mul_comm _ (splitSlotWidth s), Nat.mul_add_div hsw,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_eq : (idx - 1) % splitSlotWidth s = r := by
    rw [hoff, Nat.mul_comm _ (splitSlotWidth s), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hab_lt : a * s + b < s * s := by nlinarith
  have hv_eq : ((idx - 1) / splitSlotWidth s) / (s * s) = v := by
    rw [hblock, Nat.mul_comm v (s * s), Nat.mul_add_div (Nat.mul_pos hs hs),
      Nat.div_eq_of_lt hab_lt, Nat.add_zero]
  have hab_eq : ((idx - 1) / splitSlotWidth s) % (s * s) = a * s + b := by
    rw [hblock, Nat.mul_comm v (s * s), Nat.mul_add_mod, Nat.mod_eq_of_lt hab_lt]
  have ha_eq : (((idx - 1) / splitSlotWidth s) % (s * s)) / s = a := by
    rw [hab_eq, Nat.mul_comm a s, Nat.mul_add_div hs, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hb_eq : (((idx - 1) / splitSlotWidth s) % (s * s)) % s = b := by
    rw [hab_eq, Nat.mul_comm a s, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [circuitSplitDFA, h0, ↓reduceDIte, hbody]
  exact splitBodyGate_congr A C _ hv _ ha _ hb _ hr _ rfl hv_eq ha_eq hb_eq hr_eq

private theorem circuitSplitDFA_block_gate_idx {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool)
    {v a b r : Nat} (idx : Nat) (hv : v < C.size) (ha : a < s) (hb : b < s)
    (hr : r < splitSlotWidth s) (hidx_eq : splitBase s v a b + r = idx) :
    have hidx : idx < (circuitSplitDFA A C divMode).size := by
      have hle := splitBase_lt_final C hv ha hb
      simp only [circuitSplitDFA]; omega
    (circuitSplitDFA A C divMode).gate ⟨idx, hidx⟩ =
      splitBodyGate A C v a b r idx hv ha hb hr hidx_eq := by
  subst hidx_eq
  exact circuitSplitDFA_block_gate A C divMode hv ha hb hr

private theorem evalGate_fin_eq {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (i j : Nat) (hi : i < C.size) (hj : j < C.size) (h : i = j) :
    C.evalGate ⟨i, hi⟩ = C.evalGate ⟨j, hj⟩ := by
  subst h; rfl

-- Correctness of every internal gate `splitOutIdx s v a b` in `circuitSplitDFA`.
private theorem circuitSplitDFA_evalGate_out {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool) :
    ∀ (v : Nat) (hv : v < C.size) (a b : Fin s),
      (circuitSplitDFA A C divMode).evalGate
        ⟨splitOutIdx s v a.val b.val, by
          have := splitOutIdx_lt_splitFinal C hv (a := a.val) a.isLt b.isLt (k := 0)
          unfold splitFinalIdx at this; simp only [circuitSplitDFA]; omega⟩ =
        polySplitDFA A a b (C.evalGate ⟨v, hv⟩) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv a b
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    have hsw_last : 2 * s - 1 < splitSlotWidth s := by unfold splitSlotWidth; omega
    have hgate := circuitSplitDFA_block_gate_idx A C divMode (splitOutIdx s v a.val b.val)
      hv a.isLt b.isLt hsw_last (by rfl)
    unfold splitBodyGate at hgate
    cases hCg : C.gate ⟨v, hv⟩ with
    | const c =>
      rw [C.evalGate_const ⟨v, hv⟩ c hCg, polySplitDFA_ncConst]
      simp only [hCg, ↓reduceIte] at hgate
      rw [(circuitSplitDFA A C divMode).evalGate_const _ _ hgate]
      by_cases hab : a = b
      · subst hab; simp
      · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp only [hab, ↓reduceIte, habv, ncConst]
        apply ncCoeff_ext; simp
    | var i =>
      rw [C.evalGate_var ⟨v, hv⟩ i hCg, polySplitDFA_ncVar]
      simp only [hCg, ↓reduceIte] at hgate
      by_cases hstep : A.step a i = b
      · have hstepv : (A.step ⟨a.val, a.isLt⟩ i).val = b.val := by
          simpa using congrArg Fin.val hstep
        simp only [hstepv, ↓reduceIte] at hgate
        rw [(circuitSplitDFA A C divMode).evalGate_var _ _ hgate]
        simp [hstep]
      · have hstepv : (A.step ⟨a.val, a.isLt⟩ i).val ≠ b.val := by
          intro h; apply hstep; apply Fin.ext; simpa using h
        simp only [hstepv, ↓reduceIte] at hgate
        rw [(circuitSplitDFA A C divMode).evalGate_const _ _ hgate]
        simp [hstep, ncConst]
        apply ncCoeff_ext; simp
    | add g₁ g₂ =>
      rw [C.evalGate_add ⟨v, hv⟩ g₁ g₂ hCg, polySplitDFA_add]
      simp only [hCg, ↓reduceIte] at hgate
      have hg₁ := ih g₁.val g₁.isLt (Nat.lt_trans g₁.isLt hv) a b
      have hg₂ := ih g₂.val g₂.isLt (Nat.lt_trans g₂.isLt hv) a b
      rw [(circuitSplitDFA A C divMode).evalGate_add _ _ _ hgate]
      exact congrArg₂ (· + ·) hg₁ hg₂
    | mul g₁ g₂ =>
      rw [C.evalGate_mul ⟨v, hv⟩ g₁ g₂ hCg, polySplitDFA_mul]
      have hprod : ∀ c : Fin s,
          (circuitSplitDFA A C divMode).evalGate
            ⟨splitProdIdx s v a.val b.val c.val, by
              simp only [circuitSplitDFA]
              have hle := splitBase_lt_final C hv a.isLt b.isLt
              unfold splitProdIdx splitSlotWidth at *; omega⟩ =
            polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
              polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) := by
        intro c
        have hpc := circuitSplitDFA_block_gate_idx A C divMode (splitProdIdx s v a.val b.val c.val)
          hv a.isLt b.isLt (by unfold splitSlotWidth; omega : c.val < splitSlotWidth s) (by rfl)
        unfold splitBodyGate at hpc
        simp only [hCg, c.isLt, ↓reduceDIte] at hpc
        rw [(circuitSplitDFA A C divMode).evalGate_mul _ _ _ hpc]
        have hg₁ := ih g₁.val g₁.isLt (Nat.lt_trans g₁.isLt hv) a c
        have hg₂ := ih g₂.val g₂.isLt (Nat.lt_trans g₂.isLt hv) c b
        exact congrArg₂ (· * ·) hg₁ hg₂
      have hsum : ∀ (k : Nat) (hk : k < s),
          (circuitSplitDFA A C divMode).evalGate
            ⟨splitSumIdx s v a.val b.val k, by
              simp only [circuitSplitDFA]
              have hle := splitBase_lt_final C hv a.isLt b.isLt
              unfold splitSumIdx splitSlotWidth at *; omega⟩ =
            ∑ c : Fin s, if c.val ≤ k then
              polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0 := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hsc := circuitSplitDFA_block_gate_idx A C divMode (splitSumIdx s v a.val b.val 0)
            hv a.isLt b.isLt (by unfold splitSlotWidth; omega : s + 0 < splitSlotWidth s) (by rfl)
          unfold splitBodyGate at hsc
          have hnot : ¬ (s + 0 < s) := by omega
          have hc0 : s + 0 - s = 0 := by omega
          simp only [hCg, hnot, ↓reduceDIte, hc0] at hsc
          rw [(circuitSplitDFA A C divMode).evalGate_add _ _ _ hsc]
          have hz := circuitSplitDFA_evalGate_zero A C divMode
          have hp0 := hprod ⟨0, hk⟩
          have hsum0 : (∑ c : Fin s, if c.val ≤ 0 then
              polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) =
              polySplitDFA A a ⟨0, hk⟩ (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                polySplitDFA A ⟨0, hk⟩ b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) := by
            rw [Finset.sum_eq_single ⟨0, hk⟩]
            · simp
            · intro c _ hne
              have hcpos : ¬ (c.val ≤ 0) := by
                intro hle; apply hne; exact Fin.ext (by dsimp only; omega)
              simp [hcpos]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hsum0, hz, zero_add]
          exact hp0
        | succ k ihk =>
          intro hk
          have hsc := circuitSplitDFA_block_gate_idx A C divMode
            (splitSumIdx s v a.val b.val (k + 1)) hv a.isLt b.isLt
            (by unfold splitSlotWidth; omega : s + (k + 1) < splitSlotWidth s) (by rfl)
          unfold splitBodyGate at hsc
          have hnot : ¬ (s + (k + 1) < s) := by omega
          have hcs : s + (k + 1) - s = k + 1 := by omega
          have hc0 : k + 1 ≠ 0 := by omega
          simp only [hCg, hnot, ↓reduceDIte, hcs, hc0, Nat.add_sub_cancel] at hsc
          rw [(circuitSplitDFA A C divMode).evalGate_add _ _ _ hsc]
          have hprev := ihk (Nat.lt_of_succ_lt hk)
          have hpk := hprod ⟨k + 1, hk⟩
          have hsplit : (∑ c : Fin s, if c.val ≤ k + 1 then
              polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) =
              (∑ c : Fin s, if c.val ≤ k then
                polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                  polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) +
              (polySplitDFA A a ⟨k + 1, hk⟩ (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                polySplitDFA A ⟨k + 1, hk⟩ b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩)) := by
            have hadd_term : ∀ c : Fin s,
                (if c.val ≤ k + 1 then
                  polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                    polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) =
                (if c.val ≤ k then
                  polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                    polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) +
                (if c = ⟨k + 1, hk⟩ then
                  polySplitDFA A a c (C.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) *
                    polySplitDFA A c b (C.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) else 0) := by
              intro c
              by_cases hck : c.val ≤ k
              · have hck1 : c.val ≤ k + 1 := by omega
                have hne : c ≠ ⟨k + 1, hk⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp only at this; omega
                simp [hck, hck1, hne]
              · by_cases hce : c = ⟨k + 1, hk⟩
                · subst hce; simp [hck]
                · have hce' : c.val ≠ k + 1 := fun h => hce (Fin.ext h)
                  have hck1 : ¬ (c.val ≤ k + 1) := by omega
                  simp [hck, hck1, hce]
            simp_rw [hadd_term, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
            · simp
            · intro c _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hsplit]
          exact congrArg₂ (· + ·) hprev hpk
      have hlast := hsum (s - 1) (by omega)
      have hout_eq := evalGate_fin_eq (circuitSplitDFA A C divMode)
        (splitOutIdx s v a.val b.val) (splitSumIdx s v a.val b.val (s - 1))
        (by
          have := splitOutIdx_lt_splitFinal C hv (a := a.val) a.isLt b.isLt (k := 0)
          unfold splitFinalIdx at this; simp only [circuitSplitDFA]; omega)
        (by
          simp only [circuitSplitDFA]
          have hle := splitBase_lt_final C hv a.isLt b.isLt
          unfold splitSumIdx splitSlotWidth at *; omega)
        (splitOutIdx_eq_splitSumIdx hs)
      rw [hout_eq, hlast]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcle : c.val ≤ s - 1 := by omega
      simp [hcle]

private theorem circuitSplitDFA_final_gate {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool)
    (b : Nat) (hb : b < s) :
    let idx := splitFinalIdx C s b
    have hidx : idx < (circuitSplitDFA A C divMode).size := by
      dsimp only [idx]; unfold splitFinalIdx; simp only [circuitSplitDFA]; omega
    let termIdx : Nat :=
      if A.accept ⟨b, hb⟩ == divMode then splitOutIdx s C.out.val A.start.val b else 0
    have hterm : termIdx < idx := by
      dsimp only [termIdx, idx]
      split_ifs
      · exact splitOutIdx_lt_splitFinal C C.out.isLt (a := A.start.val) A.start.isLt hb
      · unfold splitFinalIdx; omega
    (circuitSplitDFA A C divMode).gate ⟨idx, hidx⟩ =
      if hb0 : b = 0 then
        .add ⟨0, by dsimp only [idx]; unfold splitFinalIdx; omega⟩
          ⟨termIdx, hterm⟩
      else
        .add ⟨splitFinalIdx C s (b - 1),
            by dsimp only [idx]; unfold splitFinalIdx; omega⟩
          ⟨termIdx, hterm⟩ := by
  intro idx hidx termIdx hterm
  have h0 : idx ≠ 0 := by dsimp only [idx]; unfold splitFinalIdx; omega
  have hbody : ¬ (idx < 1 + C.size * (s * s) * splitSlotWidth s) := by
    dsimp only [idx]; unfold splitFinalIdx; omega
  have hbeq : idx - (1 + C.size * (s * s) * splitSlotWidth s) = b := by
    dsimp only [idx]; unfold splitFinalIdx; omega
  simp only [circuitSplitDFA, h0, ↓reduceDIte, hbody]
  have hterm_eq : (if A.accept ⟨idx - (1 + C.size * (s * s) * splitSlotWidth s), by omega⟩ ==
      divMode then splitOutIdx s C.out.val A.start.val
        (idx - (1 + C.size * (s * s) * splitSlotWidth s)) else 0) = termIdx := by
    simp only [termIdx]
    have hfin : (⟨idx - (1 + C.size * (s * s) * splitSlotWidth s), by omega⟩ : Fin s) =
        ⟨b, hb⟩ := Fin.ext hbeq
    rw [hfin, hbeq]
  by_cases hb0 : b = 0
  · subst hb0
    have hb0' : idx - (1 + C.size * (s * s) * splitSlotWidth s) = 0 := hbeq
    simp only [↓reduceDIte, hb0']
    exact congrArg₂ NCGate.add (Fin.ext rfl) (Fin.ext rfl)
  · have hb_ne : idx - (1 + C.size * (s * s) * splitSlotWidth s) ≠ 0 := by omega
    simp only [hb0, ↓reduceDIte, hb_ne]
    refine congrArg₂ NCGate.add (Fin.ext (by simp [splitFinalIdx, hbeq])) (Fin.ext hterm_eq)

/-- **Theorem 1(1) — DFA Quotienting and Intersection for Non-Commutative Circuits:**
`(circuitSplitDFA A C true).evalOut = polyDivDFA A C.evalOut` and
`(circuitSplitDFA A C false).evalOut = polyModDFA A C.evalOut`. -/
theorem circuitSplitDFA_evalOut {F : Type*} [Semiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool) :
    (circuitSplitDFA A C divMode).evalOut =
      if divMode then polyDivDFA A C.evalOut else polyModDFA A C.evalOut := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  have hfin : ∀ (k : Nat) (hk : k < s),
      (circuitSplitDFA A C divMode).evalGate
        ⟨splitFinalIdx C s k, by simp only [circuitSplitDFA, splitFinalIdx]; omega⟩ =
        ∑ b : Fin s, if b.val ≤ k then
          (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hg := circuitSplitDFA_final_gate A C divMode 0 hk
      simp only [↓reduceDIte] at hg
      rw [(circuitSplitDFA A C divMode).evalGate_add _ _ _ hg, circuitSplitDFA_evalGate_zero,
        zero_add]
      have hterm_lt : (if A.accept ⟨0, hk⟩ == divMode then splitOutIdx s C.out.val A.start.val 0 else 0) <
          (circuitSplitDFA A C divMode).size := by
        by_cases ha : (A.accept ⟨0, hk⟩ == divMode) = true
        · simp only [ha, ↓reduceIte]
          exact (splitOutIdx_lt_splitFinal C C.out.isLt (a := A.start.val) A.start.isLt hk
            (k := 0)).trans (by simp only [circuitSplitDFA, splitFinalIdx]; omega)
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, circuitSplitDFA]; omega
      have hterm :
          (circuitSplitDFA A C divMode).evalGate
            ⟨if A.accept ⟨0, hk⟩ == divMode then splitOutIdx s C.out.val A.start.val 0 else 0, hterm_lt⟩ =
            if A.accept ⟨0, hk⟩ == divMode then polySplitDFA A A.start ⟨0, hk⟩ C.evalOut else 0 := by
        by_cases ha : (A.accept ⟨0, hk⟩ == divMode) = true
        · simp only [ha, ↓reduceIte]
          exact circuitSplitDFA_evalGate_out A C divMode C.out.val C.out.isLt A.start ⟨0, hk⟩
        · simp only [ha, ↓reduceIte, Bool.false_eq_true]
          exact circuitSplitDFA_evalGate_zero A C divMode
      rw [hterm, Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · intro b _ hne
        have hbpos : ¬ (b.val ≤ 0) := by
          intro hle; apply hne; exact Fin.ext (by dsimp; omega)
        simp [hbpos]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ k ihk =>
      intro hk
      have hg := circuitSplitDFA_final_gate A C divMode (k + 1) hk
      have hne0 : k + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel] at hg
      rw [(circuitSplitDFA A C divMode).evalGate_add _ _ _ hg]
      have hprev := ihk (Nat.lt_of_succ_lt hk)
      have hterm_lt :
          (if A.accept ⟨k + 1, hk⟩ == divMode then
              splitOutIdx s C.out.val A.start.val (k + 1) else 0) <
            (circuitSplitDFA A C divMode).size := by
        by_cases ha : (A.accept ⟨k + 1, hk⟩ == divMode) = true
        · simp only [ha, ↓reduceIte]
          exact (splitOutIdx_lt_splitFinal C C.out.isLt (a := A.start.val) A.start.isLt hk
            (k := k + 1)).trans (by simp only [circuitSplitDFA, splitFinalIdx]; omega)
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, circuitSplitDFA]; omega
      have hterm :
          (circuitSplitDFA A C divMode).evalGate
            ⟨if A.accept ⟨k + 1, hk⟩ == divMode then
                splitOutIdx s C.out.val A.start.val (k + 1) else 0, hterm_lt⟩ =
            if A.accept ⟨k + 1, hk⟩ == divMode then
              polySplitDFA A A.start ⟨k + 1, hk⟩ C.evalOut else 0 := by
        by_cases ha : (A.accept ⟨k + 1, hk⟩ == divMode) = true
        · simp only [ha, ↓reduceIte]
          exact circuitSplitDFA_evalGate_out A C divMode C.out.val C.out.isLt A.start ⟨k + 1, hk⟩
        · simp only [ha, ↓reduceIte, Bool.false_eq_true]
          exact circuitSplitDFA_evalGate_zero A C divMode
      have hsplit :
          (∑ b : Fin s, if b.val ≤ k + 1 then
            (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) =
          (∑ b : Fin s, if b.val ≤ k then
            (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) +
          (if A.accept ⟨k + 1, hk⟩ == divMode then
            polySplitDFA A A.start ⟨k + 1, hk⟩ C.evalOut else 0) := by
        have hadd : ∀ b : Fin s,
            (if b.val ≤ k + 1 then
              (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) =
            (if b.val ≤ k then
              (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) +
            (if b = ⟨k + 1, hk⟩ then
              (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) := by
          intro b
          by_cases hbk : b.val ≤ k
          · have hbk1 : b.val ≤ k + 1 := by omega
            have hne : b ≠ ⟨k + 1, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hbk, hbk1, hne]
          · by_cases hbe : b = ⟨k + 1, hk⟩
            · subst hbe; simp [hbk]
            · have hbe' : b.val ≠ k + 1 := fun h => hbe (Fin.ext h)
              have hbk1 : ¬ (b.val ≤ k + 1) := by omega
              simp [hbk, hbk1, hbe]
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
        · simp
        · intro b _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsplit]
      exact congrArg₂ (· + ·) hprev hterm
  change (circuitSplitDFA A C divMode).evalGate (circuitSplitDFA A C divMode).out = _
  have hout : (circuitSplitDFA A C divMode).out =
      ⟨splitFinalIdx C s (s - 1), by simp only [circuitSplitDFA, splitFinalIdx]; omega⟩ := rfl
  rw [hout, hfin (s - 1) (by omega)]
  have hall : (∑ b : Fin s, if b.val ≤ s - 1 then
      (if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0) else 0) =
      ∑ b : Fin s, if A.accept b == divMode then polySplitDFA A A.start b C.evalOut else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hble : b.val ≤ s - 1 := by omega
    simp [hble]
  rw [hall]
  cases divMode
  · simp [polyModDFA_eq_sum_polySplitDFA]
  · simp [polyDivDFA_eq_sum_polySplitDFA]

end CircuitSplit

/-! ## Section 3: DFA Quotienting & Intersection for ABPs & PIT (Theorem 1(3), Corollary 1(1)) -/

section ABPSplit

-- Index bijection between `Fin W × Fin s` and `Fin (W * s)`.
private def prodFin {W s : Nat} (u : Fin W) (q : Fin s) : Fin (W * s) :=
  ⟨u.val * s + q.val, by have := u.isLt; have := q.isLt; nlinarith⟩

-- First projection from `Fin (W * s)` to `Fin W`.
private def fstFin {W s : Nat} (hs : 0 < s) (x : Fin (W * s)) : Fin W :=
  ⟨x.val / s, (Nat.div_lt_iff_lt_mul hs).mpr x.isLt⟩

-- Second projection from `Fin (W * s)` to `Fin s`.
private def sndFin {W s : Nat} (hs : 0 < s) (x : Fin (W * s)) : Fin s :=
  ⟨x.val % s, Nat.mod_lt _ hs⟩

private theorem prodFin_fst_snd {W s : Nat} (hs : 0 < s) (x : Fin (W * s)) :
    prodFin (fstFin hs x) (sndFin hs x) = x := by
  apply Fin.ext
  change (x.val / s) * s + x.val % s = x.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val s

private theorem fstFin_prodFin {W s : Nat} (hs : 0 < s) (u : Fin W) (q : Fin s) :
    fstFin hs (prodFin u q) = u := by
  apply Fin.ext
  change (u.val * s + q.val) / s = u.val
  rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt q.isLt, Nat.add_zero]

private theorem sndFin_prodFin {W s : Nat} (hs : 0 < s) (u : Fin W) (q : Fin s) :
    sndFin hs (prodFin u q) = q := by
  apply Fin.ext
  change (u.val * s + q.val) % s = q.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]

private theorem sum_fin_prod' {M : Type*} [AddCommMonoid M] {W s : Nat} (hs : 0 < s)
    (g : Fin (W * s) → M) :
    (∑ x : Fin (W * s), g x) = ∑ u : Fin W, ∑ q : Fin s, g (prodFin u q) := by
  let e : Fin W × Fin s ≃ Fin (W * s) :=
    { toFun := fun p => prodFin p.1 p.2
      invFun := fun x => (fstFin hs x, sndFin hs x)
      left_inv := fun p => Prod.ext (fstFin_prodFin hs p.1 p.2) (sndFin_prodFin hs p.1 p.2)
      right_inv := prodFin_fst_snd hs }
  rw [← Equiv.sum_comp e]
  exact Fintype.sum_prod_type (fun p : Fin W × Fin s => g (prodFin p.1 p.2))

/-- **DFA-Filtered Layered ABP (`abpFilterDFA`, Theorem 1(3)):**
Given `A : RS59DFA (Fin s) (Fin n)` and `P : HomogNCABP R n d W`, builds a `HomogNCABP R n d (W * s)`
computing `polyDivDFA A P.evalFormal` (`divMode = true`) or `polyModDFA A P.evalFormal`
(`divMode = false`). -/
def abpFilterDFA {R : Type*} [Zero R] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP R n d W) (divMode : Bool) :
    HomogNCABP R n d (W * s) where
  startVec := fun x =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if sndFin hs x = A.start then P.startVec (fstFin hs x) else 0
  layerWeight := fun t i x y =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if A.step (sndFin hs x) i = sndFin hs y then P.layerWeight t i (fstFin hs x) (fstFin hs y) else 0
  acceptVec := fun x =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if A.accept (sndFin hs x) == divMode then P.acceptVec (fstFin hs x) else 0

-- State-vector invariant for `abpFilterDFA`: node `(v, q)` tracks words sending `A.start` to `q`.
private theorem abpFilterDFA_stateFormal {R : Type*} [CommRing R] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP R n d W) (divMode : Bool) :
    ∀ (t : Nat) (ht : t ≤ d) (v : Fin W) (q : Fin s) (w : NCMonomial n),
      ((abpFilterDFA A P divMode).stateFormal t ht (prodFin v q)).coeff w =
        if A.eval w.toList = q then (P.stateFormal t ht v).coeff w else 0 := by
  intro t
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  induction t with
  | zero =>
    intro ht v q w
    simp only [HomogNCABP.stateFormal, abpFilterDFA, fstFin_prodFin, sndFin_prodFin]
    rw [ncC_eq_single, coeff_single_apply]
    by_cases hw : (1 : NCMonomial n) = w
    · subst hw
      simp only [↓reduceIte, FreeMonoid.toList_one, RS59DFA.eval, RS59DFA.evalFrom_nil]
      by_cases hq : q = A.start
      · subst hq; simp [ncC_eq_single]
      · simp [hq, Ne.symm hq]
    · simp only [hw, ↓reduceIte, ncC_eq_single, coeff_single_apply, ite_self]
  | succ t ih =>
    intro ht v q w
    by_cases hlen : w.length = t + 1
    · have hne : w.toList ≠ [] := by
        intro hnil
        have : w.length = 0 := by simpa [FreeMonoid.length] using congrArg List.length hnil
        omega
      let uList := w.toList.dropLast
      let i := w.toList.getLast hne
      let w' : NCMonomial n := FreeMonoid.ofList uList
      have hw_decomp : w = w' * FreeMonoid.of i := by
        have hlist : (w' * FreeMonoid.of i).toList = w.toList := by
          change uList ++ [i] = w.toList
          exact List.dropLast_append_getLast hne
        exact (congrArg FreeMonoid.ofList hlist).symm
      rw [hw_decomp]
      rw [HomogNCABP.coeff_stateFormal_mul_of (abpFilterDFA A P divMode) t ht w' i (prodFin v q)]
      rw [HomogNCABP.coeff_stateFormal_mul_of P t ht w' i v]
      simp only [HomogNCABP.stepRow]
      rw [sum_fin_prod' hs]
      have heval : A.eval (w' * FreeMonoid.of i).toList = A.step (A.eval w'.toList) i := by
        change A.eval (uList ++ [i]) = A.step (A.eval uList) i
        simp [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      rw [heval]
      have hrewrite : ∀ (u : Fin W) (q' : Fin s),
          ((abpFilterDFA A P divMode).stateFormal t (Nat.le_of_succ_le ht) (prodFin u q')).coeff w' *
            (abpFilterDFA A P divMode).layerWeight ⟨t, ht⟩ i (prodFin u q') (prodFin v q) =
          if q' = A.eval w'.toList then
            (P.stateFormal t (Nat.le_of_succ_le ht) u).coeff w' *
              (if A.step q' i = q then P.layerWeight ⟨t, ht⟩ i u v else 0)
          else 0 := by
        intro u q'
        rw [ih (Nat.le_of_succ_le ht) u q' w']
        dsimp only [abpFilterDFA]
        rw [fstFin_prodFin hs, fstFin_prodFin hs, sndFin_prodFin hs, sndFin_prodFin hs]
        by_cases hq' : A.eval w'.toList = q'
        · subst hq'
          simp only [↓reduceIte]
        · simp [hq', Ne.symm hq']
      simp_rw [hrewrite]
      have hcollapse : ∀ u : Fin W,
          (∑ q' : Fin s, if q' = A.eval w'.toList then
            (P.stateFormal t (Nat.le_of_succ_le ht) u).coeff w' *
              (if A.step q' i = q then P.layerWeight ⟨t, ht⟩ i u v else 0)
            else 0) =
          if A.step (A.eval w'.toList) i = q then
            (P.stateFormal t (Nat.le_of_succ_le ht) u).coeff w' * P.layerWeight ⟨t, ht⟩ i u v
          else 0 := by
        intro u
        rw [Finset.sum_eq_single (A.eval w'.toList)]
        · simp only [↓reduceIte]
          split_ifs <;> simp
        · intro q' _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hcollapse]
      split_ifs with hstep
      · rfl
      · simp
    · rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne _ (t + 1) ht _ w hlen]
      rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne P (t + 1) ht v w hlen]
      simp

/-- **Theorem 1(3) (`HomogNCABP` version) — DFA Quotienting & Intersection for ABPs:**
`abpFilterDFA A P true` computes `polyDivDFA A P.evalFormal` and `abpFilterDFA A P false` computes
`polyModDFA A P.evalFormal` with width `W * s`. -/
theorem abpFilterDFA_evalFormal {R : Type*} [CommRing R] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP R n d W) (divMode : Bool) :
    (abpFilterDFA A P divMode).evalFormal =
      if divMode then polyDivDFA A P.evalFormal else polyModDFA A P.evalFormal := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  apply ncCoeff_ext
  intro wList
  let w : NCMonomial n := FreeMonoid.ofList wList
  have hLHS : ncCoeff wList (abpFilterDFA A P divMode).evalFormal =
      (abpFilterDFA A P divMode).evalFormal.coeff w := rfl
  rw [hLHS, HomogNCABP.coeff_evalFormal]
  simp only [HomogNCABP.dotVec]
  rw [sum_fin_prod' hs]
  have hterm : ∀ v : Fin W, ∀ q : Fin s,
      ((abpFilterDFA A P divMode).stateFormal d le_rfl (prodFin v q)).coeff w *
        (abpFilterDFA A P divMode).acceptVec (prodFin v q) =
      if q = A.eval wList then
        (P.stateFormal d le_rfl v).coeff w *
          (if A.accept q == divMode then P.acceptVec v else 0)
      else 0 := by
    intro v q
    rw [abpFilterDFA_stateFormal A P divMode d le_rfl v q w]
    dsimp only [abpFilterDFA]
    rw [fstFin_prodFin hs, sndFin_prodFin hs]
    have hwlist : w.toList = wList := FreeMonoid.toList_ofList wList
    rw [hwlist]
    by_cases hq : A.eval wList = q
    · subst hq
      simp
    · simp [hq, Ne.symm hq]
  simp_rw [hterm]
  have hsum_q : ∀ v : Fin W,
      (∑ q : Fin s, if q = A.eval wList then
        (P.stateFormal d le_rfl v).coeff w *
          (if A.accept q == divMode then P.acceptVec v else 0)
        else 0) =
      if A.accept (A.eval wList) == divMode then
        (P.stateFormal d le_rfl v).coeff w * P.acceptVec v
      else 0 := by
    intro v
    rw [Finset.sum_eq_single (A.eval wList)]
    · simp only [↓reduceIte]
      by_cases ha : (A.accept (A.eval wList) == divMode) = true <;> simp [ha]
    · intro q _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum_q]
  have hPcoeff : ncCoeff wList P.evalFormal =
      ∑ v : Fin W, (P.stateFormal d le_rfl v).coeff w * P.acceptVec v := by
    change P.evalFormal.coeff w = _
    rw [HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec]
  cases divMode
  · simp only [Bool.false_eq_true, ↓reduceIte, ncCoeff_polyModDFA, hPcoeff]
    by_cases hacc : A.accepts wList
    · have ha : A.accept (A.eval wList) = true := hacc
      simp [hacc, ha]
    · have ha : A.accept (A.eval wList) = false := Bool.eq_false_iff.mpr hacc
      simp [hacc, ha]
  · simp only [↓reduceIte, ncCoeff_polyDivDFA, hPcoeff]
    by_cases hacc : A.accepts wList
    · have ha : A.accept (A.eval wList) = true := hacc
      simp [hacc, ha]
    · have ha : A.accept (A.eval wList) = false := Bool.eq_false_iff.mpr hacc
      simp [hacc, ha]

/-- **DFA-Filtered `NCABP` (`ncabpFilterDFA`, Theorem 1(3)):**
Product construction on `Nisan91NonCommABPCore.NCABP F n d` scaling layer widths by `s`. -/
def ncabpFilterDFA {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool) : NCABP F n d where
  width := fun k => B.width k * s
  init := fun x =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if sndFin hs x = A.start then B.init (fstFin hs x) else 0
  final := fun x =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if A.accept (sndFin hs x) == divMode then B.final (fstFin hs x) else 0
  edge := fun k hk i x y =>
    let hs := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
    if A.step (sndFin hs x) i = sndFin hs y then
      B.edge k hk i (fstFin hs x) (fstFin hs y)
    else 0

/-- Total size of `ncabpFilterDFA` equals `B.totalSize * s`. -/
theorem ncabpFilterDFA_totalSize {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool) :
    (ncabpFilterDFA A B divMode).totalSize = B.totalSize * s := by
  simp only [NCABP.totalSize, ncabpFilterDFA, Finset.sum_mul]

private theorem ncabpFilterDFA_init {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool)
    (hs : 0 < s) (u : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) (q : Fin s) :
    (ncabpFilterDFA A B divMode).init (prodFin u q) =
      if q = A.start then B.init u else 0 := by
  dsimp only [ncabpFilterDFA]
  rw [fstFin_prodFin hs, sndFin_prodFin hs]

private theorem ncabpFilterDFA_final {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool)
    (hs : 0 < s) (u : Fin (B.width ⟨d, Nat.lt_succ_self d⟩)) (q : Fin s) :
    (ncabpFilterDFA A B divMode).final (prodFin u q) =
      if A.accept q == divMode then B.final u else 0 := by
  dsimp only [ncabpFilterDFA]
  rw [fstFin_prodFin hs, sndFin_prodFin hs]

private theorem ncabpFilterDFA_edge {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool)
    (hs : 0 < s) (k : Nat) (hk : k + 1 ≤ d) (i : Fin n)
    (u : Fin (B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) (q : Fin s)
    (v : Fin (B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩)) (q' : Fin s) :
    (ncabpFilterDFA A B divMode).edge k hk i (prodFin u q) (prodFin v q') =
      if A.step q i = q' then B.edge k hk i u v else 0 := by
  dsimp only [ncabpFilterDFA]
  rw [fstFin_prodFin hs, fstFin_prodFin hs, sndFin_prodFin hs, sndFin_prodFin hs]

-- Prefix matrix-product invariant for `ncabpFilterDFA`.
private theorem ncabpFilterDFA_evalPrefix {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool) :
    ∀ (k : Nat) (hk : k ≤ d) (w : Fin k → Fin n)
      (u₀ : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) (q₀ : Fin s)
      (u : Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) (q : Fin s),
      (ncabpFilterDFA A B divMode).evalPrefix k hk w (prodFin u₀ q₀) (prodFin u q) =
        if A.evalFrom q₀ (List.ofFn w) = q then
          B.evalPrefix k hk w u₀ u
        else 0 := by
  intro k
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  induction k with
  | zero =>
    intro hk w u₀ q₀ u q
    rw [List.ofFn_zero, RS59DFA.evalFrom_nil]
    change (1 : Matrix (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩ * s))
        (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩ * s)) F) (prodFin u₀ q₀) (prodFin u q) =
      if q₀ = q then (1 : Matrix (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩))
        (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) F) u₀ u else 0
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases hq : q₀ = q
    · subst hq
      by_cases hu : u₀ = u
      · subst hu
        split_ifs <;> first | contradiction | rfl
      · have hne : prodFin u₀ q₀ ≠ prodFin u q₀ := fun h => by
          have h1 := congrArg (fstFin hs) h
          rw [fstFin_prodFin hs, fstFin_prodFin hs] at h1
          exact hu h1
        split_ifs <;> first | contradiction | rfl
    · have hne : prodFin u₀ q₀ ≠ prodFin u q := fun h => by
        have h1 := congrArg (sndFin hs) h
        rw [sndFin_prodFin hs, sndFin_prodFin hs] at h1
        exact hq h1
      split_ifs <;> first | contradiction | rfl
  | succ k ih =>
    intro hk w u₀ q₀ u q
    change (∑ x : Fin (B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ * s),
      (ncabpFilterDFA A B divMode).evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
          (prodFin u₀ q₀) x *
        (ncabpFilterDFA A B divMode).edge k hk (w ⟨k, Nat.lt_succ_self k⟩) x (prodFin u q)) = _
    rw [sum_fin_prod' hs]
    let wPre : Fin k → Fin n := fun j => w j.castSucc
    let lastChar := w ⟨k, Nat.lt_succ_self k⟩
    have hlist : List.ofFn w = List.ofFn wPre ++ [lastChar] := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, wPre, lastChar]
        split_ifs with hlt
        · rfl
        · have : idx = k := by simp at h1; omega
          subst this; simp
    rw [hlist, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
    have hrewrite : ∀ (um : Fin (B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)) (qm : Fin s),
        (ncabpFilterDFA A B divMode).evalPrefix k (Nat.le_of_succ_le hk) wPre
            (prodFin u₀ q₀) (prodFin um qm) *
          (ncabpFilterDFA A B divMode).edge k hk lastChar (prodFin um qm) (prodFin u q) =
        if qm = A.evalFrom q₀ (List.ofFn wPre) then
          (if A.step qm lastChar = q then
            B.evalPrefix k (Nat.le_of_succ_le hk) wPre u₀ um * B.edge k hk lastChar um u
          else 0)
        else 0 := by
      intro um qm
      rw [ih (Nat.le_of_succ_le hk) wPre u₀ q₀ um qm, ncabpFilterDFA_edge A B divMode hs]
      by_cases hqm : A.evalFrom q₀ (List.ofFn wPre) = qm
      · subst hqm
        simp only [↓reduceIte]
        split_ifs <;> simp
      · simp [hqm, Ne.symm hqm]
    change (∑ um, ∑ qm, (ncabpFilterDFA A B divMode).evalPrefix k (Nat.le_of_succ_le hk) wPre
        (prodFin u₀ q₀) (prodFin um qm) *
      (ncabpFilterDFA A B divMode).edge k hk lastChar (prodFin um qm) (prodFin u q)) = _
    simp_rw [hrewrite]
    have hcollapse : ∀ um,
        (∑ qm : Fin s, if qm = A.evalFrom q₀ (List.ofFn wPre) then
          (if A.step qm lastChar = q then
            B.evalPrefix k (Nat.le_of_succ_le hk) wPre u₀ um * B.edge k hk lastChar um u
          else 0)
        else 0) =
        if A.step (A.evalFrom q₀ (List.ofFn wPre)) lastChar = q then
          B.evalPrefix k (Nat.le_of_succ_le hk) wPre u₀ um * B.edge k hk lastChar um u
        else 0 := by
      intro um
      rw [Finset.sum_eq_single (A.evalFrom q₀ (List.ofFn wPre))]
      · simp only [↓reduceIte]
      · intro qm _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcollapse]
    change _ = if A.step (A.evalFrom q₀ (List.ofFn wPre)) lastChar = q then
        ∑ um, B.evalPrefix k (Nat.le_of_succ_le hk) wPre u₀ um * B.edge k hk lastChar um u
      else 0
    split_ifs with hstep
    · rfl
    · simp

/-- **Theorem 1(3) (`NCABP` version):**
`(ncabpFilterDFA A B true).evalPoly = polyDivDFA A B.evalPoly` and
`(ncabpFilterDFA A B false).evalPoly = polyModDFA A B.evalPoly`. -/
theorem ncabpFilterDFA_evalPoly {F : Type*} [Semiring F] {s n d : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool) :
    (ncabpFilterDFA A B divMode).evalPoly =
      if divMode then polyDivDFA A B.evalPoly else polyModDFA A B.evalPoly := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt
  apply ncCoeff_ext
  intro wList
  by_cases hlen : wList.length = d
  · let w : Fin d → Fin n := fun i => wList[i.val]'(by omega)
    have hwList : List.ofFn w = wList := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i _ _; simp [w]
    rw [← hwList, NCABP.ncCoeff_evalPoly_ofFn]
    have hcoeff_B : ncCoeff (List.ofFn w) B.evalPoly = B.evalWordCoeff w :=
      B.ncCoeff_evalPoly_ofFn w
    have hword : (ncabpFilterDFA A B divMode).evalWordCoeff w =
        if A.accept (A.eval (List.ofFn w)) == divMode then B.evalWordCoeff w else 0 := by
      dsimp only [NCABP.evalWordCoeff, dotProduct, Matrix.mulVec]
      change (∑ x : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩ * s),
          (ncabpFilterDFA A B divMode).init x *
            ∑ x₁ : Fin (B.width ⟨d, Nat.lt_succ_self d⟩ * s),
              (ncabpFilterDFA A B divMode).evalPrefix d (le_refl d) w x x₁ *
                (ncabpFilterDFA A B divMode).final x₁) = _
      rw [sum_fin_prod' hs]
      have hinit : ∀ u₀ q₀,
          (ncabpFilterDFA A B divMode).init (prodFin u₀ q₀) *
            (∑ x₁ : Fin (B.width ⟨d, Nat.lt_succ_self d⟩ * s),
              (ncabpFilterDFA A B divMode).evalPrefix d (le_refl d) w (prodFin u₀ q₀) x₁ *
                (ncabpFilterDFA A B divMode).final x₁) =
          if q₀ = A.start then
            B.init u₀ * ∑ u, ∑ q : Fin s,
              (if A.evalFrom A.start (List.ofFn w) = q then
                B.evalPrefix d (le_refl d) w u₀ u else 0) *
              (if A.accept q == divMode then B.final u else 0)
          else 0 := by
        intro u₀ q₀
        rw [ncabpFilterDFA_init A B divMode hs]
        split_ifs with hq
        · subst hq
          congr 1
          rw [sum_fin_prod' hs]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ => ?_
          rw [ncabpFilterDFA_evalPrefix A B divMode d (le_refl d) w u₀ A.start u q,
            ncabpFilterDFA_final A B divMode hs]
        · simp
      simp_rw [hinit]
      rw [Finset.sum_congr rfl fun u₀ _ => Finset.sum_eq_single A.start
        (fun q₀ _ hne => by simp [hne]) (fun hmem => absurd (Finset.mem_univ _) hmem)]
      simp only [↓reduceIte]
      have hq_collapse : ∀ u₀ u,
          (∑ q : Fin s,
            (if A.evalFrom A.start (List.ofFn w) = q then
              B.evalPrefix d (le_refl d) w u₀ u else 0) *
            (if A.accept q == divMode then B.final u else 0)) =
          if A.accept (A.eval (List.ofFn w)) == divMode then
            B.evalPrefix d (le_refl d) w u₀ u * B.final u
          else 0 := by
        intro u₀ u
        rw [Finset.sum_eq_single (A.evalFrom A.start (List.ofFn w))]
        · simp only [↓reduceIte]
          change _ * (if A.accept (A.eval (List.ofFn w)) == divMode then B.final u else 0) = _
          by_cases ha : (A.accept (A.eval (List.ofFn w)) == divMode) = true <;> simp [ha]
        · intro q _ hne
          simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hq_collapse]
      split_ifs with hacc
      · refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [Finset.mul_sum]
      · simp
    cases divMode
    · simp only [Bool.false_eq_true, ↓reduceIte, ncCoeff_polyModDFA, hcoeff_B, hword]
      by_cases ha : A.accepts (List.ofFn w)
      · have : A.accept (A.eval (List.ofFn w)) = true := ha
        simp [ha, this]
      · have : A.accept (A.eval (List.ofFn w)) = false := Bool.eq_false_iff.mpr ha
        simp [ha, this]
    · simp only [↓reduceIte, ncCoeff_polyDivDFA, hcoeff_B, hword]
      by_cases ha : A.accepts (List.ofFn w)
      · have : A.accept (A.eval (List.ofFn w)) = true := ha
        simp [ha, this]
      · have : A.accept (A.eval (List.ofFn w)) = false := Bool.eq_false_iff.mpr ha
        simp [ha, this]
  · have h1 : ncCoeff wList (ncabpFilterDFA A B divMode).evalPoly = 0 := by
      by_contra hne
      exact hlen ((ncabpFilterDFA A B divMode).evalPoly_isHomog wList hne)
    have h2 : ncCoeff wList B.evalPoly = 0 := by
      by_contra hne
      exact hlen (B.evalPoly_isHomog wList hne)
    rw [h1]
    cases divMode <;> simp [h2]

/-- **Corollary 1(1):** Deterministic polynomial-time identity test for `P (mod A)` and
`P (div A)` over any field `F`, chaining `abpFilterDFA` onto `razShpilkaZeroTest`. -/
def abpDFAFilterZeroTest {F : Type*} [Field F] [DecidableEq F] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP F n d W) (divMode : Bool) : Bool :=
  razShpilkaZeroTest (abpFilterDFA A P divMode)

/-- Soundness and completeness of `abpDFAFilterZeroTest` for `polyModDFA` (`divMode = false`). -/
theorem thm1_cor1_abp_pit_modDFA {F : Type*} [Field F] [DecidableEq F] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP F n d W) :
    abpDFAFilterZeroTest A P false = true ↔ polyModDFA A P.evalFormal = 0 := by
  rw [abpDFAFilterZeroTest, raz_shpilka_ncabp_zero_iff, abpFilterDFA_evalFormal]
  rfl

/-- Soundness and completeness of `abpDFAFilterZeroTest` for `polyDivDFA` (`divMode = true`). -/
theorem thm1_cor1_abp_pit_divDFA {F : Type*} [Field F] [DecidableEq F] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP F n d W) :
    abpDFAFilterZeroTest A P true = true ↔ polyDivDFA A P.evalFormal = 0 := by
  rw [abpDFAFilterZeroTest, raz_shpilka_ncabp_zero_iff, abpFilterDFA_evalFormal]
  rfl

-- Helper: `polyFilter` preserves `Fform.evalFormal = ∑ k ≤ synDeg, slice k` word-by-word.
private theorem polyFilter_ncFormula_iff_slices {F : Type*} [CommRing F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (Fform : NonCommutativeFormulaAndABP.NCFormula F n) :
    polyFilter P Fform.evalFormal = 0 ↔
      ∀ k ≤ Fform.synDeg, polyFilter P (ncFormulaToHomogSlice Fform k).evalFormal = 0 := by
  have hslice : ∀ (wList : List (Fin n)) (k : Nat), k ≤ Fform.synDeg → wList.length = k →
      (ncFormulaToHomogSlice Fform k).evalFormal.coeff (FreeMonoid.ofList wList) =
        Fform.evalFormal.coeff (FreeMonoid.ofList wList) := by
    intro wList k hk hw
    have hsum := evalFormal_ncFormulaToHomogSlice_sum Fform
    rw [← hsum]
    change (ncFormulaToHomogSlice Fform k).evalFormal.coeff (FreeMonoid.ofList wList) =
      (∑ j ∈ Finset.range (Fform.synDeg + 1), (ncFormulaToHomogSlice Fform j).evalFormal).coeff
        (FreeMonoid.ofList wList)
    rw [NonCommutativeFormulaAndABP.coeff_finset_sum]
    symm
    rw [Finset.sum_eq_single k]
    · intro j _ hjk
      exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice Fform j)
        (FreeMonoid.ofList wList) (by change wList.length ≠ j; omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
  have hgt : ∀ wList : List (Fin n), Fform.synDeg < wList.length →
      Fform.evalFormal.coeff (FreeMonoid.ofList wList) = 0 := by
    intro wList hlen
    rw [← evalFormal_ncFormulaToHomogSlice_sum Fform, NonCommutativeFormulaAndABP.coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ Fform.synDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice Fform j)
      (FreeMonoid.ofList wList) (by change wList.length ≠ j; omega)
  constructor
  · intro hF k hk
    apply ncCoeff_ext
    intro wList
    rw [ncCoeff_polyFilter]
    change (if P wList then (ncFormulaToHomogSlice Fform k).evalFormal.coeff (FreeMonoid.ofList wList)
        else 0) = ncCoeff wList 0
    rw [ncCoeff_zero]
    by_cases hw : wList.length = k
    · rw [hslice wList k hk hw]
      have h0 := congrArg (ncCoeff wList) hF
      rwa [ncCoeff_polyFilter, ncCoeff_zero] at h0
    · have hc0 := HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice Fform k)
        (FreeMonoid.ofList wList) (by change wList.length ≠ k; exact hw)
      simp [hc0]
  · intro hk
    apply ncCoeff_ext
    intro wList
    rw [ncCoeff_polyFilter, ncCoeff_zero]
    by_cases hle : wList.length ≤ Fform.synDeg
    · simp only [ncCoeff]
      rw [← hslice wList wList.length hle rfl]
      have h0 := congrArg (ncCoeff wList) (hk wList.length hle)
      rwa [ncCoeff_polyFilter, ncCoeff_zero] at h0
    · have hgt' : Fform.synDeg < wList.length := by omega
      simp only [ncCoeff, hgt wList hgt', ite_self]

/-- Deterministic polynomial-time identity test for `NCFormula` quotiented or intersected by a
DFA `A`, evaluating each degree slice `0 ≤ k ≤ Fform.synDeg` via `ncFormulaToHomogSlice`. -/
def ncFormulaDFAFilterZeroTest {F : Type*} [Field F] [DecidableEq F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (Fform : NonCommutativeFormulaAndABP.NCFormula F n)
    (divMode : Bool) : Bool :=
  (List.finRange (Fform.synDeg + 1)).all fun k =>
    abpDFAFilterZeroTest A (ncFormulaToHomogSlice Fform k.val) divMode

/-- Soundness and completeness of `ncFormulaDFAFilterZeroTest` for `polyModDFA`. -/
theorem ncFormulaDFAFilterZeroTest_mod_iff {F : Type*} [Field F] [DecidableEq F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (Fform : NonCommutativeFormulaAndABP.NCFormula F n) :
    ncFormulaDFAFilterZeroTest A Fform false = true ↔ polyModDFA A Fform.evalFormal = 0 := by
  rw [ncFormulaDFAFilterZeroTest, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, thm1_cor1_abp_pit_modDFA]
  rw [polyModDFA, polyFilter_ncFormula_iff_slices]
  constructor
  · intro h k hk
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro h k
    exact h k.val (Nat.lt_succ_iff.mp k.isLt)

/-- Soundness and completeness of `ncFormulaDFAFilterZeroTest` for `polyDivDFA`. -/
theorem ncFormulaDFAFilterZeroTest_div_iff {F : Type*} [Field F] [DecidableEq F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (Fform : NonCommutativeFormulaAndABP.NCFormula F n) :
    ncFormulaDFAFilterZeroTest A Fform true = true ↔ polyDivDFA A Fform.evalFormal = 0 := by
  rw [ncFormulaDFAFilterZeroTest, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, thm1_cor1_abp_pit_divDFA]
  rw [polyDivDFA, polyFilter_ncFormula_iff_slices]
  constructor
  · intro h k hk
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro h k
    exact h k.val (Nat.lt_succ_iff.mp k.isLt)

end ABPSplit

/-! ## Section 4: Commutative Automata and Commutative Lift (Definition 3 & Theorem 2) -/

section CommutativeLift

/-- A DFA `A` over alphabet `Fin n` is commutative (Definition 3) if its acceptance predicate is
invariant under arbitrary permutations (shuffles) of the input word. -/
def IsCommutativeDFA {Q : Type} {n : Nat} (A : RS59DFA Q (Fin n)) : Prop :=
  ∀ u v : List (Fin n), List.Perm u v → (A.accepts u ↔ A.accepts v)

/-- Canonical sorted word corresponding to an exponent vector `α : Fin n →₀ Nat`. -/
def exponentsToWord {n : Nat} (α : Fin n →₀ Nat) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (α i) i)

-- Helper: `listToExponents` distributes over list append.
private theorem listToExponents_append {n : Nat} (u v : List (Fin n)) :
    listToExponents (u ++ v) = listToExponents u + listToExponents v := by
  induction u with
  | nil => simp [listToExponents]
  | cons a u ih =>
      simp only [List.cons_append, listToExponents, ih]
      abel

-- Helper: `listToExponents` of a constant-letter replicate list.
private theorem listToExponents_replicate {n : Nat} (i : Fin n) (k : Nat) :
    listToExponents (List.replicate k i) = Finsupp.single i k := by
  induction k with
  | zero => simp [listToExponents]
  | succ k ih =>
      simp only [List.replicate_succ, listToExponents, ih]
      rw [add_comm, ← Finsupp.single_add]

-- Helper: `listToExponents` is invariant under `List.Perm`.
private theorem listToExponents_perm {n : Nat} {u v : List (Fin n)} (h : List.Perm u v) :
    listToExponents u = listToExponents v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listToExponents, ih]
  | swap x y l =>
      simp only [listToExponents]
      abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `listToExponents (exponentsToWord α) = α`. -/
theorem listToExponents_exponentsToWord {n : Nat} (α : Fin n →₀ Nat) :
    listToExponents (exponentsToWord α) = α := by
  unfold exponentsToWord
  have hflat : ∀ (l : List (Fin n)), l.Nodup →
      listToExponents (l.flatMap fun i => List.replicate (α i) i) =
        ∑ i ∈ l.toFinset, Finsupp.single i (α i) := by
    intro l hl
    induction l with
    | nil => simp [listToExponents]
    | cons a t ih =>
        have hnot : a ∉ t := (List.nodup_cons.mp hl).1
        have hnd : t.Nodup := (List.nodup_cons.mp hl).2
        simp only [List.flatMap_cons, listToExponents_append, listToExponents_replicate, ih hnd,
          List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hnot)]
  rw [hflat (List.finRange n) (List.nodup_finRange n)]
  have hset : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hset]
  ext j
  simp only [Finset.sum_apply']
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

-- Helper: counting occurrences in `List` determines `List.Perm`.
private theorem listToExponents_count {n : Nat} (w : List (Fin n)) (i : Fin n) :
    listToExponents w i = w.count i := by
  induction w with
  | nil => simp [listToExponents]
  | cons a ws ih =>
      simp only [listToExponents, Finsupp.add_apply, Finsupp.single_apply, List.count_cons,
        ih]
      by_cases hai : a = i
      · subst hai; simp [add_comm]
      · have hne : (a == i) = false := beq_false_of_ne hai
        simp [hai, hne]

/-- Two words over `Fin n` are permutations of each other iff they have the same exponent
vector `listToExponents`. -/
theorem list_perm_iff_listToExponents_eq {n : Nat} (u v : List (Fin n)) :
    List.Perm u v ↔ listToExponents u = listToExponents v := by
  constructor
  · exact listToExponents_perm
  · intro h
    rw [List.perm_iff_count]
    intro i
    rw [← listToExponents_count, ← listToExponents_count, h]

/-- Every word `w` is a permutation of `exponentsToWord (listToExponents w)`. -/
theorem perm_exponentsToWord {n : Nat} (w : List (Fin n)) :
    List.Perm w (exponentsToWord (listToExponents w)) :=
  (list_perm_iff_listToExponents_eq w _).mpr (listToExponents_exponentsToWord _).symm

/-- Commutative polynomial intersection `f (div A)` in `MvPolynomial (Fin n) F` for a DFA `A`. -/
noncomputable def mvPolyDivDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ α ∈ g.support, if A.accepts (exponentsToWord α) then MvPolynomial.monomial α (g.coeff α) else 0

/-- Commutative polynomial quotient `f (mod A)` in `MvPolynomial (Fin n) F` for a DFA `A`. -/
noncomputable def mvPolyModDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ α ∈ g.support, if ¬ A.accepts (exponentsToWord α) then MvPolynomial.monomial α (g.coeff α) else 0

/-- Coefficient characterization of `mvPolyDivDFA`. -/
@[simp]
theorem mvCoeff_mvPolyDivDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (g : MvPolynomial (Fin n) F) (α : Fin n →₀ Nat) :
    (mvPolyDivDFA A g).coeff α = if A.accepts (exponentsToWord α) then g.coeff α else 0 := by
  classical
  unfold mvPolyDivDFA
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : α ∈ g.support
  · rw [Finset.sum_eq_single α]
    · by_cases hA : A.accepts (exponentsToWord α)
      · simp [hA]
      · simp [hA]
    · intro β _ hne
      by_cases hA : A.accepts (exponentsToWord β)
      · simp [hA, MvPolynomial.coeff_monomial, hne]
      · simp [hA]
    · intro hnot; exact absurd hmem hnot
  · have hzero : g.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hmem
    rw [hzero, ite_self]
    apply Finset.sum_eq_zero
    intro β hβ
    have hne : β ≠ α := fun h => hmem (h ▸ hβ)
    by_cases hA : A.accepts (exponentsToWord β)
    · simp [hA, MvPolynomial.coeff_monomial, hne]
    · simp [hA]

/-- Coefficient characterization of `mvPolyModDFA`. -/
@[simp]
theorem mvCoeff_mvPolyModDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (g : MvPolynomial (Fin n) F) (α : Fin n →₀ Nat) :
    (mvPolyModDFA A g).coeff α = if ¬ A.accepts (exponentsToWord α) then g.coeff α else 0 := by
  classical
  unfold mvPolyModDFA
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : α ∈ g.support
  · rw [Finset.sum_eq_single α]
    · by_cases hA : A.accepts (exponentsToWord α)
      · simp [hA]
      · simp [hA]
    · intro β _ hne
      by_cases hA : A.accepts (exponentsToWord β)
      · simp [hA]
      · simp [hA, MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd hmem hnot
  · have hzero : g.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hmem
    rw [hzero, ite_self]
    apply Finset.sum_eq_zero
    intro β hβ
    have hne : β ≠ α := fun h => hmem (h ▸ hβ)
    by_cases hA : A.accepts (exponentsToWord β)
    · simp [hA]
    · simp [hA, MvPolynomial.coeff_monomial, hne]

/-- Abelianization sends a single non-commutative monomial `w` with coefficient `c` to the
commutative monomial `listToExponents w` with coefficient `c`. -/
theorem abelianize_ncMonomial_word {F : Type*} [CommSemiring F] {n : Nat}
    (w : List (Fin n)) (c : F) :
    abelianize (ncMonomial w c : Nisan91NonCommABPCore.NCPoly F n) =
      MvPolynomial.monomial (listToExponents w) c := by
  have hlift : FreeMonoid.lift (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)
      (FreeMonoid.ofList w) = MvPolynomial.monomial (listToExponents w) 1 := by
    induction w with
    | nil =>
        change FreeMonoid.lift (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) 1 = _
        rw [map_one, listToExponents, ← MvPolynomial.C_1, MvPolynomial.C_apply]
    | cons i ws ih =>
        have hcons : FreeMonoid.ofList (i :: ws) = FreeMonoid.of i * FreeMonoid.ofList ws := rfl
        rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih, listToExponents]
        have hX : (MvPolynomial.X i : MvPolynomial (Fin n) F) =
            MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
        rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
  change abelianizeAlg (MonoidAlgebra.single (FreeMonoid.ofList w) c) = _
  simp only [abelianizeAlg, evalNCPolyAlg, MonoidAlgebra.lift_single, hlift]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]

/-- Helper: `abelianize` distributes over `polyFilter` for any permutation-invariant predicate. -/
theorem abelianize_polyFilter_of_perm {F : Type*} [CommSemiring F] {n : Nat}
    (P : List (Fin n) → Prop) [DecidablePred P]
    (hperm : ∀ u v : List (Fin n), List.Perm u v → (P u ↔ P v))
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    (abelianize (polyFilter P f)).coeff =
      fun α => if P (exponentsToWord α) then (abelianize f).coeff α else 0 := by
  funext α
  have hf_sum : f = ∑ m ∈ f.coeff.support, ncMonomial m.toList (f.coeff m) := by
    have hs := MonoidAlgebra.sum_coeff_single f
    simpa [Finsupp.sum, ncMonomial] using hs.symm
  have hfilter_sum : polyFilter P f =
      ∑ m ∈ f.coeff.support, if P m.toList then ncMonomial m.toList (f.coeff m) else 0 := rfl
  rw [hfilter_sum, map_sum, MvPolynomial.coeff_sum]
  have hLHS : (∑ m ∈ f.coeff.support,
      (abelianize (if P m.toList then ncMonomial m.toList (f.coeff m) else 0)).coeff α) =
      ∑ m ∈ f.coeff.support, if P (exponentsToWord α) then
        (abelianize (ncMonomial m.toList (f.coeff m))).coeff α else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hPm : P m.toList
    · simp only [hPm, ↓reduceIte, abelianize_ncMonomial_word, MvPolynomial.coeff_monomial]
      by_cases he : listToExponents m.toList = α
      · have hp : List.Perm m.toList (exponentsToWord α) := by
          rw [← he]; exact perm_exponentsToWord m.toList
        have hPα : P (exponentsToWord α) := (hperm _ _ hp).mp hPm
        simp only [hPα, ↓reduceIte]
      · simp only [he, ↓reduceIte]
        by_cases hPα : P (exponentsToWord α)
        · simp [hPα]
        · simp [hPα]
    · simp only [hPm, ↓reduceIte, map_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      by_cases hPα : P (exponentsToWord α)
      · simp only [hPα, ↓reduceIte, abelianize_ncMonomial_word, MvPolynomial.coeff_monomial]
        by_cases he : listToExponents m.toList = α
        · have hp : List.Perm m.toList (exponentsToWord α) := by
            rw [← he]; exact perm_exponentsToWord m.toList
          exact absurd ((hperm _ _ hp).mpr hPα) hPm
        · simp [he]
      · simp [hPα]
  rw [hLHS]
  by_cases hPα : P (exponentsToWord α)
  · simp only [hPα, ↓reduceIte]
    rw [← MvPolynomial.coeff_sum, ← map_sum, ← hf_sum]
  · simp [hPα]

/-- For every commutative DFA `A`, `abelianize (polyDivDFA A f) = mvPolyDivDFA A (abelianize f)`. -/
theorem abelianize_polyDivDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (hcomm : IsCommutativeDFA A)
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    abelianize (polyDivDFA A f) = mvPolyDivDFA A (abelianize f) := by
  apply MvPolynomial.ext
  intro α
  unfold polyDivDFA
  have h := congrFun (abelianize_polyFilter_of_perm A.accepts hcomm f) α
  rw [h]
  exact (mvCoeff_mvPolyDivDFA A (abelianize f) α).symm

/-- For every commutative DFA `A`, `abelianize (polyModDFA A f) = mvPolyModDFA A (abelianize f)`. -/
theorem abelianize_polyModDFA {F : Type*} {Q : Type} [CommSemiring F] {n : Nat}
    (A : RS59DFA Q (Fin n)) (hcomm : IsCommutativeDFA A)
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    abelianize (polyModDFA A f) = mvPolyModDFA A (abelianize f) := by
  apply MvPolynomial.ext
  intro α
  unfold polyModDFA
  have hperm : ∀ u v : List (Fin n), List.Perm u v → (¬ A.accepts u ↔ ¬ A.accepts v) :=
    fun u v hp => not_congr (hcomm u v hp)
  have h := congrFun (abelianize_polyFilter_of_perm (fun w => ¬ A.accepts w) hperm f) α
  rw [h]
  exact (mvCoeff_mvPolyModDFA A (abelianize f) α).symm

/-- **Theorem 2 (Circuits) — Commutative Lift:**
Given any circuit `C : NCCircuit F n` and commutative DFA `A : RS59DFA (Fin s) (Fin n)`,
`circuitSplitDFA A C divMode` computes `mvPolyDivDFA A (abelianize C.evalOut)` (or `mvPolyModDFA`)
after abelianization, preserving monotonicity and size `≤ 1 + 2 * C.size * s ^ 3 + s`. -/
theorem thm2_comm_circuit_split {F : Type*} [CommSemiring F] {s n : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (hcomm : IsCommutativeDFA A)
    (C : NCCircuit F n) (divMode : Bool) :
    abelianize (circuitSplitDFA A C divMode).evalOut =
      (if divMode then mvPolyDivDFA A (abelianize C.evalOut)
       else mvPolyModDFA A (abelianize C.evalOut)) ∧
    (circuitSplitDFA A C divMode).size ≤ 1 + 2 * C.size * s ^ 3 + s := by
  refine ⟨?_, circuitSplitDFA_size_le A C divMode⟩
  rw [circuitSplitDFA_evalOut]
  cases divMode
  · exact abelianize_polyModDFA A hcomm C.evalOut
  · exact abelianize_polyDivDFA A hcomm C.evalOut

/-- **Theorem 2 (ABPs) — Commutative Lift:**
Given `P : HomogNCABP R n d W` and commutative DFA `A : RS59DFA (Fin s) (Fin n)`,
`abpFilterDFA A P divMode` computes `mvPolyDivDFA A (abelianize P.evalFormal)` (or `mvPolyModDFA`)
after abelianization, with width `W * s`. -/
theorem thm2_comm_abp_split {R : Type*} [CommRing R] {s n d W : Nat}
    (A : RS59DFA (Fin s) (Fin n)) (hcomm : IsCommutativeDFA A)
    (P : HomogNCABP R n d W) (divMode : Bool) :
    abelianize (abpFilterDFA A P divMode).evalFormal =
      if divMode then mvPolyDivDFA A (abelianize P.evalFormal)
      else mvPolyModDFA A (abelianize P.evalFormal) := by
  rw [abpFilterDFA_evalFormal]
  cases divMode
  · exact abelianize_polyModDFA A hcomm P.evalFormal
  · exact abelianize_polyDivDFA A hcomm P.evalFormal

end CommutativeLift

end PNP.AJ09AutomataPolyBridgeCore

