/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BG22SubatomicDecisionTreeCore
import PNP.BG22DTsaProjectionAndCutElimCore

/-!
# Barrett–Guglielmi Sections 6–7: Polynomial Statman Proofs and Ordered Decision Trees

This module formalizes Sections 6 and 7 of Barrett and Guglielmi (*A Subatomic Proof System for
Decision Trees*):

1. **Explicit `O(1)` Structural Rules & Poly-Width Left Atom Introduction (`[BG22-E6]`):** `DTsa`
   associativity/commutativity lifts and depth-linear, linear-width `atomIntroLeftPoly`.
2. **Statman Tautologies `S_n` (Definition 6.1):** explicit right-associated decision-tree encoding
   `statmanS n` with exact unit size `4 * n^2 + 4`, linear depth `≤ 2 * n + 3`, and zero nested
   atoms (`InProp`).
3. **Polynomial-Size Cut-Free Proofs (Theorem 6.2, Figures 6–7):** cut-free base case `1 ⊢ S_1`
   and inductive projection step `S_k ⊢ S_{k+1}` using `cocontractAtom`, `atomIntroLeftPoly`,
   `weakenFromZero`, and `mergeProjCutFree`, yielding cut-free proofs `π_n : 1 ⊢ S_n` of tight
   size `O(m^2)` (and hence `size^2 = O(m^5)`, i.e. `O(m^{2.5})`).
4. **Strict & Ordered Decision Trees (Lemma 7.1, Remarks 7.2–7.3, Theorem 7.4):** constructive
   inter-derivability between `DT`, ordered `SDT`, and `Prop`, plus direct cut-free completeness via
   ordered tautology equality `B = 1`.
5. **Reduced Ordered Decision Trees & `apply` (Remark 7.5, Figure 8):** cut-free RODT reduction and
   `apply` over arbitrary strict atom orders together with the explicit Figure 8 witness.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.BG22StatmanPolyAndOrderedDTTheorem

open PNP.BG22SubatomicDecisionTreeCore
open PNP.BG22DTsaProjectionAndCutElimCore

/-! ## Section 1: Explicit Structural Rules & Linear-Width Atom Introduction (`[BG22-E6]`) -/

/-- Explicit `O(1)`-step commutativity of `∨` in `DTsa` (`[BG22-E6]`). -/
def dtOrCommDT (A B : DTForm) : DTsaDeriv (.or A B) (.or B A) :=
  sksToDT (dtOrComm A B)

/-- Explicit `O(1)`-step commutativity of `∧` in `DTsa` (`[BG22-E6]`). -/
def dtAndCommDT (A B : DTForm) : DTsaDeriv (.and A B) (.and B A) :=
  sksToDT (dtAndComm A B)

/-- Explicit `O(1)`-step left-to-right associativity of `∨` in `DTsa` (`[BG22-E6]`). -/
def dtOrAssocLDT (A B C : DTForm) : DTsaDeriv (.or (.or A B) C) (.or A (.or B C)) :=
  sksToDT (dtOrAssocL A B C)

/-- Explicit `O(1)`-step right-to-left associativity of `∨` in `DTsa` (`[BG22-E6]`). -/
def dtOrAssocRDT (A B C : DTForm) : DTsaDeriv (.or A (.or B C)) (.or (.or A B) C) :=
  sksToDT (dtOrAssocR A B C)

/-- Explicit `O(1)`-step left-to-right associativity of `∧` in `DTsa` (`[BG22-E6]`). -/
def dtAndAssocLDT (A B C : DTForm) : DTsaDeriv (.and (.and A B) C) (.and A (.and B C)) :=
  sksToDT (dtAndAssocL A B C)

/-- Explicit `O(1)`-step right-to-left associativity of `∧` in `DTsa` (`[BG22-E6]`). -/
def dtAndAssocRDT (A B C : DTForm) : DTsaDeriv (.and A (.and B C)) (.and (.and A B) C) :=
  sksToDT (dtAndAssocR A B C)

/-- All six explicit `DTsa` associativity and commutativity derivations are cut-free and
identity-free (`[BG22-E6]`). -/
theorem structural_rules_dt_cut_id_free (A B C : DTForm) :
    (dtOrCommDT A B).hasCut = false ∧ (dtOrCommDT A B).hasId = false ∧
    (dtAndCommDT A B).hasCut = false ∧ (dtAndCommDT A B).hasId = false ∧
    (dtOrAssocLDT A B C).hasCut = false ∧ (dtOrAssocLDT A B C).hasId = false ∧
    (dtOrAssocRDT A B C).hasCut = false ∧ (dtOrAssocRDT A B C).hasId = false ∧
    (dtAndAssocLDT A B C).hasCut = false ∧ (dtAndAssocLDT A B C).hasId = false ∧
    (dtAndAssocRDT A B C).hasCut = false ∧ (dtAndAssocRDT A B C).hasId = false := by
  have h := structural_rules_cut_id_free A B C
  simp [dtOrCommDT, dtAndCommDT, dtOrAssocLDT, dtOrAssocRDT, dtAndAssocLDT, dtAndAssocRDT, h]

/-- Linear-width, depth-linear left atom introduction `A ⊢ 1 a A` without `syncComp` width blowup. -/
def atomIntroLeftPoly (a : Nat) : (A : DTForm) → DTsaDeriv A (.atom a .one A)
  | .zero =>
      .inferEq (.form .zero) (.symm (.atomZero a))
        (.hcompAtom a (sksToDT unitZeroToOneCompact) (.form .zero))
  | .one => .eqStep (.symm (.atomOne a))
  | .or A B =>
      .inferRule (.up .or (.atom a)) rfl .one A .one B
        (.hcompOr (atomIntroLeftPoly a A) (atomIntroLeftPoly a B))
        (.eqStep (.congAtom a .orOne (.refl _)))
  | .and A B =>
      .inferRule (.up .and (.atom a)) rfl .one A .one B
        (.hcompAnd (atomIntroLeftPoly a A) (atomIntroLeftPoly a B))
        (.eqStep (.congAtom a (.andOneR .one) (.refl _)))
  | .atom b A B =>
      .inferRule (.up (.atom b) (.atom a)) rfl .one A .one B
        (.hcompAtom b (atomIntroLeftPoly a A) (atomIntroLeftPoly a B))
        (.eqStep (.congAtom a (.atomOne b) (.refl _)))

/-- `atomIntroLeftPoly a A` is cut-free (`hasCut = false`). -/
theorem hasCut_atomIntroLeftPoly (a : Nat) : ∀ A : DTForm, (atomIntroLeftPoly a A).hasCut = false
  | .zero => by
      simp [atomIntroLeftPoly, DTDeriv.hasCut, unitZeroToOneCompact, DTRuleKind.isCut]
  | .one => rfl
  | .or A B => by
      simp [atomIntroLeftPoly, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroLeftPoly a A, hasCut_atomIntroLeftPoly a B]
  | .and A B => by
      simp [atomIntroLeftPoly, DTDeriv.hasCut, DTRuleKind.isCut, DTRuleKind.isCutTuple,
        dtNorm, hasCut_atomIntroLeftPoly a A, hasCut_atomIntroLeftPoly a B]
  | .atom b A B => by
      simp [atomIntroLeftPoly, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_atomIntroLeftPoly a A, hasCut_atomIntroLeftPoly a B]

/-- Width bound for `atomIntroLeftPoly`: `width ≤ 6 * A.unitSize`. -/
theorem width_atomIntroLeftPoly (a : Nat) :
    ∀ A : DTForm, (atomIntroLeftPoly a A).width ≤ 6 * A.unitSize
  | .zero => by
      simp [atomIntroLeftPoly, DTDeriv.width, DTForm.unitSize, unitZeroToOneCompact,
        sksToDT, DTDeriv.liftFrag, DTDeriv.ruleStep, dtRuleStep]
  | .one => by simp [atomIntroLeftPoly, DTDeriv.eqStep, DTDeriv.width, DTForm.unitSize]
  | .or A B | .and A B | .atom _ A B => by
      have ihA := width_atomIntroLeftPoly a A
      have ihB := width_atomIntroLeftPoly a B
      have hposA := A.unitSize_pos
      have hposB := B.unitSize_pos
      simp only [atomIntroLeftPoly, DTDeriv.width, DTDeriv.eqStep, DTRuleKind.concl,
        DTForm.conn, DTForm.unitSize]
      omega

/-- Height bound for `atomIntroLeftPoly`: `height ≤ 2 * A.astDepth + 4`. -/
theorem height_atomIntroLeftPoly (a : Nat) :
    ∀ A : DTForm, (atomIntroLeftPoly a A).height ≤ 2 * A.astDepth + 4
  | .zero => by
      simp [atomIntroLeftPoly, DTDeriv.height, unitZeroToOneCompact,
        sksToDT, DTDeriv.liftFrag, DTDeriv.ruleStep, dtRuleStep]
  | .one => by simp [atomIntroLeftPoly, DTDeriv.eqStep, DTDeriv.height]
  | .or A B | .and A B | .atom _ A B => by
      have ihA := height_atomIntroLeftPoly a A
      have ihB := height_atomIntroLeftPoly a B
      simp only [atomIntroLeftPoly, DTDeriv.height, DTDeriv.eqStep, DTForm.astDepth]
      omega

private theorem hasAtom_eq_false_of_hasAnyAtom_false (a : Nat) :
    ∀ A : DTForm, A.hasAnyAtom = false → A.hasAtom a = false
  | .zero, _ | .one, _ => rfl
  | .or A B, h | .and A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.hasAtom, hasAtom_eq_false_of_hasAnyAtom_false a A h.1,
        hasAtom_eq_false_of_hasAnyAtom_false a B h.2]
  | .atom _ _ _, h => by simp [DTForm.hasAnyAtom] at h

/-- A formula with no nested atoms has no nested occurrence of any specific atom `a`. -/
theorem hasNestedAtomOf_eq_false_of_hasNestedAtom :
    ∀ A : DTForm, A.hasNestedAtom = false → ∀ a : Nat, A.hasNestedAtomOf a = false
  | .zero, _, _ | .one, _, _ => rfl
  | .or A B, h, a | .and A B, h, a => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.hasNestedAtomOf,
        hasNestedAtomOf_eq_false_of_hasNestedAtom A h.1 a,
        hasNestedAtomOf_eq_false_of_hasNestedAtom B h.2 a]
  | .atom _ A B, h, a => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.hasNestedAtomOf,
        hasAtom_eq_false_of_hasAnyAtom_false a A h.1,
        hasAtom_eq_false_of_hasAnyAtom_false a B h.2]

/-- Left projection preserves `hasNestedAtom = false`. -/
theorem hasNestedAtom_lproj (a : Nat) :
    ∀ A : DTForm, A.hasNestedAtom = false → (lproj a A).hasNestedAtom = false
  | .zero, _ | .one, _ => rfl
  | .or A B, h | .and A B, h => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      simp [lproj, DTForm.hasNestedAtom,
        hasNestedAtom_lproj a A h.1, hasNestedAtom_lproj a B h.2]
  | .atom b A B, h => by
      simp only [DTForm.hasNestedAtom, Bool.or_eq_false_iff] at h
      have hA : A.hasAnyAtom = false := h.1
      have hB : B.hasAnyAtom = false := h.2
      have hAny : ∀ X : DTForm, X.hasAnyAtom = false → (lproj a X).hasAnyAtom = false := by
        intro X hX
        induction X with
        | zero | one => rfl
        | or X₁ X₂ ih₁ ih₂ =>
            simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at hX
            simp [lproj, DTForm.hasAnyAtom, ih₁ hX.1, ih₂ hX.2]
        | and X₁ X₂ ih₁ ih₂ =>
            simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at hX
            simp [lproj, DTForm.hasAnyAtom, ih₁ hX.1, ih₂ hX.2]
        | atom _ _ _ => simp [DTForm.hasAnyAtom] at hX
      have hNest : ∀ X : DTForm, X.hasAnyAtom = false → (lproj a X).hasNestedAtom = false := by
        intro X hX
        induction X with
        | zero | one => rfl
        | or X₁ X₂ ih₁ ih₂ =>
            simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at hX
            simp [lproj, DTForm.hasNestedAtom, ih₁ hX.1, ih₂ hX.2]
        | and X₁ X₂ ih₁ ih₂ =>
            simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at hX
            simp [lproj, DTForm.hasNestedAtom, ih₁ hX.1, ih₂ hX.2]
        | atom _ _ _ => simp [DTForm.hasAnyAtom] at hX
      dsimp only [lproj]
      split
      · exact hNest A hA
      · simp [DTForm.hasNestedAtom, hAny A hA, hAny B hB]

/-! ## Section 2: Statman Tautologies `S_n` (Definition 6.1) -/

/-- Even atom index `a_k = 2 * k` for Statman tautologies. -/
abbrev statmanAtomA (k : Nat) : Nat := 2 * k

/-- Odd atom index `b_k = 2 * k + 1` for Statman tautologies. -/
abbrev statmanAtomB (k : Nat) : Nat := 2 * k + 1

/-- Positive literal `a_k = 0 a_k 1`. -/
@[reducible] def statmanPosA (k : Nat) : DTForm := .atom (statmanAtomA k) .zero .one

/-- Negative literal `ā_k = 1 a_k 0`. -/
@[reducible] def statmanNegA (k : Nat) : DTForm := .atom (statmanAtomA k) .one .zero

/-- Positive literal `b_k = 0 b_k 1`. -/
@[reducible] def statmanPosB (k : Nat) : DTForm := .atom (statmanAtomB k) .zero .one

/-- Negative literal `b̄_k = 1 b_k 0`. -/
@[reducible] def statmanNegB (k : Nat) : DTForm := .atom (statmanAtomB k) .one .zero

/-- Clause `a_k ∨ b_k`. -/
@[reducible] def statmanClause (k : Nat) : DTForm := .or (statmanPosA k) (statmanPosB k)

/-- Right-associated prefix `(a_{top} ∨ b_{top}) ∧ ... ∧ (a_{lo+1} ∨ b_{lo+1}) ∧ lit`. -/
def statmanConjChain (top lo : Nat) (lit : DTForm) : DTForm :=
  match top with
  | 0 => lit
  | t + 1 =>
      if t + 1 > lo then .and (statmanClause (t + 1)) (statmanConjChain t lo lit)
      else lit

/-- Disjunct term `A^n_i ∧ B^n_i` (`i = n` gives `ā_n ∧ b̄_n`). -/
def statmanTerm (n i : Nat) : DTForm :=
  .and (statmanConjChain n i (statmanNegA i)) (statmanConjChain n i (statmanNegB i))

/-- Right-associated disjunction `(A^n_k ∧ B^n_k) ∨ ... ∨ (A^n_1 ∧ B^n_1) ∨ (a_1 ∨ b_1)`. -/
def statmanDisj (n : Nat) : Nat → DTForm
  | 0 => statmanClause 1
  | i + 1 => .or (statmanTerm n (i + 1)) (statmanDisj n i)

/-- Statman tautology `S_n` (Definition 6.1, right-associated modulo associativity; `n = 0` is
`1`, and `S_{m+1} = (ā_{m+1} ∧ b̄_{m+1}) ∨ statmanDisj (m + 1) m`). -/
def statmanS : Nat → DTForm
  | 0 => .one
  | n + 1 => statmanDisj (n + 1) (n + 1)

private theorem hasNestedAtom_statmanConjChain (top lo : Nat) (lit : DTForm)
    (hlit : lit.hasNestedAtom = false) :
    (statmanConjChain top lo lit).hasNestedAtom = false := by
  induction top with
  | zero => exact hlit
  | succ t ih =>
      dsimp only [statmanConjChain]
      split
      · simp [DTForm.hasNestedAtom, DTForm.hasAnyAtom, ih]
      · exact hlit

/-- Every Statman tautology `S_n` has zero nested atoms (`hasNestedAtom = false`). -/
theorem hasNestedAtom_statmanS : ∀ n : Nat, (statmanS n).hasNestedAtom = false
  | 0 => rfl
  | n + 1 => by
      dsimp only [statmanS]
      have hd : ∀ k : Nat, (statmanDisj (n + 1) k).hasNestedAtom = false := by
        intro k
        induction k with
        | zero => simp [statmanDisj, DTForm.hasNestedAtom, DTForm.hasAnyAtom]
        | succ i ih =>
            have hA := hasNestedAtom_statmanConjChain (n + 1) (i + 1) (statmanNegA (i + 1))
              (by simp [DTForm.hasNestedAtom, DTForm.hasAnyAtom])
            have hB := hasNestedAtom_statmanConjChain (n + 1) (i + 1) (statmanNegB (i + 1))
              (by simp [DTForm.hasNestedAtom, DTForm.hasAnyAtom])
            simp [statmanDisj, statmanTerm, DTForm.hasNestedAtom, hA, hB, ih]
      exact hd (n + 1)

/-- Every Statman tautology `S_n` belongs to `Prop` (`InProp (statmanS n)`). -/
theorem inProp_statmanS (n : Nat) : InProp (statmanS n) :=
  ⟨statmanS n, .refl _, hasNestedAtom_statmanS n⟩

private theorem unitSize_statmanConjChain (top lo : Nat) (lit : DTForm) (hlit : lit.unitSize = 2)
    (hle : lo ≤ top) :
    (statmanConjChain top lo lit).unitSize = 4 * (top - lo) + 2 := by
  induction top with
  | zero =>
      have : lo = 0 := by omega
      subst this
      exact hlit
  | succ t ih =>
      dsimp only [statmanConjChain]
      split
      · rename_i hgt
        have hle' : lo ≤ t := by omega
        have hih := ih hle'
        simp only [DTForm.unitSize]
        omega
      · have hle' : lo = t + 1 := by omega
        subst hle'
        simpa using hlit

private theorem unitSize_statmanDisj (n k : Nat) (hk : k ≤ n) :
    (statmanDisj n k).unitSize = 4 + 4 * k * (2 * n - k) := by
  induction k with
  | zero => simp [statmanDisj, DTForm.unitSize]
  | succ i ih =>
      have ih' := ih (by omega)
      have hA := unitSize_statmanConjChain n (i + 1) (statmanNegA (i + 1))
        (by simp [DTForm.unitSize]) hk
      have hB := unitSize_statmanConjChain n (i + 1) (statmanNegB (i + 1))
        (by simp [DTForm.unitSize]) hk
      simp only [statmanDisj, statmanTerm, DTForm.unitSize, hA, hB] at ih' ⊢
      let d := 2 * n - (i + 1)
      have hd : 2 * n - i = d + 1 := by omega
      have hlhs : 4 * (i + 1) * d = 4 * i * d + 4 * d := by
        rw [Nat.mul_add 4 i 1, Nat.mul_one, Nat.add_mul (4 * i) 4 d]
      have hrhs : 4 * i * (d + 1) = 4 * i * d + 4 * i := by
        rw [Nat.mul_add]
        omega
      have hgoal : 4 * (i + 1) * (2 * n - (i + 1)) =
          4 * i * (2 * n - i) + 8 * (n - (i + 1)) + 4 := by
        change 4 * (i + 1) * d = 4 * i * (2 * n - i) + 8 * (n - (i + 1)) + 4
        rw [hd, hlhs, hrhs]
        omega
      omega

/-- Exact unit size of `S_n` for `n ≥ 1`: `(statmanS n).unitSize = 4 * n^2 + 4`
(`8, 20, 40, 68, 104` for `n = 1..5`). -/
theorem unitSize_statmanS (n : Nat) (hn : 1 ≤ n) :
    (statmanS n).unitSize = 4 * n * n + 4 := by
  cases n with
  | zero => omega
  | succ m =>
      have h := unitSize_statmanDisj (m + 1) (m + 1) (Nat.le_refl _)
      have heq : 2 * (m + 1) - (m + 1) = m + 1 := by omega
      dsimp only [statmanS]
      rw [h, heq]
      omega

private theorem unitSize_statmanS_mono {k n : Nat} (hkn : k ≤ n) :
    (statmanS k).unitSize ≤ (statmanS n).unitSize := by
  cases k with
  | zero => exact (statmanS n).unitSize_pos
  | succ m =>
      have hn : 1 ≤ n := by omega
      rw [unitSize_statmanS (m + 1) (by omega), unitSize_statmanS n hn]
      have hsq : (m + 1) * (m + 1) ≤ n * n := Nat.mul_le_mul hkn hkn
      have hmul : 4 * (m + 1) * (m + 1) ≤ 4 * n * n := by
        rw [Nat.mul_assoc 4 (m + 1) _, Nat.mul_assoc 4 n _]
        exact Nat.mul_le_mul_left 4 hsq
      omega

private theorem astDepth_statmanConjChain (top lo : Nat) (lit : DTForm) (hlit : lit.astDepth ≤ 1) :
    (statmanConjChain top lo lit).astDepth ≤ (top - lo) + 2 := by
  induction top with
  | zero =>
      dsimp only [statmanConjChain]
      omega
  | succ t ih =>
      dsimp only [statmanConjChain]
      split
      · simp only [DTForm.astDepth]
        omega
      · omega

/-- Linear AST depth bound for Statman tautologies: `(statmanS n).astDepth ≤ 2 * n + 3`. -/
theorem astDepth_statmanS : ∀ n : Nat, (statmanS n).astDepth ≤ 2 * n + 3
  | 0 => by simp [statmanS, DTForm.astDepth]
  | n + 1 => by
      dsimp only [statmanS]
      have hd : ∀ k : Nat, k ≤ n + 1 → (statmanDisj (n + 1) k).astDepth ≤ n + k + 3 := by
        intro k hk
        induction k with
        | zero => simp [statmanDisj, DTForm.astDepth]
        | succ i ih =>
            have ih' := ih (by omega)
            have hA := astDepth_statmanConjChain (n + 1) (i + 1) (statmanNegA (i + 1)) (by simp [DTForm.astDepth])
            have hB := astDepth_statmanConjChain (n + 1) (i + 1) (statmanNegB (i + 1)) (by simp [DTForm.astDepth])
            simp only [statmanDisj, statmanTerm, DTForm.astDepth]
            omega
      have h := hd (n + 1) (Nat.le_refl _)
      omega

private theorem hasAtom_statmanConjChain_false {k top lo : Nat} {lit : DTForm}
    (htop : 2 * top + 1 < k) (hlit : lit.hasAtom k = false) :
    (statmanConjChain top lo lit).hasAtom k = false := by
  induction top with
  | zero => exact hlit
  | succ t ih =>
      dsimp only [statmanConjChain]
      split
      · have hneA : statmanAtomA (t + 1) ≠ k := by
          dsimp only [statmanAtomA]
          omega
        have hneB : statmanAtomB (t + 1) ≠ k := by
          dsimp only [statmanAtomB]
          omega
        simp [DTForm.hasAtom, beq_false_of_ne hneA, beq_false_of_ne hneB, ih (by omega)]
      · exact hlit

private theorem lproj_statmanConjChain_eq (m k : Nat) (lit : DTForm) (_hk : k ≤ m)
    (hlit : lit.hasAtom (statmanAtomA (m + 1)) = false ∧
            lit.hasAtom (statmanAtomB (m + 1)) = false) :
    lproj (statmanAtomA (m + 1)) (statmanConjChain m k lit) = statmanConjChain m k lit :=
  lproj_of_hasAtom_false _ _
    (hasAtom_statmanConjChain_false (by dsimp only [statmanAtomA]; omega) hlit.1)

private theorem rproj_b_lproj_a_statmanConjChain_eq (m k : Nat) (lit : DTForm) (hk : k ≤ m)
    (hlit : lit.hasAtom (statmanAtomA (m + 1)) = false ∧
            lit.hasAtom (statmanAtomB (m + 1)) = false) :
    rproj (statmanAtomB (m + 1))
      (lproj (statmanAtomA (m + 1)) (statmanConjChain m k lit)) = statmanConjChain m k lit := by
  rw [lproj_statmanConjChain_eq m k lit hk hlit]
  exact rproj_of_hasAtom_false _ _
    (hasAtom_statmanConjChain_false (by dsimp only [statmanAtomB]; omega) hlit.2)

private theorem rproj_a_statmanConjChain_eq (m k : Nat) (lit : DTForm) (_hk : k ≤ m)
    (hlit : lit.hasAtom (statmanAtomA (m + 1)) = false) :
    rproj (statmanAtomA (m + 1)) (statmanConjChain m k lit) = statmanConjChain m k lit :=
  rproj_of_hasAtom_false _ _
    (hasAtom_statmanConjChain_false (by dsimp only [statmanAtomA]; omega) hlit)

/-! ## Section 3: Polynomial-Size Cut-Free Proofs (Theorem 6.2, Figures 6–7) -/

/-- Figure 6 base case derivation `1 ⊢ S_1`: cut-free with constant width and height. -/
def statmanBase : DTsaDeriv .one (statmanS 1) :=
  let a := statmanAtomA 1
  let b := statmanAtomB 1
  let hOneB : DTEq .one (.atom b (.or .one .zero) (.or .zero .one)) :=
    .symm (.trans (.congAtom b (.orZeroR .one) (.orZeroL .one)) (.atomOne b))
  let baseL : DTsaDeriv .one (.or (.and .one (statmanNegB 1)) (.or .zero (statmanPosB 1))) :=
    ((DTDeriv.eqStep hOneB).vcomp
      (dtRuleStep (.down .or (.atom b)) .one .zero .zero .one)).vcomp
      (.hcompOr (.eqStep (.symm (.andOneL (statmanNegB 1))))
                (.eqStep (.symm (.orZeroL (statmanPosB 1)))))
  let hOneR : DTEq .one (.or (.and .zero .zero) (.or .one .zero)) :=
    .symm (.trans (.congOr .andZero (.orZeroR .one)) (.orZeroL .one))
  let baseR : DTsaDeriv .one (.or (.and .zero (statmanNegB 1)) (.or .one (statmanPosB 1))) :=
    (DTDeriv.eqStep hOneR).vcomp
      (.hcompOr
        (.hcompAnd (.form .zero) (sksToDT (weakenFromZero (statmanNegB 1))))
        (.hcompOr (.form .one) (sksToDT (weakenFromZero (statmanPosB 1)))))
  have hBaseEq :
      DTForm.atom a (.or (.and .one (statmanNegB 1)) (.or .zero (statmanPosB 1)))
                    (.or (.and .zero (statmanNegB 1)) (.or .one (statmanPosB 1))) =
        .atom a (lproj a (statmanS 1)) (rproj a (statmanS 1)) := by
    simp [a, statmanS, statmanDisj, statmanTerm, statmanConjChain, statmanClause,
      statmanPosA, statmanNegA, statmanPosB, statmanNegB, lproj, rproj, statmanAtomA, statmanAtomB]
  (DTDeriv.eqStep (.symm (.atomOne a))).vcomp
    ((castFrom (DTDeriv.hcompAtom a baseL baseR) rfl hBaseEq).vcomp (mergeProjCutFree a (statmanS 1)))

/-- `statmanBase` (`1 ⊢ S_1`) is cut-free (`hasCut = false`). -/
theorem hasCut_statmanBase : statmanBase.hasCut = false := by
  dsimp only [statmanBase]
  rw [DTDeriv.hasCut_vcomp, DTDeriv.hasCut_vcomp, hasCut_castFrom]
  simp only [DTDeriv.hasCut, DTDeriv.hasCut_syncComp, dtRuleStep, DTDeriv.ruleStep,
    DTRuleKind.isCut, hasCut_sksToDT, hasCut_weakenFromZero, hasCut_mergeProjCutFree]
  rfl

/-- Concrete width and height bounds for `statmanBase`. -/
theorem width_height_statmanBase : statmanBase.width ≤ 32 ∧ statmanBase.height ≤ 20 := by
  have hw := width_mergeProjCutFree_of_noNested (statmanAtomA 1) (statmanS 1)
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _ (hasNestedAtom_statmanS 1) _)
  have hh := height_mergeProjCutFree_of_noNested (statmanAtomA 1) (statmanS 1)
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _ (hasNestedAtom_statmanS 1) _)
  have hsu : (statmanS 1).unitSize = 8 := unitSize_statmanS 1 (by omega)
  have hsd : (statmanS 1).astDepth ≤ 5 := astDepth_statmanS 1
  have hwn : (sksToDT (weakenFromZero (statmanNegB 1))).width ≤ 5 := by decide
  have hwp : (sksToDT (weakenFromZero (statmanPosB 1))).width ≤ 5 := by decide
  have hhn : (sksToDT (weakenFromZero (statmanNegB 1))).height ≤ 4 := by decide
  have hhp : (sksToDT (weakenFromZero (statmanPosB 1))).height ≤ 4 := by decide
  have hsnb : (statmanNegB 1).unitSize ≤ 3 := by decide
  have hspb : (statmanPosB 1).unitSize ≤ 3 := by decide
  dsimp only [statmanBase]
  simp only [DTDeriv.width_vcomp, DTDeriv.height_vcomp, width_castFrom, height_castFrom,
    dtRuleStep, DTDeriv.ruleStep, DTDeriv.eqStep, DTDeriv.width, DTDeriv.height,
    DTForm.unitSize, DTForm.conn, DTRuleKind.prem, DTRuleKind.concl]
  constructor <;> omega

private theorem lproj_b_lproj_a_statmanS_top (m : Nat) :
    lproj (statmanAtomB (m + 1)) (lproj (statmanAtomA (m + 1)) (statmanS (m + 1))) =
      .or (.and .one .one)
        (lproj (statmanAtomB (m + 1)) (lproj (statmanAtomA (m + 1)) (statmanDisj (m + 1) m))) := by
  have hne : statmanAtomB (m + 1) ≠ statmanAtomA (m + 1) := by
    dsimp only [statmanAtomA, statmanAtomB]
    omega
  simp [statmanS, statmanDisj, statmanTerm, statmanConjChain, lproj, hne]

private theorem statmanDisj_succ_eq_or (m' i : Nat) :
    DTForm.or
      (DTForm.and (statmanConjChain (m' + 1) (i + 1) (statmanNegA (i + 1)))
                  (statmanConjChain (m' + 1) (i + 1) (statmanNegB (i + 1))))
      (statmanDisj (m' + 1) i) =
      statmanDisj (m' + 1) (i + 1) := by
  simp [statmanDisj, statmanTerm]

private def statmanTailLeft (m' : Nat) : (i : Nat) → i ≤ m' + 1 →
    DTsaDeriv (statmanDisj (m' + 1) i)
      (rproj (statmanAtomB (m' + 2)) (lproj (statmanAtomA (m' + 2)) (statmanDisj (m' + 2) i)))
  | 0, _ =>
      have heq : rproj (statmanAtomB (m' + 2))
          (lproj (statmanAtomA (m' + 2)) (statmanDisj (m' + 2) 0)) =
          statmanDisj (m' + 1) 0 := by
        have h1 : statmanAtomA 1 ≠ statmanAtomA (m' + 2) := by
          dsimp only [statmanAtomA]; omega
        have h2 : statmanAtomB 1 ≠ statmanAtomA (m' + 2) := by
          dsimp only [statmanAtomA, statmanAtomB]; omega
        have h3 : statmanAtomA 1 ≠ statmanAtomB (m' + 2) := by
          dsimp only [statmanAtomA, statmanAtomB]; omega
        have h4 : statmanAtomB 1 ≠ statmanAtomB (m' + 2) := by
          dsimp only [statmanAtomB]; omega
        simp [statmanDisj, lproj, rproj, h1, h2, h3, h4]
      castFrom (.form (statmanDisj (m' + 1) 0)) rfl heq.symm
  | i + 1, hi =>
      let m := m' + 1
      let a := statmanAtomA (m + 1)
      let b := statmanAtomB (m + 1)
      let X := statmanConjChain m (i + 1) (statmanNegA (i + 1))
      let Y := statmanConjChain m (i + 1) (statmanNegB (i + 1))
      have hX : rproj b (lproj a (statmanConjChain (m + 1) (i + 1) (statmanNegA (i + 1)))) =
          .and (.or .zero .one) X := by
        have h1 : rproj b (lproj a (statmanClause (m + 1))) = .or .zero .one := by
          have hne1 : b ≠ a := by dsimp [a, b, statmanAtomA, statmanAtomB]; omega
          have hne2 : a ≠ b := by dsimp [a, b, statmanAtomA, statmanAtomB]; omega
          simp [a, b, lproj, rproj, hne1, hne2]
        have h2 := rproj_b_lproj_a_statmanConjChain_eq m (i + 1) (statmanNegA (i + 1)) hi
          ⟨by simp [a, statmanAtomA, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) ≠ 2 * (m + 1))],
           by simp [b, statmanAtomB, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) ≠ 2 * (m + 1) + 1)]⟩
        have hgt : m + 1 > i + 1 := by omega
        have h2' : rproj b (lproj a (statmanConjChain m (i + 1) (statmanNegA (i + 1)))) = X := h2
        simp only [statmanConjChain, hgt, ite_true]
        rw [show ∀ U V : DTForm, lproj a (.and U V) = .and (lproj a U) (lproj a V)
              from fun _ _ => rfl,
            show ∀ U V : DTForm, rproj b (.and U V) = .and (rproj b U) (rproj b V)
              from fun _ _ => rfl,
            h1, h2']
      have hY : rproj b (lproj a (statmanConjChain (m + 1) (i + 1) (statmanNegB (i + 1)))) =
          .and (.or .zero .one) Y := by
        have h1 : rproj b (lproj a (statmanClause (m + 1))) = .or .zero .one := by
          have hne1 : b ≠ a := by dsimp [a, b, statmanAtomA, statmanAtomB]; omega
          have hne2 : a ≠ b := by dsimp [a, b, statmanAtomA, statmanAtomB]; omega
          simp [a, b, lproj, rproj, hne1, hne2]
        have h2 := rproj_b_lproj_a_statmanConjChain_eq m (i + 1) (statmanNegB (i + 1)) hi
          ⟨by simp [a, statmanAtomA, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) + 1 ≠ 2 * (m + 1))],
           by simp [b, statmanAtomB, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) + 1 ≠ 2 * (m + 1) + 1)]⟩
        have hgt : m + 1 > i + 1 := by omega
        have h2' : rproj b (lproj a (statmanConjChain m (i + 1) (statmanNegB (i + 1)))) = Y := h2
        simp only [statmanConjChain, hgt, ite_true]
        rw [show ∀ U V : DTForm, lproj a (.and U V) = .and (lproj a U) (lproj a V)
              from fun _ _ => rfl,
            show ∀ U V : DTForm, rproj b (.and U V) = .and (rproj b U) (rproj b V)
              from fun _ _ => rfl,
            h1, h2']
      have hdEq : DTEq (.and X Y) (.and (.and (.or .zero .one) X) (.and (.or .zero .one) Y)) :=
        .congAnd
          (.trans (.symm (.andOneL X)) (.congAnd (.symm (.orZeroL .one)) (.refl X)))
          (.trans (.symm (.andOneL Y)) (.congAnd (.symm (.orZeroL .one)) (.refl Y)))
      have htEq : rproj b (lproj a (statmanTerm (m + 1) (i + 1))) =
          .and (.and (.or .zero .one) X) (.and (.or .zero .one) Y) := by
        simp [statmanTerm, lproj, rproj, hX, hY]
      let stepHead := castFrom (DTDeriv.eqStep hdEq) rfl htEq.symm
      castFrom (.hcompOr stepHead (statmanTailLeft m' i (by omega)))
        (statmanDisj_succ_eq_or m' i)
        (by simp [m, a, b, statmanDisj, lproj, rproj])

private theorem hasCut_statmanTailLeft (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1), (statmanTailLeft m' i hi).hasCut = false
  | 0, _ => by
      rw [statmanTailLeft]
      simp only [hasCut_castFrom, DTDeriv.hasCut]
  | i + 1, hi => by
      rw [statmanTailLeft]
      simp only [hasCut_castFrom, DTDeriv.hasCut]
      simp [DTDeriv.eqStep, DTDeriv.hasCut, hasCut_statmanTailLeft m' i (by omega)]

private theorem height_statmanTailLeft (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1), (statmanTailLeft m' i hi).height ≤ 1
  | 0, _ => by
      rw [statmanTailLeft]
      simp only [height_castFrom, DTDeriv.height]
      omega
  | i + 1, hi => by
      have ih := height_statmanTailLeft m' i (by omega)
      rw [statmanTailLeft]
      simp only [height_castFrom, DTDeriv.height]
      omega

private theorem width_statmanTailLeft (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1),
      (statmanTailLeft m' i hi).width ≤ 2 * (statmanDisj (m' + 1) i).unitSize + 4 * (i + 1)
  | 0, _ => by
      rw [statmanTailLeft]
      simp only [width_castFrom, DTDeriv.width]
      omega
  | i + 1, hi => by
      have ih := width_statmanTailLeft m' i (by omega)
      have hXpos := DTForm.unitSize_pos
        (statmanConjChain (m' + 1) (i + 1) (statmanNegA (i + 1)))
      have hYpos := DTForm.unitSize_pos
        (statmanConjChain (m' + 1) (i + 1) (statmanNegB (i + 1)))
      rw [statmanTailLeft]
      simp only [width_castFrom, DTDeriv.width]
      simp only [DTDeriv.eqStep, DTDeriv.width, statmanDisj, statmanTerm,
        DTForm.unitSize] at ih ⊢
      omega

private def statmanTailRight (m' : Nat) : (i : Nat) → i ≤ m' + 1 →
    DTsaDeriv (statmanDisj (m' + 1) i)
      (rproj (statmanAtomA (m' + 2)) (statmanDisj (m' + 2) i))
  | 0, _ =>
      have heq : rproj (statmanAtomA (m' + 2)) (statmanDisj (m' + 2) 0) =
          statmanDisj (m' + 1) 0 := by
        have h1 : statmanAtomA 1 ≠ statmanAtomA (m' + 2) := by
          dsimp only [statmanAtomA]; omega
        have h2 : statmanAtomB 1 ≠ statmanAtomA (m' + 2) := by
          dsimp only [statmanAtomA, statmanAtomB]; omega
        simp [statmanDisj, rproj, h1, h2]
      castFrom (.form (statmanDisj (m' + 1) 0)) rfl heq.symm
  | i + 1, hi =>
      let m := m' + 1
      let a := statmanAtomA (m + 1)
      let X := statmanConjChain m (i + 1) (statmanNegA (i + 1))
      let Y := statmanConjChain m (i + 1) (statmanNegB (i + 1))
      let wkB := sksToDT (weakenFromZero (statmanPosB (m + 1)))
      let liftLeft : DTsaDeriv X (.and (.or .one (statmanPosB (m + 1))) X) :=
        (DTDeriv.eqStep (.trans (.symm (.andOneL X)) (.congAnd (.symm (.orZeroR .one)) (.refl X)))).vcomp
          (.hcompAnd (.hcompOr (.form .one) wkB) (.form X))
      let liftRight : DTsaDeriv Y (.and (.or .one (statmanPosB (m + 1))) Y) :=
        (DTDeriv.eqStep (.trans (.symm (.andOneL Y)) (.congAnd (.symm (.orZeroR .one)) (.refl Y)))).vcomp
          (.hcompAnd (.hcompOr (.form .one) wkB) (.form Y))
      have hX : rproj a (statmanConjChain (m + 1) (i + 1) (statmanNegA (i + 1))) =
          .and (.or .one (statmanPosB (m + 1))) X := by
        have h1 : rproj a (statmanClause (m + 1)) = .or .one (statmanPosB (m + 1)) := by
          have hne : statmanAtomB (m + 1) ≠ a := by
            dsimp [a, statmanAtomA, statmanAtomB]; omega
          simp [a, rproj, hne]
        have h2 := rproj_a_statmanConjChain_eq m (i + 1) (statmanNegA (i + 1)) hi
          (by simp [a, statmanAtomA, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) ≠ 2 * (m + 1))])
        have hgt : m + 1 > i + 1 := by omega
        have h2' : rproj a (statmanConjChain m (i + 1) (statmanNegA (i + 1))) = X := h2
        simp only [statmanConjChain, hgt, ite_true]
        rw [show ∀ U V : DTForm, rproj a (.and U V) = .and (rproj a U) (rproj a V)
              from fun _ _ => rfl,
            h1, h2']
      have hY : rproj a (statmanConjChain (m + 1) (i + 1) (statmanNegB (i + 1))) =
          .and (.or .one (statmanPosB (m + 1))) Y := by
        have h1 : rproj a (statmanClause (m + 1)) = .or .one (statmanPosB (m + 1)) := by
          have hne : statmanAtomB (m + 1) ≠ a := by
            dsimp [a, statmanAtomA, statmanAtomB]; omega
          simp [a, rproj, hne]
        have h2 := rproj_a_statmanConjChain_eq m (i + 1) (statmanNegB (i + 1)) hi
          (by simp [a, statmanAtomA, DTForm.hasAtom,
                beq_false_of_ne (by omega : 2 * (i + 1) + 1 ≠ 2 * (m + 1))])
        have hgt : m + 1 > i + 1 := by omega
        have h2' : rproj a (statmanConjChain m (i + 1) (statmanNegB (i + 1))) = Y := h2
        simp only [statmanConjChain, hgt, ite_true]
        rw [show ∀ U V : DTForm, rproj a (.and U V) = .and (rproj a U) (rproj a V)
              from fun _ _ => rfl,
            h1, h2']
      have htEq : rproj a (statmanTerm (m + 1) (i + 1)) =
          .and (.and (.or .one (statmanPosB (m + 1))) X)
               (.and (.or .one (statmanPosB (m + 1))) Y) := by
        simp [statmanTerm, rproj, hX, hY]
      let stepHead := castFrom (DTDeriv.hcompAnd liftLeft liftRight) rfl htEq.symm
      castFrom (.hcompOr stepHead (statmanTailRight m' i (by omega)))
        (statmanDisj_succ_eq_or m' i)
        (by simp [m, a, statmanDisj, rproj])

private theorem hasCut_statmanTailRight (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1), (statmanTailRight m' i hi).hasCut = false
  | 0, _ => by
      rw [statmanTailRight]
      simp only [hasCut_castFrom, DTDeriv.hasCut]
  | i + 1, hi => by
      rw [statmanTailRight]
      simp only [hasCut_castFrom, DTDeriv.hasCut]
      simp [DTDeriv.hasCut_vcomp, DTDeriv.hasCut, DTDeriv.eqStep, hasCut_sksToDT,
        hasCut_weakenFromZero, hasCut_statmanTailRight m' i (by omega)]

private theorem height_statmanTailRight (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1), (statmanTailRight m' i hi).height ≤ 6
  | 0, _ => by
      rw [statmanTailRight]
      simp only [height_castFrom, DTDeriv.height]
      omega
  | i + 1, hi => by
      have ih := height_statmanTailRight m' i (by omega)
      have hwk : (weakenFromZero (statmanPosB (m' + 1 + 1))).height ≤ 4 :=
        height_weakenFromZero _
      rw [statmanTailRight]
      simp only [height_castFrom, DTDeriv.height]
      simp only [DTDeriv.height_vcomp, DTDeriv.height, DTDeriv.eqStep, height_sksToDT]
      omega

private theorem width_statmanTailRight (m' : Nat) :
    ∀ (i : Nat) (hi : i ≤ m' + 1),
      (statmanTailRight m' i hi).width ≤ 2 * (statmanDisj (m' + 1) i).unitSize + 18 * (i + 1)
  | 0, _ => by
      rw [statmanTailRight]
      simp only [width_castFrom, DTDeriv.width]
      omega
  | i + 1, hi => by
      have ih := width_statmanTailRight m' i (by omega)
      have hwk : (weakenFromZero (statmanPosB (m' + 1 + 1))).width ≤ 8 := by
        simpa [DTForm.unitSize] using width_weakenFromZero (statmanPosB (m' + 1 + 1))
      have hXpos := DTForm.unitSize_pos
        (statmanConjChain (m' + 1) (i + 1) (statmanNegA (i + 1)))
      have hYpos := DTForm.unitSize_pos
        (statmanConjChain (m' + 1) (i + 1) (statmanNegB (i + 1)))
      rw [statmanTailRight]
      simp only [width_castFrom, DTDeriv.width]
      simp only [DTDeriv.width_vcomp, DTDeriv.width, DTDeriv.eqStep, width_sksToDT,
        statmanDisj, statmanTerm, DTForm.unitSize] at ih ⊢
      omega

private def statmanTailLeftTop (k : Nat) :
    DTsaDeriv (statmanDisj (k + 1) (k + 1))
      (rproj (statmanAtomB (k + 2)) (lproj (statmanAtomA (k + 2)) (statmanDisj (k + 2) (k + 1)))) :=
  statmanTailLeft k (k + 1) (Nat.le_refl (k + 1))

private theorem hasCut_statmanTailLeftTop (k : Nat) :
    (statmanTailLeftTop k).hasCut = false :=
  hasCut_statmanTailLeft k (k + 1) (Nat.le_refl (k + 1))

private theorem height_statmanTailLeftTop (k : Nat) :
    (statmanTailLeftTop k).height ≤ 1 :=
  height_statmanTailLeft k (k + 1) (Nat.le_refl (k + 1))

private theorem width_statmanTailLeftTop (k : Nat) :
    (statmanTailLeftTop k).width ≤
      2 * (statmanDisj (k + 1) (k + 1)).unitSize + 4 * (k + 1 + 1) :=
  width_statmanTailLeft k (k + 1) (Nat.le_refl (k + 1))

private def statmanTailRightTop (k : Nat) :
    DTsaDeriv (statmanDisj (k + 1) (k + 1))
      (rproj (statmanAtomA (k + 2)) (statmanDisj (k + 2) (k + 1))) :=
  statmanTailRight k (k + 1) (Nat.le_refl (k + 1))

private theorem hasCut_statmanTailRightTop (k : Nat) :
    (statmanTailRightTop k).hasCut = false :=
  hasCut_statmanTailRight k (k + 1) (Nat.le_refl (k + 1))

private theorem height_statmanTailRightTop (k : Nat) :
    (statmanTailRightTop k).height ≤ 6 :=
  height_statmanTailRight k (k + 1) (Nat.le_refl (k + 1))

private theorem width_statmanTailRightTop (k : Nat) :
    (statmanTailRightTop k).width ≤
      2 * (statmanDisj (k + 1) (k + 1)).unitSize + 18 * (k + 1 + 1) :=
  width_statmanTailRight k (k + 1) (Nat.le_refl (k + 1))

private theorem statmanDisj_eq_statmanS_succ (k : Nat) :
    statmanDisj (k + 1) (k + 1) = statmanS (k + 1) := by
  simp [statmanS, statmanDisj]

/-- Figure 7 inductive derivation `S_{k+1} ⊢ S_{k+2}`: cut-free with width `O(n^2)` and
depth-linear height `O(n)`. -/
def statmanStep (k : Nat) : DTsaDeriv (statmanS (k + 1)) (statmanS (k + 2)) :=
  let m := k + 1
  let a := statmanAtomA (m + 1)
  let b := statmanAtomB (m + 1)
  let pi := cocontractAtom a (statmanS m)
  let rho := atomIntroLeftPoly b (statmanS m)
  let phiBody := lproj b (lproj a (statmanDisj (m + 1) m))
  let phi : DTsaDeriv .one (lproj b (lproj a (statmanS (m + 1)))) :=
    castFrom
      ((DTDeriv.eqStep (.symm (.orZeroR .one))).vcomp
        (.hcompOr (.eqStep (.symm (.andOneL .one))) (sksToDT (weakenFromZero phiBody))))
      rfl (lproj_b_lproj_a_statmanS_top m).symm
  have hrbEq :
      .or (.and .one .zero)
          (rproj (statmanAtomB (k + 2)) (lproj (statmanAtomA (k + 2)) (statmanDisj (k + 2) (k + 1)))) =
        rproj b (lproj a (statmanS (m + 1))) := by
    have hne : b ≠ a := by dsimp [a, b, statmanAtomA, statmanAtomB]; omega
    simp [m, a, b, statmanS, statmanDisj, statmanTerm, statmanConjChain, lproj, rproj, hne]
  let rbRaw :=
    (DTDeriv.eqStep (.symm (.orZeroL (statmanDisj (k + 1) (k + 1))))).vcomp
      (.hcompOr (sksToDT (weakenFromZero (.and .one .zero)))
        (statmanTailLeftTop k))
  let rb : DTsaDeriv (statmanS m) (rproj b (lproj a (statmanS (m + 1)))) :=
    castFrom rbRaw (statmanDisj_eq_statmanS_succ k) hrbEq
  let chi := mergeProjCutFree b (lproj a (statmanS (m + 1)))
  let leftBranch : DTsaDeriv (statmanS m) (lproj a (statmanS (m + 1))) :=
    rho.vcomp ((DTDeriv.hcompAtom b phi rb).vcomp chi)
  have hraEq :
      .or (.and .zero (statmanNegB (m + 1)))
          (rproj (statmanAtomA (k + 2)) (statmanDisj (k + 2) (k + 1))) =
        rproj a (statmanS (m + 1)) := by
    have hne : statmanAtomB (m + 1) ≠ a := by
      dsimp [a, statmanAtomA, statmanAtomB]; omega
    simp [m, a, statmanS, statmanDisj, statmanTerm, statmanConjChain, rproj, hne]
  let psiRaw :=
    (DTDeriv.eqStep (.symm (.orZeroL (statmanDisj (k + 1) (k + 1))))).vcomp
      (.hcompOr (sksToDT (weakenFromZero (.and .zero (statmanNegB (m + 1)))))
        (statmanTailRightTop k))
  let psi : DTsaDeriv (statmanS m) (rproj a (statmanS (m + 1))) :=
    castFrom psiRaw (statmanDisj_eq_statmanS_succ k) hraEq
  let theta := mergeProjCutFree a (statmanS (m + 1))
  pi.vcomp ((DTDeriv.hcompAtom a leftBranch psi).vcomp theta)

/-- `statmanStep k` (`S_{k+1} ⊢ S_{k+2}`) is cut-free (`hasCut = false`). -/
theorem hasCut_statmanStep (k : Nat) : (statmanStep k).hasCut = false := by
  dsimp only [statmanStep]
  simp [DTDeriv.hasCut_vcomp, DTDeriv.hasCut, hasCut_castFrom, hasCut_cocontractAtom,
    hasCut_atomIntroLeftPoly, hasCut_sksToDT, hasCut_weakenFromZero, hasCut_statmanTailLeftTop,
    hasCut_statmanTailRightTop, hasCut_mergeProjCutFree]

/-- Width bound for `statmanStep k`: `width ≤ 16 * (statmanS (k + 2)).unitSize`. -/
theorem width_statmanStep (k : Nat) :
    (statmanStep k).width ≤ 16 * (statmanS (k + 2)).unitSize := by
  have hSm := unitSize_statmanS (k + 1) (by omega)
  have hSm1 : (statmanS (k + 1 + 1)).unitSize = 4 * (k + 1 + 1) * (k + 1 + 1) + 4 :=
    unitSize_statmanS (k + 2) (by omega)
  have hDm : (statmanDisj (k + 1) (k + 1)).unitSize = 4 + 4 * (k + 1) * (k + 1) := by
    simpa [show 2 * (k + 1) - (k + 1) = k + 1 by omega] using
      unitSize_statmanDisj (k + 1) (k + 1) (Nat.le_refl _)
  have hmono : (statmanS (k + 1)).unitSize ≤ (statmanS (k + 1 + 1)).unitSize :=
    unitSize_statmanS_mono (by omega)
  have hpi := width_cocontractAtom (statmanAtomA (k + 1 + 1)) (statmanS (k + 1))
  have hrho := width_atomIntroLeftPoly (statmanAtomB (k + 1 + 1)) (statmanS (k + 1))
  have hphiBody :
      (lproj (statmanAtomB (k + 1 + 1))
        (lproj (statmanAtomA (k + 1 + 1)) (statmanDisj (k + 1 + 1) (k + 1)))).unitSize ≤
      (statmanS (k + 1 + 1)).unitSize := by
    refine Nat.le_trans (unitSize_lproj_le _ _) (Nat.le_trans (unitSize_lproj_le _ _) ?_)
    simp [statmanS, statmanDisj, DTForm.unitSize]
  have hwkPhi :
      (weakenFromZero (lproj (statmanAtomB (k + 1 + 1))
        (lproj (statmanAtomA (k + 1 + 1)) (statmanDisj (k + 1 + 1) (k + 1))))).width ≤
      4 * (statmanS (k + 1 + 1)).unitSize :=
    Nat.le_trans (width_weakenFromZero _) (Nat.mul_le_mul_left 4 hphiBody)
  have hwkZero : (weakenFromZero (.and .one .zero)).width ≤ 8 := by
    simpa [DTForm.unitSize] using width_weakenFromZero (.and .one .zero)
  have hwkNeg : (weakenFromZero (.and .zero (statmanNegB (k + 1 + 1)))).width ≤ 12 := by
    simpa [DTForm.unitSize] using width_weakenFromZero (.and .zero (statmanNegB (k + 1 + 1)))
  have htl := width_statmanTailLeftTop k
  have htr := width_statmanTailRightTop k
  have hchi := width_mergeProjCutFree_of_noNested (statmanAtomB (k + 1 + 1))
    (lproj (statmanAtomA (k + 1 + 1)) (statmanS (k + 1 + 1)))
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _
      (hasNestedAtom_lproj (statmanAtomA (k + 1 + 1)) _ (hasNestedAtom_statmanS (k + 1 + 1)))
      (statmanAtomB (k + 1 + 1)))
  have hchi' :
      (mergeProjCutFree (statmanAtomB (k + 1 + 1))
        (lproj (statmanAtomA (k + 1 + 1)) (statmanS (k + 1 + 1)))).width ≤
      2 * (statmanS (k + 1 + 1)).unitSize :=
    Nat.le_trans hchi
      (Nat.mul_le_mul_left 2 (unitSize_lproj_le (statmanAtomA (k + 1 + 1)) (statmanS (k + 1 + 1))))
  have htheta := width_mergeProjCutFree_of_noNested (statmanAtomA (k + 1 + 1))
    (statmanS (k + 1 + 1))
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _ (hasNestedAtom_statmanS (k + 1 + 1))
      (statmanAtomA (k + 1 + 1)))
  have hm2 : k + 1 + 1 ≤ (k + 1 + 1) * (k + 1 + 1) := Nat.le_mul_self (k + 1 + 1)
  have hm4 : 4 * (k + 1 + 1) ≤ 4 * (k + 1 + 1) * (k + 1 + 1) := by
    rw [Nat.mul_assoc 4 (k + 1 + 1) (k + 1 + 1)]
    exact Nat.mul_le_mul_left 4 hm2
  have ha16 : 16 ≤ 4 * (k + 1 + 1) * (k + 1 + 1) := by
    have h4 : 2 * 2 ≤ (k + 1 + 1) * (k + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc 4 (k + 1 + 1) (k + 1 + 1)]
    exact Nat.mul_le_mul_left 4 h4
  change (statmanStep k).width ≤ 16 * (statmanS (k + 1 + 1)).unitSize
  dsimp only [statmanStep]
  simp only [DTDeriv.width_vcomp, width_castFrom, DTDeriv.width, DTDeriv.eqStep,
    width_sksToDT, DTForm.unitSize] at hpi hrho hwkPhi hwkZero hwkNeg htl htr hchi' htheta ⊢
  omega

/-- Linear height bound for `statmanStep k`: `height ≤ 14 * (k + 2) + 45`. -/
theorem height_statmanStep (k : Nat) :
    (statmanStep k).height ≤ 14 * (k + 2) + 45 := by
  have hdSm : (statmanS (k + 1)).astDepth ≤ 2 * (k + 1) + 3 := astDepth_statmanS (k + 1)
  have hdSm1 : (statmanS (k + 1 + 1)).astDepth ≤ 2 * (k + 1 + 1) + 3 := astDepth_statmanS (k + 2)
  have hpi := height_cocontractAtom (statmanAtomA (k + 1 + 1)) (statmanS (k + 1))
  have hrho := height_atomIntroLeftPoly (statmanAtomB (k + 1 + 1)) (statmanS (k + 1))
  have hwk1 := height_weakenFromZero
    (lproj (statmanAtomB (k + 1 + 1))
      (lproj (statmanAtomA (k + 1 + 1)) (statmanDisj (k + 1 + 1) (k + 1))))
  have hwk2 := height_weakenFromZero (.and .one .zero)
  have hwk3 := height_weakenFromZero (.and .zero (statmanNegB (k + 1 + 1)))
  have htl := height_statmanTailLeftTop k
  have htr := height_statmanTailRightTop k
  have hdLA : (lproj (statmanAtomA (k + 1 + 1)) (statmanS (k + 1 + 1))).astDepth ≤
      (statmanS (k + 1 + 1)).astDepth := by
    clear hdSm hdSm1 hpi hrho hwk1 hwk2 hwk3 htl htr
    induction (statmanS (k + 1 + 1)) with
    | zero | one => simp [lproj, DTForm.astDepth]
    | or A B ihA ihB | and A B ihA ihB => simp [lproj, DTForm.astDepth]; omega
    | atom c A B ihA ihB =>
        dsimp only [lproj]
        split <;> simp only [DTForm.astDepth] <;> omega
  have hchi := height_mergeProjCutFree_of_noNested (statmanAtomB (k + 1 + 1))
    (lproj (statmanAtomA (k + 1 + 1)) (statmanS (k + 1 + 1)))
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _
      (hasNestedAtom_lproj (statmanAtomA (k + 1 + 1)) _ (hasNestedAtom_statmanS (k + 1 + 1)))
      (statmanAtomB (k + 1 + 1)))
  have htheta := height_mergeProjCutFree_of_noNested (statmanAtomA (k + 1 + 1))
    (statmanS (k + 1 + 1))
    (hasNestedAtomOf_eq_false_of_hasNestedAtom _ (hasNestedAtom_statmanS (k + 1 + 1))
      (statmanAtomA (k + 1 + 1)))
  dsimp only [statmanStep]
  simp only [DTDeriv.height_vcomp, height_castFrom, DTDeriv.height, DTDeriv.eqStep,
    height_sksToDT] at hpi hrho hwk1 hwk2 hwk3 htl htr hchi htheta ⊢
  omega

/-- Constructive cut-free proof `1 ⊢ S_n` of polynomial size for every `n`. -/
def statmanProof : (n : Nat) → DTsaDeriv .one (statmanS n)
  | 0 => .form .one
  | 1 => statmanBase
  | n + 2 => (statmanProof (n + 1)).vcomp (statmanStep n)

/-- `statmanProof n` is strictly cut-free (`hasCut = false`) for every `n`. -/
theorem hasCut_statmanProof : ∀ n : Nat, (statmanProof n).hasCut = false
  | 0 => rfl
  | 1 => hasCut_statmanBase
  | n + 2 => by
      simp [statmanProof, DTDeriv.hasCut_vcomp, hasCut_statmanProof (n + 1), hasCut_statmanStep n]

/-- Every Statman formula `S_n` is a semantic tautology (`(statmanS n).IsTaut`). -/
theorem isTaut_statmanS (n : Nat) : (statmanS n).IsTaut := by
  intro X
  exact (statmanProof n).sound X rfl

/-- Linear width bound `width(π_n) ≤ 16 * (statmanS n).unitSize` (`= O(n^2) = O(m)`). -/
theorem width_statmanProof :
    ∀ (n : Nat), 1 ≤ n → (statmanProof n).width ≤ 16 * (statmanS n).unitSize
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
      have hb := width_height_statmanBase.1
      have hs : (statmanS 1).unitSize = 8 := unitSize_statmanS 1 (by omega)
      change statmanBase.width ≤ 16 * (statmanS 1).unitSize
      omega
  | n + 2, _ => by
      have ih := width_statmanProof (n + 1) (by omega)
      have hs := width_statmanStep n
      have hmono : (statmanS (n + 1)).unitSize ≤ (statmanS (n + 2)).unitSize :=
        unitSize_statmanS_mono (by omega)
      simp only [statmanProof, DTDeriv.width_vcomp]
      omega

/-- Quadratic height bound `height(π_n) ≤ 60 * n^2` (`= O(m)`). -/
theorem height_statmanProof :
    ∀ (n : Nat), 1 ≤ n → (statmanProof n).height ≤ 60 * n * n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
      have hb := width_height_statmanBase.2
      change statmanBase.height ≤ 60 * 1 * 1
      omega
  | n + 2, _ => by
      have ih := height_statmanProof (n + 1) (by omega)
      have hs := height_statmanStep n
      simp only [statmanProof, DTDeriv.height_vcomp]
      have hsq : 60 * (n + 2) * (n + 2) = 60 * (n + 1) * (n + 1) + 120 * (n + 1) + 60 := by
        have h1 : (n + 2) * (n + 2) = (n + 1) * (n + 1) + 2 * (n + 1) + 1 := by
          rw [show n + 2 = (n + 1) + 1 from rfl, Nat.add_mul, Nat.mul_add]
          omega
        rw [Nat.mul_assoc 60 (n + 2) (n + 2), h1, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
        omega
      omega

/-- **Theorem 6.2 (Polynomial-Size Cut-Free Proofs of Statman Tautologies):** for every `n ≥ 1`,
`statmanProof n` is a cut-free `DTsa` derivation `1 ⊢ S_n` of tight size `O(m^2)` (where `m` is
`S_n.unitSize`), hence satisfying `size^2 ≤ O(m^5)` (`O(m^{2.5})`). -/
theorem theorem6_2_statman_poly_cutFree (n : Nat) (hn : 1 ≤ n) :
    let m := (statmanS n).unitSize
    ∃ π : DTsaDeriv .one (statmanS n),
      π.hasCut = false ∧
      π.width ≤ 16 * m ∧
      π.height ≤ 15 * m ∧
      π.size ≤ 256 * m * m ∧
      π.size * π.size ≤ (256 * 256) * (m * m * m * m * m) := by
  intro m
  have hm : m = 4 * n * n + 4 := unitSize_statmanS n hn
  have hpos : 1 ≤ m := (statmanS n).unitSize_pos
  have hw := width_statmanProof n hn
  have hh0 := height_statmanProof n hn
  have h15 : 60 * n * n ≤ 15 * (4 * n * n + 4) := by
    have hmul : 15 * (4 * n * n) = 60 * n * n := by
      rw [← Nat.mul_assoc 15 (4 * n) n, ← Nat.mul_assoc 15 4 n]
    rw [Nat.mul_add, hmul]
    omega
  have hh : (statmanProof n).height ≤ 15 * m := by
    rw [hm]
    omega
  have harith : (16 * m) * (16 * m) = 256 * m * m := by
    rw [Nat.mul_assoc 16 m (16 * m), Nat.mul_left_comm m 16 m, ← Nat.mul_assoc 16 16 (m * m),
      ← Nat.mul_assoc 256 m m]
  have hsz : (statmanProof n).size ≤ 256 * m * m := by
    have hs := (statmanProof n).size_le_width_mul_height_succ
    have hmul : (statmanProof n).width * ((statmanProof n).height + 1) ≤ (16 * m) * (16 * m) :=
      Nat.mul_le_mul hw (by omega)
    omega
  refine ⟨statmanProof n, hasCut_statmanProof n, hw, hh, hsz, ?_⟩
  have hsq : (statmanProof n).size * (statmanProof n).size ≤ (256 * m * m) * (256 * m * m) :=
    Nat.mul_le_mul hsz hsz
  have hpow4 : (256 * m * m) * (256 * m * m) = (256 * 256) * (m * m * m * m) := by
    rw [Nat.mul_assoc 256 m m, Nat.mul_assoc 256 (m * m) _,
      Nat.mul_left_comm (m * m) 256 (m * m), ← Nat.mul_assoc 256 256 _,
      Nat.mul_assoc (m * m) m m]
  have hm5 : m * m * m * m ≤ m * m * m * m * m := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (m * m * m * m) hpos
  exact Nat.le_trans hsq (by rw [hpow4]; exact Nat.mul_le_mul_left _ hm5)

/-! ## Section 4: Strict & Ordered Decision Trees (Lemma 7.1, Remarks 7.2–7.3, Theorem 7.4) -/

/-- Total strict ordering over atom identifiers (`Nat`):
- `lt`: strict comparator `lt a b = true` iff `a < b`;
- `irrefl`: `lt a a = false`;
- `trans`: transitivity of `lt`;
- `total`: totality on distinct atoms. -/
structure StrictAtomOrder where
  lt : Nat → Nat → Bool
  irrefl : ∀ a : Nat, lt a a = false
  trans : ∀ a b c : Nat, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b : Nat, a ≠ b → lt a b = true ∨ lt b a = true

/-- Canonical ascending natural-number atom order `0 < 1 < 2 < ...`. -/
def natAscOrder : StrictAtomOrder where
  lt a b := decide (a < b)
  irrefl a := by simp
  trans a b c h1 h2 := by simp at h1 h2 ⊢; omega
  total a b hne := by simp; omega

/-- Helper checking that `A` is a strict decision tree whose path atoms strictly ascend above
`prev` under `lt`. -/
def isOrderedDTAux (lt : Nat → Nat → Bool) (prev : Option Nat) : DTForm → Bool
  | .zero | .one => true
  | .or _ _ | .and _ _ => false
  | .atom a L R =>
      let ok := match prev with
        | none => true
        | some p => lt p a
      ok && isOrderedDTAux lt (some a) L && isOrderedDTAux lt (some a) R

/-- Is `A` an ordered strict decision tree respecting `lt` (Remark 7.2)? -/
def isOrderedDT (lt : Nat → Nat → Bool) (A : DTForm) : Bool :=
  isOrderedDTAux lt none A

/-- Monotonicity of `isOrderedDTAux` when decreasing the lower-bound predecessor `p < q`. -/
theorem isOrderedDTAux_weaken_prev (ord : StrictAtomOrder) (p q : Nat) (hpq : ord.lt p q = true) :
    ∀ A : DTForm, isOrderedDTAux ord.lt (some q) A = true →
      isOrderedDTAux ord.lt (some p) A = true
  | .zero, _ | .one, _ => rfl
  | .or _ _, h | .and _ _, h => by simp [isOrderedDTAux] at h
  | .atom a L R, h => by
      simp only [isOrderedDTAux, Bool.and_eq_true] at h ⊢
      exact ⟨⟨ord.trans p q a hpq h.1.1, h.1.2⟩, h.2⟩

/-- Dropping the lower-bound predecessor preserves `isOrderedDTAux`. -/
theorem isOrderedDTAux_weaken_none (ord : StrictAtomOrder) (q : Nat) :
    ∀ A : DTForm, isOrderedDTAux ord.lt (some q) A = true →
      isOrderedDTAux ord.lt none A = true
  | .zero, _ | .one, _ => rfl
  | .or _ _, h | .and _ _, h => by simp [isOrderedDTAux] at h
  | .atom a L R, h => by
      simp only [isOrderedDTAux, Bool.and_eq_true] at h ⊢
      exact ⟨⟨trivial, h.1.2⟩, h.2⟩

/-- Every ordered decision tree belongs to `SDT` (`InSDT B`). -/
theorem inSDT_of_isOrderedDT (lt : Nat → Nat → Bool) {B : DTForm}
    (h : isOrderedDT lt B = true) : InSDT B := by
  refine ⟨B, .refl B, ?_⟩
  have aux : ∀ prev (X : DTForm), isOrderedDTAux lt prev X = true → X.hasOrAnd = false := by
    intro prev X hX
    induction X generalizing prev with
    | zero | one => rfl
    | or _ _ | and _ _ => simp [isOrderedDTAux] at hX
    | atom a L R ihL ihR =>
        simp only [isOrderedDTAux, Bool.and_eq_true] at hX
        simp [DTForm.hasOrAnd, ihL (some a) hX.1.2, ihR (some a) hX.2]
  exact aux none B h

private theorem hasAtom_eq_false_of_isOrderedDTAux_le (ord : StrictAtomOrder) :
    ∀ (X : DTForm) (prev p : Nat),
      (prev = p ∨ ord.lt p prev = true) →
      isOrderedDTAux ord.lt (some prev) X = true →
      X.hasAtom p = false
  | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .or _ _, _, _, _, h => by simp [isOrderedDTAux] at h
  | .and _ _, _, _, _, h => by simp [isOrderedDTAux] at h
  | .atom a L R, prev, p, hle, h => by
      simp only [isOrderedDTAux, Bool.and_eq_true] at h
      have hlt : ord.lt p a = true := by
        rcases hle with rfl | hlt
        · exact h.1.1
        · exact ord.trans p prev a hlt h.1.1
      have hne : a ≠ p := by
        intro heq
        subst heq
        rw [ord.irrefl a] at hlt
        cases hlt
      have hL := hasAtom_eq_false_of_isOrderedDTAux_le ord L a p (Or.inr hlt) h.1.2
      have hR := hasAtom_eq_false_of_isOrderedDTAux_le ord R a p (Or.inr hlt) h.2
      simp [DTForm.hasAtom, beq_false_of_ne hne, hL, hR]

private theorem eval_setAtom_of_hasAtom_false (a : Nat) (v : Bool) (X : Nat → Bool) :
    ∀ A : DTForm, A.hasAtom a = false →
      A.eval (fun k => if k = a then v else X k) = A.eval X
  | .zero, _ | .one, _ => rfl
  | .or A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.eval, eval_setAtom_of_hasAtom_false a v X A h.1,
        eval_setAtom_of_hasAtom_false a v X B h.2]
  | .and A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.eval, eval_setAtom_of_hasAtom_false a v X A h.1,
        eval_setAtom_of_hasAtom_false a v X B h.2]
  | .atom b A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      have hne : b ≠ a := h.1.1
      simp [DTForm.eval, hne, eval_setAtom_of_hasAtom_false a v X A h.1.2,
        eval_setAtom_of_hasAtom_false a v X B h.2]

/-- **Remark 7.3 (Ordered Decision Tree Tautology Completeness):** every tautological ordered
decision tree is `=`-equivalent to unit `1`. -/
theorem orderedDT_taut_dtEq_one (ord : StrictAtomOrder) :
    ∀ (B : DTForm), isOrderedDT ord.lt B = true → B.IsTaut → DTEq B .one
  | .zero, _, ht => by
      have h := ht (fun _ => false)
      cases h
  | .one, _, _ => .refl .one
  | .or _ _, h, _ | .and _ _, h, _ => by simp [isOrderedDT, isOrderedDTAux] at h
  | .atom a L R, h, ht => by
      simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at h
      have haL : L.hasAtom a = false :=
        hasAtom_eq_false_of_isOrderedDTAux_le ord L a a (Or.inl rfl) h.1.2
      have haR : R.hasAtom a = false :=
        hasAtom_eq_false_of_isOrderedDTAux_le ord R a a (Or.inl rfl) h.2
      have hLtaut : L.IsTaut := by
        intro X
        have hX := ht (fun k => if k = a then false else X k)
        simp only [DTForm.eval, ite_true] at hX
        rwa [eval_setAtom_of_hasAtom_false a false X L haL] at hX
      have hRtaut : R.IsTaut := by
        intro X
        have hX := ht (fun k => if k = a then true else X k)
        simp only [DTForm.eval, ite_true] at hX
        rwa [eval_setAtom_of_hasAtom_false a true X R haR] at hX
      have hL1 := orderedDT_taut_dtEq_one ord L
        (isOrderedDTAux_weaken_none ord a L h.1.2) hLtaut
      have hR1 := orderedDT_taut_dtEq_one ord R
        (isOrderedDTAux_weaken_none ord a R h.2) hRtaut
      exact .trans (.congAtom a hL1 hR1) (.atomOne a)

private theorem hasAnyAtom_eq_false_of_atoms_nil :
    ∀ A : DTForm, A.atoms = [] → A.hasAnyAtom = false
  | .zero, _ | .one, _ => rfl
  | .or A B, h | .and A B, h => by
      have hA : A.hasAnyAtom = false := by
        apply hasAnyAtom_eq_false_of_atoms_nil
        cases hc : A.atoms with
        | nil => rfl
        | cons x _ =>
            have hx : A.hasAtom x = true :=
              (DTForm.mem_atoms_iff x A).mp (by rw [hc]; exact List.mem_cons_self)
            have hx' : (DTForm.or A B).hasAtom x = true := by simp [DTForm.hasAtom, hx]
            have hx'' : (DTForm.and A B).hasAtom x = true := by simp [DTForm.hasAtom, hx]
            first
              | exact absurd ((DTForm.mem_atoms_iff x (.or A B)).mpr hx') (by rw [h]; simp)
              | exact absurd ((DTForm.mem_atoms_iff x (.and A B)).mpr hx'') (by rw [h]; simp)
      have hB : B.hasAnyAtom = false := by
        apply hasAnyAtom_eq_false_of_atoms_nil
        cases hc : B.atoms with
        | nil => rfl
        | cons x _ =>
            have hx : B.hasAtom x = true :=
              (DTForm.mem_atoms_iff x B).mp (by rw [hc]; exact List.mem_cons_self)
            have hx' : (DTForm.or A B).hasAtom x = true := by simp [DTForm.hasAtom, hx]
            have hx'' : (DTForm.and A B).hasAtom x = true := by simp [DTForm.hasAtom, hx]
            first
              | exact absurd ((DTForm.mem_atoms_iff x (.or A B)).mpr hx') (by rw [h]; simp)
              | exact absurd ((DTForm.mem_atoms_iff x (.and A B)).mpr hx'') (by rw [h]; simp)
      simp [DTForm.hasAnyAtom, hA, hB]
  | .atom a A B, h => by
      have ha : (DTForm.atom a A B).hasAtom a = true := by simp [DTForm.hasAtom]
      exact absurd ((DTForm.mem_atoms_iff a (.atom a A B)).mpr ha) (by rw [h]; simp)

private theorem dtNorm_eq_unit_of_hasAnyAtom_false (X : Nat → Bool) :
    ∀ A : DTForm, A.hasAnyAtom = false →
      dtNorm A = (if A.eval X then .one else .zero)
  | .zero, _ => rfl
  | .one, _ => rfl
  | .or A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      have ihA := dtNorm_eq_unit_of_hasAnyAtom_false X A h.1
      have ihB := dtNorm_eq_unit_of_hasAnyAtom_false X B h.2
      simp only [dtNorm, DTForm.eval]
      rw [ihA, ihB]
      by_cases hA : A.eval X = true <;> by_cases hB : B.eval X = true <;> simp [hA, hB] <;> rfl
  | .and A B, h => by
      simp only [DTForm.hasAnyAtom, Bool.or_eq_false_iff] at h
      have ihA := dtNorm_eq_unit_of_hasAnyAtom_false X A h.1
      have ihB := dtNorm_eq_unit_of_hasAnyAtom_false X B h.2
      simp only [dtNorm, DTForm.eval]
      rw [ihA, ihB]
      by_cases hA : A.eval X = true <;> by_cases hB : B.eval X = true <;> simp [hA, hB] <;> rfl
  | .atom _ _ _, h => by simp [DTForm.hasAnyAtom] at h

private def pickMinAtom (lt : Nat → Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match pickMinAtom lt xs with
      | none => some x
      | some m => if lt x m then some x else some m

private theorem pickMinAtom_cons (lt : Nat → Nat → Bool) (x : Nat) (xs : List Nat) :
    pickMinAtom lt (x :: xs) =
      match pickMinAtom lt xs with
      | none => some x
      | some m => if lt x m then some x else some m :=
  rfl

private theorem pickMinAtom_spec (ord : StrictAtomOrder) :
    ∀ (xs : List Nat), xs ≠ [] →
      ∃ a, pickMinAtom ord.lt xs = some a ∧ a ∈ xs ∧
        ∀ x ∈ xs, x = a ∨ ord.lt a x = true
  | [], h => absurd rfl h
  | x :: xs, _ => by
      cases xs with
      | nil =>
          exact ⟨x, rfl, List.mem_cons_self, fun y hy => by
            simp only [List.mem_singleton] at hy
            exact Or.inl hy⟩
      | cons y ys =>
          obtain ⟨m, hmEq, hmMem, hmMin⟩ := pickMinAtom_spec ord (y :: ys) (by simp)
          rw [pickMinAtom_cons, hmEq]
          dsimp only
          split
          · rename_i hlt
            refine ⟨x, rfl, List.mem_cons_self, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl rfl
            · rcases hmMin z hz' with rfl | hmz
              · exact Or.inr hlt
              · exact Or.inr (ord.trans x m z hlt hmz)
          · rename_i hnlt
            refine ⟨m, rfl, List.mem_cons_of_mem x hmMem, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with hzx | hz'
            · rw [hzx]
              by_cases hxm : x = m
              · exact Or.inl hxm
              · rcases ord.total x m hxm with hlt | hgt
                · simp [hlt] at hnlt
                · exact Or.inr hgt
            · exact hmMin z hz'

private structure Lem71Res (ord : StrictAtomOrder) (A : DTForm) where
  B : DTForm
  ordB : isOrderedDT ord.lt B = true
  subB : ∀ x : Nat, B.hasAtom x = true → A.hasAtom x = true
  d1 : DTsaDeriv B A
  hd1 : d1.hasCut = false
  d2 : DTsaDeriv A B
  hd2 : d2.hasId = false

private def lem71Aux (ord : StrictAtomOrder) :
    (k : Nat) → (A : DTForm) → A.atoms.length ≤ k → Lem71Res ord A
  | _, .zero, _ =>
      { B := .zero, ordB := rfl, subB := fun _ h => h,
        d1 := .form .zero, hd1 := rfl, d2 := .form .zero, hd2 := rfl }
  | _, .one, _ =>
      { B := .one, ordB := rfl, subB := fun _ h => h,
        d1 := .form .one, hd1 := rfl, d2 := .form .one, hd2 := rfl }
  | 0, A, hk =>
      have hnil : A.atoms = [] := by
        cases h : A.atoms with
        | nil => rfl
        | cons _ _ => simp [h] at hk
      have hna := hasAnyAtom_eq_false_of_atoms_nil A hnil
      let U : DTForm := if A.eval (fun _ => false) then .one else .zero
      have heq : DTEq A U := by
        have h1 := dtEq_dtNorm A
        rwa [dtNorm_eq_unit_of_hasAnyAtom_false (fun _ => false) A hna] at h1
      { B := U
        ordB := by dsimp only [U]; cases A.eval (fun _ => false) <;> rfl
        subB := fun x hx => by
          cases hb : A.eval (fun _ => false) <;> simp [U, hb, DTForm.hasAtom] at hx
        d1 := .eqStep (.symm heq)
        hd1 := rfl
        d2 := .eqStep heq
        hd2 := rfl }
  | k + 1, A, hk => by
      cases hxs : A.atoms with
      | nil =>
          have hna := hasAnyAtom_eq_false_of_atoms_nil A hxs
          let U : DTForm := if A.eval (fun _ => false) then .one else .zero
          have heq : DTEq A U := by
            have h1 := dtEq_dtNorm A
            rwa [dtNorm_eq_unit_of_hasAnyAtom_false (fun _ => false) A hna] at h1
          exact
            { B := U
              ordB := by dsimp only [U]; cases A.eval (fun _ => false) <;> rfl
              subB := fun x hx => by
                cases hb : A.eval (fun _ => false) <;> simp [U, hb, DTForm.hasAtom] at hx
              d1 := .eqStep (.symm heq)
              hd1 := rfl
              d2 := .eqStep heq
              hd2 := rfl }
      | cons _ _ =>
          let hne : A.atoms ≠ [] := by rw [hxs]; simp
          have hSpec := pickMinAtom_spec ord A.atoms hne
          let a := (pickMinAtom ord.lt A.atoms).getD 0
          have ha_eq : pickMinAtom ord.lt A.atoms = some a := by
            rcases hSpec with ⟨a0, h0, _⟩
            simp [a, h0]
          have ha_mem : a ∈ A.atoms := by
            rcases hSpec with ⟨a0, h0, hm, _⟩
            have : a = a0 := by simp [a, h0]
            exact this ▸ hm
          have ha_min : ∀ x ∈ A.atoms, x = a ∨ ord.lt a x = true := by
            rcases hSpec with ⟨a0, h0, _, hmin⟩
            have : a = a0 := by simp [a, h0]
            simpa [this] using hmin
          have hlenL : (lproj a A).atoms.length ≤ k := by
            have hlt := length_lt_of_nodup_subset_ne (a := a) (DTForm.nodup_atoms (lproj a A))
              (fun y hy => by
                have hy' := (DTForm.mem_atoms_iff y (lproj a A)).mp hy
                obtain ⟨hA, hne⟩ := hasAtom_lproj_imp a y A hy'
                exact ⟨(DTForm.mem_atoms_iff y A).mpr hA, hne⟩)
              ha_mem
            omega
          have hlenR : (rproj a A).atoms.length ≤ k := by
            have hlt := length_lt_of_nodup_subset_ne (a := a) (DTForm.nodup_atoms (rproj a A))
              (fun y hy => by
                have hy' := (DTForm.mem_atoms_iff y (rproj a A)).mp hy
                obtain ⟨hA, hne⟩ := hasAtom_rproj_imp a y A hy'
                exact ⟨(DTForm.mem_atoms_iff y A).mpr hA, hne⟩)
              ha_mem
            omega
          let recL := lem71Aux ord k (lproj a A) hlenL
          let recR := lem71Aux ord k (rproj a A) hlenR
          let B : DTForm := .atom a recL.B recR.B
          have hLift : ∀ (C : DTForm), isOrderedDT ord.lt C = true →
              (∀ x : Nat, C.hasAtom x = true → A.hasAtom x = true ∧ x ≠ a) →
              isOrderedDTAux ord.lt (some a) C = true := by
            intro C hC hSub
            cases C with
            | zero | one => rfl
            | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hC
            | atom c C₁ C₂ =>
                have hcA := hSub c (by simp [DTForm.hasAtom])
                have hmin := ha_min c ((DTForm.mem_atoms_iff c A).mpr hcA.1)
                have hlt : ord.lt a c = true := by
                  rcases hmin with rfl | hlt
                  · exact absurd rfl hcA.2
                  · exact hlt
                simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at hC ⊢
                exact ⟨⟨hlt, hC.1.2⟩, hC.2⟩
          have hOrdL : isOrderedDTAux ord.lt (some a) recL.B = true :=
            hLift recL.B recL.ordB (fun x hx => hasAtom_lproj_imp a x A (recL.subB x hx))
          have hOrdR : isOrderedDTAux ord.lt (some a) recR.B = true :=
            hLift recR.B recR.ordB (fun x hx => hasAtom_rproj_imp a x A (recR.subB x hx))
          have hOrdB : isOrderedDT ord.lt B = true := by
            simp [B, isOrderedDT, isOrderedDTAux, hOrdL, hOrdR]
          have hSubB : ∀ x : Nat, B.hasAtom x = true → A.hasAtom x = true := by
            intro x hx
            simp only [B, DTForm.hasAtom, Bool.or_eq_true, beq_iff_eq] at hx
            rcases hx with (rfl | hL) | hR
            · exact (DTForm.mem_atoms_iff a A).mp ha_mem
            · exact (hasAtom_lproj_imp a x A (recL.subB x hL)).1
            · exact (hasAtom_rproj_imp a x A (recR.subB x hR)).1
          let d1 : DTsaDeriv B A :=
            (DTDeriv.hcompAtom a recL.d1 recR.d1).vcomp (mergeProjCutFree a A)
          have hd1 : d1.hasCut = false := by
            simp [d1, DTDeriv.hasCut_vcomp, DTDeriv.hasCut, recL.hd1, recR.hd1,
              hasCut_mergeProjCutFree]
          let d2 : DTsaDeriv A B :=
            (splitProjIdFree a A).vcomp (DTDeriv.hcompAtom a recL.d2 recR.d2)
          have hd2 : d2.hasId = false := by
            simp [d2, DTDeriv.hasId_vcomp, DTDeriv.hasId, recL.hd2, recR.hd2,
              hasId_splitProjIdFree]
          exact { B := B, ordB := hOrdB, subB := hSubB, d1 := d1, hd1 := hd1, d2 := d2, hd2 := hd2 }

/-- Canonical ordered decision tree extracted from `A` with respect to `ord` (Remark 7.2). -/
def toOrderedDT (ord : StrictAtomOrder) (A : DTForm) : DTForm :=
  (lem71Aux ord A.atoms.length A (Nat.le_refl _)).B

/-- **Lemma 7.1 & Remark 7.2:** every formula `A ∈ DT` is semantically equivalent and
inter-derivable with an ordered decision tree `B` respecting `ord` (`B ⊢ A` cut-free,
`A ⊢ B` identity-free). -/
theorem lemma7_1_remark7_2_ordered_dt (ord : StrictAtomOrder) (A : DTForm) :
    let B := toOrderedDT ord A
    isOrderedDT ord.lt B = true ∧ InSDT B ∧ A.SemEquiv B ∧
      (∃ d₁ : DTsaDeriv B A, d₁.hasCut = false) ∧
      (∃ d₂ : DTsaDeriv A B, d₂.hasId = false) := by
  intro B
  let r := lem71Aux ord A.atoms.length A (Nat.le_refl _)
  have hB : B = r.B := rfl
  have hSem : A.SemEquiv B := by
    intro X
    change A.eval X = r.B.eval X
    cases hAX : A.eval X <;> cases hBX : r.B.eval X
    · rfl
    · have := r.d1.sound X hBX; simp_all
    · have := r.d2.sound X hAX; simp_all
    · rfl
  exact ⟨r.ordB, inSDT_of_isOrderedDT ord.lt r.ordB, hSem, ⟨r.d1, r.hd1⟩, ⟨r.d2, r.hd2⟩⟩

/-- **Remark 7.3 (Direct Cut-Free Completeness via Ordered Decision Trees):** for any tautology
`A.IsTaut`, the ordered decision tree `B` of Remark 7.2 equals `1`, giving a cut-free `DTsa` proof
`1 ⊢ A`. -/
theorem remark7_3_odt_cutFree_complete (ord : StrictAtomOrder) {A : DTForm} (htaut : A.IsTaut) :
    ∃ d : DTsaDeriv .one A, d.hasCut = false := by
  obtain ⟨hOrd, _, hSem, ⟨d1, hd1⟩, _⟩ := lemma7_1_remark7_2_ordered_dt ord A
  have hBtaut : (toOrderedDT ord A).IsTaut := by
    intro X
    rw [← hSem X]
    exact htaut X
  have heq : DTEq .one (toOrderedDT ord A) :=
    .symm (orderedDT_taut_dtEq_one ord (toOrderedDT ord A) hOrd hBtaut)
  exact ⟨(DTDeriv.eqStep heq).vcomp d1, by simp [DTDeriv.hasCut_vcomp, DTDeriv.hasCut, hd1]⟩

/-- **Theorem 7.4 (`Prop ↔ SDT` Translation inside `DTsa`):**
1. Every `A ∈ Prop` has a semantically equivalent `B ∈ SDT` with derivations `A ⊢ B` (`hasId = false`)
   and `B ⊢ A` (`hasCut = false`).
2. Every `C ∈ SDT` has a semantically equivalent `D ∈ Prop` with derivations `C ⊢ D` (`hasCut = false`)
   and `D ⊢ C` (`hasCut = false`). -/
theorem theorem7_4_prop_sdt_equiv :
    (∀ A : DTForm, InProp A →
      ∃ B : DTForm, InSDT B ∧ A.SemEquiv B ∧
        (∃ d₁ : DTsaDeriv A B, d₁.hasId = false) ∧
        (∃ d₂ : DTsaDeriv B A, d₂.hasCut = false)) ∧
    (∀ C : DTForm, InSDT C →
      ∃ D : DTForm, InProp D ∧ C.SemEquiv D ∧
        (∃ d₁ : DTsaDeriv C D, d₁.hasCut = false) ∧
        (∃ d₂ : DTsaDeriv D C, d₂.hasCut = false)) := by
  constructor
  · intro A _
    obtain ⟨_, hSDT, hSem, ⟨d2, hd2⟩, ⟨d1, hd1⟩⟩ :=
      lemma7_1_remark7_2_ordered_dt natAscOrder A
    exact ⟨toOrderedDT natAscOrder A, hSDT, hSem, ⟨d1, hd1⟩, ⟨d2, hd2⟩⟩
  · intro C _
    exact lemma4_5_dt_prop_equiv C

/-! ## Section 5: Reduced Ordered Decision Trees & `apply` (Remark 7.5, Figure 8) -/

/-- Decidable equality check for `DTForm` used to detect duplicate `A a A` branches in RODTs. -/
def dtFormBEq : DTForm → DTForm → Bool
  | .zero, .zero | .one, .one => true
  | .or A₁ A₂, .or B₁ B₂ | .and A₁ A₂, .and B₁ B₂ => dtFormBEq A₁ B₁ && dtFormBEq A₂ B₂
  | .atom a A₁ A₂, .atom b B₁ B₂ => (a == b) && dtFormBEq A₁ B₁ && dtFormBEq A₂ B₂
  | _, _ => false

/-- Boolean equality check `dtFormBEq` agrees with propositional equality on `DTForm`. -/
theorem dtFormBEq_eq_true_iff : ∀ A B : DTForm, dtFormBEq A B = true ↔ A = B
  | .zero, .zero | .one, .one => by simp [dtFormBEq]
  | .or A₁ A₂, .or B₁ B₂ | .and A₁ A₂, .and B₁ B₂ => by
      simp [dtFormBEq, dtFormBEq_eq_true_iff A₁ B₁, dtFormBEq_eq_true_iff A₂ B₂]
  | .atom a A₁ A₂, .atom b B₁ B₂ => by
      simp only [dtFormBEq, Bool.and_eq_true, beq_iff_eq, DTForm.atom.injEq,
        dtFormBEq_eq_true_iff A₁ B₁, dtFormBEq_eq_true_iff A₂ B₂]
      exact and_assoc
  | .zero, .one | .zero, .or _ _ | .zero, .and _ _ | .zero, .atom _ _ _
  | .one, .zero | .one, .or _ _ | .one, .and _ _ | .one, .atom _ _ _
  | .or _ _, .zero | .or _ _, .one | .or _ _, .and _ _ | .or _ _, .atom _ _ _
  | .and _ _, .zero | .and _ _, .one | .and _ _, .or _ _ | .and _ _, .atom _ _ _
  | .atom _ _ _, .zero | .atom _ _ _, .one | .atom _ _ _, .or _ _
  | .atom _ _ _, .and _ _ => by simp [dtFormBEq]

/-- Does `A` contain no redundant equal branches `L a L`? -/
def noEqualBranches : DTForm → Bool
  | .zero | .one => true
  | .or _ _ | .and _ _ => false
  | .atom _ L R => !(dtFormBEq L R) && noEqualBranches L && noEqualBranches R

/-- Is `A` a reduced ordered decision tree (RODT) respecting `lt`? -/
def isReducedODT (lt : Nat → Nat → Bool) (A : DTForm) : Bool :=
  isOrderedDT lt A && noEqualBranches A

/-- Reduce an ordered decision tree bottom-up by collapsing `L a L` branches to `L`. -/
def rodtReduceForm : DTForm → DTForm
  | .zero => .zero
  | .one => .one
  | .or A B => .or (rodtReduceForm A) (rodtReduceForm B)
  | .and A B => .and (rodtReduceForm A) (rodtReduceForm B)
  | .atom a L R =>
      let L' := rodtReduceForm L
      let R' := rodtReduceForm R
      if dtFormBEq L' R' then L' else .atom a L' R'

/-- Cut-free and identity-free derivation `A ⊢ rodtReduceForm A` via `contractAtom`. -/
def rodtReduceDeriv : (A : DTForm) → DTsaDeriv A (rodtReduceForm A)
  | .zero => .form .zero
  | .one => .form .one
  | .or A B => .hcompOr (rodtReduceDeriv A) (rodtReduceDeriv B)
  | .and A B => .hcompAnd (rodtReduceDeriv A) (rodtReduceDeriv B)
  | .atom a L R =>
      if h : dtFormBEq (rodtReduceForm L) (rodtReduceForm R) = true then
        have hEq : rodtReduceForm L = rodtReduceForm R := (dtFormBEq_eq_true_iff _ _).mp h
        let dRec : DTsaDeriv (.atom a L R) (.atom a (rodtReduceForm L) (rodtReduceForm L)) :=
          .hcompAtom a (rodtReduceDeriv L)
            (castEqRight (rodtReduceDeriv R) hEq.symm)
        castFrom (dRec.vcomp (contractAtom a (rodtReduceForm L))) rfl (by simp [rodtReduceForm, h])
      else
        castFrom (.hcompAtom a (rodtReduceDeriv L) (rodtReduceDeriv R))
          rfl (by simp [rodtReduceForm, h])

/-- `rodtReduceDeriv A` is cut-free (`hasCut = false`). -/
theorem hasCut_rodtReduceDeriv : ∀ A : DTForm, (rodtReduceDeriv A).hasCut = false
  | .zero | .one => rfl
  | .or A B | .and A B => by
      simp [rodtReduceDeriv, DTDeriv.hasCut, hasCut_rodtReduceDeriv A, hasCut_rodtReduceDeriv B]
  | .atom a L R => by
      dsimp only [rodtReduceDeriv]
      split
      · simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut,
          hasCut_rodtReduceDeriv L, hasCut_rodtReduceDeriv R, hasCut_contractAtom]
      · simp [hasCut_castFrom, DTDeriv.hasCut,
          hasCut_rodtReduceDeriv L, hasCut_rodtReduceDeriv R]

/-- `rodtReduceForm` preserves `isOrderedDTAux` and yields a valid RODT (`isReducedODT = true`). -/
theorem isReducedODT_rodtReduceForm (ord : StrictAtomOrder) :
    ∀ A : DTForm, isOrderedDT ord.lt A = true →
      isReducedODT ord.lt (rodtReduceForm A) = true := by
  have auxOrd : ∀ (prev : Option Nat) (A : DTForm),
      isOrderedDTAux ord.lt prev A = true →
      isOrderedDTAux ord.lt prev (rodtReduceForm A) = true := by
    intro prev A hA
    induction A generalizing prev with
    | zero | one => exact hA
    | or _ _ | and _ _ => simp [isOrderedDTAux] at hA
    | atom a L R ihL ihR =>
        simp only [isOrderedDTAux, Bool.and_eq_true] at hA
        have ihL' := ihL (some a) hA.1.2
        have ihR' := ihR (some a) hA.2
        dsimp only [rodtReduceForm]
        split
        · cases prev with
          | none => exact isOrderedDTAux_weaken_none ord a _ ihL'
          | some p => exact isOrderedDTAux_weaken_prev ord p a hA.1.1 _ ihL'
        · simp [isOrderedDTAux, hA.1.1, ihL', ihR']
  have auxNoEq : ∀ (A : DTForm),
      isOrderedDT ord.lt A = true → noEqualBranches (rodtReduceForm A) = true := by
    intro A hA
    induction A with
    | zero | one => rfl
    | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hA
    | atom a L R ihL ihR =>
        simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at hA
        have hL := ihL (isOrderedDTAux_weaken_none ord a L hA.1.2)
        have hR := ihR (isOrderedDTAux_weaken_none ord a R hA.2)
        dsimp only [rodtReduceForm]
        split
        · exact hL
        · rename_i hne
          have hbf : dtFormBEq (rodtReduceForm L) (rodtReduceForm R) = false :=
            Bool.eq_false_iff.mpr hne
          simp only [noEqualBranches, hbf, hL, hR]
          rfl
  intro A hA
  simp only [isReducedODT, isOrderedDT, auxOrd none A hA, auxNoEq A hA]
  rfl

/-- Pure `apply` combination formula combining ordered decision trees `A` and `B` under binary
Boolean connective `op ∈ {.or, .and}` respecting `ord` (`Remark 7.5`). -/
def rodtApplyRawForm (ord : StrictAtomOrder) (op : DTConn) : DTForm → DTForm → DTForm
  | .zero, B => match op with | .or => B | .and => .zero | .atom _ => .zero
  | .one, B => match op with | .or => .one | .and => B | .atom _ => .one
  | A, .zero => match op with | .or => A | .and => .zero | .atom _ => .zero
  | A, .one => match op with | .or => .one | .and => A | .atom _ => .one
  | .or A₁ A₂, B => .or (rodtApplyRawForm ord op A₁ B) (rodtApplyRawForm ord op A₂ B)
  | .and A₁ A₂, B => .and (rodtApplyRawForm ord op A₁ B) (rodtApplyRawForm ord op A₂ B)
  | A, .or B₁ B₂ => .or (rodtApplyRawForm ord op A B₁) (rodtApplyRawForm ord op A B₂)
  | A, .and B₁ B₂ => .and (rodtApplyRawForm ord op A B₁) (rodtApplyRawForm ord op A B₂)
  | .atom a A₁ A₂, .atom b B₁ B₂ =>
      if a = b then
        .atom a (rodtApplyRawForm ord op A₁ B₁) (rodtApplyRawForm ord op A₂ B₂)
      else if ord.lt a b then
        .atom a (rodtApplyRawForm ord op A₁ (.atom b B₁ B₂))
                (rodtApplyRawForm ord op A₂ (.atom b B₁ B₂))
      else
        .atom b (rodtApplyRawForm ord op (.atom a A₁ A₂) B₁)
                (rodtApplyRawForm ord op (.atom a A₁ A₂) B₂)
termination_by A B => A.astSize + B.astSize
decreasing_by
  all_goals simp only [DTForm.astSize]
  all_goals omega

private def applySplitStep (op : DTConn) (hop : op = .or ∨ op = .and)
    (a : Nat) (P Q R T : DTForm) :
    DTsaDeriv (DTForm.conn op (.atom a P Q) (.atom a R T))
      (.atom a (DTForm.conn op P R) (DTForm.conn op Q T)) :=
  match op with
  | .or => dtRuleStep (.down (.atom a) .or) P Q R T
  | .and => dtRuleStep (.up .and (.atom a)) P Q R T
  | .atom _ => False.elim (by rcases hop with h | h <;> cases h)

private theorem hasCut_applySplitStep (a : Nat) (P Q R T : DTForm)
    (hop : DTConn.or = .or ∨ DTConn.or = .and) :
    (applySplitStep .or hop a P Q R T).hasCut = false := by
  simp [applySplitStep, dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasCut, DTRuleKind.isCut]

/-- `DTsa` derivation implementing unreduced `apply` on `A` and `B` (`Remark 7.5`); cut-free when
`op = .or`. -/
def rodtApplyRawDeriv (ord : StrictAtomOrder) (op : DTConn) (hop : op = .or ∨ op = .and) :
    (A B : DTForm) →
    isOrderedDT ord.lt A = true → isOrderedDT ord.lt B = true →
    DTsaDeriv (DTForm.conn op A B) (rodtApplyRawForm ord op A B)
  | .zero, B, _, _ =>
      match op with
      | .or => castFrom (DTDeriv.eqStep (.orZeroL B)) rfl (by simp [rodtApplyRawForm])
      | .and =>
          castFrom
            ((DTDeriv.hcompAnd (.form .zero) (sksToDT (coweakenToOne B))).vcomp
              (DTDeriv.eqStep (.andOneR .zero)))
            rfl (by simp [rodtApplyRawForm])
      | .atom _ => False.elim (by rcases hop with h | h <;> cases h)
  | .one, B, _, _ =>
      match op with
      | .or =>
          castFrom
            ((DTDeriv.hcompOr (.form .one) (sksToDT (coweakenToOne B))).vcomp
              (DTDeriv.eqStep .orOne))
            rfl (by simp [rodtApplyRawForm])
      | .and => castFrom (DTDeriv.eqStep (.andOneL B)) rfl (by simp [rodtApplyRawForm])
      | .atom _ => False.elim (by rcases hop with h | h <;> cases h)
  | .atom a A₁ A₂, .zero, _, _ =>
      match op with
      | .or =>
          castFrom (DTDeriv.eqStep (.orZeroR (.atom a A₁ A₂))) rfl
            (by simp [rodtApplyRawForm])
      | .and =>
          castFrom
            ((DTDeriv.hcompAnd (sksToDT (coweakenToOne (.atom a A₁ A₂))) (.form .zero)).vcomp
              (DTDeriv.eqStep (.andOneL .zero)))
            rfl (by simp [rodtApplyRawForm])
      | .atom _ => False.elim (by rcases hop with h | h <;> cases h)
  | .atom a A₁ A₂, .one, _, _ =>
      match op with
      | .or =>
          castFrom
            ((DTDeriv.hcompOr (sksToDT (coweakenToOne (.atom a A₁ A₂))) (.form .one)).vcomp
              (DTDeriv.eqStep .orOne))
            rfl (by simp [rodtApplyRawForm])
      | .and =>
          castFrom (DTDeriv.eqStep (.andOneR (.atom a A₁ A₂))) rfl
            (by simp [rodtApplyRawForm])
      | .atom _ => False.elim (by rcases hop with h | h <;> cases h)
  | .or _ _, _, hA, _ | .and _ _, _, hA, _ =>
      False.elim (by simp [isOrderedDT, isOrderedDTAux] at hA)
  | .atom _ _ _, .or _ _, _, hB | .atom _ _ _, .and _ _, _, hB =>
      False.elim (by simp [isOrderedDT, isOrderedDTAux] at hB)
  | .atom a A₁ A₂, .atom b B₁ B₂, hA, hB => by
      have hA' := hA; have hB' := hB
      simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at hA' hB'
      have hA₁ : isOrderedDT ord.lt A₁ = true := isOrderedDTAux_weaken_none ord a A₁ hA'.1.2
      have hA₂ : isOrderedDT ord.lt A₂ = true := isOrderedDTAux_weaken_none ord a A₂ hA'.2
      have hB₁ : isOrderedDT ord.lt B₁ = true := isOrderedDTAux_weaken_none ord b B₁ hB'.1.2
      have hB₂ : isOrderedDT ord.lt B₂ = true := isOrderedDTAux_weaken_none ord b B₂ hB'.2
      by_cases hab : a = b
      · subst hab
        let d₁ := rodtApplyRawDeriv ord op hop A₁ B₁ hA₁ hB₁
        let d₂ := rodtApplyRawDeriv ord op hop A₂ B₂ hA₂ hB₂
        let dStep := applySplitStep op hop a A₁ A₂ B₁ B₂
        have hOut : rodtApplyRawForm ord op (.atom a A₁ A₂) (.atom a B₁ B₂) =
            .atom a (rodtApplyRawForm ord op A₁ B₁) (rodtApplyRawForm ord op A₂ B₂) := by
          rw [rodtApplyRawForm]
          simp
        exact castFrom (dStep.vcomp (DTDeriv.hcompAtom a d₁ d₂)) rfl hOut.symm
      · by_cases hlt : ord.lt a b = true
        · let B := DTForm.atom b B₁ B₂
          let dDup := cocontractAtom a B
          let d₁ := rodtApplyRawDeriv ord op hop A₁ B hA₁ hB
          let d₂ := rodtApplyRawDeriv ord op hop A₂ B hA₂ hB
          let dStep := applySplitStep op hop a A₁ A₂ B B
          have hOut : rodtApplyRawForm ord op (.atom a A₁ A₂) B =
              .atom a (rodtApplyRawForm ord op A₁ B) (rodtApplyRawForm ord op A₂ B) := by
            rw [rodtApplyRawForm]
            simp [hab, hlt, B]
          exact castFrom
            ((hcompConn op hop (.form (.atom a A₁ A₂)) dDup).vcomp
              (dStep.vcomp (DTDeriv.hcompAtom a d₁ d₂)))
            rfl hOut.symm
        · let A := DTForm.atom a A₁ A₂
          let dDup := cocontractAtom b A
          let d₁ := rodtApplyRawDeriv ord op hop A B₁ hA hB₁
          let d₂ := rodtApplyRawDeriv ord op hop A B₂ hA hB₂
          let dStep := applySplitStep op hop b A A B₁ B₂
          have hOut : rodtApplyRawForm ord op A (.atom b B₁ B₂) =
              .atom b (rodtApplyRawForm ord op A B₁) (rodtApplyRawForm ord op A B₂) := by
            rw [rodtApplyRawForm]
            simp [hab, hlt, A]
          exact castFrom
            ((hcompConn op hop dDup (.form (.atom b B₁ B₂))).vcomp
              (dStep.vcomp (DTDeriv.hcompAtom b d₁ d₂)))
            rfl hOut.symm
termination_by A B _ _ => A.astSize + B.astSize
decreasing_by
  all_goals simp only [DTForm.astSize]
  all_goals omega

where
  hcompConn (op : DTConn) (hop : op = .or ∨ op = .and) {X₁ Y₁ X₂ Y₂ : DTForm}
      (ψ : DTsaDeriv X₁ Y₁) (χ : DTsaDeriv X₂ Y₂) :
      DTsaDeriv (DTForm.conn op X₁ X₂) (DTForm.conn op Y₁ Y₂) :=
    match op with
    | .or => DTDeriv.hcompOr ψ χ
    | .and => DTDeriv.hcompAnd ψ χ
    | .atom _ => False.elim (by rcases hop with h | h <;> cases h)

private theorem hasCut_hcompConn (op : DTConn) (hop : op = .or ∨ op = .and)
    {X₁ Y₁ X₂ Y₂ : DTForm} (ψ : DTsaDeriv X₁ Y₁) (χ : DTsaDeriv X₂ Y₂) :
    (rodtApplyRawDeriv.hcompConn op hop ψ χ).hasCut = (ψ.hasCut || χ.hasCut) := by
  rcases hop with rfl | rfl <;> rfl

/-- `rodtApplyRawDeriv` for `op = .or` is cut-free (`hasCut = false`). -/
theorem hasCut_rodtApplyRawDeriv_or (ord : StrictAtomOrder)
    (A B : DTForm) (hA : isOrderedDT ord.lt A = true) (hB : isOrderedDT ord.lt B = true) :
    (rodtApplyRawDeriv ord .or (Or.inl rfl) A B hA hB).hasCut = false := by
  have aux : ∀ (k : Nat) (A B : DTForm), A.astSize + B.astSize ≤ k →
      (hA : isOrderedDT ord.lt A = true) → (hB : isOrderedDT ord.lt B = true) →
      (rodtApplyRawDeriv ord .or (Or.inl rfl) A B hA hB).hasCut = false := by
    intro k
    induction k with
    | zero =>
        intro A B hk _ _
        have hpos := DTForm.astSize_pos A
        omega
    | succ k ih =>
        intro A B hk hA hB
        cases A with
        | zero =>
            rw [rodtApplyRawDeriv]
            simp [hasCut_castFrom, DTDeriv.hasCut]
        | one =>
            rw [rodtApplyRawDeriv]
            simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut, DTDeriv.eqStep,
              hasCut_sksToDT, hasCut_coweakenToOne]
        | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hA
        | atom a A₁ A₂ =>
            cases B with
            | zero =>
                rw [rodtApplyRawDeriv]
                simp [hasCut_castFrom, DTDeriv.hasCut]
            | one =>
                rw [rodtApplyRawDeriv]
                simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut, DTDeriv.eqStep,
                  hasCut_sksToDT, hasCut_coweakenToOne]
            | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hB
            | atom b B₁ B₂ =>
                have hA' := hA; have hB' := hB
                simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at hA' hB'
                have hA₁ : isOrderedDT ord.lt A₁ = true :=
                  isOrderedDTAux_weaken_none ord a A₁ hA'.1.2
                have hA₂ : isOrderedDT ord.lt A₂ = true :=
                  isOrderedDTAux_weaken_none ord a A₂ hA'.2
                have hB₁ : isOrderedDT ord.lt B₁ = true :=
                  isOrderedDTAux_weaken_none ord b B₁ hB'.1.2
                have hB₂ : isOrderedDT ord.lt B₂ = true :=
                  isOrderedDTAux_weaken_none ord b B₂ hB'.2
                by_cases hab : a = b
                · subst hab
                  have ih₁ := ih A₁ B₁ (by simp only [DTForm.astSize] at hk ⊢; omega) hA₁ hB₁
                  have ih₂ := ih A₂ B₂ (by simp only [DTForm.astSize] at hk ⊢; omega) hA₂ hB₂
                  rw [rodtApplyRawDeriv, dite_eq_left rfl]
                  simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut,
                    hasCut_applySplitStep, ih₁, ih₂]
                · by_cases hlt : ord.lt a b = true
                  · have ih₁ := ih A₁ (.atom b B₁ B₂)
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA₁ hB
                    have ih₂ := ih A₂ (.atom b B₁ B₂)
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA₂ hB
                    rw [rodtApplyRawDeriv, dite_eq_right hab, dite_eq_left hlt]
                    simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut,
                      hasCut_hcompConn, hasCut_cocontractAtom, hasCut_applySplitStep, ih₁, ih₂]
                  · have ih₁ := ih (.atom a A₁ A₂) B₁
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA hB₁
                    have ih₂ := ih (.atom a A₁ A₂) B₂
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA hB₂
                    rw [rodtApplyRawDeriv, dite_eq_right hab, dite_eq_right hlt]
                    simp [hasCut_castFrom, DTDeriv.hasCut_vcomp, DTDeriv.hasCut,
                      hasCut_hcompConn, hasCut_cocontractAtom, hasCut_applySplitStep, ih₁, ih₂]
  exact aux (A.astSize + B.astSize) A B (Nat.le_refl _) hA hB

/-- `rodtApplyRawForm` preserves `isOrderedDTAux` under arbitrary `prev : Option Nat`. -/
theorem isOrderedDT_rodtApplyRawForm (ord : StrictAtomOrder) (op : DTConn) :
    ∀ (prev : Option Nat) (A B : DTForm),
      isOrderedDTAux ord.lt prev A = true → isOrderedDTAux ord.lt prev B = true →
      isOrderedDTAux ord.lt prev (rodtApplyRawForm ord op A B) = true := by
  have aux : ∀ (k : Nat) (prev : Option Nat) (A B : DTForm),
      A.astSize + B.astSize ≤ k →
      isOrderedDTAux ord.lt prev A = true → isOrderedDTAux ord.lt prev B = true →
      isOrderedDTAux ord.lt prev (rodtApplyRawForm ord op A B) = true := by
    intro k
    induction k with
    | zero =>
        intro prev A B hk _ _
        have hpos := DTForm.astSize_pos A
        omega
    | succ k ih =>
        intro prev A B hk hA hB
        cases A with
        | zero =>
            rw [rodtApplyRawForm.eq_def]; dsimp only
            cases op with | or => exact hB | and => rfl | atom _ => rfl
        | one =>
            rw [rodtApplyRawForm.eq_def]; dsimp only
            cases op with | or => rfl | and => exact hB | atom _ => rfl
        | or _ _ | and _ _ => simp [isOrderedDTAux] at hA
        | atom a A₁ A₂ =>
            cases B with
            | zero =>
                rw [rodtApplyRawForm.eq_def]; dsimp only
                cases op with | or => exact hA | and => rfl | atom _ => rfl
            | one =>
                rw [rodtApplyRawForm.eq_def]; dsimp only
                cases op with | or => rfl | and => exact hA | atom _ => rfl
            | or _ _ | and _ _ => simp [isOrderedDTAux] at hB
            | atom b B₁ B₂ =>
                simp only [isOrderedDTAux, Bool.and_eq_true] at hA hB
                rw [rodtApplyRawForm.eq_def]; dsimp only
                split
                · rename_i hab
                  subst hab
                  have ih₁ := ih (some a) A₁ B₁
                    (by simp only [DTForm.astSize] at hk ⊢; omega) hA.1.2 hB.1.2
                  have ih₂ := ih (some a) A₂ B₂
                    (by simp only [DTForm.astSize] at hk ⊢; omega) hA.2 hB.2
                  simp [isOrderedDTAux, hA.1.1, ih₁, ih₂]
                · split
                  · rename_i hab hlt
                    have hB' : isOrderedDTAux ord.lt (some a) (.atom b B₁ B₂) = true := by
                      simp [isOrderedDTAux, hlt, hB.1.2, hB.2]
                    have ih₁ := ih (some a) A₁ (.atom b B₁ B₂)
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA.1.2 hB'
                    have ih₂ := ih (some a) A₂ (.atom b B₁ B₂)
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA.2 hB'
                    simp [isOrderedDTAux, hA.1.1, ih₁, ih₂]
                  · rename_i hab hnlt
                    have hgt : ord.lt b a = true := by
                      rcases ord.total a b hab with h1 | h2
                      · exact absurd h1 hnlt
                      · exact h2
                    have hA' : isOrderedDTAux ord.lt (some b) (.atom a A₁ A₂) = true := by
                      simp [isOrderedDTAux, hgt, hA.1.2, hA.2]
                    have ih₁ := ih (some b) (.atom a A₁ A₂) B₁
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA' hB.1.2
                    have ih₂ := ih (some b) (.atom a A₁ A₂) B₂
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA' hB.2
                    simp [isOrderedDTAux, hB.1.1, ih₁, ih₂]
  intro prev A B hA hB
  exact aux (A.astSize + B.astSize) prev A B (Nat.le_refl _) hA hB

/-- **Remark 7.5 (`apply` for Reduced Ordered Decision Trees):** for any strict atom order `ord`,
binary Boolean connective `op ∈ {.or, .and}`, and ordered decision trees `A, B`, there exists an
RODT `C` respecting `ord` together with a `DTsa` derivation `A op B ⊢ C` (cut-free when `op = .or`)
and semantic equivalence. -/
theorem remark7_5_rodt_apply (ord : StrictAtomOrder) (op : DTConn) (hop : op = .or ∨ op = .and)
    {A B : DTForm} (hA : isOrderedDT ord.lt A = true) (hB : isOrderedDT ord.lt B = true) :
    ∃ C : DTForm, isReducedODT ord.lt C = true ∧ (DTForm.conn op A B).SemEquiv C ∧
      ∃ d : DTsaDeriv (DTForm.conn op A B) C, (op = .or → d.hasCut = false) := by
  let R := rodtApplyRawForm ord op A B
  let C := rodtReduceForm R
  have hOrdR : isOrderedDT ord.lt R = true :=
    isOrderedDT_rodtApplyRawForm ord op none A B hA hB
  have hRedC : isReducedODT ord.lt C = true :=
    isReducedODT_rodtReduceForm ord R hOrdR
  let d : DTsaDeriv (DTForm.conn op A B) C :=
    (rodtApplyRawDeriv ord op hop A B hA hB).vcomp (rodtReduceDeriv R)
  have hd : op = .or → d.hasCut = false := by
    intro hor
    subst hor
    dsimp only [d]
    rw [DTDeriv.hasCut_vcomp, hasCut_rodtApplyRawDeriv_or, hasCut_rodtReduceDeriv]
    rfl
  have hSem : (DTForm.conn op A B).SemEquiv C := by
    intro X
    have hRawAux : ∀ (k : Nat) (A B : DTForm), A.astSize + B.astSize ≤ k →
        isOrderedDT ord.lt A = true → isOrderedDT ord.lt B = true →
        (DTForm.conn op A B).eval X = (rodtApplyRawForm ord op A B).eval X := by
      intro k
      induction k with
      | zero =>
          intro A B hk _ _
          have hpos := DTForm.astSize_pos A
          omega
      | succ k ih =>
          intro A B hk hA hB
          cases A with
          | zero =>
              rw [rodtApplyRawForm.eq_def]; dsimp only
              rcases hop with rfl | rfl <;> simp [DTForm.conn, DTForm.eval]
          | one =>
              rw [rodtApplyRawForm.eq_def]; dsimp only
              rcases hop with rfl | rfl <;> simp [DTForm.conn, DTForm.eval]
          | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hA
          | atom a A₁ A₂ =>
              cases B with
              | zero =>
                  rw [rodtApplyRawForm.eq_def]; dsimp only
                  rcases hop with rfl | rfl <;> simp [DTForm.conn, DTForm.eval]
              | one =>
                  rw [rodtApplyRawForm.eq_def]; dsimp only
                  rcases hop with rfl | rfl <;> simp [DTForm.conn, DTForm.eval]
              | or _ _ | and _ _ => simp [isOrderedDT, isOrderedDTAux] at hB
              | atom b B₁ B₂ =>
                  have hA0 := hA; have hB0 := hB
                  simp only [isOrderedDT, isOrderedDTAux, Bool.and_eq_true] at hA hB
                  have hA₁ := isOrderedDTAux_weaken_none ord a A₁ hA.1.2
                  have hA₂ := isOrderedDTAux_weaken_none ord a A₂ hA.2
                  have hB₁ := isOrderedDTAux_weaken_none ord b B₁ hB.1.2
                  have hB₂ := isOrderedDTAux_weaken_none ord b B₂ hB.2
                  by_cases hab : a = b
                  · subst hab
                    have ih₁ := ih A₁ B₁
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA₁ hB₁
                    have ih₂ := ih A₂ B₂
                      (by simp only [DTForm.astSize] at hk ⊢; omega) hA₂ hB₂
                    rw [rodtApplyRawForm.eq_def]; dsimp only
                    rw [ite_eq_left rfl]
                    rcases hop with rfl | rfl <;>
                      (simp only [DTForm.conn, DTForm.eval] at ih₁ ih₂ ⊢; cases X a <;> simp_all)
                  · by_cases hlt : ord.lt a b = true
                    · have ih₁ := ih A₁ (.atom b B₁ B₂)
                        (by simp only [DTForm.astSize] at hk ⊢; omega) hA₁ hB0
                      have ih₂ := ih A₂ (.atom b B₁ B₂)
                        (by simp only [DTForm.astSize] at hk ⊢; omega) hA₂ hB0
                      rw [rodtApplyRawForm.eq_def]; dsimp only
                      rw [ite_eq_right hab, ite_eq_left hlt]
                      rcases hop with rfl | rfl <;>
                        (simp only [DTForm.conn, DTForm.eval] at ih₁ ih₂ ⊢; cases X a <;> simp_all)
                    · have ih₁ := ih (.atom a A₁ A₂) B₁
                        (by simp only [DTForm.astSize] at hk ⊢; omega) hA0 hB₁
                      have ih₂ := ih (.atom a A₁ A₂) B₂
                        (by simp only [DTForm.astSize] at hk ⊢; omega) hA0 hB₂
                      rw [rodtApplyRawForm.eq_def]; dsimp only
                      rw [ite_eq_right hab, ite_eq_right hlt]
                      rcases hop with rfl | rfl <;>
                        (simp only [DTForm.conn, DTForm.eval] at ih₁ ih₂ ⊢; cases X b <;> simp_all)
    have hRaw : (DTForm.conn op A B).eval X = R.eval X :=
      hRawAux (A.astSize + B.astSize) A B (Nat.le_refl _) hA hB
    have hRedAux : ∀ T : DTForm, T.eval X = (rodtReduceForm T).eval X := by
      intro T
      induction T with
      | zero | one => rfl
      | or R₁ R₂ ih₁ ih₂ => simp [rodtReduceForm, DTForm.eval, ih₁, ih₂]
      | and R₁ R₂ ih₁ ih₂ => simp [rodtReduceForm, DTForm.eval, ih₁, ih₂]
      | atom x L R' ihL ihR =>
          dsimp only [rodtReduceForm]
          split
          · rename_i heq
            have hEq := (dtFormBEq_eq_true_iff _ _).mp heq
            simp only [DTForm.eval, ihL, ihR, hEq]
            cases X x <;> rfl
          · simp [DTForm.eval, ihL, ihR]
    exact hRaw.trans (hRedAux R)
  exact ⟨C, hRedC, hSem, d, hd⟩

/-- Explicit Figure 8 derivation corresponding to a run of `apply ∧` on
`((0 a 1) b (1 a 0)) c (0 a 1)` and `(0 a 1) c (1 a 0)` (`c < b < a`), concluding with the
RODT `((0 a 1) b 0) c 0`. -/
def fig8ApplyDeriv (a b c : Nat) :
    DTsaDeriv
      (.and (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one))
            (.atom c (.atom a .zero .one) (.atom a .one .zero)))
      (.atom c (.atom b (.atom a .zero .one) .zero) .zero) :=
  let litPosA := DTForm.atom a .zero .one
  let litNegA := DTForm.atom a .one .zero
  let leftTop := dtRuleStep (.up .and (.atom c)) (.atom b litPosA litNegA) litPosA litPosA litNegA
  let liftR : DTsaDeriv litPosA (.atom b litPosA litPosA) :=
    (DTDeriv.eqStep (.symm (.congAtom a (.atomZero b) (.atomOne b)))).vcomp
      (dtRuleStep (.up (.atom a) (.atom b)) .zero .zero .one .one)
  let leftB : DTsaDeriv (.and (.atom b litPosA litNegA) litPosA) (.atom b litPosA .zero) :=
    (DTDeriv.hcompAnd (.form (.atom b litPosA litNegA)) liftR).vcomp
      ((dtRuleStep (.up .and (.atom b)) litPosA litNegA litPosA litPosA).vcomp
        (DTDeriv.hcompAtom b
          ((dtRuleStep (.up .and (.atom a)) .zero .one .zero .one).vcomp
            (DTDeriv.eqStep (.congAtom a .andZero (.andOneL .one))))
          ((dtRuleStep (.up .and (.atom a)) .one .zero .zero .one).vcomp
            (DTDeriv.eqStep (.trans (.congAtom a (.andOneL .zero) (.andOneR .zero))
              (.atomZero a))))))
  let rightC : DTsaDeriv (.and litPosA litNegA) .zero :=
    (dtRuleStep (.up .and (.atom a)) .zero .one .one .zero).vcomp
      (DTDeriv.eqStep (.trans (.congAtom a (.andOneR .zero) (.andOneL .zero)) (.atomZero a)))
  leftTop.vcomp (DTDeriv.hcompAtom c leftB rightC)

/-- `fig8ApplyDeriv` is identity-free (`hasId = false`), preserves semantics (`SemEquiv`), and
for `c < b < a` its inputs and output are valid reduced ordered decision trees
(`Remark 7.5`, `Fig 8`). -/
theorem fig8ApplyDeriv_spec (a b c : Nat) (ord : StrictAtomOrder)
    (hcb : ord.lt c b = true) (hba : ord.lt b a = true) :
    (fig8ApplyDeriv a b c).hasId = false ∧
    DTForm.SemEquiv
      (.and (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one))
            (.atom c (.atom a .zero .one) (.atom a .one .zero)))
      (.atom c (.atom b (.atom a .zero .one) .zero) .zero) ∧
    isReducedODT ord.lt
      (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one)) = true ∧
    isReducedODT ord.lt (.atom c (.atom a .zero .one) (.atom a .one .zero)) = true ∧
    isReducedODT ord.lt (.atom c (.atom b (.atom a .zero .one) .zero) .zero) = true := by
  have hca : ord.lt c a = true := ord.trans c b a hcb hba
  have hi_top : (fig8ApplyDeriv a b c).hasId = false := by
    simp [fig8ApplyDeriv, dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasId_vcomp, DTDeriv.hasId,
      DTDeriv.eqStep, DTRuleKind.isId]
  have hSem : DTForm.SemEquiv
      (.and (.atom c (.atom b (.atom a .zero .one) (.atom a .one .zero)) (.atom a .zero .one))
            (.atom c (.atom a .zero .one) (.atom a .one .zero)))
      (.atom c (.atom b (.atom a .zero .one) .zero) .zero) := by
    intro X
    simp only [DTForm.eval]
    cases X c <;> cases X b <;> cases X a <;> rfl
  refine ⟨hi_top, hSem, ?_, ?_, ?_⟩
  · simp [isReducedODT, isOrderedDT, isOrderedDTAux, noEqualBranches, dtFormBEq, hcb, hba, hca]
  · simp [isReducedODT, isOrderedDT, isOrderedDTAux, noEqualBranches, dtFormBEq, hca]
  · simp [isReducedODT, isOrderedDT, isOrderedDTAux, noEqualBranches, dtFormBEq, hcb, hba]

end PNP.BG22StatmanPolyAndOrderedDTTheorem
