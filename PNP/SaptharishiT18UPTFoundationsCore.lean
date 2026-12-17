/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.NonCommutativeFormulaAndABPCore
import PNP.GHJL15NoncommCircuitTheorem

/-!
# UPT Circuits, `×_p`-Products, Canonicalization (`Lemma 2.7`), and Gate Quotients (`Claim 3.3`)

This module develops the foundational algebra and circuit theory for Sections 2 and 3 of
Ramprasad Saptharishi and Anamay Tengse, *"Quasipolynomial Hitting Sets for Circuits with
Restricted Parse Trees"* (*FSTTCS 2018*, LIPIcs Vol. 122, pp. 6:1–6:19,
`doi:10.4230/LIPIcs.FSTTCS.2018.6`; full version `arXiv:1709.03068v2`):

1. **Parse-Tree Shapes, Positions, and Shufflings (`Section 1`):**
   - `ParseShape`, `TreePos`, `degAt`, `leftLeaves`, and the shuffling operator `shufflePoly` (`Δ_σ`).
2. **`×_p`-Products (`Section 2`):**
   - `xProd p f g` (`f ×_p g`) over `PNP.Nisan91NonCommABPCore.NCPoly`, bilinearity, homogeneity,
     left/right multiplication associativity, `ncCoeff_xProd_insertAt`, and `insertShufflePerm`.
3. **Standalone `NCFieldCircuit` and Dual-Clean Anchor Bridges (`Section 3`):**
   - `NCFieldCircuit F n` with arbitrary field constants `const (c : F)` and embeddings from
     `GHJL15NoncommCircuitTheorem.NCArithCircuit` and `Nisan91NonCommABPCore.NCFormula`.
4. **`UPTCircuit`, Canonicalization (`Lemma 2.7`), and Gate Quotients (`Claim 3.3`, `Lemma 2.8`):**
   - Proves `lemma27_canonical_wlog`, defines `gateQuot` (`[u : v]`) and `scalarQuot`, and
     proves Equations `(3.4)`–`(3.5)` (`claim33_gate`, `claim33_quot`) and `Lemma 2.8`.
-/

set_option autoImplicit false

namespace PNP.SaptharishiT18UPTFoundationsCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore

/-! ## Section 1: Parse-Tree Shapes, Positions, and Shufflings -/

/-- Shape of a parse tree for a homogeneous non-commutative circuit whose leaves have degree `1`. -/
inductive ParseShape : Type where
  | leaf : ParseShape
  | sum (child : ParseShape) : ParseShape
  | mul (left right : ParseShape) : ParseShape
  deriving DecidableEq, Repr

/-- Number of variable leaves in a `ParseShape` (homogeneous degree). -/
def ParseShape.leafCount : ParseShape → Nat
  | .leaf => 1
  | .sum c => c.leafCount
  | .mul l r => l.leafCount + r.leafCount

/-- Every `ParseShape` has at least one leaf (`1 ≤ T.leafCount`). -/
theorem ParseShape.leafCount_pos : ∀ T : ParseShape, 1 ≤ T.leafCount
  | .leaf => le_rfl
  | .sum c => c.leafCount_pos
  | .mul l _ => Nat.le_add_right_of_le l.leafCount_pos

/-- Child step direction inside a `ParseShape`. -/
inductive TreeDir : Type where
  | sumChild : TreeDir
  | mulLeft : TreeDir
  | mulRight : TreeDir
  deriving DecidableEq, Repr

/-- Address of a node in a `ParseShape` as a path from the root. -/
abbrev TreePos := List TreeDir

/-- Subtree at position `pos` inside `T`, if `pos` is a valid position in `T`. -/
def ParseShape.subtree? : ParseShape → TreePos → Option ParseShape
  | T, [] => some T
  | .sum c, .sumChild :: rest => c.subtree? rest
  | .mul l _, .mulLeft :: rest => l.subtree? rest
  | .mul _ r, .mulRight :: rest => r.subtree? rest
  | _, _ => none

/-- Predicate asserting that `pos` addresses an existing node of `T`. -/
def ParseShape.ValidPos (T : ParseShape) (pos : TreePos) : Prop :=
  (T.subtree? pos).isSome = true

/-- Subtree degree (`leafCount`) at position `pos` in `T`. -/
def ParseShape.degAt (T : ParseShape) (pos : TreePos) : Nat :=
  match T.subtree? pos with
  | some sub => sub.leafCount
  | none => 0

/-- Number of leaves strictly to the left of `pos` in the inorder traversal of `T`. -/
def ParseShape.leftLeaves : ParseShape → TreePos → Nat
  | _, [] => 0
  | .sum c, .sumChild :: rest => c.leftLeaves rest
  | .mul l _, .mulLeft :: rest => l.leftLeaves rest
  | .mul l r, .mulRight :: rest => l.leafCount + r.leftLeaves rest
  | _, _ => 0

/-- `subtree?` composes over `pos₁ ++ pos₂`. -/
theorem ParseShape.subtree?_append : ∀ (T : ParseShape) (pos₁ pos₂ : TreePos),
    T.subtree? (pos₁ ++ pos₂) = (T.subtree? pos₁).bind (fun S => S.subtree? pos₂)
  | _, [], _ => by simp [ParseShape.subtree?]
  | .leaf, _ :: _, _ => by simp [ParseShape.subtree?]
  | .sum c, .sumChild :: r, p₂ => c.subtree?_append r p₂
  | .sum _, .mulLeft :: _, _ => rfl
  | .sum _, .mulRight :: _, _ => rfl
  | .mul l _, .mulLeft :: r, p₂ => l.subtree?_append r p₂
  | .mul _ r, .mulRight :: rest, p₂ => r.subtree?_append rest p₂
  | .mul _ _, .sumChild :: _, _ => rfl

/-- Extending a valid position preserves `ValidPos` iff the extension is valid in the subtree. -/
theorem ParseShape.validPos_append_iff {T : ParseShape} {pos₁ pos₂ : TreePos} :
    T.ValidPos (pos₁ ++ pos₂) ↔
      ∃ S : ParseShape, T.subtree? pos₁ = some S ∧ S.ValidPos pos₂ := by
  unfold ValidPos
  rw [ParseShape.subtree?_append]
  cases h : T.subtree? pos₁ with
  | none => simp
  | some S => simp

/-- Every valid position `pos` satisfies `1 ≤ T.degAt pos`. -/
theorem ParseShape.degAt_pos {T : ParseShape} {pos : TreePos} (h : T.ValidPos pos) :
    1 ≤ T.degAt pos := by
  unfold ValidPos at h; unfold degAt
  cases hsub : T.subtree? pos with
  | none => simp [hsub] at h
  | some S => exact S.leafCount_pos

/-- At every valid position `pos`, `T.leftLeaves pos + T.degAt pos ≤ T.leafCount`. -/
theorem ParseShape.leftLeaves_add_degAt_le : ∀ (T : ParseShape) (pos : TreePos),
    T.ValidPos pos → T.leftLeaves pos + T.degAt pos ≤ T.leafCount
  | _, [], _ => by simp [leftLeaves, degAt, subtree?]
  | .leaf, _ :: _, h => by simp [ValidPos, subtree?] at h
  | .sum c, .sumChild :: rest, h => by
      simpa [leftLeaves, degAt, subtree?, leafCount] using c.leftLeaves_add_degAt_le rest h
  | .sum _, .mulLeft :: _, h => by simp [ValidPos, subtree?] at h
  | .sum _, .mulRight :: _, h => by simp [ValidPos, subtree?] at h
  | .mul l _, .mulLeft :: rest, h => by
      have hle := l.leftLeaves_add_degAt_le rest h
      simp only [leftLeaves, degAt, subtree?, leafCount] at hle ⊢; omega
  | .mul l r, .mulRight :: rest, h => by
      have hle := r.leftLeaves_add_degAt_le rest h
      simp only [leftLeaves, degAt, subtree?, leafCount] at hle ⊢; omega
  | .mul _ _, .sumChild :: _, h => by simp [ValidPos, subtree?] at h

/-- If `pos₁` is a prefix of `pos₂`, then `T.leftLeaves pos₁ ≤ T.leftLeaves pos₂` and
`T.leftLeaves pos₂ + T.degAt pos₂ ≤ T.leftLeaves pos₁ + T.degAt pos₁`. -/
theorem ParseShape.leftLeaves_mono_and_bound :
    ∀ (T : ParseShape) (pos₁ pos₂ : TreePos),
      T.ValidPos (pos₁ ++ pos₂) →
      T.leftLeaves pos₁ ≤ T.leftLeaves (pos₁ ++ pos₂) ∧
      T.leftLeaves (pos₁ ++ pos₂) + T.degAt (pos₁ ++ pos₂) ≤
        T.leftLeaves pos₁ + T.degAt pos₁
  | T, [], pos₂, h => by
      simp only [List.nil_append, leftLeaves, Nat.zero_le, true_and]
      simpa [degAt, subtree?] using T.leftLeaves_add_degAt_le pos₂ h
  | .leaf, _ :: _, _, h => by simp [ValidPos, subtree?] at h
  | .sum c, .sumChild :: r₁, p₂, h => by
      simpa [leftLeaves, degAt, subtree?] using c.leftLeaves_mono_and_bound r₁ p₂ h
  | .sum _, .mulLeft :: _, _, h => by simp [ValidPos, subtree?] at h
  | .sum _, .mulRight :: _, _, h => by simp [ValidPos, subtree?] at h
  | .mul l _, .mulLeft :: r₁, p₂, h => by
      simpa [leftLeaves, degAt, subtree?] using l.leftLeaves_mono_and_bound r₁ p₂ h
  | .mul l r, .mulRight :: r₁, p₂, h => by
      have hrec := r.leftLeaves_mono_and_bound r₁ p₂ h
      simp only [List.cons_append, leftLeaves, degAt, subtree?] at hrec ⊢; omega
  | .mul _ _, .sumChild :: _, _, h => by simp [ValidPos, subtree?] at h

/-- For a prefix `pos₁ <+: pos₂`, `leftLeaves pos₂ - leftLeaves pos₁ ≤ degAt pos₁ - degAt pos₂`. -/
theorem ParseShape.leftOffset_le_degDiff {T : ParseShape} {pos₁ pos₂ : TreePos}
    (hp : pos₁ <+: pos₂) (hv : T.ValidPos pos₂) :
    T.leftLeaves pos₂ - T.leftLeaves pos₁ ≤ T.degAt pos₁ - T.degAt pos₂ := by
  rcases hp with ⟨suf, rfl⟩
  have h := T.leftLeaves_mono_and_bound pos₁ suf hv
  omega

/-- `ParseShape.leftLeaves` at `pos ++ [.mulLeft]` equals `T.leftLeaves pos`. -/
theorem ParseShape.leftLeaves_mulLeft : ∀ (T : ParseShape) (pos : TreePos),
    T.leftLeaves (pos ++ [.mulLeft]) = T.leftLeaves pos
  | .leaf, [] => by simp [leftLeaves]
  | .sum _, [] => by simp [leftLeaves]
  | .mul _ _, [] => by simp [leftLeaves]
  | .leaf, _ :: _ => by simp [leftLeaves]
  | .sum c, .sumChild :: r => c.leftLeaves_mulLeft r
  | .sum _, .mulLeft :: _ => rfl
  | .sum _, .mulRight :: _ => rfl
  | .mul l _, .mulLeft :: r => l.leftLeaves_mulLeft r
  | .mul _ r, .mulRight :: rest => by simp [leftLeaves, r.leftLeaves_mulLeft rest]
  | .mul _ _, .sumChild :: _ => rfl

/-- `ParseShape.leftLeaves` at `pos ++ [.sumChild]` equals `T.leftLeaves pos`. -/
theorem ParseShape.leftLeaves_sumChild : ∀ (T : ParseShape) (pos : TreePos),
    T.leftLeaves (pos ++ [.sumChild]) = T.leftLeaves pos
  | .leaf, [] => by simp [leftLeaves]
  | .sum _, [] => by simp [leftLeaves]
  | .mul _ _, [] => by simp [leftLeaves]
  | .leaf, _ :: _ => by simp [leftLeaves]
  | .sum c, .sumChild :: r => c.leftLeaves_sumChild r
  | .sum _, .mulLeft :: _ => rfl
  | .sum _, .mulRight :: _ => rfl
  | .mul l _, .mulLeft :: r => l.leftLeaves_sumChild r
  | .mul _ r, .mulRight :: rest => by simp [leftLeaves, r.leftLeaves_sumChild rest]
  | .mul _ _, .sumChild :: _ => rfl

/-- `ParseShape.leftLeaves` at `pos ++ [.mulRight]` increases by `L.leafCount`. -/
theorem ParseShape.leftLeaves_mulRight : ∀ (T : ParseShape) (pos : TreePos)
    {l r : ParseShape}, T.subtree? pos = some (.mul l r) →
    T.leftLeaves (pos ++ [.mulRight]) = T.leftLeaves pos + l.leafCount
  | _, [], l, r, h => by
      simp only [subtree?, Option.some.injEq] at h; subst h; simp [leftLeaves]
  | .leaf, _ :: _, _, _, h => by simp [subtree?] at h
  | .sum c, .sumChild :: rest, l, r, h => c.leftLeaves_mulRight rest h
  | .sum _, .mulLeft :: _, _, _, h => by simp [subtree?] at h
  | .sum _, .mulRight :: _, _, _, h => by simp [subtree?] at h
  | .mul lt _, .mulLeft :: rest, l, r, h => lt.leftLeaves_mulRight rest h
  | .mul lt rt, .mulRight :: rest, l, r, h => by
      simp only [List.cons_append, leftLeaves]; rw [rt.leftLeaves_mulRight rest h]; omega
  | .mul _ _, .sumChild :: _, _, _, h => by simp [subtree?] at h

/-- Permute a length-`d` word `w` by `σ : Equiv.Perm (Fin d)`: `(Δ_σ w) i = w (σ i)`. -/
def shuffleWord {n d : Nat} (σ : Equiv.Perm (Fin d)) (w : List (Fin n)) : List (Fin n) :=
  if hw : w.length = d then
    List.ofFn (fun i : Fin d => w[(σ i).val]'(by rw [hw]; exact (σ i).isLt))
  else
    w

/-- `shuffleWord σ` preserves word length. -/
@[simp]
theorem shuffleWord_length {n d : Nat} (σ : Equiv.Perm (Fin d)) (w : List (Fin n)) :
    (shuffleWord σ w).length = w.length := by
  unfold shuffleWord; split_ifs with hw <;> simp [hw]

/-- Action of `shuffleWord σ` on `List.ofFn f`. -/
theorem shuffleWord_ofFn {n d : Nat} (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin n) :
    shuffleWord σ (List.ofFn f) = List.ofFn (f ∘ σ) := by
  unfold shuffleWord
  have hlen : (List.ofFn f).length = d := List.length_ofFn
  simp only [hlen, ↓reduceDIte]
  apply List.ext_getElem <;> simp

/-- `shuffleWord (1 : Equiv.Perm (Fin d))` is the identity on words. -/
@[simp]
theorem shuffleWord_one {n d : Nat} (w : List (Fin n)) :
    shuffleWord (1 : Equiv.Perm (Fin d)) w = w := by
  unfold shuffleWord
  split_ifs with hw
  · apply List.ext_getElem <;> simp [hw]
  · rfl

/-- Composition law for `shuffleWord`: `shuffleWord τ (shuffleWord σ w) = shuffleWord (σ * τ) w`. -/
theorem shuffleWord_comp {n d : Nat} (σ τ : Equiv.Perm (Fin d)) (w : List (Fin n)) :
    shuffleWord τ (shuffleWord σ w) = shuffleWord (σ * τ) w := by
  by_cases hw : w.length = d
  · unfold shuffleWord
    have hlen1 : (List.ofFn (fun i : Fin d => w[(σ i).val]'(by rw [hw]; exact (σ i).isLt))).length =
        d := List.length_ofFn
    simp only [hw, ↓reduceDIte, hlen1]
    apply List.ext_getElem <;> simp [Equiv.Perm.mul_apply]
  · unfold shuffleWord; simp [hw]

/-- `shuffleWord σ` is a bijection on `List (Fin n)` with inverse `shuffleWord σ⁻¹`. -/
theorem shuffleWord_symm_cancel {n d : Nat} (σ : Equiv.Perm (Fin d)) (w : List (Fin n)) :
    shuffleWord σ⁻¹ (shuffleWord σ w) = w := by
  rw [shuffleWord_comp, mul_inv_cancel, shuffleWord_one]

/-- **Polynomial Shuffling Operator (`Δ_σ`):**
`F`-linear operator on `NCPoly F n` extending `w ↦ shuffleWord σ w` on monomials. -/
noncomputable def shufflePoly {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (f : NCPoly F n) : NCPoly F n :=
  f.coeff.sum fun u a => ncMonomial (shuffleWord σ (FreeMonoid.toList u)) a

/-- Action of `shufflePoly σ` on a single monomial `ncMonomial w c`. -/
@[simp]
theorem shufflePoly_ncMonomial {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (w : List (Fin n)) (c : F) :
    shufflePoly σ (ncMonomial w c) = ncMonomial (shuffleWord σ w) c := by
  classical
  unfold shufflePoly ncMonomial
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

/-- `shufflePoly σ` maps `0` to `0`. -/
@[simp]
theorem shufflePoly_zero {F : Type*} [Semiring F] {n d : Nat} (σ : Equiv.Perm (Fin d)) :
    shufflePoly σ (0 : NCPoly F n) = 0 := by
  simp [shufflePoly]

/-- `shufflePoly σ` preserves addition. -/
@[simp]
theorem shufflePoly_add {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (f g : NCPoly F n) :
    shufflePoly σ (f + g) = shufflePoly σ f + shufflePoly σ g := by
  classical
  unfold shufflePoly
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp [ncMonomial]) (fun _ a b => by
    simp [ncMonomial, MonoidAlgebra.single_add])

/-- `shufflePoly σ` preserves left scalar multiplication. -/
@[simp]
theorem shufflePoly_smul {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (c : F) (f : NCPoly F n) :
    shufflePoly σ (c • f) = c • shufflePoly σ f := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, shufflePoly_add, ih₁, ih₂, shufflePoly_add, smul_add]
  | single w a =>
      change shufflePoly σ (c • ncMonomial (FreeMonoid.toList w) a) =
        c • shufflePoly σ (ncMonomial (FreeMonoid.toList w) a)
      simp only [ncMonomial, MonoidAlgebra.smul_single, smul_eq_mul]
      change shufflePoly σ (ncMonomial (FreeMonoid.toList w) (c * a)) =
        c • shufflePoly σ (ncMonomial (FreeMonoid.toList w) a)
      rw [shufflePoly_ncMonomial, shufflePoly_ncMonomial]
      simp [ncMonomial, MonoidAlgebra.smul_single]

/-- `shufflePoly σ` preserves finite sums. -/
theorem shufflePoly_sum {F : Type*} [Semiring F] {n d : Nat} {ι : Type*}
    (σ : Equiv.Perm (Fin d)) (s : Finset ι) (g : ι → NCPoly F n) :
    shufflePoly σ (∑ i ∈ s, g i) = ∑ i ∈ s, shufflePoly σ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, shufflePoly_add, ih]

/-- `shufflePoly (1 : Equiv.Perm (Fin d))` is the identity on `NCPoly F n`. -/
@[simp]
theorem shufflePoly_one {F : Type*} [Semiring F] {n d : Nat} (f : NCPoly F n) :
    shufflePoly (1 : Equiv.Perm (Fin d)) f = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [shufflePoly_add, ih₁, ih₂]
  | single w a =>
      change shufflePoly (1 : Equiv.Perm (Fin d)) (ncMonomial (FreeMonoid.toList w) a) =
        ncMonomial (FreeMonoid.toList w) a
      rw [shufflePoly_ncMonomial, shuffleWord_one]

/-- Composition law for `shufflePoly`. -/
theorem shufflePoly_comp {F : Type*} [Semiring F] {n d : Nat}
    (σ τ : Equiv.Perm (Fin d)) (f : NCPoly F n) :
    shufflePoly τ (shufflePoly σ f) = shufflePoly (σ * τ) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [shufflePoly_add, shufflePoly_add, shufflePoly_add, ih₁, ih₂]
  | single w a =>
      change shufflePoly τ (shufflePoly σ (ncMonomial (FreeMonoid.toList w) a)) =
        shufflePoly (σ * τ) (ncMonomial (FreeMonoid.toList w) a)
      rw [shufflePoly_ncMonomial, shufflePoly_ncMonomial, shufflePoly_ncMonomial, shuffleWord_comp]

/-- `shufflePoly σ` preserves homogeneity of degree `m`. -/
theorem shufflePoly_isHomog {F : Type*} [Semiring F] {n d m : Nat}
    (σ : Equiv.Perm (Fin d)) {f : NCPoly F n} (hf : IsHomogNCPoly m f) :
    IsHomogNCPoly m (shufflePoly σ f) := by
  classical
  have hsum : shufflePoly σ f =
      ∑ u ∈ f.coeff.support, ncMonomial (shuffleWord σ (FreeMonoid.toList u)) (f.coeff u) := rfl
  rw [hsum]
  apply isHomogNCPoly_sum
  intro u hu
  have hne : ncCoeff (FreeMonoid.toList u) f ≠ 0 := by
    simpa [ncCoeff, Finsupp.mem_support_iff] using hu
  have hlen : (FreeMonoid.toList u).length = m := hf _ hne
  have h := isHomogNCPoly_ncMonomial (shuffleWord σ (FreeMonoid.toList u)) (f.coeff u)
  rwa [shuffleWord_length, hlen] at h

/-- Word coefficient of `shufflePoly σ f` at word `w` equals `ncCoeff (shuffleWord σ⁻¹ w) f`. -/
theorem ncCoeff_shufflePoly {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (w : List (Fin n)) (f : NCPoly F n) :
    ncCoeff w (shufflePoly σ f) = ncCoeff (shuffleWord σ⁻¹ w) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [shufflePoly_add, ncCoeff_add, ncCoeff_add, ih₁, ih₂]
  | single u a =>
      change ncCoeff w (shufflePoly σ (ncMonomial (FreeMonoid.toList u) a)) =
        ncCoeff (shuffleWord σ⁻¹ w) (ncMonomial (FreeMonoid.toList u) a)
      rw [shufflePoly_ncMonomial, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
      have heq : shuffleWord σ (FreeMonoid.toList u) = w ↔ FreeMonoid.toList u = shuffleWord σ⁻¹ w := by
        constructor
        · intro h; rw [← h, shuffleWord_symm_cancel]
        · intro h; rw [h, shuffleWord_comp, inv_mul_cancel, shuffleWord_one]
      simp [heq]

/-- `shufflePoly σ` is bijective: `shufflePoly σ f = 0 ↔ f = 0`. -/
theorem shufflePoly_eq_zero_iff {F : Type*} [Semiring F] {n d : Nat}
    (σ : Equiv.Perm (Fin d)) (f : NCPoly F n) :
    shufflePoly σ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hinv := congrArg (shufflePoly σ⁻¹) h
    rw [shufflePoly_comp, mul_inv_cancel, shufflePoly_one, shufflePoly_zero] at hinv
    exact hinv
  · intro h; subst h; simp

/-! ## Section 2: `×_p`-Products (`xProd`) -/

/-- Word-level `×_p` insertion: inserts `u` into `v` right after the first `p` elements of `v`. -/
def listInsertAt {α : Type*} (p : Nat) (u v : List α) : List α :=
  v.take p ++ u ++ v.drop p

/-- Length of `listInsertAt p u v` equals `u.length + v.length`. -/
@[simp]
theorem listInsertAt_length {α : Type*} (p : Nat) (u v : List α) :
    (listInsertAt p u v).length = u.length + v.length := by
  unfold listInsertAt; simp [List.length_take, List.length_drop]; omega

/-- Inserting `u` at position `0` into the empty word returns `u`. -/
@[simp]
theorem listInsertAt_zero_nil {α : Type*} (u : List α) : listInsertAt 0 u [] = u := by
  simp [listInsertAt]

/-- Inserting the empty word at position `p` into `v` leaves `v` unchanged. -/
@[simp]
theorem listInsertAt_nil_left {α : Type*} (p : Nat) (v : List α) : listInsertAt p [] v = v := by
  simp [listInsertAt]

/-- Inserting `u` at position `0` into `v` yields concatenation `u ++ v`. -/
@[simp]
theorem listInsertAt_zero {α : Type*} (u v : List α) : listInsertAt 0 u v = u ++ v := by
  simp [listInsertAt]

/-- Right multiplication associativity on words: if `p ≤ v.length`,
`(listInsertAt p u v) ++ w = listInsertAt p u (v ++ w)`. -/
theorem listInsertAt_append_right {α : Type*} {p : Nat} {u v w : List α} (hp : p ≤ v.length) :
    listInsertAt p u v ++ w = listInsertAt p u (v ++ w) := by
  unfold listInsertAt
  rw [List.take_append_of_le_length hp, List.drop_append_of_le_length hp]
  simp [List.append_assoc]

/-- Left multiplication associativity on words:
`u ++ listInsertAt p v w = listInsertAt (u.length + p) v (u ++ w)`. -/
theorem listInsertAt_append_left {α : Type*} (p : Nat) (u v w : List α) :
    u ++ listInsertAt p v w = listInsertAt (u.length + p) v (u ++ w) := by
  unfold listInsertAt
  have ht : (u ++ w).take (u.length + p) = u ++ w.take p := by
    rw [List.take_append]; simp
  have hd : (u ++ w).drop (u.length + p) = w.drop p := by
    rw [List.drop_append]; simp
  rw [ht, hd]
  simp [List.append_assoc]

/-- **Bilinear `×_p`-product (`xProd p f g`):**
For homogeneous polynomials `f` of degree `d₁` and `g` of degree `d₂` (`p ≤ d₂`), `f ×_p g`
inserts each word of `f` after the first `p` letters of each word of `g`. -/
noncomputable def xProd {F : Type*} [Semiring F] {n : Nat}
    (p : Nat) (f g : NCPoly F n) : NCPoly F n :=
  f.coeff.sum fun u a =>
    g.coeff.sum fun v b =>
      ncMonomial (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)) (a * b)

/-- Evaluation of `xProd p` on two `ncMonomial` terms via `listInsertAt`. -/
@[simp]
theorem xProd_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (p : Nat) (u v : List (Fin n)) (a b : F) :
    xProd p (ncMonomial u a) (ncMonomial v b) = ncMonomial (listInsertAt p u v) (a * b) := by
  classical
  unfold xProd ncMonomial
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

/-- Left zero absorption for the insertion product `xProd p`. -/
@[simp]
theorem xProd_zero_left {F : Type*} [Semiring F] {n : Nat} (p : Nat) (g : NCPoly F n) :
    xProd p (0 : NCPoly F n) g = 0 := by simp [xProd]

/-- Right zero absorption for the insertion product `xProd p`. -/
@[simp]
theorem xProd_zero_right {F : Type*} [Semiring F] {n : Nat} (p : Nat) (f : NCPoly F n) :
    xProd p f (0 : NCPoly F n) = 0 := by
  classical
  unfold xProd
  simp [MonoidAlgebra.coeff_zero, Finsupp.sum]

/-- Left additivity of the insertion product `xProd p`. -/
theorem xProd_add_left {F : Type*} [Semiring F] {n : Nat} (p : Nat) (f₁ f₂ g : NCPoly F n) :
    xProd p (f₁ + f₂) g = xProd p f₁ g + xProd p f₂ g := by
  classical
  unfold xProd; rw [MonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun u => ?_) (fun u a b => ?_)
  · simp [Finsupp.sum, ncMonomial]
  · simp only [Finsupp.sum, add_mul, ncMonomial, MonoidAlgebra.single_add,
      Finset.sum_add_distrib]

/-- Right additivity of the insertion product `xProd p`. -/
theorem xProd_add_right {F : Type*} [Semiring F] {n : Nat} (p : Nat) (f g₁ g₂ : NCPoly F n) :
    xProd p f (g₁ + g₂) = xProd p f g₁ + xProd p f g₂ := by
  classical
  unfold xProd; rw [MonoidAlgebra.coeff_add]
  calc Finsupp.sum f.coeff (fun u a =>
          Finsupp.sum (g₁.coeff + g₂.coeff) (fun v b =>
            ncMonomial (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)) (a * b)))
      = Finsupp.sum f.coeff (fun u a =>
          Finsupp.sum g₁.coeff (fun v b =>
            ncMonomial (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)) (a * b)) +
          Finsupp.sum g₂.coeff (fun v b =>
            ncMonomial (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)) (a * b))) := by
        refine Finset.sum_congr rfl fun u _ =>
          Finsupp.sum_add_index' (fun _ => by simp [ncMonomial]) fun v b₁ b₂ => by
            simp [mul_add, ncMonomial, MonoidAlgebra.single_add]
    _ = _ := by simp only [Finsupp.sum, Finset.sum_add_distrib]

/-- Finite-sum linearity in the left argument of `xProd p`. -/
theorem xProd_sum_left {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (p : Nat) (s : Finset ι) (f : ι → NCPoly F n) (g : NCPoly F n) :
    xProd p (∑ i ∈ s, f i) g = ∑ i ∈ s, xProd p (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, xProd_add_left, ih]

/-- Finite-sum linearity in the right argument of `xProd p`. -/
theorem xProd_sum_right {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (p : Nat) (f : NCPoly F n) (s : Finset ι) (g : ι → NCPoly F n) :
    xProd p f (∑ i ∈ s, g i) = ∑ i ∈ s, xProd p f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, xProd_add_right, ih]

/-- Scalar equivariance in the left argument of `xProd p`. -/
theorem xProd_smul_left {F : Type*} [CommSemiring F] {n : Nat}
    (p : Nat) (c : F) (f g : NCPoly F n) :
    xProd p (c • f) g = c • xProd p f g := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [smul_add, xProd_add_left, ih₁, ih₂, xProd_add_left, smul_add]
  | single u a =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => rw [xProd_add_right, ih₁, ih₂, xProd_add_right, smul_add]
      | single v b =>
          change xProd p (c • ncMonomial (FreeMonoid.toList u) a)
              (ncMonomial (FreeMonoid.toList v) b) =
            c • xProd p (ncMonomial (FreeMonoid.toList u) a) (ncMonomial (FreeMonoid.toList v) b)
          simp only [ncMonomial, MonoidAlgebra.smul_single, smul_eq_mul]
          change xProd p (ncMonomial (FreeMonoid.toList u) (c * a))
              (ncMonomial (FreeMonoid.toList v) b) =
            c • xProd p (ncMonomial (FreeMonoid.toList u) a) (ncMonomial (FreeMonoid.toList v) b)
          rw [xProd_ncMonomial, xProd_ncMonomial]
          simp [ncMonomial, MonoidAlgebra.smul_single, mul_assoc]

/-- Scalar equivariance in the right argument of `xProd p`. -/
theorem xProd_smul_right {F : Type*} [CommSemiring F] {n : Nat}
    (p : Nat) (c : F) (f g : NCPoly F n) :
    xProd p f (c • g) = c • xProd p f g := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [xProd_add_left, ih₁, ih₂, xProd_add_left, smul_add]
  | single u a =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => rw [smul_add, xProd_add_right, ih₁, ih₂, xProd_add_right, smul_add]
      | single v b =>
          change xProd p (ncMonomial (FreeMonoid.toList u) a)
              (c • ncMonomial (FreeMonoid.toList v) b) =
            c • xProd p (ncMonomial (FreeMonoid.toList u) a) (ncMonomial (FreeMonoid.toList v) b)
          simp only [ncMonomial, MonoidAlgebra.smul_single, smul_eq_mul]
          change xProd p (ncMonomial (FreeMonoid.toList u) a)
              (ncMonomial (FreeMonoid.toList v) (c * b)) =
            c • xProd p (ncMonomial (FreeMonoid.toList u) a) (ncMonomial (FreeMonoid.toList v) b)
          rw [xProd_ncMonomial, xProd_ncMonomial]
          simp [ncMonomial, MonoidAlgebra.smul_single, mul_left_comm]

/-- Inserting `f` at position `0` into `1` recovers `f`. -/
@[simp]
theorem xProd_zero_one_right {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    xProd 0 f (1 : NCPoly F n) = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [xProd_add_left, ih₁, ih₂]
  | single u a =>
      have h1 : (1 : NCPoly F n) = ncMonomial [] 1 := rfl
      change xProd 0 (ncMonomial (FreeMonoid.toList u) a) 1 = ncMonomial (FreeMonoid.toList u) a
      rw [h1, xProd_ncMonomial, listInsertAt_zero_nil, mul_one]

/-- At offset `0`, `xProd 0 f g` coincides with ordinary polynomial multiplication `f * g`. -/
theorem xProd_zero_eq_mul {F : Type*} [Semiring F] {n : Nat} (f g : NCPoly F n) :
    xProd 0 f g = f * g := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [xProd_add_left, ih₁, ih₂, add_mul]
  | single u a =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => rw [xProd_add_right, ih₁, ih₂, mul_add]
      | single v b =>
          change xProd 0 (ncMonomial (FreeMonoid.toList u) a) (ncMonomial (FreeMonoid.toList v) b) =
            ncMonomial (FreeMonoid.toList u) a * ncMonomial (FreeMonoid.toList v) b
          rw [xProd_ncMonomial, listInsertAt_zero, ncMonomial_mul_ncMonomial]

private theorem ncPoly_eq_sum_support {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    f = ∑ u ∈ f.coeff.support, ncMonomial (FreeMonoid.toList u) (f.coeff u) :=
  (MonoidAlgebra.sum_coeff_single f).symm

/-- `xProd p f g` is homogeneous of degree `d₁ + d₂` when `f` has degree `d₁` and `g` has
degree `d₂`. -/
theorem xProd_isHomog {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (p : Nat)
    {f g : NCPoly F n} (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) :
    IsHomogNCPoly (d₁ + d₂) (xProd p f g) := by
  classical
  conv => arg 2; rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g]
  rw [xProd_sum_left]
  apply isHomogNCPoly_sum; intro u hu
  rw [xProd_sum_right]
  apply isHomogNCPoly_sum; intro v hv
  rw [xProd_ncMonomial]
  have hlu : (FreeMonoid.toList u).length = d₁ :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
  have hlv : (FreeMonoid.toList v).length = d₂ :=
    hg _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hv)
  have h := isHomogNCPoly_ncMonomial
    (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)) (f.coeff u * g.coeff v)
  rwa [listInsertAt_length, hlu, hlv] at h

/-- Mixed associativity when `p ≤ d₂` and `g` is `d₂`-homogeneous:
`(xProd p f g) * h = xProd p f (g * h)`. -/
theorem xProd_assoc_mul_right {F : Type*} [Semiring F] {n d₂ : Nat} (p : Nat)
    (hp : p ≤ d₂) (f g h : NCPoly F n) (hg : IsHomogNCPoly d₂ g) :
    xProd p f g * h = xProd p f (g * h) := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, ncPoly_eq_sum_support h]
  conv_rhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, ncPoly_eq_sum_support h]
  simp only [xProd_sum_left, Finset.sum_mul, Finset.mul_sum, xProd_sum_right]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w _ => ?_
  have hlv : (FreeMonoid.toList v).length = d₂ :=
    hg _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hv)
  rw [xProd_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, xProd_ncMonomial,
    listInsertAt_append_right (hlv ▸ hp), mul_assoc]

/-- Left mixed associativity when `f` is `d₁`-homogeneous:
`f * xProd p g h = xProd (d₁ + p) g (f * h)`. -/
theorem xProd_assoc_mul_left {F : Type*} [CommSemiring F] {n d₁ : Nat} (p : Nat)
    (f g h : NCPoly F n) (hf : IsHomogNCPoly d₁ f) :
    f * xProd p g h = xProd (d₁ + p) g (f * h) := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, ncPoly_eq_sum_support h]
  conv_rhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, ncPoly_eq_sum_support h]
  conv_lhs =>
    rw [Finset.sum_mul]; arg 2; ext u
    rw [xProd_sum_left, Finset.mul_sum]; arg 2; ext v
    rw [xProd_sum_right, Finset.mul_sum]
  conv_rhs =>
    rw [xProd_sum_left]; arg 2; ext v
    rw [Finset.sum_mul, xProd_sum_right]; arg 2; ext u
    rw [Finset.mul_sum, xProd_sum_right]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u hu =>
    Finset.sum_congr rfl fun w _ => ?_
  have hlu : (FreeMonoid.toList u).length = d₁ :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
  rw [xProd_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, xProd_ncMonomial,
    listInsertAt_append_left p (FreeMonoid.toList u) (FreeMonoid.toList v) (FreeMonoid.toList w),
    hlu, mul_left_comm]

/-- Injectivity of `listInsertAt p` on fixed-length word pairs `(u, v)` with `p ≤ v.length`. -/
theorem listInsertAt_inj {α : Type*} {p d₁ d₂ : Nat} (hp : p ≤ d₂)
    {u₁ u₂ v₁ v₂ : List α} (hu₁ : u₁.length = d₁) (hu₂ : u₂.length = d₁)
    (hv₁ : v₁.length = d₂) (hv₂ : v₂.length = d₂)
    (heq : listInsertAt p u₁ v₁ = listInsertAt p u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have ht1 : (listInsertAt p u₁ v₁).take p = v₁.take p := by
    unfold listInsertAt
    rw [List.append_assoc, List.take_left' (by simp [List.length_take]; omega)]
  have ht2 : (listInsertAt p u₂ v₂).take p = v₂.take p := by
    unfold listInsertAt
    rw [List.append_assoc, List.take_left' (by simp [List.length_take]; omega)]
  have hvt : v₁.take p = v₂.take p := by rw [← ht1, ← ht2, heq]
  have hm1 : ((listInsertAt p u₁ v₁).drop p).take d₁ = u₁ := by
    unfold listInsertAt
    rw [List.append_assoc, List.drop_left' (by simp [List.length_take]; omega), List.take_left' hu₁]
  have hm2 : ((listInsertAt p u₂ v₂).drop p).take d₁ = u₂ := by
    unfold listInsertAt
    rw [List.append_assoc, List.drop_left' (by simp [List.length_take]; omega), List.take_left' hu₂]
  have hu : u₁ = u₂ := by rw [← hm1, ← hm2, heq]
  have hd1 : (listInsertAt p u₁ v₁).drop (p + d₁) = v₁.drop p := by
    unfold listInsertAt; rw [List.drop_left' (by simp [List.length_take, hu₁]; omega)]
  have hd2 : (listInsertAt p u₂ v₂).drop (p + d₁) = v₂.drop p := by
    unfold listInsertAt; rw [List.drop_left' (by simp [List.length_take, hu₂]; omega)]
  have hvd : v₁.drop p = v₂.drop p := by rw [← hd1, ← hd2, heq]
  refine ⟨hu, ?_⟩
  rw [← List.take_append_drop p v₁, ← List.take_append_drop p v₂, hvt, hvd]

/-- Coefficient extraction on `listInsertAt p u v` from `xProd p f g` for homogeneous `f`, `g`. -/
theorem ncCoeff_xProd_insertAt {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (p : Nat) (hp : p ≤ d₂)
    {f g : NCPoly F n} (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g)
    {u v : List (Fin n)} (hu : u.length = d₁) (hv : v.length = d₂) :
    ncCoeff (listInsertAt p u v) (xProd p f g) = ncCoeff u f * ncCoeff v g := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, xProd_sum_left]
  simp only [xProd_sum_right, xProd_ncMonomial, ncCoeff_sum, ncCoeff_ncMonomial]
  have hcu : ncCoeff u f =
      ∑ a ∈ f.coeff.support, if FreeMonoid.toList a = u then f.coeff a else 0 := by
    conv_lhs => rw [ncPoly_eq_sum_support f, ncCoeff_sum]; simp [ncCoeff_ncMonomial]
  have hcv : ncCoeff v g =
      ∑ b ∈ g.coeff.support, if FreeMonoid.toList b = v then g.coeff b else 0 := by
    conv_lhs => rw [ncPoly_eq_sum_support g, ncCoeff_sum]; simp [ncCoeff_ncMonomial]
  rw [hcu, hcv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
  have hla : (FreeMonoid.toList a).length = d₁ :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using ha)
  have hlb : (FreeMonoid.toList b).length = d₂ :=
    hg _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hb)
  by_cases hau : FreeMonoid.toList a = u <;> by_cases hbv : FreeMonoid.toList b = v
  · simp [hau, hbv]
  · have hne : listInsertAt p (FreeMonoid.toList a) (FreeMonoid.toList b) ≠ listInsertAt p u v :=
      fun heq => hbv (listInsertAt_inj hp hla hu hlb hv heq).2
    simp [hne, hbv]
  · have hne : listInsertAt p (FreeMonoid.toList a) (FreeMonoid.toList b) ≠ listInsertAt p u v :=
      fun heq => hau (listInsertAt_inj hp hla hu hlb hv heq).1
    simp [hne, hau]
  · have hne : listInsertAt p (FreeMonoid.toList a) (FreeMonoid.toList b) ≠ listInsertAt p u v :=
      fun heq => hau (listInsertAt_inj hp hla hu hlb hv heq).1
    simp [hne, hau]

/-- Explicit permutation combining `σ₁` and `σ₂` across a `×_p`-product (`p ≤ d₂`). -/
def insertShufflePerm {d₁ d₂ : Nat} (p : Nat) (hp : p ≤ d₂)
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) : Equiv.Perm (Fin (d₁ + d₂)) where
  toFun j :=
    if hj : j.val < d₁ then ⟨p + (σ₁ ⟨j.val, hj⟩).val, by omega⟩
    else
      let i' := (σ₂ ⟨j.val - d₁, by omega⟩).val
      if hi : i' < p then ⟨i', by omega⟩ else ⟨d₁ + i', by omega⟩
  invFun k :=
    if hk1 : k.val < p then ⟨d₁ + (σ₂⁻¹ ⟨k.val, by omega⟩).val, by omega⟩
    else if hk2 : k.val < p + d₁ then ⟨(σ₁⁻¹ ⟨k.val - p, by omega⟩).val, by omega⟩
    else ⟨d₁ + (σ₂⁻¹ ⟨k.val - d₁, by omega⟩).val, by omega⟩
  left_inv j := by
    apply Fin.ext; dsimp only
    by_cases hj : j.val < d₁
    · have hk1 : ¬ (p + (σ₁ ⟨j.val, hj⟩).val < p) := by omega
      have hk2 : p + (σ₁ ⟨j.val, hj⟩).val < p + d₁ := by
        have := (σ₁ ⟨j.val, hj⟩).isLt; omega
      simp only [hj, ↓reduceDIte, hk1, hk2]
      have hsub : (⟨p + (σ₁ ⟨j.val, hj⟩).val - p, by omega⟩ : Fin d₁) = σ₁ ⟨j.val, hj⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub]; erw [Equiv.symm_apply_apply]
    · by_cases hi : (σ₂ ⟨j.val - d₁, by omega⟩).val < p
      · simp only [hj, ↓reduceDIte, hi]
        have hsub : (⟨(σ₂ ⟨j.val - d₁, by omega⟩).val, by omega⟩ : Fin d₂) =
            σ₂ ⟨j.val - d₁, by omega⟩ := rfl
        rw [hsub]; erw [Equiv.symm_apply_apply]; dsimp; omega
      · have hi_lt := (σ₂ ⟨j.val - d₁, by omega⟩).isLt
        have hk1 : ¬ (d₁ + (σ₂ ⟨j.val - d₁, by omega⟩).val < p) := by omega
        have hk2 : ¬ (d₁ + (σ₂ ⟨j.val - d₁, by omega⟩).val < p + d₁) := by omega
        simp only [hj, ↓reduceDIte, hi, hk1, hk2]
        have hsub : (⟨d₁ + (σ₂ ⟨j.val - d₁, by omega⟩).val - d₁, by omega⟩ : Fin d₂) =
            σ₂ ⟨j.val - d₁, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hsub]; erw [Equiv.symm_apply_apply]; dsimp; omega
  right_inv k := by
    apply Fin.ext; dsimp only
    by_cases hk1 : k.val < p
    · have hnot : ¬ (d₁ + (σ₂⁻¹ ⟨k.val, by omega⟩).val < d₁) := by omega
      simp only [hk1, ↓reduceDIte, hnot]
      have hsub : (⟨d₁ + (σ₂⁻¹ ⟨k.val, by omega⟩).val - d₁, by omega⟩ : Fin d₂) =
          σ₂⁻¹ ⟨k.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hlt : (σ₂ ⟨d₁ + (σ₂⁻¹ ⟨k.val, by omega⟩).val - d₁, by omega⟩).val < p := by
        rw [hsub]; erw [Equiv.apply_symm_apply]; exact hk1
      simp only [hlt, ↓reduceDIte]
      rw [hsub]; erw [Equiv.apply_symm_apply]
    · by_cases hk2 : k.val < p + d₁
      · have hlt : (σ₁⁻¹ ⟨k.val - p, by omega⟩).val < d₁ := (σ₁⁻¹ _).isLt
        simp only [hk1, hk2, ↓reduceDIte, hlt]
        have hsub : (⟨(σ₁⁻¹ ⟨k.val - p, by omega⟩).val, hlt⟩ : Fin d₁) =
            σ₁⁻¹ ⟨k.val - p, by omega⟩ := rfl
        rw [hsub]; erw [Equiv.apply_symm_apply]; dsimp; omega
      · have hnot : ¬ (d₁ + (σ₂⁻¹ ⟨k.val - d₁, by omega⟩).val < d₁) := by omega
        simp only [hk1, hk2, ↓reduceDIte, hnot]
        have hsub : (⟨d₁ + (σ₂⁻¹ ⟨k.val - d₁, by omega⟩).val - d₁, by omega⟩ : Fin d₂) =
            σ₂⁻¹ ⟨k.val - d₁, by omega⟩ := Fin.ext (by dsimp; omega)
        have hnot2 : ¬ ((σ₂ ⟨d₁ + (σ₂⁻¹ ⟨k.val - d₁, by omega⟩).val - d₁, by omega⟩).val < p) := by
          rw [hsub]; erw [Equiv.apply_symm_apply]; dsimp; omega
        simp only [hnot2, ↓reduceDIte]
        rw [hsub]; erw [Equiv.apply_symm_apply]; dsimp; omega

/-- Shuffling `xProd p f g` by `insertShufflePerm` splits as the product of the individual
shuffles of `f` and `g`. -/
theorem shufflePoly_xProd_eq {F : Type*} [Semiring F] {n d₁ d₂ : Nat} (p : Nat) (hp : p ≤ d₂)
    (σ₁ : Equiv.Perm (Fin d₁)) (σ₂ : Equiv.Perm (Fin d₂)) (f g : NCPoly F n)
    (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) :
    shufflePoly (insertShufflePerm p hp σ₁ σ₂) (xProd p f g) =
      shufflePoly σ₁ f * shufflePoly σ₂ g := by
  classical
  conv_lhs => rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, xProd_sum_left, shufflePoly_sum]
  conv_rhs =>
    rw [ncPoly_eq_sum_support f, ncPoly_eq_sum_support g, shufflePoly_sum, shufflePoly_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [xProd_sum_right, shufflePoly_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hlu : (FreeMonoid.toList u).length = d₁ :=
    hf _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hu)
  have hlv : (FreeMonoid.toList v).length = d₂ :=
    hg _ (by simpa [ncCoeff, Finsupp.mem_support_iff] using hv)
  rw [xProd_ncMonomial, shufflePoly_ncMonomial, shufflePoly_ncMonomial, shufflePoly_ncMonomial,
    ncMonomial_mul_ncMonomial]
  congr 1; unfold shuffleWord
  have hli : (listInsertAt p (FreeMonoid.toList u) (FreeMonoid.toList v)).length = d₁ + d₂ := by
    simp [hlu, hlv]
  simp only [hli, ↓reduceDIte, hlu, hlv]
  apply List.ext_getElem
  · simp
  · intro idx hidx1 hidx2
    have hidx_lt : idx < d₁ + d₂ := by simpa [hli] using hidx1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases hidx : idx < d₁
    · simp only [hidx, ↓reduceDIte]
      have hσ : (insertShufflePerm p hp σ₁ σ₂ ⟨idx, hidx_lt⟩).val =
          p + (σ₁ ⟨idx, hidx⟩).val := by simp [insertShufflePerm, hidx]
      simp only [hσ, listInsertAt, List.append_assoc, List.getElem_append, List.length_take, hlv,
        Nat.min_eq_left hp]
      have hnp : ¬ (p + (σ₁ ⟨idx, hidx⟩).val < p) := by omega
      have hlt : (σ₁ ⟨idx, hidx⟩).val < (FreeMonoid.toList u).length := by
        rw [hlu]; exact (σ₁ ⟨idx, hidx⟩).isLt
      simp [hnp, hlt]
    · simp only [hidx, ↓reduceDIte]
      by_cases hi : (σ₂ ⟨idx - d₁, by omega⟩).val < p
      · have hσ : (insertShufflePerm p hp σ₁ σ₂ ⟨idx, hidx_lt⟩).val =
            (σ₂ ⟨idx - d₁, by omega⟩).val := by simp [insertShufflePerm, hidx, hi]
        simp only [hσ, listInsertAt, List.append_assoc, List.getElem_append, List.length_take, hlv,
          Nat.min_eq_left hp, hi, ↓reduceDIte, List.getElem_take]
      · have hi_ge : p ≤ (σ₂ ⟨idx - d₁, by omega⟩).val := Nat.le_of_not_lt hi
        have hσ : (insertShufflePerm p hp σ₁ σ₂ ⟨idx, hidx_lt⟩).val =
            d₁ + (σ₂ ⟨idx - d₁, by omega⟩).val := by simp [insertShufflePerm, hidx, hi]
        have htake_len : ((FreeMonoid.toList v).take p).length = p := by
          rw [List.length_take, hlv, Nat.min_eq_left hp]
        simp only [hσ, listInsertAt, List.append_assoc]
        rw [List.getElem_append_right (by rw [htake_len]; omega)]
        simp only [htake_len]
        rw [List.getElem_append_right (by rw [hlu]; omega)]
        simp only [hlu, List.getElem_drop]
        congr 1; omega

/-! ## Section 3: Standalone `NCFieldCircuit` and Dual-Clean Anchor Bridges -/

/-- Gate of a general non-commutative arithmetic circuit over `F` supporting arbitrary scalar
constants `const (c : F)`, unbounded fan-in sums `sum`, and binary products `mul`. -/
inductive NCFieldGate (F : Type*) (n : Nat) : Type _ where
  | const (c : F)
  | var (i : Fin n)
  | sum (cs : List Nat)
  | mul (l r : Nat)
  deriving DecidableEq, Repr

/-- Well-foundedness predicate: all child gate indices of an `NCFieldGate` are strictly
below gate index `i`. -/
def NCFieldGate.ValidBelow {F : Type*} {n : Nat} (i : Nat) : NCFieldGate F n → Prop
  | .const _ | .var _ => True
  | .sum cs => ∀ c ∈ cs, c < i
  | .mul l r => l < i ∧ r < i

/-- Fuel-bounded formal `NCPoly` evaluator for an `NCFieldGate` list. -/
noncomputable def ncFieldEvalPolyFuel {F : Type*} [Semiring F] {n : Nat}
    (gates : List (NCFieldGate F n)) : Nat → Nat → NCPoly F n
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.const c) => ncConst c
      | some (.var v) => ncVar F v
      | some (.sum cs) => (cs.map (ncFieldEvalPolyFuel gates fuel)).sum
      | some (.mul l r) => ncFieldEvalPolyFuel gates fuel l * ncFieldEvalPolyFuel gates fuel r
      | none => 0

/-- Fuel-bounded point evaluator for an `NCFieldGate` list over a target semiring `S`. -/
def ncFieldEvalAlgFuel {F S : Type*} [Semiring F] [Semiring S] {n : Nat}
    (cToS : F → S) (env : Fin n → S) (gates : List (NCFieldGate F n)) : Nat → Nat → S
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.const c) => cToS c
      | some (.var v) => env v
      | some (.sum cs) => (cs.map (ncFieldEvalAlgFuel cToS env gates fuel)).sum
      | some (.mul l r) =>
          ncFieldEvalAlgFuel cToS env gates fuel l * ncFieldEvalAlgFuel cToS env gates fuel r
      | none => 0

/-- Fuel-bounded multiplicative/syntactic depth evaluator for an `NCFieldGate` list. -/
def ncFieldDepthFuel {F : Type*} {n : Nat} (gates : List (NCFieldGate F n)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.const _) | some (.var _) | none => 0
      | some (.sum cs) => (cs.map (ncFieldDepthFuel gates fuel)).foldr max 0 + 1
      | some (.mul l r) => max (ncFieldDepthFuel gates fuel l) (ncFieldDepthFuel gates fuel r) + 1

/-- DAG-structured non-commutative algebraic circuit over `F` in `n` variables. -/
structure NCFieldCircuit (F : Type*) (n : Nat) : Type _ where
  gates : List (NCFieldGate F n)
  out : Nat
  out_lt : out < gates.length
  wf : ∀ {i : Nat} {g : NCFieldGate F n}, gates[i]? = some g → g.ValidBelow i

/-- Formal non-commutative polynomial computed at the output gate of `C`. -/
noncomputable def NCFieldCircuit.evalPoly {F : Type*} [Semiring F] {n : Nat}
    (C : NCFieldCircuit F n) : NCPoly F n :=
  ncFieldEvalPolyFuel C.gates (C.out + 1) C.out

/-- Scalar evaluation of an `NCFieldCircuit` at an assignment `v : Fin n → F`. -/
def NCFieldCircuit.evalPoint {F : Type*} [Semiring F] {n : Nat}
    (v : Fin n → F) (C : NCFieldCircuit F n) : F :=
  ncFieldEvalAlgFuel id v C.gates (C.out + 1) C.out

/-- Number of gates in `C : NCFieldCircuit F n`. -/
def NCFieldCircuit.size {F : Type*} {n : Nat} (C : NCFieldCircuit F n) : Nat :=
  C.gates.length

/-- Syntactic depth of the output gate of `C : NCFieldCircuit F n`. -/
def NCFieldCircuit.depth {F : Type*} {n : Nat} (C : NCFieldCircuit F n) : Nat :=
  ncFieldDepthFuel C.gates (C.out + 1) C.out

/-- Stability of `ncFieldEvalPolyFuel`, `ncFieldEvalAlgFuel`, and `ncFieldDepthFuel` under
prefix-preserving gate extensions and sufficient fuel. -/
theorem ncFieldFuel_stable {F S : Type*} [Semiring F] [Semiring S] {n : Nat}
    (cToS : F → S) (env : Fin n → S) (gates ext : List (NCFieldGate F n))
    (hwf : ∀ {i : Nat} {g : NCFieldGate F n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      ncFieldEvalPolyFuel (gates ++ ext) f₁ i = ncFieldEvalPolyFuel gates f₂ i ∧
      ncFieldEvalAlgFuel cToS env (gates ++ ext) f₁ i = ncFieldEvalAlgFuel cToS env gates f₂ i ∧
      ncFieldDepthFuel (gates ++ ext) f₁ i = ncFieldDepthFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [ncFieldEvalPolyFuel, ncFieldEvalAlgFuel, ncFieldDepthFuel, hget]
              cases hg : gates[k]? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some gate =>
                  cases gate with
                  | const _ | var _ => exact ⟨rfl, rfl, rfl⟩
                  | sum cs =>
                      have hcs : ∀ c ∈ cs,
                          ncFieldEvalPolyFuel (gates ++ ext) m₁ c = ncFieldEvalPolyFuel gates m₂ c ∧
                          ncFieldEvalAlgFuel cToS env (gates ++ ext) m₁ c =
                            ncFieldEvalAlgFuel cToS env gates m₂ c ∧
                          ncFieldDepthFuel (gates ++ ext) m₁ c = ncFieldDepthFuel gates m₂ c := by
                        intro c hc
                        have hlt := hwf hg c hc
                        exact ih c hlt m₁ m₂ (by omega) (by omega) (by omega)
                      refine ⟨?_, ?_, ?_⟩
                      · dsimp only; congr 1; exact List.map_congr_left fun c hc => (hcs c hc).1
                      · dsimp only; congr 1; exact List.map_congr_left fun c hc => (hcs c hc).2.1
                      · dsimp only; congr 1; congr 1
                        exact List.map_congr_left fun c hc => (hcs c hc).2.2
                  | mul l r =>
                      rcases hwf hg with ⟨hl, hr⟩
                      have ihl := ih l hl m₁ m₂ (by omega) (by omega) (by omega)
                      have ihr := ih r hr m₁ m₂ (by omega) (by omega) (by omega)
                      dsimp only
                      exact ⟨by rw [ihl.1, ihr.1], by rw [ihl.2.1, ihr.2.1],
                        by rw [ihl.2.2, ihr.2.2]⟩

/-- Embed a `GHJL15NoncommCircuitTheorem.NCArithCircuit` into `NCFieldCircuit F n`. -/
def NCFieldCircuit.ofGHJL15 (F : Type*) [Zero F] [One F] {n : Nat}
    (C : PNP.GHJL15NoncommCircuitTheorem.NCArithCircuit n) : NCFieldCircuit F n where
  gates := C.gates.map fun
    | .zero => .const 0
    | .one => .const 1
    | .var i => .var i
    | .add l r => .sum [l, r]
    | .mul l r => .mul l r
  out := C.out
  out_lt := by simpa using C.out_lt
  wf := by
    intro i g hg
    simp only [List.getElem?_map] at hg
    cases hci : C.gates[i]? with
    | none => simp [hci] at hg
    | some cg =>
        rw [hci] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        have hwf := C.wf hci
        cases cg with
        | zero | one | var _ => subst hg; trivial
        | add l r =>
            subst hg; intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hwf with ⟨hl, hr⟩; rcases hc with rfl | rfl <;> assumption
        | mul l r => subst hg; exact hwf

/-- Embedding an `NCArithCircuit` preserves size, depth, formal polynomial evaluation, and
algebraic point evaluations under any semiring homomorphism `cToS`. -/
theorem NCFieldCircuit.ofGHJL15_spec {F : Type*} {S : Type} [Semiring F] [Semiring S]
    {n : Nat} (C : PNP.GHJL15NoncommCircuitTheorem.NCArithCircuit n)
    (cToS : F → S) (h0 : cToS 0 = 0) (h1 : cToS 1 = 1) (env : Fin n → S) :
    (NCFieldCircuit.ofGHJL15 F C).size = C.size ∧
    (NCFieldCircuit.ofGHJL15 F C).depth = C.depth ∧
    ncFieldEvalAlgFuel cToS env (NCFieldCircuit.ofGHJL15 F C).gates (C.out + 1) C.out =
      C.eval env := by
  have haux : ∀ i fuel, i < fuel →
      ncFieldEvalAlgFuel cToS env (NCFieldCircuit.ofGHJL15 F C).gates fuel i =
        PNP.GHJL15NoncommCircuitTheorem.circuitEvalFuel env C.gates fuel i ∧
      ncFieldDepthFuel (NCFieldCircuit.ofGHJL15 F C).gates fuel i =
        PNP.GHJL15NoncommCircuitTheorem.circuitDepthFuel C.gates fuel i := by
    intro i fuel
    induction fuel generalizing i with
    | zero => intro hi; omega
    | succ f ih =>
        intro hi
        have hget : (NCFieldCircuit.ofGHJL15 F C).gates[i]? =
            C.gates[i]?.map fun
              | .zero => .const 0
              | .one => .const 1
              | .var i => .var i
              | .add l r => .sum [l, r]
              | .mul l r => .mul l r := by
          simp [NCFieldCircuit.ofGHJL15]
        simp only [ncFieldEvalAlgFuel, ncFieldDepthFuel,
          PNP.GHJL15NoncommCircuitTheorem.circuitEvalFuel,
          PNP.GHJL15NoncommCircuitTheorem.circuitDepthFuel, hget]
        cases hci : C.gates[i]? with
        | none => exact ⟨rfl, rfl⟩
        | some cg =>
            cases cg with
            | zero => simp [h0]
            | one => simp [h1]
            | var _ => exact ⟨rfl, rfl⟩
            | add l r =>
                have hwf := C.wf hci
                have hl := ih l (by rcases hwf with ⟨hl, _⟩; omega)
                have hr := ih r (by rcases hwf with ⟨_, hr⟩; omega)
                simp only [Option.map_some, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil]
                exact ⟨by rw [hl.1, hr.1], by rw [hl.2, hr.2, Nat.max_zero]⟩
            | mul l r =>
                have hwf := C.wf hci
                have hl := ih l (by rcases hwf with ⟨hl, _⟩; omega)
                have hr := ih r (by rcases hwf with ⟨_, hr⟩; omega)
                simp only [Option.map_some]
                exact ⟨by rw [hl.1, hr.1], by rw [hl.2, hr.2]⟩
  have hres := haux C.out (C.out + 1) (Nat.lt_succ_self _)
  refine ⟨by simp [NCFieldCircuit.size, NCFieldCircuit.ofGHJL15,
      PNP.GHJL15NoncommCircuitTheorem.NCArithCircuit.size], hres.2, hres.1⟩

/-- Compile an `NCFormula F n` into an `NCFieldCircuit F n`. -/
def ncFormulaToNCFieldCircuitAux {F : Type*} {n : Nat} :
    NCFormula F n → List (NCFieldGate F n) → List (NCFieldGate F n) × Nat
  | .const c, acc => (acc ++ [.const c], acc.length)
  | .var i, acc => (acc ++ [.var i], acc.length)
  | .add φ ψ, acc =>
      let r1 := ncFormulaToNCFieldCircuitAux φ acc
      let r2 := ncFormulaToNCFieldCircuitAux ψ r1.1
      (r2.1 ++ [.sum [r1.2, r2.2]], r2.1.length)
  | .mul φ ψ, acc =>
      let r1 := ncFormulaToNCFieldCircuitAux φ acc
      let r2 := ncFormulaToNCFieldCircuitAux ψ r1.1
      (r2.1 ++ [.mul r1.2 r2.2], r2.1.length)

private theorem ncFormulaToNCFieldCircuitAux_spec {F : Type*} [Semiring F] {n : Nat}
    (φ : NCFormula F n) (acc : List (NCFieldGate F n))
    (ha : ∀ {i : Nat} {g : NCFieldGate F n}, acc[i]? = some g → g.ValidBelow i) :
    (∀ {i : Nat} {g : NCFieldGate F n},
      (ncFormulaToNCFieldCircuitAux φ acc).1[i]? = some g → g.ValidBelow i) ∧
    (∃ ext, (ncFormulaToNCFieldCircuitAux φ acc).1 = acc ++ ext) ∧
    (ncFormulaToNCFieldCircuitAux φ acc).2 < (ncFormulaToNCFieldCircuitAux φ acc).1.length ∧
    ncFieldEvalPolyFuel (ncFormulaToNCFieldCircuitAux φ acc).1
      ((ncFormulaToNCFieldCircuitAux φ acc).2 + 1)
      (ncFormulaToNCFieldCircuitAux φ acc).2 = φ.eval := by
  induction φ generalizing acc with
  | const c =>
      refine ⟨fun {i} {g} hg => ?_, ⟨[.const c], rfl⟩,
        by simp [ncFormulaToNCFieldCircuitAux],
        by simp [ncFormulaToNCFieldCircuitAux, ncFieldEvalPolyFuel, NCFormula.eval]⟩
      by_cases hi : i < acc.length
      · rw [ncFormulaToNCFieldCircuitAux, List.getElem?_append_left hi] at hg; exact ha hg
      · rw [ncFormulaToNCFieldCircuitAux, List.getElem?_append_right (by omega)] at hg
        have h0 : i - acc.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hg).1; simp at this; omega
        simp [h0] at hg; subst hg; trivial
  | var v =>
      refine ⟨fun {i} {g} hg => ?_, ⟨[.var v], rfl⟩,
        by simp [ncFormulaToNCFieldCircuitAux],
        by simp [ncFormulaToNCFieldCircuitAux, ncFieldEvalPolyFuel, NCFormula.eval]⟩
      by_cases hi : i < acc.length
      · rw [ncFormulaToNCFieldCircuitAux, List.getElem?_append_left hi] at hg; exact ha hg
      · rw [ncFormulaToNCFieldCircuitAux, List.getElem?_append_right (by omega)] at hg
        have h0 : i - acc.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hg).1; simp at this; omega
        simp [h0] at hg; subst hg; trivial
  | add φ ψ ih1 ih2 =>
      rcases ih1 acc ha with ⟨hwf1, ⟨e1, he1⟩, hlt1, hev1⟩
      set r1 := ncFormulaToNCFieldCircuitAux φ acc
      rcases ih2 r1.1 hwf1 with ⟨hwf2, ⟨e2, he2⟩, hlt2, hev2⟩
      set r2 := ncFormulaToNCFieldCircuitAux ψ r1.1
      have hr1_lt : r1.2 < r2.1.length := by rw [he2]; simp; omega
      have hwf' : ∀ {i : Nat} {g : NCFieldGate F n},
          (r2.1 ++ [.sum [r1.2, r2.2]])[i]? = some g → g.ValidBelow i := by
        intro i g hg
        by_cases hi : i < r2.1.length
        · rw [List.getElem?_append_left hi] at hg; exact hwf2 hg
        · rw [List.getElem?_append_right (by omega)] at hg
          have h0 : i - r2.1.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hg).1; simp at this; omega
          have hieq : i = r2.1.length := by omega
          simp [h0] at hg; subst hg; subst hieq
          intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption
      have htop : (r2.1 ++ [.sum [r1.2, r2.2]])[r2.1.length]? = some (.sum [r1.2, r2.2]) := by simp
      have hs1 := (ncFieldFuel_stable (S := F) id (fun _ => 0) r1.1 (e2 ++ [.sum [r1.2, r2.2]])
        hwf1 r1.2 r2.1.length (r1.2 + 1) hlt1 (by rw [he2]; simp; omega) (by omega)).1
      rw [show r1.1 ++ (e2 ++ [.sum [r1.2, r2.2]]) = r2.1 ++ [.sum [r1.2, r2.2]] by
        rw [he2, List.append_assoc]] at hs1
      have hs2 := (ncFieldFuel_stable (S := F) id (fun _ => 0) r2.1 [.sum [r1.2, r2.2]]
        hwf2 r2.2 r2.1.length (r2.2 + 1) hlt2 (by omega) (by omega)).1
      refine ⟨hwf', ⟨e1 ++ e2 ++ [.sum [r1.2, r2.2]], ?_⟩,
        by simp [ncFormulaToNCFieldCircuitAux], ?_⟩
      · change r2.1 ++ [.sum [r1.2, r2.2]] = acc ++ (e1 ++ e2 ++ [.sum [r1.2, r2.2]])
        rw [he2, he1]; simp [List.append_assoc]
      · change ncFieldEvalPolyFuel (r2.1 ++ [.sum [r1.2, r2.2]]) (r2.1.length + 1) r2.1.length =
          φ.eval + ψ.eval
        rw [ncFieldEvalPolyFuel, htop]; dsimp only
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hs1, hs2, hev1, hev2]
  | mul φ ψ ih1 ih2 =>
      rcases ih1 acc ha with ⟨hwf1, ⟨e1, he1⟩, hlt1, hev1⟩
      set r1 := ncFormulaToNCFieldCircuitAux φ acc
      rcases ih2 r1.1 hwf1 with ⟨hwf2, ⟨e2, he2⟩, hlt2, hev2⟩
      set r2 := ncFormulaToNCFieldCircuitAux ψ r1.1
      have hr1_lt : r1.2 < r2.1.length := by rw [he2]; simp; omega
      have hwf' : ∀ {i : Nat} {g : NCFieldGate F n},
          (r2.1 ++ [.mul r1.2 r2.2])[i]? = some g → g.ValidBelow i := by
        intro i g hg
        by_cases hi : i < r2.1.length
        · rw [List.getElem?_append_left hi] at hg; exact hwf2 hg
        · rw [List.getElem?_append_right (by omega)] at hg
          have h0 : i - r2.1.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hg).1; simp at this; omega
          have hieq : i = r2.1.length := by omega
          simp [h0] at hg; subst hg; subst hieq; exact ⟨hr1_lt, hlt2⟩
      have htop : (r2.1 ++ [.mul r1.2 r2.2])[r2.1.length]? = some (.mul r1.2 r2.2) := by simp
      have hs1 := (ncFieldFuel_stable (S := F) id (fun _ => 0) r1.1 (e2 ++ [.mul r1.2 r2.2])
        hwf1 r1.2 r2.1.length (r1.2 + 1) hlt1 (by rw [he2]; simp; omega) (by omega)).1
      rw [show r1.1 ++ (e2 ++ [.mul r1.2 r2.2]) = r2.1 ++ [.mul r1.2 r2.2] by
        rw [he2, List.append_assoc]] at hs1
      have hs2 := (ncFieldFuel_stable (S := F) id (fun _ => 0) r2.1 [.mul r1.2 r2.2]
        hwf2 r2.2 r2.1.length (r2.2 + 1) hlt2 (by omega) (by omega)).1
      refine ⟨hwf', ⟨e1 ++ e2 ++ [.mul r1.2 r2.2], ?_⟩,
        by simp [ncFormulaToNCFieldCircuitAux], ?_⟩
      · change r2.1 ++ [.mul r1.2 r2.2] = acc ++ (e1 ++ e2 ++ [.mul r1.2 r2.2])
        rw [he2, he1]; simp [List.append_assoc]
      · change ncFieldEvalPolyFuel (r2.1 ++ [.mul r1.2 r2.2]) (r2.1.length + 1) r2.1.length =
          φ.eval * ψ.eval
        rw [ncFieldEvalPolyFuel, htop]; dsimp only; rw [hs1, hs2, hev1, hev2]

/-- Embedded `NCFormula` as an `NCFieldCircuit F n` preserving `evalPoly`. -/
def NCFieldCircuit.ofNCFormula {F : Type*} [Semiring F] {n : Nat} (φ : NCFormula F n) :
    NCFieldCircuit F n :=
  let res := ncFormulaToNCFieldCircuitAux φ []
  have h := ncFormulaToNCFieldCircuitAux_spec φ [] (fun {i} {g} hg => by simp at hg)
  { gates := res.1, out := res.2, out_lt := h.2.2.1, wf := h.1 }

/-- Translation of a non-commutative formula `φ : NCFormula F n` preserves `evalPoly`. -/
theorem NCFieldCircuit.ofNCFormula_evalPoly {F : Type*} [Semiring F] {n : Nat}
    (φ : NCFormula F n) :
    (NCFieldCircuit.ofNCFormula φ).evalPoly = φ.eval :=
  (ncFormulaToNCFieldCircuitAux_spec φ [] (fun {i} {g} hg => by simp at hg)).2.2.2

/-- Example witness that `NCFieldCircuit F 2` computes `x₀ - x₁` for any `[Ring F]`. -/
def subVarCircuit (F : Type*) [Ring F] : NCFieldCircuit F 2 where
  gates := [.var 0, .const (-1), .var 1, .mul 1 2, .sum [0, 3]]
  out := 4
  out_lt := by simp [List.length]
  wf := by
    intro i g hg
    have hi : i < 5 := (List.getElem?_eq_some_iff.mp hg).1
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp at hg; subst hg; trivial
    · simp at hg; subst hg; trivial
    · simp at hg; subst hg; trivial
    · simp at hg; subst hg; exact ⟨by decide, by decide⟩
    · simp at hg; subst hg; intro c hc; simp at hc; rcases hc with rfl | rfl <;> decide

/-- Exact formal polynomial `x₀ - x₁` computed by the `subVarCircuit F` gadget. -/
theorem subVarCircuit_evalPoly (F : Type*) [CommRing F] :
    (subVarCircuit F).evalPoly = ncVar F (0 : Fin 2) - ncVar F (1 : Fin 2) := by
  have hc : (ncConst (-1 : F) : NCPoly F 2) * ncVar F (1 : Fin 2) = -ncVar F (1 : Fin 2) := by
    rw [ncConst, ncVar, ncMonomial_mul_ncMonomial, List.nil_append, neg_one_mul]
    apply ncCoeff_ext; intro w
    rw [ncCoeff_neg, ncCoeff_ncMonomial, ncCoeff_ncMonomial]; split_ifs <;> simp
  simp [NCFieldCircuit.evalPoly, subVarCircuit, ncFieldEvalPolyFuel, hc, sub_eq_add_neg]

/-! ## Section 4: `UPTCircuit`, Canonicalization (`Lemma 2.7`), and Gate Quotients -/

/-- Gate constructors for constant-free homogeneous `UPTCircuit`s (`.var`, weighted `.sum`,
and ordered `.mul`). -/
inductive UPTGate (F : Type*) (n : Nat) : Type _ where
  | var (i : Fin n)
  | sum (terms : List (F × Nat))
  | mul (l r : Nat)
  deriving DecidableEq, Repr

/-- Acyclic index bound ensuring all child gate references of a `UPTGate` are `< i`. -/
def UPTGate.ValidBelow {F : Type*} {n : Nat} (i : Nat) : UPTGate F n → Prop
  | .var _ => True
  | .sum terms => ∀ t ∈ terms, t.2 < i
  | .mul l r => l < i ∧ r < i

/-- Acyclic non-commutative circuit model supporting `UPT` parse-tree indexing. -/
structure UPTCircuit (F : Type*) (n : Nat) : Type _ where
  gates : List (UPTGate F n)
  out : Nat
  out_lt : out < gates.length
  wf : ∀ {i : Nat} {g : UPTGate F n}, gates[i]? = some g → g.ValidBelow i

/-- Fuel-bounded formal `NCPoly` evaluator for a `UPTGate` list. -/
noncomputable def uptEvalFuel {F : Type*} [Semiring F] {n : Nat}
    (gates : List (UPTGate F n)) : Nat → Nat → NCPoly F n
  | 0, _ => 0
  | fuel + 1, i =>
      match gates[i]? with
      | some (.var v) => ncVar F v
      | some (.sum terms) => (terms.map fun (c, ch) => c • uptEvalFuel gates fuel ch).sum
      | some (.mul l r) => uptEvalFuel gates fuel l * uptEvalFuel gates fuel r
      | none => 0

/-- Formal polynomial computed at gate `i` of a `UPTCircuit`. -/
noncomputable def UPTCircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (i : Nat) : NCPoly F n :=
  uptEvalFuel C.gates (i + 1) i

/-- Output polynomial `C.evalGate C.out` of a `UPTCircuit`. -/
noncomputable def UPTCircuit.evalPoly {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) : NCPoly F n :=
  C.evalGate C.out

/-- Number of gates in `C : UPTCircuit F n`. -/
def UPTCircuit.size {F : Type*} {n : Nat} (C : UPTCircuit F n) : Nat :=
  C.gates.length

/-- Fuel- and suffix-stability of `uptEvalFuel` for well-formed `UPTGate` lists. -/
theorem uptEvalFuel_stable {F : Type*} [Semiring F] {n : Nat}
    (gates ext : List (UPTGate F n))
    (hwf : ∀ {i : Nat} {g : UPTGate F n}, gates[i]? = some g → g.ValidBelow i) :
    ∀ i f₁ f₂, i < gates.length → i < f₁ → i < f₂ →
      uptEvalFuel (gates ++ ext) f₁ i = uptEvalFuel gates f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              have hget : (gates ++ ext)[k]? = gates[k]? := List.getElem?_append_left hk
              simp only [uptEvalFuel, hget]
              cases hg : gates[k]? with
              | none => rfl
              | some gate =>
                  cases gate with
                  | var _ => rfl
                  | sum terms =>
                      dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
                      have hlt := hwf hg t ht
                      rw [ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)]
                  | mul l r =>
                      rcases hwf hg with ⟨hl, hr⟩
                      dsimp only
                      rw [ih l hl m₁ m₂ (by omega) (by omega) (by omega),
                        ih r hr m₁ m₂ (by omega) (by omega) (by omega)]

/-- One-step recursive unfolding of `UPTCircuit.evalGate` for in-bounds gate indices. -/
theorem UPTCircuit.evalGate_eq {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) {i : Nat} (hi : i < C.gates.length) :
    C.evalGate i =
      match C.gates[i]? with
      | some (.var v) => ncVar F v
      | some (.sum terms) => (terms.map fun (c, ch) => c • C.evalGate ch).sum
      | some (.mul l r) => C.evalGate l * C.evalGate r
      | none => 0 := by
  unfold UPTCircuit.evalGate; conv_lhs => unfold uptEvalFuel
  cases hg : C.gates[i]? with
  | none => rfl
  | some gate =>
      cases gate with
      | var _ => rfl
      | sum terms =>
          dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
          have hlt := C.wf hg t ht
          have hst := uptEvalFuel_stable C.gates [] C.wf t.2 i (t.2 + 1) (by omega) hlt (by omega)
          simp only [List.append_nil] at hst; rw [hst]
      | mul l r =>
          rcases C.wf hg with ⟨hl, hr⟩
          have hsl := uptEvalFuel_stable C.gates [] C.wf l i (l + 1) (by omega) hl (by omega)
          have hsr := uptEvalFuel_stable C.gates [] C.wf r i (r + 1) (by omega) hr (by omega)
          simp only [List.append_nil] at hsl hsr; dsimp only; rw [hsl, hsr]

/-- Gate-annotated syntactic parse tree witnessing a derivation inside a `UPTCircuit`. -/
inductive UPTParseTree (F : Type*) : Type _ where
  | leaf (g : Nat)
  | sum (g : Nat) (coeff : F) (child : UPTParseTree F)
  | mul (g : Nat) (left right : UPTParseTree F)
  deriving DecidableEq, Repr

/-- Forget gate annotations and scalar weights of a `UPTParseTree` to obtain its
underlying `ParseShape`. -/
def UPTParseTree.shape {F : Type*} : UPTParseTree F → ParseShape
  | .leaf _ => .leaf
  | .sum _ _ ch => .sum ch.shape
  | .mul _ l r => .mul l.shape r.shape

/-- Look up the gate index recorded at position `pos : TreePos` in a `UPTParseTree`. -/
def UPTParseTree.atPos? {F : Type*} : UPTParseTree F → TreePos → Option Nat
  | .leaf g, [] => some g
  | .sum g _ _, [] => some g
  | .sum _ _ ch, .sumChild :: rest => ch.atPos? rest
  | .mul g _ _, [] => some g
  | .mul _ l _, .mulLeft :: rest => l.atPos? rest
  | .mul _ _ r, .mulRight :: rest => r.atPos? rest
  | _, _ => none

/-- Root gate index of a `UPTParseTree`. -/
def UPTParseTree.rootGate {F : Type*} : UPTParseTree F → Nat
  | .leaf g | .sum g _ _ | .mul g _ _ => g

/-- Inductive validity relation `ValidPT C idx pt` asserting that `pt` is a legal parse tree
rooted at gate `idx` of `C`. -/
inductive ValidPT {F : Type*} {n : Nat} (C : UPTCircuit F n) : Nat → UPTParseTree F → Prop where
  | var {idx i} : C.gates[idx]? = some (.var i) → ValidPT C idx (.leaf idx)
  | sum {idx terms c ch pt} :
      C.gates[idx]? = some (.sum terms) → (c, ch) ∈ terms → ValidPT C ch pt →
      ValidPT C idx (.sum idx c pt)
  | mul {idx l r ptl ptr} :
      C.gates[idx]? = some (.mul l r) → ValidPT C l ptl → ValidPT C r ptr →
      ValidPT C idx (.mul idx ptl ptr)

/-- A valid parse tree rooted at `idx` maps the empty root position `[]` to `some idx`. -/
theorem ValidPT.atPos?_nil {F : Type*} {n : Nat} {C : UPTCircuit F n} {idx : Nat}
    {pt : UPTParseTree F} (h : ValidPT C idx pt) : pt.atPos? [] = some idx := by
  cases h <;> rfl

/-- Any gate with no valid parse tree evaluates to the zero polynomial. -/
theorem UPTCircuit.evalGate_eq_zero_of_no_pt {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) : ∀ idx, idx < C.gates.length →
    (¬ ∃ pt, ValidPT C idx pt) → C.evalGate idx = 0 := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h k ih =>
      intro hk hno
      rw [C.evalGate_eq hk]
      cases hg : C.gates[k]? with
      | none => rfl
      | some gate =>
          cases gate with
          | var _ => exfalso; exact hno ⟨.leaf k, ValidPT.var hg⟩
          | sum terms =>
              dsimp only; apply List.sum_eq_zero; intro x hx
              rw [List.mem_map] at hx; rcases hx with ⟨⟨c, ch⟩, hm, rfl⟩
              have hch_lt : ch < k := C.wf hg (c, ch) hm
              have hnoch : ¬ ∃ pt, ValidPT C ch pt := fun ⟨pt, hpt⟩ =>
                hno ⟨.sum k c pt, ValidPT.sum hg hm hpt⟩
              rw [ih ch hch_lt (by omega) hnoch, smul_zero]
          | mul l r =>
              rcases C.wf hg with ⟨hl, hr⟩
              dsimp only
              by_cases hpl : ∃ ptl, ValidPT C l ptl
              · rcases hpl with ⟨ptl, hptl⟩
                have hnor : ¬ ∃ ptr, ValidPT C r ptr := fun ⟨ptr, hptr⟩ =>
                  hno ⟨.mul k ptl ptr, ValidPT.mul hg hptl hptr⟩
                rw [ih r hr (by omega) hnor, mul_zero]
              · rw [ih l hl (by omega) hpl, zero_mul]

/-- Graft a replacement subtree `sub` at position `pos` inside a `UPTParseTree`. -/
def UPTParseTree.graftAt {F : Type*} :
    UPTParseTree F → TreePos → UPTParseTree F → UPTParseTree F
  | _, [], sub => sub
  | .sum g c ch, .sumChild :: rest, sub => .sum g c (ch.graftAt rest sub)
  | .mul g l r, .mulLeft :: rest, sub => .mul g (l.graftAt rest sub) r
  | .mul g l r, .mulRight :: rest, sub => .mul g l (r.graftAt rest sub)
  | pt, _, _ => pt

/-- Grafting preserves `ValidPT` and determines the immediate child gate indices below `pos`. -/
theorem ValidPT.graftAt {F : Type*} {n : Nat} {C : UPTCircuit F n} :
    ∀ {idx : Nat} {pt sub : UPTParseTree F} {pos : TreePos} {g : Nat},
      ValidPT C idx pt → pt.atPos? pos = some g → ValidPT C g sub →
      ValidPT C idx (pt.graftAt pos sub) ∧
      (∀ d rest, sub.atPos? [d] = some rest →
        (pt.graftAt pos sub).atPos? (pos ++ [d]) = some rest) := by
  intro idx pt sub pos g hpt hat hsub
  induction hpt generalizing pos with
  | @var _ _ _ =>
      cases pos with
      | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
               exact ⟨hsub, fun _ _ hd => by simpa [UPTParseTree.graftAt] using hd⟩
      | cons _ _ => simp [UPTParseTree.atPos?] at hat
  | @sum _ _ _ _ _ hg hm _ ih =>
      cases pos with
      | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
               exact ⟨hsub, fun _ _ hd => by simpa [UPTParseTree.graftAt] using hd⟩
      | cons d rest =>
          cases d with
          | sumChild =>
              rcases ih hat with ⟨hv, ha⟩
              exact ⟨ValidPT.sum hg hm hv, fun d' r' hd' => by
                simpa [UPTParseTree.graftAt, UPTParseTree.atPos?] using ha d' r' hd'⟩
          | mulLeft | mulRight => simp [UPTParseTree.atPos?] at hat
  | @mul _ _ _ _ _ hg _ hptr ihl ihr =>
      cases pos with
      | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
               exact ⟨hsub, fun _ _ hd => by simpa [UPTParseTree.graftAt] using hd⟩
      | cons d rest =>
          cases d with
          | sumChild => simp [UPTParseTree.atPos?] at hat
          | mulLeft =>
              rcases ihl hat with ⟨hv, ha⟩
              exact ⟨ValidPT.mul hg hv hptr, fun d' r' hd' => by
                simpa [UPTParseTree.graftAt, UPTParseTree.atPos?] using ha d' r' hd'⟩
          | mulRight =>
              rcases ihr hat with ⟨hv, ha⟩
              exact ⟨ValidPT.mul hg ‹_› hv, fun d' r' hd' => by
                simpa [UPTParseTree.graftAt, UPTParseTree.atPos?] using ha d' r' hd'⟩

private theorem ValidPT.mul_children_atPos {F : Type*} {n : Nat} {C : UPTCircuit F n}
    {idx g l r : Nat} {pt : UPTParseTree F} {pos : TreePos}
    (hpt : ValidPT C idx pt) (hat : pt.atPos? pos = some g)
    (hg : C.gates[g]? = some (.mul l r)) :
    pt.atPos? (pos ++ [.mulLeft]) = some l ∧ pt.atPos? (pos ++ [.mulRight]) = some r := by
  induction hpt generalizing pos with
  | @var _ _ hv_g =>
      cases pos with
      | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
               rw [hv_g] at hg; cases hg
      | cons _ _ => simp [UPTParseTree.atPos?] at hat
  | @sum _ _ _ _ _ hv_g _ _ ih =>
      cases pos with
      | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
               rw [hv_g] at hg; cases hg
      | cons d rest =>
          cases d with
          | sumChild => exact ih hat
          | mulLeft | mulRight => simp [UPTParseTree.atPos?] at hat
  | @mul _ _ _ _ _ hv_g hptl hptr ihl ihr =>
      cases pos with
      | nil =>
          simp only [UPTParseTree.atPos?, Option.some.injEq] at hat; subst hat
          rw [hv_g] at hg; simp only [Option.some.injEq, UPTGate.mul.injEq] at hg
          rcases hg with ⟨rfl, rfl⟩
          exact ⟨hptl.atPos?_nil, hptr.atPos?_nil⟩
      | cons d rest =>
          cases d with
          | sumChild => simp [UPTParseTree.atPos?] at hat
          | mulLeft => exact ihl hat
          | mulRight => exact ihr hat

/-- `PreimageAt C g pos` holds when gate `g` appears at position `pos` in some valid parse
tree of `C`. -/
def PreimageAt {F : Type*} {n : Nat} (C : UPTCircuit F n) (g : Nat) (pos : TreePos) : Prop :=
  ∃ pt : UPTParseTree F, ValidPT C C.out pt ∧ pt.atPos? pos = some g

open Classical in
/-- Unambiguous Parse Tree (`UPT`) predicate: every valid parse tree has shape `T`, and every
node position `pos` has at most `w` preimage gates in `C`. -/
def IsUPT {F : Type*} {n : Nat} (C : UPTCircuit F n) (T : ParseShape) (w : Nat) : Prop :=
  (∀ pt, ValidPT C C.out pt → pt.shape = T) ∧
  (∀ pos : TreePos,
    (Finset.range C.gates.length |>.filter (fun g => PreimageAt C g pos)).card ≤ w)

/-- Canonicalized `UPT` certificate pairing each gate `< C.gates.length` with a unique
`typeOf g : TreePos` matching `T` and bounded fiber cardinality `≤ w`. -/
structure TypedUPT {F : Type*} {n : Nat} (C : UPTCircuit F n) (T : ParseShape)
    (typeOf : Nat → TreePos) (w : Nat) : Prop where
  out_pos : typeOf C.out = []
  gate_validPos : ∀ g < C.gates.length, T.ValidPos (typeOf g)
  var_leaf : ∀ g i, C.gates[g]? = some (.var i) → T.subtree? (typeOf g) = some .leaf
  sum_step : ∀ g terms, C.gates[g]? = some (.sum terms) →
    (∃ S, T.subtree? (typeOf g) = some (.sum S)) ∧
    ∀ t ∈ terms, typeOf t.2 = typeOf g ++ [.sumChild]
  mul_step : ∀ g l r, C.gates[g]? = some (.mul l r) →
    (∃ L R, T.subtree? (typeOf g) = some (.mul L R)) ∧
    typeOf l = typeOf g ++ [.mulLeft] ∧ typeOf r = typeOf g ++ [.mulRight]
  width_bound : ∀ pos : TreePos,
    (Finset.range C.gates.length |>.filter (fun g => typeOf g = pos)).card ≤ w

/-- In a `TypedUPT`, every gate `g` evaluates to a polynomial homogeneous of degree
`T.degAt (typeOf g)`. -/
theorem TypedUPT.evalGate_isHomog {F : Type*} [Semiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) :
    ∀ g, g < C.gates.length → IsHomogNCPoly (T.degAt (typeOf g)) (C.evalGate g) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      rw [C.evalGate_eq hk]
      cases hg : C.gates[k]? with
      | none => exact isHomogNCPoly_zero _
      | some gate =>
          cases gate with
          | var v =>
              have hleaf := hT.var_leaf k v hg
              have hdeg : T.degAt (typeOf k) = 1 := by
                simp [ParseShape.degAt, hleaf, ParseShape.leafCount]
              rw [hdeg]
              simpa [ncVar] using isHomogNCPoly_ncMonomial [v] (1 : F)
          | sum terms =>
              rcases hT.sum_step k terms hg with ⟨⟨S, hS⟩, hch⟩
              have hdeg : ∀ t ∈ terms, T.degAt (typeOf t.2) = T.degAt (typeOf k) := by
                intro t ht
                rw [hch t ht, ParseShape.degAt, ParseShape.degAt, ParseShape.subtree?_append, hS]
                simp [ParseShape.subtree?, ParseShape.leafCount]
              have hlist : ∀ (ts : List (F × Nat)), (∀ t ∈ ts, t.2 < k ∧
                  IsHomogNCPoly (T.degAt (typeOf k)) (C.evalGate t.2)) →
                  IsHomogNCPoly (T.degAt (typeOf k))
                    ((ts.map fun (c, ch) => c • C.evalGate ch).sum) := by
                intro ts hts
                induction ts with
                | nil => simpa using isHomogNCPoly_zero _
                | cons a as ihas =>
                    simp only [List.map_cons, List.sum_cons]
                    apply isHomogNCPoly_add
                    · intro wd hwd; apply (hts a List.mem_cons_self).2 wd
                      intro hz; apply hwd
                      simp only [ncCoeff] at hz
                      rw [ncCoeff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
                        hz, mul_zero]
                    · exact ihas fun t ht => hts t (List.mem_cons_of_mem _ ht)
              dsimp only; apply hlist
              intro t ht; have hlt := C.wf hg t ht
              refine ⟨hlt, ?_⟩
              have hih := ih t.2 hlt (by omega); rwa [hdeg t ht] at hih
          | mul l r =>
              rcases C.wf hg with ⟨hl, hr⟩
              rcases hT.mul_step k l r hg with ⟨⟨L, R, hLR⟩, htl, htr⟩
              have hdegl : T.degAt (typeOf l) = L.leafCount := by
                rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
              have hdegr : T.degAt (typeOf r) = R.leafCount := by
                rw [htr, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
              have hdegk : T.degAt (typeOf k) = L.leafCount + R.leafCount := by
                simp [ParseShape.degAt, hLR, ParseShape.leafCount]
              dsimp only; rw [hdegk]
              have hL := ih l hl (by omega); rw [hdegl] at hL
              have hR := ih r hr (by omega); rw [hdegr] at hR
              intro wd hwd; rw [ncCoeff_mul] at hwd
              have hex : ∃ m : Fin (wd.length + 1),
                  ncCoeff (wd.take m.val) (C.evalGate l) *
                  ncCoeff (wd.drop m.val) (C.evalGate r) ≠ 0 := by
                by_contra hall; push Not at hall
                exact hwd (Finset.sum_eq_zero fun m _ => hall m)
              rcases hex with ⟨m, hm⟩
              have hl1 := hL _ fun hz => by rw [hz, zero_mul] at hm; exact hm rfl
              have hr1 := hR _ fun hz => by rw [hz, mul_zero] at hm; exact hm rfl
              rw [List.length_take] at hl1; rw [List.length_drop] at hr1; omega

private theorem PreimageAt.subtree_agree {F : Type*} {n : Nat} {C : UPTCircuit F n}
    {T : ParseShape} (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T)
    {g : Nat} {pos : TreePos} (hpre : PreimageAt C g pos) :
    match C.gates[g]? with
    | some (.var _) => T.subtree? pos = some .leaf
    | some (.sum _) => ∃ S, T.subtree? pos = some (.sum S)
    | some (.mul _ _) => ∃ L R, T.subtree? pos = some (.mul L R)
    | none => False := by
  rcases hpre with ⟨pt, hpt, hat⟩
  have hsh : pt.shape = T := hshape pt hpt
  subst hsh; clear hshape
  have aux : ∀ {idx : Nat} {pt' : UPTParseTree F} {p : TreePos} {g' : Nat},
      ValidPT C idx pt' → pt'.atPos? p = some g' →
      match C.gates[g']? with
      | some (.var _) => pt'.shape.subtree? p = some .leaf
      | some (.sum _) => ∃ S, pt'.shape.subtree? p = some (.sum S)
      | some (.mul _ _) => ∃ L R, pt'.shape.subtree? p = some (.mul L R)
      | none => False := by
    intro idx pt' p g' hv ha
    induction hv generalizing p with
    | @var _ _ hg =>
        cases p with
        | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at ha
                 subst ha; simp [hg, UPTParseTree.shape, ParseShape.subtree?]
        | cons _ _ => simp [UPTParseTree.atPos?] at ha
    | @sum _ _ _ _ _ hg _ _ ih =>
        cases p with
        | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at ha
                 subst ha; simp [hg, UPTParseTree.shape, ParseShape.subtree?]
        | cons d rest =>
            cases d with
            | sumChild => simpa [UPTParseTree.shape, ParseShape.subtree?] using ih ha
            | mulLeft | mulRight => simp [UPTParseTree.atPos?] at ha
    | @mul _ _ _ _ _ hg _ _ ihl ihr =>
        cases p with
        | nil => simp only [UPTParseTree.atPos?, Option.some.injEq] at ha
                 subst ha; simp [hg, UPTParseTree.shape, ParseShape.subtree?]
        | cons d rest =>
            cases d with
            | sumChild => simp [UPTParseTree.atPos?] at ha
            | mulLeft => simpa [UPTParseTree.shape, ParseShape.subtree?] using ihl ha
            | mulRight => simpa [UPTParseTree.shape, ParseShape.subtree?] using ihr ha
  exact aux hpt hat

private def collectAllPos : ParseShape → List TreePos
  | .leaf => [[]]
  | .sum c => [] :: (collectAllPos c).map (.sumChild :: ·)
  | .mul l r =>
      [] :: ((collectAllPos l).map (.mulLeft :: ·) ++ (collectAllPos r).map (.mulRight :: ·))

private theorem mem_collectAllPos : ∀ (S : ParseShape) (p : TreePos),
    S.ValidPos p → p ∈ collectAllPos S
  | .leaf, [], _ => by simp [collectAllPos]
  | .leaf, _ :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .sum _, [], _ => by simp [collectAllPos]
  | .sum c, .sumChild :: r, h => by
      simp only [collectAllPos, List.mem_cons, List.mem_map]; right
      exact ⟨r, mem_collectAllPos c r h, rfl⟩
  | .sum _, .mulLeft :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .sum _, .mulRight :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h
  | .mul _ _, [], _ => by simp [collectAllPos]
  | .mul l _, .mulLeft :: r, h => by
      simp only [collectAllPos, List.mem_cons, List.mem_append, List.mem_map]; right; left
      exact ⟨r, mem_collectAllPos l r h, rfl⟩
  | .mul _ r, .mulRight :: rest, h => by
      simp only [collectAllPos, List.mem_cons, List.mem_append, List.mem_map]; right; right
      exact ⟨rest, mem_collectAllPos r rest h, rfl⟩
  | .mul _ _, .sumChild :: _, h => by simp [ParseShape.ValidPos, ParseShape.subtree?] at h

private theorem nodup_collectAllPos : ∀ S : ParseShape, (collectAllPos S).Nodup
  | .leaf => by simp [collectAllPos]
  | .sum c => by
      simp only [collectAllPos, List.nodup_cons, List.mem_map]
      refine ⟨fun ⟨_, _, hx⟩ => (by cases hx), ?_⟩
      exact (nodup_collectAllPos c).map fun a b h => by injection h
  | .mul l r => by
      simp only [collectAllPos, List.nodup_cons, List.mem_append, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro (⟨x, _, hx⟩ | ⟨x, _, hx⟩) <;> cases hx
      · rw [List.nodup_append]
        refine ⟨(nodup_collectAllPos l).map (fun a b h => by injection h),
          (nodup_collectAllPos r).map (fun a b h => by injection h), ?_⟩
        intro a ha b hb h
        simp only [List.mem_map] at ha hb
        rcases ha with ⟨p₁, _, rfl⟩; rcases hb with ⟨p₂, _, rfl⟩; cases h

private theorem flatMap_filter_mono {α β : Type*} (l : List α) (f : α → List β)
    (P : α × β → Bool) (r : α → Nat) (hl : l.Pairwise (fun x y => r x < r y))
    {a b : Nat} {u v : α × β}
    (ha : ((l.flatMap fun g => (f g).map (g, ·)).filter P)[a]? = some u)
    (hb : ((l.flatMap fun g => (f g).map (g, ·)).filter P)[b]? = some v)
    (hab : a ≤ b) : r u.1 ≤ r v.1 := by
  have hp_mono : ((l.flatMap fun g => (f g).map (g, ·)).filter P).Pairwise
      (fun p q => r p.1 ≤ r q.1) := by
    apply List.Pairwise.filter
    clear ha hb hab a b u v
    induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.flatMap_cons, List.pairwise_append]
        rw [List.pairwise_cons] at hl
        refine ⟨?_, ih hl.2, ?_⟩
        · have : ∀ ps : List β, (ps.map (hd, ·)).Pairwise (fun p q => r p.1 ≤ r q.1) := by
            intro ps; induction ps with
            | nil => simp
            | cons _ _ ihp => simp [List.pairwise_cons, ihp]
          exact this _
        · intro x hx y hy
          simp only [List.mem_map] at hx; simp only [List.mem_flatMap, List.mem_map] at hy
          rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨g', hg', _, _, rfl⟩
          exact Nat.le_of_lt (hl.1 g' hg')
  have hlt : a < ((l.flatMap fun g => (f g).map (g, ·)).filter P).length :=
    (List.getElem?_eq_some_iff.mp ha).1
  have hltb : b < ((l.flatMap fun g => (f g).map (g, ·)).filter P).length :=
    (List.getElem?_eq_some_iff.mp hb).1
  by_cases heq : a = b
  · subst heq; rw [ha] at hb; injection hb with h; subst h; exact le_rfl
  · have hpget := List.pairwise_iff_getElem.mp hp_mono a b hlt hltb (lt_of_le_of_ne hab heq)
    rw [List.getElem?_eq_getElem hlt] at ha; rw [List.getElem?_eq_getElem hltb] at hb
    injection ha with ha'; injection hb with hb'; rw [← ha', ← hb']; exact hpget

private noncomputable def preimagePred {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (x : Nat × TreePos) : Bool :=
  @decide (PreimageAt C x.1 x.2) (Classical.propDecidable _)

private theorem preimagePred_eq_true {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (x : Nat × TreePos) :
    preimagePred C x = true ↔ PreimageAt C x.1 x.2 := by
  simp only [preimagePred]
  exact eq_iff_iff.mp (@decide_eq_true_eq _ (Classical.propDecidable _))

private noncomputable def lemma27Pairs {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) : List (Nat × TreePos) :=
  ((List.range C.gates.length).flatMap fun g =>
    (collectAllPos T).map fun pos => (g, pos)).filter (preimagePred C)

private noncomputable def lemma27IdxOf {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (g : Nat) (pos : TreePos) : Nat :=
  (lemma27Pairs C T).idxOf (g, pos)

private noncomputable def lemma27BuildGate {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (pair : Nat × TreePos) : UPTGate F n :=
  match C.gates[pair.1]? with
  | some (.var v) => .var v
  | some (.sum terms) =>
      .sum (terms.filterMap fun x =>
        if preimagePred C (x.2, pair.2 ++ [.sumChild]) then
          some (x.1, lemma27IdxOf C T x.2 (pair.2 ++ [.sumChild]))
        else none)
  | some (.mul l r) =>
      .mul (lemma27IdxOf C T l (pair.2 ++ [.mulLeft]))
        (lemma27IdxOf C T r (pair.2 ++ [.mulRight]))
  | none => .sum []

private theorem lemma27Pairs_nodup {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) : (lemma27Pairs C T).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun g _ => (nodup_collectAllPos T).map (fun p₁ p₂ h => by injection h), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij a ha hb
  simp only [List.getElem_range, List.mem_map] at ha hb
  rcases ha with ⟨p₁, _, rfl⟩; rcases hb with ⟨p₂, _, h⟩
  injection h with h1 _; exact Nat.ne_of_lt hij h1.symm

private theorem lemma27Pairs_sorted {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) {i j : Nat} {x y : Nat × TreePos}
    (hxi : (lemma27Pairs C T)[i]? = some x) (hyj : (lemma27Pairs C T)[j]? = some y)
    (hxy : x.1 < y.1) : i < j := by
  by_contra hle
  have hle' := flatMap_filter_mono (List.range C.gates.length) (fun _ => collectAllPos T)
    (preimagePred C) id List.pairwise_lt_range hyj hxi (by omega)
  simp only [id_eq] at hle'; omega

private theorem lemma27_mem_pairs {F : Type*} {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {w : Nat} (hUPT : IsUPT C T w)
    {g : Nat} {pos : TreePos} (hpre : PreimageAt C g pos) : (g, pos) ∈ lemma27Pairs C T := by
  have hag := PreimageAt.subtree_agree hUPT.1 hpre
  have hvalid_pos : T.ValidPos pos := by
    cases hg : C.gates[g]? with
    | none => rw [hg] at hag; exact hag.elim
    | some gate =>
        rw [hg] at hag
        cases gate with
        | var _ => simp [ParseShape.ValidPos, hag]
        | sum _ => rcases hag with ⟨S, hS⟩; simp [ParseShape.ValidPos, hS]
        | mul _ _ => rcases hag with ⟨L, R, hLR⟩; simp [ParseShape.ValidPos, hLR]
  have hg_lt : g < C.gates.length := by
    cases hg : C.gates[g]? with
    | none => rw [hg] at hag; exact hag.elim
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  simp only [lemma27Pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨⟨g, hg_lt, pos, mem_collectAllPos T pos hvalid_pos, rfl⟩,
    (preimagePred_eq_true C (g, pos)).mpr hpre⟩

private theorem lemma27_pairs_pre {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) {i : Nat} {pair : Nat × TreePos}
    (hp : (lemma27Pairs C T)[i]? = some pair) : PreimageAt C pair.1 pair.2 := by
  have hm := List.mem_of_getElem? hp
  simp only [lemma27Pairs, List.mem_filter] at hm
  exact (preimagePred_eq_true C pair).mp hm.2

private noncomputable def lemma27Circuit {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat) (hUPT : IsUPT C T w)
    (hout : ∃ pt, ValidPT C C.out pt) : UPTCircuit F n where
  gates := (lemma27Pairs C T).map (lemma27BuildGate C T)
  out := lemma27IdxOf C T C.out []
  out_lt := by
    have hout_pre : PreimageAt C C.out [] := by
      rcases hout with ⟨pt, hpt⟩; exact ⟨pt, hpt, hpt.atPos?_nil⟩
    simp only [List.length_map, lemma27IdxOf]
    exact List.idxOf_lt_length_of_mem (lemma27_mem_pairs hUPT hout_pre)
  wf := by
    intro i g' hg'
    simp only [List.getElem?_map] at hg'
    cases hp : (lemma27Pairs C T)[i]? with
    | none => simp [hp] at hg'
    | some pair =>
        rw [hp] at hg'; simp only [Option.map_some, Option.some.injEq] at hg'; subst hg'
        have hpre := lemma27_pairs_pre C T hp
        rcases pair with ⟨g, pos⟩; dsimp only [lemma27BuildGate]
        cases hg : C.gates[g]? with
        | none => intro c hc; simp at hc
        | some gate =>
            cases gate with
            | var _ => trivial
            | sum terms =>
                intro t ht; simp only [List.mem_filterMap] at ht
                rcases ht with ⟨⟨c, ch⟩, hm, hsome⟩
                by_cases hch : preimagePred C (ch, pos ++ [.sumChild]) = true
                · simp only [hch, ↓reduceIte, Option.some.injEq] at hsome
                  subst hsome; dsimp only
                  have hpre_ch := (preimagePred_eq_true C _).mp hch
                  exact lemma27Pairs_sorted C T
                    (List.getElem?_idxOf (lemma27_mem_pairs hUPT hpre_ch)) hp
                    (C.wf hg (c, ch) hm)
                · simp [hch] at hsome
            | mul l r =>
                rcases C.wf hg with ⟨hl, hr⟩; rcases hpre with ⟨pt, hpt, hat⟩
                have hkids := ValidPT.mul_children_atPos hpt hat hg
                exact ⟨lemma27Pairs_sorted C T
                    (List.getElem?_idxOf (lemma27_mem_pairs hUPT ⟨pt, hpt, hkids.1⟩)) hp hl,
                  lemma27Pairs_sorted C T
                    (List.getElem?_idxOf (lemma27_mem_pairs hUPT ⟨pt, hpt, hkids.2⟩)) hp hr⟩

private noncomputable def lemma27TypeOf {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (i : Nat) : TreePos :=
  ((lemma27Pairs C T).getD i (0, [])).2

private theorem lemma27_typedUPT {F : Type*} {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat) (hUPT : IsUPT C T w)
    (hout : ∃ pt, ValidPT C C.out pt) :
    TypedUPT (lemma27Circuit C T w hUPT hout) T (lemma27TypeOf C T) w := by
  have hout_pre : PreimageAt C C.out [] := by
    rcases hout with ⟨pt, hpt⟩; exact ⟨pt, hpt, hpt.atPos?_nil⟩
  have hout_mem := lemma27_mem_pairs hUPT hout_pre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((lemma27Pairs C T).getD (lemma27IdxOf C T C.out []) (0, [])).2 = []
    have hget : (lemma27Pairs C T)[lemma27IdxOf C T C.out []]? = some (C.out, []) :=
      List.getElem?_idxOf hout_mem
    simp [List.getD_eq_getElem?_getD, hget]
  · intro i hi
    have hlt : i < (lemma27Pairs C T).length := by
      simpa [lemma27Circuit] using hi
    have hpre := lemma27_pairs_pre C T (List.getElem?_eq_getElem hlt)
    have hag := PreimageAt.subtree_agree hUPT.1 hpre
    have hty : lemma27TypeOf C T i = (lemma27Pairs C T)[i].2 := by
      simp [lemma27TypeOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hty]
    cases hg : C.gates[(lemma27Pairs C T)[i].1]? with
    | none => rw [hg] at hag; exact hag.elim
    | some gate =>
        rw [hg] at hag
        cases gate with
        | var _ => simp [ParseShape.ValidPos, hag]
        | sum _ => rcases hag with ⟨S, hS⟩; simp [ParseShape.ValidPos, hS]
        | mul _ _ => rcases hag with ⟨L, R, hLR⟩; simp [ParseShape.ValidPos, hLR]
  · intro i v hvi
    simp only [lemma27Circuit, List.getElem?_map] at hvi
    cases hp : (lemma27Pairs C T)[i]? with
    | none => simp [hp] at hvi
    | some pair =>
        rw [hp] at hvi; simp only [Option.map_some, Option.some.injEq] at hvi
        have hag := PreimageAt.subtree_agree hUPT.1 (lemma27_pairs_pre C T hp)
        have hty : lemma27TypeOf C T i = pair.2 := by
          simp [lemma27TypeOf, List.getD_eq_getElem?_getD, hp]
        rw [hty]; dsimp only [lemma27BuildGate] at hvi
        cases hg : C.gates[pair.1]? with
        | none => rw [hg] at hag; exact hag.elim
        | some gate =>
            rw [hg] at hag
            cases gate <;> simp [hg] at hvi; exact hag
  · intro i terms' hti
    simp only [lemma27Circuit, List.getElem?_map] at hti
    cases hp : (lemma27Pairs C T)[i]? with
    | none => simp [hp] at hti
    | some pair =>
        rw [hp] at hti; simp only [Option.map_some, Option.some.injEq] at hti
        have hag := PreimageAt.subtree_agree hUPT.1 (lemma27_pairs_pre C T hp)
        have hty : lemma27TypeOf C T i = pair.2 := by
          simp [lemma27TypeOf, List.getD_eq_getElem?_getD, hp]
        dsimp only [lemma27BuildGate] at hti
        cases hg : C.gates[pair.1]? with
        | none => rw [hg] at hag; exact hag.elim
        | some gate =>
            rw [hg] at hag
            cases gate with
            | var _ | mul _ _ => simp [hg] at hti
            | sum terms =>
                rw [hg] at hti; injection hti with hteq; refine ⟨hty ▸ hag, ?_⟩
                intro t ht; rw [← hteq, List.mem_filterMap] at ht
                rcases ht with ⟨⟨c, ch⟩, _, hsome⟩
                by_cases hch : preimagePred C (ch, pair.2 ++ [TreeDir.sumChild]) = true
                · simp only [hch, ↓reduceIte, Option.some.injEq] at hsome
                  subst hsome
                  have hpre_ch := (preimagePred_eq_true C _).mp hch
                  have hget_ch :
                      (lemma27Pairs C T)[lemma27IdxOf C T ch (pair.2 ++ [TreeDir.sumChild])]? =
                        some (ch, pair.2 ++ [TreeDir.sumChild]) :=
                    List.getElem?_idxOf (lemma27_mem_pairs hUPT hpre_ch)
                  dsimp only [lemma27TypeOf]
                  rw [List.getD_eq_getElem?_getD, hget_ch]
                  simp [List.getD_eq_getElem?_getD, hp]
                · simp [hch] at hsome
  · intro i l' r' hmi
    simp only [lemma27Circuit, List.getElem?_map] at hmi
    cases hp : (lemma27Pairs C T)[i]? with
    | none => simp [hp] at hmi
    | some pair =>
        rw [hp] at hmi; simp only [Option.map_some, Option.some.injEq] at hmi
        have hpre := lemma27_pairs_pre C T hp
        have hag := PreimageAt.subtree_agree hUPT.1 hpre
        have hty : lemma27TypeOf C T i = pair.2 := by
          simp [lemma27TypeOf, List.getD_eq_getElem?_getD, hp]
        dsimp only [lemma27BuildGate] at hmi
        cases hg : C.gates[pair.1]? with
        | none => rw [hg] at hag; exact hag.elim
        | some gate =>
            rw [hg] at hag
            cases gate with
            | var _ | sum _ => simp [hg] at hmi
            | mul l r =>
                rw [hg] at hmi; injection hmi with hleq hreq
                rcases hpre with ⟨pt, hpt, hat⟩
                have hkids := ValidPT.mul_children_atPos hpt hat hg
                have hget_l :
                    (lemma27Pairs C T)[lemma27IdxOf C T l (pair.2 ++ [TreeDir.mulLeft])]? =
                      some (l, pair.2 ++ [TreeDir.mulLeft]) :=
                  List.getElem?_idxOf (lemma27_mem_pairs hUPT ⟨pt, hpt, hkids.1⟩)
                have hget_r :
                    (lemma27Pairs C T)[lemma27IdxOf C T r (pair.2 ++ [TreeDir.mulRight])]? =
                      some (r, pair.2 ++ [TreeDir.mulRight]) :=
                  List.getElem?_idxOf (lemma27_mem_pairs hUPT ⟨pt, hpt, hkids.2⟩)
                refine ⟨hty ▸ hag, ?_, ?_⟩
                · rw [← hleq, hty]; dsimp only [lemma27TypeOf]
                  rw [List.getD_eq_getElem?_getD, hget_l]; rfl
                · rw [← hreq, hty]; dsimp only [lemma27TypeOf]
                  rw [List.getD_eq_getElem?_getD, hget_r]; rfl
  · intro pos
    classical
    refine le_trans ?_ (hUPT.2 pos)
    let f : Nat → Nat := fun i => ((lemma27Pairs C T).getD i (0, [])).1
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      have hlt : i < (lemma27Pairs C T).length := by simpa [lemma27Circuit] using hi.1
      have hpre := lemma27_pairs_pre C T (List.getElem?_eq_getElem hlt)
      have hglt : (lemma27Pairs C T)[i].1 < C.gates.length := by
        have hag := PreimageAt.subtree_agree hUPT.1 hpre
        cases hg : C.gates[(lemma27Pairs C T)[i].1]? with
        | none => rw [hg] at hag; exact hag.elim
        | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
      have hpos : (lemma27Pairs C T)[i].2 = pos := by
        simpa [lemma27TypeOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hi.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, f,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact ⟨hglt, hpos ▸ hpre⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have hlt₁ : i₁ < (lemma27Pairs C T).length := by simpa [lemma27Circuit] using hi₁.1
      have hlt₂ : i₂ < (lemma27Pairs C T).length := by simpa [lemma27Circuit] using hi₂.1
      have hp₁ : (lemma27Pairs C T)[i₁].2 = pos := by
        simpa [lemma27TypeOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁] using hi₁.2
      have hp₂ : (lemma27Pairs C T)[i₂].2 = pos := by
        simpa [lemma27TypeOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₂] using hi₂.2
      have hf_eq : (lemma27Pairs C T)[i₁].1 = (lemma27Pairs C T)[i₂].1 := by
        simpa [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt₁,
          List.getElem?_eq_getElem hlt₂] using heq
      exact (List.Nodup.getElem_inj_iff (lemma27Pairs_nodup C T)).mp
        (Prod.ext hf_eq (hp₁.trans hp₂.symm))

private theorem lemma27_evalGate_sum_helper {F : Type*} [Semiring F] {n : Nat}
    (C C' : UPTCircuit F n) (T : ParseShape) {k : Nat} {pos : TreePos} {terms : List (F × Nat)}
    (hk : k < C.gates.length) (hg : C.gates[k]? = some (.sum terms))
    (hpre : PreimageAt C k pos)
    (hih : ∀ cha < k, PreimageAt C cha (pos ++ [TreeDir.sumChild]) →
      C'.evalGate (lemma27IdxOf C T cha (pos ++ [TreeDir.sumChild])) = C.evalGate cha) :
    ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
      ((ts.filterMap fun x =>
        if preimagePred C (x.2, pos ++ [TreeDir.sumChild]) then
          some (x.1, lemma27IdxOf C T x.2 (pos ++ [TreeDir.sumChild]))
        else none).map (fun (c, ch) => c • C'.evalGate ch)).sum =
      (ts.map (fun (c, ch) => c • C.evalGate ch)).sum := by
  intro ts
  induction ts with
  | nil => intro _; simp only [List.filterMap_nil, List.map_nil, List.sum_nil]
  | cons a as ihas =>
      intro hsub
      rcases a with ⟨ca, cha⟩
      have hm_in := hsub (ca, cha) List.mem_cons_self
      have hcha_lt : cha < k := C.wf hg (ca, cha) hm_in
      have hrest := ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
      by_cases hcha : preimagePred C (cha, pos ++ [TreeDir.sumChild]) = true
      · rw [List.filterMap_cons]; dsimp only; rw [ite_eq_left hcha]; dsimp only
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        have hpre_ch := (preimagePred_eq_true C _).mp hcha
        rw [hih cha hcha_lt hpre_ch, hrest]
      · have hnot : ¬ PreimageAt C cha (pos ++ [TreeDir.sumChild]) := by
          intro hp'; exact hcha ((preimagePred_eq_true C _).mpr hp')
        have hno : ¬ ∃ pt, ValidPT C cha pt := by
          rintro ⟨pt_ch, hpt_ch⟩; rcases hpre with ⟨pt, hpt, hat⟩
          have hgr := ValidPT.graftAt hpt hat (ValidPT.sum hg hm_in hpt_ch)
          have hc_at : (UPTParseTree.sum k ca pt_ch).atPos? [.sumChild] =
              some cha := by simp [UPTParseTree.atPos?, hpt_ch.atPos?_nil]
          exact hnot ⟨pt.graftAt pos (.sum k ca pt_ch), hgr.1, hgr.2 .sumChild cha hc_at⟩
        have h0 := C.evalGate_eq_zero_of_no_pt cha (by omega) hno
        rw [List.filterMap_cons]; dsimp only; rw [ite_eq_right hcha]; dsimp only
        rw [List.map_cons, List.sum_cons, h0, smul_zero, zero_add, hrest]

private theorem lemma27_evalGate_aux {F : Type*} [Semiring F] {n : Nat}
    (C C' : UPTCircuit F n) (T : ParseShape) (w : Nat) (hUPT : IsUPT C T w)
    (hgates : C'.gates = (lemma27Pairs C T).map (lemma27BuildGate C T)) :
    ∀ g, g < C.gates.length → ∀ pos, PreimageAt C g pos →
      C'.evalGate (lemma27IdxOf C T g pos) = C.evalGate g := by
  intro g
  induction g using Nat.strong_induction_on with
  | h k ih =>
      intro hk pos hpre
      have hmem := lemma27_mem_pairs hUPT hpre
      have hidx_lt : lemma27IdxOf C T k pos < C'.gates.length := by
        rw [hgates, List.length_map]; exact List.idxOf_lt_length_of_mem hmem
      rw [C'.evalGate_eq hidx_lt, C.evalGate_eq hk]
      have hget_pair : (lemma27Pairs C T)[lemma27IdxOf C T k pos]? = some (k, pos) :=
        List.getElem?_idxOf hmem
      have hget_c' :
          C'.gates[lemma27IdxOf C T k pos]? = some (lemma27BuildGate C T (k, pos)) := by
        rw [hgates, List.getElem?_map, hget_pair]; rfl
      rw [hget_c']; dsimp only [lemma27BuildGate]
      cases hg : C.gates[k]? with
      | none => exact absurd (PreimageAt.subtree_agree hUPT.1 hpre) (by simp [hg])
      | some gate =>
          cases gate with
          | var _ => rfl
          | sum terms =>
              dsimp only
              exact lemma27_evalGate_sum_helper C C' T hk hg hpre
                (fun cha hlt hpc => ih cha hlt (by omega) (pos ++ [TreeDir.sumChild]) hpc)
                terms fun _ ht => ht
          | mul l r =>
              rcases C.wf hg with ⟨hl, hr⟩; rcases hpre with ⟨pt, hpt, hat⟩
              have hkids := ValidPT.mul_children_atPos hpt hat hg
              dsimp only
              have hl_eq : C'.evalGate (lemma27IdxOf C T l (pos ++ [TreeDir.mulLeft])) =
                  C.evalGate l :=
                ih l hl (by omega) (pos ++ [TreeDir.mulLeft]) ⟨pt, hpt, hkids.1⟩
              have hr_eq : C'.evalGate (lemma27IdxOf C T r (pos ++ [TreeDir.mulRight])) =
                  C.evalGate r :=
                ih r hr (by omega) (pos ++ [TreeDir.mulRight]) ⟨pt, hpt, hkids.2⟩
              rw [hl_eq, hr_eq]

/-- **`Lemma 2.7` (`canonical-wlog`):**
Every semantic `UPTCircuit` of parse-tree shape `T` and preimage-width `w` (with at least one
valid parse tree) is equivalent to a syntactically typed canonical `UPT` circuit
(`TypedUPT C' T typeOf w`) computing the same polynomial. -/
theorem lemma27_canonical_wlog {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat) (hUPT : IsUPT C T w)
    (hout : ∃ pt, ValidPT C C.out pt) :
    ∃ (C' : UPTCircuit F n) (typeOf : Nat → TreePos),
      TypedUPT C' T typeOf w ∧ C'.evalPoly = C.evalPoly := by
  refine ⟨lemma27Circuit C T w hUPT hout, lemma27TypeOf C T,
    lemma27_typedUPT C T w hUPT hout, ?_⟩
  rcases hout with ⟨pt, hpt⟩
  exact lemma27_evalGate_aux C (lemma27Circuit C T w hUPT ⟨pt, hpt⟩) T w hUPT rfl
    C.out C.out_lt [] ⟨pt, hpt, hpt.atPos?_nil⟩

/-- Gate quotient `[u : v]` (`gateQuot C typeOf u v`). -/
noncomputable def gateQuotFuel {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (v : Nat) : Nat → Nat → NCPoly F n
  | 0, _ => 0
  | fuel + 1, u =>
      if u = v then 1
      else if ¬ (typeOf u <+: typeOf v) then 0
      else
        match C.gates[u]? with
        | some (.var _) => 0
        | some (.sum terms) => (terms.map fun (c, ch) => c • gateQuotFuel C typeOf v fuel ch).sum
        | some (.mul l r) =>
            if typeOf l <+: typeOf v then gateQuotFuel C typeOf v fuel l * C.evalGate r
            else C.evalGate l * gateQuotFuel C typeOf v fuel r
        | none => 0

/-- Gate quotient polynomial `[v : u]` between typed gates `u` and `v` of a `TypedUPT`. -/
noncomputable def gateQuot {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (u v : Nat) : NCPoly F n :=
  gateQuotFuel C typeOf v (u + 1) u

private theorem gateQuotFuel_stable {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (v : Nat) :
    ∀ u f₁ f₂, u < C.gates.length → u < f₁ → u < f₂ →
      gateQuotFuel C typeOf v f₁ u = gateQuotFuel C typeOf v f₂ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              simp only [gateQuotFuel]
              by_cases heq : k = v
              · simp [heq]
              · simp only [heq, ↓reduceIte]
                by_cases hnp : typeOf k <+: typeOf v
                · simp only [hnp, not_true_eq_false, ↓reduceIte]
                  cases hg : C.gates[k]? with
                  | none => rfl
                  | some gate =>
                      cases gate with
                      | var _ => rfl
                      | sum terms =>
                          dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
                          have hlt : t.2 < k := C.wf hg t ht
                          congr 1; exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                      | mul l r =>
                          rcases C.wf hg with ⟨hl, hr⟩; dsimp only
                          split_ifs
                          · rw [ih l hl m₁ m₂ (by omega) (by omega) (by omega)]
                          · rw [ih r hr m₁ m₂ (by omega) (by omega) (by omega)]
                · simp [hnp]

/-- Recursive characterization of `gateQuot C typeOf u v` for `u < C.gates.length`. -/
theorem gateQuot_eq {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) {u : Nat} (hu : u < C.gates.length) (v : Nat) :
    gateQuot C typeOf u v =
      if u = v then 1
      else if ¬ (typeOf u <+: typeOf v) then 0
      else
        match C.gates[u]? with
        | some (.var _) => 0
        | some (.sum terms) => (terms.map fun (c, ch) => c • gateQuot C typeOf ch v).sum
        | some (.mul l r) =>
            if typeOf l <+: typeOf v then gateQuot C typeOf l v * C.evalGate r
            else C.evalGate l * gateQuot C typeOf r v
        | none => 0 := by
  unfold gateQuot; conv_lhs => unfold gateQuotFuel
  by_cases heq : u = v
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_cases hnp : typeOf u <+: typeOf v
    · simp only [hnp, not_true_eq_false, ↓reduceIte]
      cases hg : C.gates[u]? with
      | none => rfl
      | some gate =>
          cases gate with
          | var _ => rfl
          | sum terms =>
              dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
              have hlt : t.2 < u := C.wf hg t ht
              congr 1
              exact gateQuotFuel_stable C typeOf v t.2 u (t.2 + 1) (by omega) hlt (by omega)
          | mul l r =>
              rcases C.wf hg with ⟨hl, hr⟩; dsimp only
              split_ifs
              · congr 1; exact gateQuotFuel_stable C typeOf v l u (l + 1) (by omega) hl (by omega)
              · congr 1; exact gateQuotFuel_stable C typeOf v r u (r + 1) (by omega) hr (by omega)
    · simp [hnp]

/-- Diagonal gate quotient evaluates to `1`. -/
@[simp]
theorem gateQuot_self {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) {v : Nat} (hv : v < C.gates.length) :
    gateQuot C typeOf v v = 1 := by
  rw [gateQuot_eq C typeOf hv v, ite_eq_left rfl]

/-- `gateQuot C typeOf u v = 0` whenever `typeOf u` is not a prefix of `typeOf v`. -/
theorem gateQuot_eq_zero_of_not_prefix {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) {u : Nat} (hu : u < C.gates.length)
    {v : Nat} (hnp : ¬ (typeOf u <+: typeOf v)) :
    gateQuot C typeOf u v = 0 := by
  rw [gateQuot_eq C typeOf hu v]
  split_ifs with heq
  · subst heq; exact absurd (List.prefix_refl _) hnp
  · rfl

/-- Two distinct gates at the same `ParseShape` position have zero gate quotient. -/
theorem gateQuot_eq_zero_of_eq_pos_ne {F : Type*} [Semiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) {u v : Nat} (hu : u < C.gates.length)
    (hpos : typeOf u = typeOf v) (hne : u ≠ v) :
    gateQuot C typeOf u v = 0 := by
  rw [gateQuot_eq C typeOf hu v, ite_eq_right hne, ite_eq_right (not_not.mpr (hpos ▸ List.prefix_refl _))]
  cases hg : C.gates[u]? with
  | none => rfl
  | some gate =>
      cases gate with
      | var _ => rfl
      | sum terms =>
          dsimp only; apply List.sum_eq_zero; intro x hx
          rw [List.mem_map] at hx; rcases hx with ⟨⟨c, ch⟩, hm, rfl⟩
          have hch := (hT.sum_step u terms hg).2 (c, ch) hm
          have hnp : ¬ (typeOf ch <+: typeOf v) := by
            rw [hch, ← hpos]; intro h; have := List.IsPrefix.length_le h; simp at this
          rw [gateQuot_eq_zero_of_not_prefix C typeOf (by have := C.wf hg (c, ch) hm; omega) hnp,
            smul_zero]
      | mul l r =>
          have hst := (hT.mul_step u l r hg).2
          have hnpl : ¬ (typeOf l <+: typeOf v) := by
            rw [hst.1, ← hpos]; intro h; have := List.IsPrefix.length_le h; simp at this
          have hnpr : ¬ (typeOf r <+: typeOf v) := by
            rw [hst.2, ← hpos]; intro h; have := List.IsPrefix.length_le h; simp at this
          dsimp only; rw [ite_eq_right hnpl,
            gateQuot_eq_zero_of_not_prefix C typeOf (by rcases C.wf hg with ⟨_, hr⟩; omega) hnpr,
            mul_zero]

private theorem prefix_dir_exclusive {p₁ p₂ : TreePos} {d₁ d₂ : TreeDir} (hne : d₁ ≠ d₂) :
    ¬ (p₁ ++ [d₁] <+: p₂ ∧ p₁ ++ [d₂] <+: p₂) := by
  rintro ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩
  have h1' : p₁ ++ ([d₁] ++ s₁) = p₂ := by simpa [List.append_assoc] using h₁
  have h2' : p₁ ++ ([d₂] ++ s₂) = p₂ := by simpa [List.append_assoc] using h₂
  have h := List.append_cancel_left (h1'.trans h2'.symm)
  cases h; exact hne rfl

private theorem prefix_next_dir {T : ParseShape} {p : TreePos}
    {L R : ParseShape} (hLR : T.subtree? p = some (.mul L R)) {pos : TreePos}
    (hvp : T.ValidPos pos) (hp : p <+: pos) (hne : p ≠ pos) :
    p ++ [.mulLeft] <+: pos ∨ p ++ [.mulRight] <+: pos := by
  rcases hp with ⟨suf, rfl⟩
  cases suf with
  | nil => exact absurd (List.append_nil p).symm hne
  | cons d rest =>
      cases d with
      | sumChild =>
          exfalso; unfold ParseShape.ValidPos at hvp
          rw [ParseShape.subtree?_append, hLR] at hvp; simp [ParseShape.subtree?] at hvp
      | mulLeft => left; exact ⟨rest, by simp⟩
      | mulRight => right; exact ⟨rest, by simp⟩

/-- Homogeneity of `gateQuot C typeOf u v` of degree `T.degAt (typeOf u) - T.degAt (typeOf v)`
when `typeOf u <+: typeOf v`. -/
theorem gateQuot_isHomog {F : Type*} [Semiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) :
    ∀ u, u < C.gates.length → ∀ v, v < C.gates.length →
      typeOf u <+: typeOf v →
      IsHomogNCPoly (T.degAt (typeOf u) - T.degAt (typeOf v)) (gateQuot C typeOf u v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro hk v hv hp
      rw [gateQuot_eq C typeOf hk v]
      by_cases heq : k = v
      · subst heq; rw [ite_eq_left rfl, Nat.sub_self]
        change IsHomogNCPoly 0 (ncMonomial ([] : List (Fin n)) (1 : F))
        exact isHomogNCPoly_ncMonomial [] (1 : F)
      · rw [ite_eq_right heq, ite_eq_right (not_not.mpr hp)]
        cases hg : C.gates[k]? with
        | none => exact isHomogNCPoly_zero _
        | some gate =>
            cases gate with
            | var _ => exact isHomogNCPoly_zero _
            | sum terms =>
                rcases hT.sum_step k terms hg with ⟨⟨S, hS⟩, hch⟩
                have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                    IsHomogNCPoly (T.degAt (typeOf k) - T.degAt (typeOf v))
                      ((ts.map fun (c, ch) => c • gateQuot C typeOf ch v).sum) := by
                  intro ts hsub
                  induction ts with
                  | nil => simpa using isHomogNCPoly_zero _
                  | cons a as ihas =>
                      rcases a with ⟨ca, cha⟩
                      have hm := hsub (ca, cha) List.mem_cons_self
                      have hcha_lt : cha < k := C.wf hg (ca, cha) hm
                      have hdeg : T.degAt (typeOf cha) = T.degAt (typeOf k) := by
                        rw [hch (ca, cha) hm, ParseShape.degAt, ParseShape.degAt,
                          ParseShape.subtree?_append, hS]
                        simp [ParseShape.subtree?, ParseShape.leafCount]
                      simp only [List.map_cons, List.sum_cons]
                      apply isHomogNCPoly_add
                      · by_cases hpc : typeOf cha <+: typeOf v
                        · have hih := ih cha hcha_lt (by omega) v hv hpc
                          rw [hdeg] at hih
                          intro wd hwd; apply hih wd; intro hz; apply hwd
                          simp only [ncCoeff] at hz
                          rw [ncCoeff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
                            hz, mul_zero]
                        · rw [gateQuot_eq_zero_of_not_prefix C typeOf (by omega) hpc, smul_zero]
                          exact isHomogNCPoly_zero _
                      · exact ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
                dsimp only; exact hts terms fun _ ht => ht
            | mul l r =>
                rcases C.wf hg with ⟨hl, hr⟩
                rcases hT.mul_step k l r hg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                have hdegl : T.degAt (typeOf l) = L.leafCount := by
                  rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
                have hdegr : T.degAt (typeOf r) = R.leafCount := by
                  rw [htr, ParseShape.degAt, ParseShape.subtree?_append, hLR]; simp [ParseShape.subtree?]
                have hdegk : T.degAt (typeOf k) = L.leafCount + R.leafCount := by
                  simp [ParseShape.degAt, hLR, ParseShape.leafCount]
                by_cases hkeq : typeOf k = typeOf v
                · have hnpl : ¬ (typeOf l <+: typeOf v) := by
                    rw [htl, ← hkeq]; intro h; have := List.IsPrefix.length_le h; simp at this
                  have hnpr : ¬ (typeOf r <+: typeOf v) := by
                    rw [htr, ← hkeq]; intro h; have := List.IsPrefix.length_le h; simp at this
                  dsimp only; rw [ite_eq_right hnpl,
                    gateQuot_eq_zero_of_not_prefix C typeOf (by omega) hnpr, mul_zero]
                  exact isHomogNCPoly_zero _
                · have hdir := prefix_next_dir hLR (hT.gate_validPos v hv) hp hkeq
                  have hvp := hT.gate_validPos v hv
                  dsimp only; split_ifs with hpl
                  · have hle_lv : T.degAt (typeOf v) ≤ L.leafCount := by
                      rcases hpl with ⟨suf, hsuf⟩; rw [htl] at hsuf
                      have hmono := T.leftLeaves_mono_and_bound (typeOf k ++ [.mulLeft]) suf
                        (hsuf ▸ hvp)
                      rw [hsuf, ← htl, hdegl] at hmono; omega
                    have hih := ih l hl (by omega) v hv hpl
                    have hR := hT.evalGate_isHomog r (by omega)
                    rw [hdegl] at hih; rw [hdegr] at hR
                    have hdeg_eq : (L.leafCount - T.degAt (typeOf v)) + R.leafCount =
                        T.degAt (typeOf k) - T.degAt (typeOf v) := by rw [hdegk]; omega
                    rw [← hdeg_eq]; intro wd hwd; rw [ncCoeff_mul] at hwd
                    have hex : ∃ m : Fin (wd.length + 1),
                        ncCoeff (wd.take m.val) (gateQuot C typeOf l v) *
                        ncCoeff (wd.drop m.val) (C.evalGate r) ≠ 0 := by
                      by_contra hall; push Not at hall
                      exact hwd (Finset.sum_eq_zero fun m _ => hall m)
                    rcases hex with ⟨m, hm⟩
                    have hl1 := hih _ fun hz => by rw [hz, zero_mul] at hm; exact hm rfl
                    have hr1 := hR _ fun hz => by rw [hz, mul_zero] at hm; exact hm rfl
                    rw [List.length_take] at hl1; rw [List.length_drop] at hr1; omega
                  · have hpr : typeOf r <+: typeOf v := by
                      rcases hdir with hl' | hr'
                      · exact absurd (htl ▸ hl') hpl
                      · exact htr ▸ hr'
                    have hle_rv : T.degAt (typeOf v) ≤ R.leafCount := by
                      rcases hpr with ⟨suf, hsuf⟩; rw [htr] at hsuf
                      have hmono := T.leftLeaves_mono_and_bound (typeOf k ++ [.mulRight]) suf
                        (hsuf ▸ hvp)
                      rw [hsuf, ← htr, hdegr] at hmono; omega
                    have hL := hT.evalGate_isHomog l (by omega)
                    have hih := ih r hr (by omega) v hv hpr
                    rw [hdegl] at hL; rw [hdegr] at hih
                    have hdeg_eq : L.leafCount + (R.leafCount - T.degAt (typeOf v)) =
                        T.degAt (typeOf k) - T.degAt (typeOf v) := by rw [hdegk]; omega
                    rw [← hdeg_eq]; intro wd hwd; rw [ncCoeff_mul] at hwd
                    have hex : ∃ m : Fin (wd.length + 1),
                        ncCoeff (wd.take m.val) (C.evalGate l) *
                        ncCoeff (wd.drop m.val) (gateQuot C typeOf r v) ≠ 0 := by
                      by_contra hall; push Not at hall
                      exact hwd (Finset.sum_eq_zero fun m _ => hall m)
                    rcases hex with ⟨m, hm⟩
                    have hl1 := hL _ fun hz => by rw [hz, zero_mul] at hm; exact hm rfl
                    have hr1 := hih _ fun hz => by rw [hz, mul_zero] at hm; exact hm rfl
                    rw [List.length_take] at hl1; rw [List.length_drop] at hr1; omega

/-- Fuel-bounded scalar coefficient extractor for equal-position gate quotients. -/
def scalarQuotFuel {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (v : Nat) : Nat → Nat → F
  | 0, _ => 0
  | fuel + 1, u =>
      if u = v then 1
      else if ¬ (typeOf u <+: typeOf v) then 0
      else
        match C.gates[u]? with
        | some (.sum terms) => (terms.map fun (c, ch) => c * scalarQuotFuel C typeOf v fuel ch).sum
        | _ => 0

/-- Scalar quotient coefficient `[v : u]_0` when `T.degAt (typeOf u) ≤ T.degAt (typeOf v)`. -/
def scalarQuot {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (u v : Nat) : F :=
  scalarQuotFuel C typeOf v (u + 1) u

private theorem scalarQuotFuel_stable {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) (v : Nat) :
    ∀ u f₁ f₂, u < C.gates.length → u < f₁ → u < f₂ →
      scalarQuotFuel C typeOf v f₁ u = scalarQuotFuel C typeOf v f₂ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro f₁ f₂ hk hf₁ hf₂
      cases f₁ with
      | zero => omega
      | succ m₁ =>
          cases f₂ with
          | zero => omega
          | succ m₂ =>
              simp only [scalarQuotFuel]
              by_cases heq : k = v
              · simp [heq]
              · simp only [heq, ↓reduceIte]
                by_cases hnp : typeOf k <+: typeOf v
                · simp only [hnp, not_true_eq_false, ↓reduceIte]
                  cases hg : C.gates[k]? with
                  | none => rfl
                  | some gate =>
                      cases gate with
                      | var _ | mul _ _ => rfl
                      | sum terms =>
                          dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
                          have hlt : t.2 < k := C.wf hg t ht
                          congr 1; exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                · simp [hnp]

/-- One-step recursive unfolding of `scalarQuot C typeOf u v` for `u < C.gates.length`. -/
theorem scalarQuot_eq {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (typeOf : Nat → TreePos) {u : Nat} (hu : u < C.gates.length) (v : Nat) :
    scalarQuot C typeOf u v =
      if u = v then 1
      else if ¬ (typeOf u <+: typeOf v) then 0
      else
        match C.gates[u]? with
        | some (.sum terms) => (terms.map fun (c, ch) => c * scalarQuot C typeOf ch v).sum
        | _ => 0 := by
  unfold scalarQuot; conv_lhs => unfold scalarQuotFuel
  by_cases heq : u = v
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_cases hnp : typeOf u <+: typeOf v
    · simp only [hnp, not_true_eq_false, ↓reduceIte]
      cases hg : C.gates[u]? with
      | none => rfl
      | some gate =>
          cases gate with
          | var _ | mul _ _ => rfl
          | sum terms =>
              dsimp only; congr 1; refine List.map_congr_left fun t ht => ?_
              have hlt : t.2 < u := C.wf hg t ht
              congr 1
              exact scalarQuotFuel_stable C typeOf v t.2 u (t.2 + 1) (by omega) hlt (by omega)
    · simp [hnp]

/-- When `T.degAt (typeOf u) ≤ T.degAt (typeOf v)`, `gateQuot C typeOf u v` collapses to the
constant polynomial `ncConst (scalarQuot C typeOf u v)`. -/
theorem gateQuot_eq_ncConst_of_deg_le {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) :
    ∀ u, u < C.gates.length → ∀ v, v < C.gates.length →
      T.degAt (typeOf u) ≤ T.degAt (typeOf v) →
      gateQuot C typeOf u v = ncConst (scalarQuot C typeOf u v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro hk v hv hdeg
      rw [gateQuot_eq C typeOf hk v, scalarQuot_eq C typeOf hk v]
      by_cases heq : k = v
      · subst heq; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · rw [ite_eq_right heq, ite_eq_right heq]
        by_cases hnp : typeOf k <+: typeOf v
        · rw [ite_eq_right (not_not.mpr hnp), ite_eq_right (not_not.mpr hnp)]
          cases hg : C.gates[k]? with
          | none => simp [ncConst, ncMonomial]
          | some gate =>
              cases gate with
              | var _ => simp [ncConst, ncMonomial]
              | sum terms =>
                  rcases hT.sum_step k terms hg with ⟨⟨S, hS⟩, hch⟩
                  have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                      (ts.map fun (c, ch) => c • gateQuot C typeOf ch v).sum =
                      ncConst (ts.map fun (c, ch) => c * scalarQuot C typeOf ch v).sum := by
                    intro ts hsub
                    induction ts with
                    | nil => simp [ncConst, ncMonomial]
                    | cons a as ihas =>
                        rcases a with ⟨ca, cha⟩
                        have hm := hsub (ca, cha) List.mem_cons_self
                        have hcha_lt : cha < k := C.wf hg (ca, cha) hm
                        have hdeg_ch : T.degAt (typeOf cha) = T.degAt (typeOf k) := by
                          rw [hch (ca, cha) hm, ParseShape.degAt, ParseShape.degAt,
                            ParseShape.subtree?_append, hS]
                          simp [ParseShape.subtree?, ParseShape.leafCount]
                        have hih := ih cha hcha_lt (by omega) v hv (by omega)
                        have hrest := ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
                        simp only [List.map_cons, List.sum_cons, hih, hrest]
                        have hsm : ca • (ncConst (scalarQuot C typeOf cha v) : NCPoly F n) =
                            ncConst (ca * scalarQuot C typeOf cha v) := by
                          simp [ncConst, ncMonomial, MonoidAlgebra.smul_single]
                        have hadd : ∀ x y : F,
                            ncConst (n := n) x + ncConst y = ncConst (x + y) := by
                          intro x y; simp [ncConst, ncMonomial, MonoidAlgebra.single_add]
                        rw [hsm, hadd]
                  exact hts terms fun _ ht => ht
              | mul l r =>
                  rcases hT.mul_step k l r hg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                  have hdegk : T.degAt (typeOf k) = L.leafCount + R.leafCount := by
                    simp [ParseShape.degAt, hLR, ParseShape.leafCount]
                  have hvp := hT.gate_validPos v hv
                  by_cases hkeq : typeOf k = typeOf v
                  · have hnpl : ¬ (typeOf l <+: typeOf v) := by
                      rw [htl, ← hkeq]; intro h; have := List.IsPrefix.length_le h; simp at this
                    have hnpr : ¬ (typeOf r <+: typeOf v) := by
                      rw [htr, ← hkeq]; intro h; have := List.IsPrefix.length_le h; simp at this
                    dsimp only; rw [ite_eq_right hnpl,
                      gateQuot_eq_zero_of_not_prefix C typeOf (by rcases C.wf hg with ⟨_, hr⟩; omega)
                        hnpr, mul_zero]
                    simp [ncConst, ncMonomial]
                  · exfalso
                    rcases hnp with ⟨suf, hsuf⟩
                    cases suf with
                    | nil => exact hkeq (by simpa using hsuf)
                    | cons d rest =>
                        cases d with
                        | sumChild =>
                            unfold ParseShape.ValidPos at hvp
                            rw [← hsuf, ParseShape.subtree?_append, hLR] at hvp
                            simp [ParseShape.subtree?] at hvp
                        | mulLeft =>
                            have h1 := L.leftLeaves_add_degAt_le rest (by
                              unfold ParseShape.ValidPos at hvp ⊢
                              rw [← hsuf, ParseShape.subtree?_append, hLR] at hvp; exact hvp)
                            have hdegv : T.degAt (typeOf v) = L.degAt rest := by
                              rw [← hsuf, ParseShape.degAt, ParseShape.subtree?_append, hLR]; rfl
                            have := R.leafCount_pos; omega
                        | mulRight =>
                            have h1 := R.leftLeaves_add_degAt_le rest (by
                              unfold ParseShape.ValidPos at hvp ⊢
                              rw [← hsuf, ParseShape.subtree?_append, hLR] at hvp; exact hvp)
                            have hdegv : T.degAt (typeOf v) = R.degAt rest := by
                              rw [← hsuf, ParseShape.degAt, ParseShape.subtree?_append, hLR]; rfl
                            have := L.leafCount_pos; omega
        · simp only [ite_eq_left hnp, ncConst, ncMonomial]; simp

/-- **`Claim 3.3` Equation `(3.4)`:**
For every gate `u` and valid position `pos` with `typeOf u <+: pos`,
`[u] = ∑_{w.pos = pos} [w] ×_p [u : w]` with `p = T.leftLeaves pos - T.leftLeaves (typeOf u)`. -/
theorem claim33_gate {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) :
    ∀ u, u < C.gates.length → ∀ pos, T.ValidPos pos → typeOf u <+: pos →
      C.evalGate u =
        ∑ g ∈ (Finset.range C.gates.length).filter (fun g => typeOf g = pos),
          xProd (T.leftLeaves pos - T.leftLeaves (typeOf u))
            (C.evalGate g) (gateQuot C typeOf u g) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro hk pos hvp hp
      set S := (Finset.range C.gates.length).filter (fun g => typeOf g = pos)
      by_cases hkeq : typeOf k = pos
      · have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkeq⟩
        rw [Finset.sum_eq_single k]
        · rw [hkeq, Nat.sub_self, gateQuot_self C typeOf hk, xProd_zero_one_right]
        · intro g hg hne
          rw [gateQuot_eq_zero_of_eq_pos_ne hT hk
              (hkeq.trans (Finset.mem_filter.mp hg).2.symm) hne.symm, xProd_zero_right]
        · intro h; exact absurd hk_mem h
      · rw [C.evalGate_eq hk]
        cases hg : C.gates[k]? with
        | none => exact absurd hk (by simp [List.getElem?_eq_none_iff.mp hg])
        | some gate =>
            cases gate with
            | var v =>
                exfalso; have hleaf := hT.var_leaf k v hg; rcases hp with ⟨suf, hsuf⟩
                cases suf with
                | nil => exact hkeq (by simpa using hsuf)
                | cons _ _ =>
                    unfold ParseShape.ValidPos at hvp
                    rw [← hsuf, ParseShape.subtree?_append, hleaf] at hvp
                    simp [ParseShape.subtree?] at hvp
            | sum terms =>
                rcases hT.sum_step k terms hg with ⟨⟨S_sub, hS⟩, hch⟩
                have hnext : typeOf k ++ [.sumChild] <+: pos := by
                  rcases hp with ⟨suf, hsuf⟩
                  cases suf with
                  | nil => exact absurd (by simpa using hsuf) hkeq
                  | cons d rest =>
                      cases d with
                      | sumChild => exact ⟨rest, by simpa [List.append_assoc] using hsuf⟩
                      | mulLeft | mulRight =>
                          exfalso; unfold ParseShape.ValidPos at hvp
                          rw [← hsuf, ParseShape.subtree?_append, hS] at hvp
                          simp [ParseShape.subtree?] at hvp
                have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                    (ts.map fun (c, ch) => c • C.evalGate ch).sum =
                    ∑ g ∈ S, xProd (T.leftLeaves pos - T.leftLeaves (typeOf k)) (C.evalGate g)
                      ((ts.map fun (c, ch) => c • gateQuot C typeOf ch g).sum) := by
                  intro ts hsub
                  induction ts with
                  | nil => simp
                  | cons a as ihas =>
                      rcases a with ⟨ca, cha⟩
                      have hm := hsub (ca, cha) List.mem_cons_self
                      have hcha_lt : cha < k := C.wf hg (ca, cha) hm
                      have hpc : typeOf cha <+: pos := (hch (ca, cha) hm).symm ▸ hnext
                      have hih := ih cha hcha_lt (by omega) pos hvp hpc
                      have hleaf_eq : T.leftLeaves (typeOf cha) = T.leftLeaves (typeOf k) := by
                        rw [hch (ca, cha) hm, T.leftLeaves_sumChild]
                      rw [hleaf_eq] at hih
                      have hrest := ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
                      simp only [List.map_cons, List.sum_cons, xProd_add_right, xProd_smul_right,
                        Finset.sum_add_distrib, ← Finset.smul_sum]
                      rw [← hih, ← hrest]
                dsimp only; rw [hts terms (fun _ ht => ht)]
                refine Finset.sum_congr rfl fun g hg_S => ?_
                have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                  ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hp)), hg]
            | mul l r =>
                rcases C.wf hg with ⟨hl, hr⟩
                rcases hT.mul_step k l r hg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                have hdir := prefix_next_dir hLR hvp hp hkeq
                have hdegl : IsHomogNCPoly L.leafCount (C.evalGate l) := by
                  have h := hT.evalGate_isHomog l (by omega)
                  have hdl : T.degAt (typeOf l) = L.leafCount := by
                    rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                    simp [ParseShape.subtree?]
                  rwa [hdl] at h
                dsimp only
                rcases hdir with hl_pref | hr_pref
                · have hpl : typeOf l <+: pos := htl.symm ▸ hl_pref
                  have hih := ih l hl (by omega) pos hvp hpl
                  have hll : T.leftLeaves (typeOf l) = T.leftLeaves (typeOf k) := by
                    rw [htl, T.leftLeaves_mulLeft]
                  rw [hll] at hih; rw [hih, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun g hg_S => ?_
                  have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                  have hqg : gateQuot C typeOf k g = gateQuot C typeOf l g * C.evalGate r := by
                    rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                      ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hp)), hg]
                    dsimp only; rw [ite_eq_left ((Finset.mem_filter.mp hg_S).2 ▸ hpl)]
                  have hdeg_qlg : IsHomogNCPoly (L.leafCount - T.degAt pos)
                      (gateQuot C typeOf l g) := by
                    have hq := gateQuot_isHomog hT l (by omega) g
                      (Finset.mem_range.mp (Finset.mem_filter.mp hg_S).1)
                      ((Finset.mem_filter.mp hg_S).2 ▸ hpl)
                    have hdl : T.degAt (typeOf l) = L.leafCount := by
                      rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                      simp [ParseShape.subtree?]
                    rwa [hdl, (Finset.mem_filter.mp hg_S).2] at hq
                  have hle_p : T.leftLeaves pos - T.leftLeaves (typeOf k) ≤
                      L.leafCount - T.degAt pos := by
                    rw [← hll]
                    have h0 := T.leftOffset_le_degDiff ((Finset.mem_filter.mp hg_S).2 ▸ hpl)
                      ((Finset.mem_filter.mp hg_S).2 ▸ hvp)
                    have hdl : T.degAt (typeOf l) = L.leafCount := by
                      rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                      simp [ParseShape.subtree?]
                    rwa [hdl, (Finset.mem_filter.mp hg_S).2] at h0
                  rw [hqg, xProd_assoc_mul_right _ hle_p _ _ _ hdeg_qlg]
                · have hpr : typeOf r <+: pos := htr.symm ▸ hr_pref
                  have hih := ih r hr (by omega) pos hvp hpr
                  have hlr : T.leftLeaves (typeOf r) = T.leftLeaves (typeOf k) + L.leafCount := by
                    rw [htr, T.leftLeaves_mulRight (typeOf k) hLR]
                  have hoff2 : T.leftLeaves (typeOf r) ≤ T.leftLeaves pos := by
                    rcases hpr with ⟨suf, hsuf⟩
                    have hm := T.leftLeaves_mono_and_bound (typeOf r) suf (hsuf ▸ hvp)
                    rw [hsuf] at hm; exact hm.1
                  have hshift : L.leafCount + (T.leftLeaves pos - T.leftLeaves (typeOf r)) =
                      T.leftLeaves pos - T.leftLeaves (typeOf k) := by omega
                  rw [hih, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun g hg_S => ?_
                  have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                  have hnpl : ¬ (typeOf l <+: typeOf g) := by
                    rw [(Finset.mem_filter.mp hg_S).2]; intro h1
                    exact prefix_dir_exclusive (by decide) ⟨htl ▸ h1, htr ▸ hpr⟩
                  have hqg : gateQuot C typeOf k g = C.evalGate l * gateQuot C typeOf r g := by
                    rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                      ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hp)), hg]
                    dsimp only; rw [ite_eq_right hnpl]
                  rw [hqg, xProd_assoc_mul_left _ _ _ _ hdegl, hshift]

/-- **`Claim 3.3` Equation `(3.5)`:**
For gates `u, v` and valid position `pos` with `typeOf u <+: pos` and `pos <+: typeOf v`,
`[u : v] = ∑_{w.pos = pos} [w : v] ×_p [u : w]` with `p = T.leftLeaves pos - T.leftLeaves (typeOf u)`. -/
theorem claim33_quot {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) :
    ∀ u, u < C.gates.length → ∀ v, v < C.gates.length →
      ∀ pos, T.ValidPos pos → typeOf u <+: pos → pos <+: typeOf v →
      gateQuot C typeOf u v =
        ∑ g ∈ (Finset.range C.gates.length).filter (fun g => typeOf g = pos),
          xProd (T.leftLeaves pos - T.leftLeaves (typeOf u))
            (gateQuot C typeOf g v) (gateQuot C typeOf u g) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h k ih =>
      intro hk v hv pos hvp hup hpv
      set S := (Finset.range C.gates.length).filter (fun g => typeOf g = pos)
      by_cases hkeq : typeOf k = pos
      · have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkeq⟩
        rw [Finset.sum_eq_single k]
        · rw [hkeq, Nat.sub_self, gateQuot_self C typeOf hk, xProd_zero_one_right]
        · intro g hg hne
          rw [gateQuot_eq_zero_of_eq_pos_ne hT hk
              (hkeq.trans (Finset.mem_filter.mp hg).2.symm) hne.symm, xProd_zero_right]
        · intro h; exact absurd hk_mem h
      · have hk_ne_v : k ≠ v := fun h => hkeq (by
          subst h; exact List.IsPrefix.eq_of_length hup (by
            have := List.IsPrefix.length_le hup; have := List.IsPrefix.length_le hpv; omega))
        rw [gateQuot_eq C typeOf hk v, ite_eq_right hk_ne_v, ite_eq_right (not_not.mpr (hup.trans hpv))]
        cases hg : C.gates[k]? with
        | none => exact absurd hk (by simp [List.getElem?_eq_none_iff.mp hg])
        | some gate =>
            cases gate with
            | var _ =>
                exfalso; have hleaf := hT.var_leaf k _ hg; rcases hup with ⟨suf, hsuf⟩
                cases suf with
                | nil => exact hkeq (by simpa using hsuf)
                | cons _ _ =>
                    unfold ParseShape.ValidPos at hvp
                    rw [← hsuf, ParseShape.subtree?_append, hleaf] at hvp
                    simp [ParseShape.subtree?] at hvp
            | sum terms =>
                rcases hT.sum_step k terms hg with ⟨⟨S_sub, hS⟩, hch⟩
                have hnext : typeOf k ++ [.sumChild] <+: pos := by
                  rcases hup with ⟨suf, hsuf⟩
                  cases suf with
                  | nil => exact absurd (by simpa using hsuf) hkeq
                  | cons d rest =>
                      cases d with
                      | sumChild => exact ⟨rest, by simpa [List.append_assoc] using hsuf⟩
                      | mulLeft | mulRight =>
                          exfalso; unfold ParseShape.ValidPos at hvp
                          rw [← hsuf, ParseShape.subtree?_append, hS] at hvp
                          simp [ParseShape.subtree?] at hvp
                have hts : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                    (ts.map fun (c, ch) => c • gateQuot C typeOf ch v).sum =
                    ∑ g ∈ S, xProd (T.leftLeaves pos - T.leftLeaves (typeOf k))
                      (gateQuot C typeOf g v)
                      ((ts.map fun (c, ch) => c • gateQuot C typeOf ch g).sum) := by
                  intro ts hsub
                  induction ts with
                  | nil => simp
                  | cons a as ihas =>
                      rcases a with ⟨ca, cha⟩
                      have hm := hsub (ca, cha) List.mem_cons_self
                      have hcha_lt : cha < k := C.wf hg (ca, cha) hm
                      have hpc : typeOf cha <+: pos := (hch (ca, cha) hm).symm ▸ hnext
                      have hih := ih cha hcha_lt (by omega) v hv pos hvp hpc hpv
                      have hleaf_eq : T.leftLeaves (typeOf cha) = T.leftLeaves (typeOf k) := by
                        rw [hch (ca, cha) hm, T.leftLeaves_sumChild]
                      rw [hleaf_eq] at hih
                      have hrest := ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht)
                      simp only [List.map_cons, List.sum_cons, xProd_add_right, xProd_smul_right,
                        Finset.sum_add_distrib, ← Finset.smul_sum]
                      rw [← hih, ← hrest]
                dsimp only; rw [hts terms (fun _ ht => ht)]
                refine Finset.sum_congr rfl fun g hg_S => ?_
                have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                  ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hup)), hg]
            | mul l r =>
                rcases C.wf hg with ⟨hl, hr⟩
                rcases hT.mul_step k l r hg with ⟨⟨L, R, hLR⟩, htl, htr⟩
                have hdir := prefix_next_dir hLR hvp hup hkeq
                have hdegl : IsHomogNCPoly L.leafCount (C.evalGate l) := by
                  have h := hT.evalGate_isHomog l (by omega)
                  have hdl : T.degAt (typeOf l) = L.leafCount := by
                    rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                    simp [ParseShape.subtree?]
                  rwa [hdl] at h
                dsimp only
                rcases hdir with hl_pref | hr_pref
                · have hpl : typeOf l <+: pos := htl.symm ▸ hl_pref
                  have hih := ih l hl (by omega) v hv pos hvp hpl hpv
                  have hll : T.leftLeaves (typeOf l) = T.leftLeaves (typeOf k) := by
                    rw [htl, T.leftLeaves_mulLeft]
                  rw [hll] at hih; rw [ite_eq_left (hpl.trans hpv), hih, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun g hg_S => ?_
                  have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                  have hqg : gateQuot C typeOf k g = gateQuot C typeOf l g * C.evalGate r := by
                    rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                      ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hup)), hg]
                    dsimp only; rw [ite_eq_left ((Finset.mem_filter.mp hg_S).2 ▸ hpl)]
                  have hdeg_qlg : IsHomogNCPoly (L.leafCount - T.degAt pos)
                      (gateQuot C typeOf l g) := by
                    have hq := gateQuot_isHomog hT l (by omega) g
                      (Finset.mem_range.mp (Finset.mem_filter.mp hg_S).1)
                      ((Finset.mem_filter.mp hg_S).2 ▸ hpl)
                    have hdl : T.degAt (typeOf l) = L.leafCount := by
                      rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                      simp [ParseShape.subtree?]
                    rwa [hdl, (Finset.mem_filter.mp hg_S).2] at hq
                  have hle_p : T.leftLeaves pos - T.leftLeaves (typeOf k) ≤
                      L.leafCount - T.degAt pos := by
                    rw [← hll]
                    have h0 := T.leftOffset_le_degDiff ((Finset.mem_filter.mp hg_S).2 ▸ hpl)
                      ((Finset.mem_filter.mp hg_S).2 ▸ hvp)
                    have hdl : T.degAt (typeOf l) = L.leafCount := by
                      rw [htl, ParseShape.degAt, ParseShape.subtree?_append, hLR]
                      simp [ParseShape.subtree?]
                    rwa [hdl, (Finset.mem_filter.mp hg_S).2] at h0
                  rw [hqg, xProd_assoc_mul_right _ hle_p _ _ _ hdeg_qlg]
                · have hpr : typeOf r <+: pos := htr.symm ▸ hr_pref
                  have hprv : typeOf r <+: typeOf v := hpr.trans hpv
                  have hnplv : ¬ (typeOf l <+: typeOf v) := fun h1 =>
                    prefix_dir_exclusive (by decide) ⟨htl ▸ h1, htr ▸ hprv⟩
                  have hih := ih r hr (by omega) v hv pos hvp hpr hpv
                  have hlr : T.leftLeaves (typeOf r) = T.leftLeaves (typeOf k) + L.leafCount := by
                    rw [htr, T.leftLeaves_mulRight (typeOf k) hLR]
                  have hoff2 : T.leftLeaves (typeOf r) ≤ T.leftLeaves pos := by
                    rcases hpr with ⟨suf, hsuf⟩
                    have hm := T.leftLeaves_mono_and_bound (typeOf r) suf (hsuf ▸ hvp)
                    rw [hsuf] at hm; exact hm.1
                  have hshift : L.leafCount + (T.leftLeaves pos - T.leftLeaves (typeOf r)) =
                      T.leftLeaves pos - T.leftLeaves (typeOf k) := by omega
                  rw [ite_eq_right hnplv, hih, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun g hg_S => ?_
                  have hne_kg : k ≠ g := fun h => hkeq (h ▸ (Finset.mem_filter.mp hg_S).2)
                  have hnpl : ¬ (typeOf l <+: typeOf g) := by
                    rw [(Finset.mem_filter.mp hg_S).2]; intro h1
                    exact prefix_dir_exclusive (by decide) ⟨htl ▸ h1, htr ▸ hpr⟩
                  have hqg : gateQuot C typeOf k g = C.evalGate l * gateQuot C typeOf r g := by
                    rw [gateQuot_eq C typeOf hk g, ite_eq_right hne_kg,
                      ite_eq_right (not_not.mpr ((Finset.mem_filter.mp hg_S).2 ▸ hup)), hg]
                    dsimp only; rw [ite_eq_right hnpl]
                  rw [hqg, xProd_assoc_mul_left _ _ _ _ hdegl, hshift]

/-- **`Lemma 2.8` (`parse-tree-to-p-product`):**
For any canonical `UPT` circuit `C` of shape `T`, preimage-width `w`, and any valid node `pos` in
`T` of position-type `(i, p)` (`i = T.degAt pos`, `p = T.leftLeaves pos`), `C.evalPoly` writes
as a sum of at most `w` products `g_r ×_p h_r`. -/
theorem lemma28_parse_tree_to_p_product {F : Type*} [CommSemiring F] {n : Nat}
    {C : UPTCircuit F n} {T : ParseShape} {typeOf : Nat → TreePos} {w : Nat}
    (hT : TypedUPT C T typeOf w) (pos : TreePos) (hvp : T.ValidPos pos) :
    ∃ (k : Nat), k ≤ w ∧ ∃ (g h : Fin k → NCPoly F n),
      (∀ r, IsHomogNCPoly (T.degAt pos) (g r) ∧
        IsHomogNCPoly (T.leafCount - T.degAt pos) (h r)) ∧
      C.evalPoly = ∑ r : Fin k, xProd (T.leftLeaves pos) (g r) (h r) := by
  classical
  let S := (Finset.range C.gates.length).filter (fun g => typeOf g = pos)
  have hcard : S.card ≤ w := hT.width_bound pos
  let e := S.equivFin
  refine ⟨S.card, hcard, fun r => C.evalGate (e.symm r).1,
    fun r => gateQuot C typeOf C.out (e.symm r).1, ?_, ?_⟩
  · intro r
    have hmem := (e.symm r).2
    have hlt : (e.symm r).1 < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hpos : typeOf (e.symm r).1 = pos := (Finset.mem_filter.mp hmem).2
    refine ⟨by simpa [hpos] using hT.evalGate_isHomog _ hlt, ?_⟩
    have hq := gateQuot_isHomog hT C.out C.out_lt _ hlt (hT.out_pos ▸ List.nil_prefix)
    simpa [hT.out_pos, hpos, ParseShape.degAt, ParseShape.subtree?] using hq
  · have h33 := claim33_gate hT C.out C.out_lt pos hvp (hT.out_pos ▸ List.nil_prefix)
    have hroot : T.leftLeaves (typeOf C.out) = 0 := by rw [hT.out_pos]; cases T <;> rfl
    rw [hroot, Nat.sub_zero] at h33
    change C.evalGate C.out = _; rw [h33]
    calc ∑ g ∈ S, xProd (T.leftLeaves pos) (C.evalGate g) (gateQuot C typeOf C.out g)
        = ∑ g : S, xProd (T.leftLeaves pos) (C.evalGate g.1) (gateQuot C typeOf C.out g.1) :=
            (Finset.sum_coe_sort S _).symm
      _ = ∑ r : Fin S.card, xProd (T.leftLeaves pos) (C.evalGate (e.symm r).1)
            (gateQuot C typeOf C.out (e.symm r).1) :=
            (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

end PNP.SaptharishiT18UPTFoundationsCore
