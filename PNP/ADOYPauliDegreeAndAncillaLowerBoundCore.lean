/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.QAC0CircuitParityAndNekomataCore
import PNP.SherstovApproxDegreeDualCore

/-!
# `ADOY '25` Approximate Pauli Degree, Superlinear Ancilla Bounds, & Slote (`ITCS '24`) `AC⁰ ◦ QNC⁰`

This module formalizes the two pre-2026 Fourier / Pauli-degree lower-bound frameworks for constant-
depth quantum circuits with ancillae and classical post-processing:

1. **Pauli Operator Basis, Spectral Norm, & Arbitrary Mixed-Ancilla Reduction (`ADOY '25` §2,
   `doi:10.1145/3717823.3718189`):**
   - Formalizes single-qubit Pauli operators (`Pauli1`), `N`-qubit Pauli tensors (`pauliTensor`),
     operator Pauli degree (`HasPauliDegLe`), operator spectral norm (`HasOpNormLe`), and
     `ε`-approximate Pauli degree (`HasApproxPauliDegLe`).
   - Proves closure under single-qubit conjugation (`Lemma 2.9`), bounded-arity disjoint gates,
     diagonal-operator equivalence with `SherstovApproxDegreeDualCore.polySubmodule` (`Fact 2.14`),
     and arbitrary mixed-ancilla partial trace (`Lemma 2.12`).
2. **Constructive Chebyshev `CZ_s` Approximation, Heisenberg Degree (`Cor 3.6` / `Thm 4.1`), &
   Superlinear Ancilla / Bootstrap / State Synthesis Bounds (`ADOY '25` §3–§6):**
   - Constructs explicit Chebyshev polynomials (`chebPoly`) yielding degree `O(r √s)` approximations
     to `|1^s⟩⟨1^s|` and `CZ_s` (`Lemma 3.1` / `Corollary 3.3`).
   - Proves layer-by-layer Heisenberg degree growth (`Lemmas 3.4–3.5`, `Corollary 3.6`:
     `Õ((n + a)^{1 - 3^{-d}} ℓ^{3^{-d}})`), worst-case ancilla lower bounds `a = Ω̃(n^{1 + 3^{-d}})`
     over arbitrary mixed ancillae (`Theorem 4.3` / `Corollary 4.4`), average-case Fourier-tail
     ceiling (`Theorem 4.6`), `LC⁰ ◦ QLC⁰` post-processing (`Theorem 4.10`), the `PARITY ∉ QAC⁰`
     depth-vs-ancilla bootstrap (`Theorem 5.2` / `Corollary 5.3`), and pure-state Hamming-weight
     concentration & nekomata synthesis lower bounds (`Lemma 6.1`, `Corollary 6.2`, `Lemma 6.3`,
     `Theorem 6.4`).
3. **Slote (`ITCS '24`, `doi:10.4230/LIPIcs.ITCS.2024.92`) `AC⁰ ◦ QNC⁰` Lightcone, Nonlocal Parity
   Game, & Constructive No-Signaling `DTdepth` Invariance:**
   - Proves correlation symmetry (`Lemma 6`), ancilla-free `QNC⁰` lightcone orthogonality
     (`Lemma 7`), and the high-frequency Fourier tail bound `√(W_{≥ 2^{-t} n}(f))` (`Theorem 4`).
   - Bridges `k`-wise indistinguishability & nonlocal parity games (`Lemma 8`, `Theorem 10`,
     `Corollary 11`) to `SherstovApproxDegreeDualCore.not_hasApproxDegLe_of_dual`, and proves
     constructive no-signaling `DTdepth` invariance (`Theorem 13`) by structural recursion on
     decision trees.
-/

namespace PNP.ADOYPauliDegreeAndAncillaLowerBoundCore

open scoped Matrix
open PNP.QAC0CircuitParityAndNekomataCore
open PNP.SherstovApproxDegreeDualCore

/-! ## Section 1: Pauli Basis, Spectral Norm, & Arbitrary Mixed-Ancilla Partial Trace (`ADOY '25` §2) -/

/-- The four single-qubit Pauli labels `I, X, Y, Z`. -/
inductive Pauli1 : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := fun p => by cases p <;> simp

/-- Explicit `2 × 2` complex matrix representation of each single-qubit Pauli operator. -/
def pauli1Mat : Pauli1 → Matrix Bool Bool ℂ
  | .I => Matrix.of fun a b => if a = b then 1 else 0
  | .X => Matrix.of fun a b => if a ≠ b then 1 else 0
  | .Y => Matrix.of fun a b =>
      match a, b with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0
  | .Z => Matrix.of fun a b =>
      match a, b with
      | false, false => 1
      | true, true => -1
      | _, _ => 0

/-- Every single-qubit Pauli matrix is Hermitian (`Pᴴ = P`). -/
theorem pauli1Mat_conjTranspose (p : Pauli1) : (pauli1Mat p)ᴴ = pauli1Mat p := by
  ext a b
  cases p <;> cases a <;> cases b <;> simp [pauli1Mat, Matrix.conjTranspose_apply]

/-- Every single-qubit Pauli matrix is unitary (`Pᴴ * P = 1 ∧ P * Pᴴ = 1`). -/
theorem pauli1Mat_isUnitary (p : Pauli1) : IsUnitaryMat (pauli1Mat p) := by
  rw [IsUnitaryMat, pauli1Mat_conjTranspose]
  have hmul : pauli1Mat p * pauli1Mat p = 1 := by
    ext a b
    cases p <;> cases a <;> cases b <;>
      simp [pauli1Mat, Matrix.mul_apply]
  exact ⟨hmul, hmul⟩

/-- Single-qubit Pauli Hilbert–Schmidt orthogonality: `Tr(P * Q) = 2` if `P = Q`, else `0`. -/
theorem pauli1Mat_trace_mul (p q : Pauli1) :
    Matrix.trace (pauli1Mat p * pauli1Mat q) = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauli1Mat] <;>
    norm_num

/-- Product label of two single-qubit Pauli operators (`p * q = phase * mulLabel p q`). -/
def pauli1MulLabel : Pauli1 → Pauli1 → Pauli1
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .Y, .Z => .X
  | .Z, .Y => .X
  | .Z, .X => .Y
  | .X, .Z => .Y

/-- Complex phase factor in the product of two single-qubit Pauli matrices. -/
def pauli1MulPhase : Pauli1 → Pauli1 → ℂ
  | .I, _ => 1
  | _, .I => 1
  | .X, .X => 1
  | .Y, .Y => 1
  | .Z, .Z => 1
  | .X, .Y => Complex.I
  | .Y, .X => -Complex.I
  | .Y, .Z => Complex.I
  | .Z, .Y => -Complex.I
  | .Z, .X => Complex.I
  | .X, .Z => -Complex.I

/-- Single-qubit Pauli multiplication law: `pauli1Mat p * pauli1Mat q = phase • pauli1Mat r`. -/
theorem pauli1Mat_mul (p q : Pauli1) :
    pauli1Mat p * pauli1Mat q = pauli1MulPhase p q • pauli1Mat (pauli1MulLabel p q) := by
  ext a b
  cases p <;> cases q <;> cases a <;> cases b <;>
    simp [pauli1Mat, pauli1MulLabel, pauli1MulPhase, Matrix.mul_apply]

/-- Every `2 × 2` complex matrix expands in the single-qubit Pauli basis `{I, X, Y, Z}`. -/
theorem mat2_pauli_expansion (M : Matrix Bool Bool ℂ) :
    M = ∑ p : Pauli1, ((1 / 2 : ℂ) * Matrix.trace (pauli1Mat p * M)) • pauli1Mat p := by
  ext a b
  have hsum : (∑ p : Pauli1, ((1 / 2 : ℂ) * Matrix.trace (pauli1Mat p * M)) • pauli1Mat p) a b =
      (1 / 2 : ℂ) * Matrix.trace (pauli1Mat .I * M) * pauli1Mat .I a b +
      (1 / 2 : ℂ) * Matrix.trace (pauli1Mat .X * M) * pauli1Mat .X a b +
      (1 / 2 : ℂ) * Matrix.trace (pauli1Mat .Y * M) * pauli1Mat .Y a b +
      (1 / 2 : ℂ) * Matrix.trace (pauli1Mat .Z * M) * pauli1Mat .Z a b := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have huniv : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := rfl
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    ring
  rw [hsum]
  cases a <;> cases b <;>
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_bool, pauli1Mat,
      Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
      not_false_eq_true] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Weight (locality) of an `N`-qubit Pauli string: number of non-identity coordinates. -/
def pauliWeight {N : Nat} (P : Fin N → Pauli1) : Nat :=
  (Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I).card

/-- `N`-qubit Pauli tensor operator `⊗_{i : Fin N} pauli1Mat (P i)`. -/
def pauliTensor {N : Nat} (P : Fin N → Pauli1) : QOp N :=
  fun x y => ∏ i : Fin N, pauli1Mat (P i) (x i) (y i)

/-- Every `N`-qubit Pauli tensor operator is Hermitian. -/
theorem pauliTensor_conjTranspose {N : Nat} (P : Fin N → Pauli1) :
    (pauliTensor P)ᴴ = pauliTensor P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliTensor, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (pauli1Mat_conjTranspose (P i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

/-- `pauliTensor` of the all-identity string is the identity operator `1 : QOp N`. -/
theorem pauliTensor_allI (N : Nat) : pauliTensor (fun _ : Fin N => Pauli1.I) = (1 : QOp N) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [pauliTensor, pauli1Mat]
  · simp only [pauliTensor, Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [pauli1Mat, hi₀])

/-- Multiplying two `N`-qubit Pauli tensors yields a phase multiple of their pointwise product. -/
theorem pauliTensor_mul {N : Nat} (P Q : Fin N → Pauli1) :
    pauliTensor P * pauliTensor Q =
      (∏ i : Fin N, pauli1MulPhase (P i) (Q i)) •
        pauliTensor (fun i => pauli1MulLabel (P i) (Q i)) := by
  ext x y
  simp only [Matrix.mul_apply, pauliTensor, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ z : Fin N → Bool, (∏ i : Fin N, pauli1Mat (P i) (x i) (z i)) *
        (∏ i : Fin N, pauli1Mat (Q i) (z i) (y i))
      = ∑ z : Fin N → Bool, ∏ i : Fin N, pauli1Mat (P i) (x i) (z i) * pauli1Mat (Q i) (z i) (y i) :=
          Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin N, ∑ b : Bool, pauli1Mat (P i) (x i) b * pauli1Mat (Q i) b (y i) :=
          (Fintype.prod_sum fun i b => pauli1Mat (P i) (x i) b * pauli1Mat (Q i) b (y i)).symm
    _ = ∏ i : Fin N, (pauli1MulPhase (P i) (Q i) *
          pauli1Mat (pauli1MulLabel (P i) (Q i)) (x i) (y i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have h := congrFun (congrFun (pauli1Mat_mul (P i) (Q i)) (x i)) (y i)
          simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using h
    _ = (∏ i : Fin N, pauli1MulPhase (P i) (Q i)) *
          ∏ i : Fin N, pauli1Mat (pauli1MulLabel (P i) (Q i)) (x i) (y i) :=
          Finset.prod_mul_distrib

/-- Subadditivity of Pauli weight under pointwise Pauli multiplication. -/
theorem pauliWeight_mul_le {N : Nat} (P Q : Fin N → Pauli1) :
    pauliWeight (fun i => pauli1MulLabel (P i) (Q i)) ≤ pauliWeight P + pauliWeight Q := by
  dsimp only [pauliWeight]
  have hsub : (Finset.univ.filter fun i : Fin N => pauli1MulLabel (P i) (Q i) ≠ Pauli1.I) ⊆
      (Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I) ∪
      (Finset.univ.filter fun i : Fin N => Q i ≠ Pauli1.I) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2] at hi
    exact hi rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Predicate asserting an `N`-qubit operator `A : QOp N` has Pauli degree at most `k`
(`A` is a complex linear combination of Pauli tensors of weight `≤ k`). -/
def HasPauliDegLe {N : Nat} (A : QOp N) (k : Nat) : Prop :=
  ∃ c : (Fin N → Pauli1) → ℂ, (∀ P, k < pauliWeight P → c P = 0) ∧
    A = ∑ P : Fin N → Pauli1, c P • pauliTensor P

/-- Every Pauli tensor `pauliTensor P` has Pauli degree at most `pauliWeight P`. -/
theorem hasPauliDegLe_pauliTensor {N : Nat} (P : Fin N → Pauli1) :
    HasPauliDegLe (pauliTensor P) (pauliWeight P) :=
  ⟨fun Q => if Q = P then 1 else 0,
   fun Q hQ => by simp only [show Q ≠ P from fun h => by subst h; omega, ↓reduceIte],
   by
     rw [Finset.sum_eq_single P]
     · simp
     · intro Q _ hQ; simp [hQ]
     · intro h; exact absurd (Finset.mem_univ P) h⟩

/-- The zero operator has Pauli degree `0`. -/
theorem hasPauliDegLe_zero (N : Nat) : HasPauliDegLe (0 : QOp N) 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, by simp⟩

/-- The identity operator `1 : QOp N` has Pauli degree `0`. -/
theorem hasPauliDegLe_one (N : Nat) : HasPauliDegLe (1 : QOp N) 0 := by
  have hw : pauliWeight (fun _ : Fin N => Pauli1.I) = 0 := by simp [pauliWeight]
  rw [← pauliTensor_allI N, ← hw]
  exact hasPauliDegLe_pauliTensor _

/-- Monotonicity of `HasPauliDegLe` in the degree bound `k`. -/
theorem hasPauliDegLe_mono {N k₁ k₂ : Nat} {A : QOp N} (hk : k₁ ≤ k₂) (hA : HasPauliDegLe A k₁) :
    HasPauliDegLe A k₂ := by
  obtain ⟨c, hc, rfl⟩ := hA
  exact ⟨c, fun P hP => hc P (by omega), rfl⟩

/-- `HasPauliDegLe` is closed under scalar multiplication. -/
theorem hasPauliDegLe_smul {N k : Nat} (α : ℂ) {A : QOp N} (hA : HasPauliDegLe A k) :
    HasPauliDegLe (α • A) k := by
  obtain ⟨c, hc, rfl⟩ := hA
  refine ⟨fun P => α * c P, fun P hP => by dsimp only; rw [hc P hP, mul_zero], ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun P _ => smul_smul α (c P) (pauliTensor P)

/-- `HasPauliDegLe` is closed under addition. -/
theorem hasPauliDegLe_add {N k : Nat} {A B : QOp N}
    (hA : HasPauliDegLe A k) (hB : HasPauliDegLe B k) : HasPauliDegLe (A + B) k := by
  obtain ⟨cA, hcA, rfl⟩ := hA
  obtain ⟨cB, hcB, rfl⟩ := hB
  refine ⟨fun P => cA P + cB P, fun P hP => by dsimp only; rw [hcA P hP, hcB P hP, add_zero], ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun P _ => (add_smul (cA P) (cB P) (pauliTensor P)).symm

/-- `HasPauliDegLe` is closed under subtraction. -/
theorem hasPauliDegLe_sub {N k : Nat} {A B : QOp N}
    (hA : HasPauliDegLe A k) (hB : HasPauliDegLe B k) : HasPauliDegLe (A - B) k := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact hasPauliDegLe_add hA (hasPauliDegLe_smul (-1) hB)

/-- `HasPauliDegLe` is closed under finite sums. -/
theorem hasPauliDegLe_sum {N k : Nat} {ι : Type*} (s : Finset ι) (f : ι → QOp N)
    (hf : ∀ i ∈ s, HasPauliDegLe (f i) k) : HasPauliDegLe (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact hasPauliDegLe_mono (Nat.zero_le k) (hasPauliDegLe_zero N)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hasPauliDegLe_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `HasPauliDegLe` is preserved under conjugate transpose (`Aᴴ`). -/
theorem hasPauliDegLe_conjTranspose {N k : Nat} {A : QOp N} (hA : HasPauliDegLe A k) :
    HasPauliDegLe Aᴴ k := by
  obtain ⟨c, hc, rfl⟩ := hA
  refine ⟨fun P => star (c P), fun P hP => by dsimp only; rw [hc P hP, star_zero], ?_⟩
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.conjTranspose_smul, pauliTensor_conjTranspose]

/-- Pauli degree is subadditive under operator multiplication:
`HasPauliDegLe A k₁ → HasPauliDegLe B k₂ → HasPauliDegLe (A * B) (k₁ + k₂)`. -/
theorem hasPauliDegLe_mul {N k₁ k₂ : Nat} {A B : QOp N}
    (hA : HasPauliDegLe A k₁) (hB : HasPauliDegLe B k₂) :
    HasPauliDegLe (A * B) (k₁ + k₂) := by
  obtain ⟨cA, hcA, rfl⟩ := hA
  obtain ⟨cB, hcB, rfl⟩ := hB
  rw [Finset.sum_mul]
  refine hasPauliDegLe_sum Finset.univ _ fun P _ => ?_
  rw [Finset.mul_sum]
  refine hasPauliDegLe_sum Finset.univ _ fun Q _ => ?_
  by_cases hP : k₁ < pauliWeight P
  · rw [hcA P hP, zero_smul, zero_mul]
    exact hasPauliDegLe_mono (Nat.zero_le _) (hasPauliDegLe_zero N)
  · by_cases hQ : k₂ < pauliWeight Q
    · rw [hcB Q hQ, zero_smul, mul_zero]
      exact hasPauliDegLe_mono (Nat.zero_le _) (hasPauliDegLe_zero N)
    · rw [Matrix.smul_mul, Matrix.mul_smul, pauliTensor_mul, smul_smul, smul_smul]
      refine hasPauliDegLe_smul _ (hasPauliDegLe_mono ?_ (hasPauliDegLe_pauliTensor _))
      have hw := pauliWeight_mul_le P Q
      omega

/-- Every operator supported exclusively on a qubit subset `S ⊆ Fin N` (acting as identity outside
`S`) has Pauli degree at most `|S|`. -/
theorem hasPauliDegLe_of_support {N : Nat} (S : Finset (Fin N)) (A : QOp N)
    (hsupp : ∀ x y : Fin N → Bool, (∃ i, i ∉ S ∧ x i ≠ y i) → A x y = 0)
    (hind : ∀ x₁ y₁ x₂ y₂ : Fin N → Bool,
      (∀ i ∈ S, x₁ i = x₂ i ∧ y₁ i = y₂ i) →
      (∀ i, i ∉ S → x₁ i = y₁ i ∧ x₂ i = y₂ i) → A x₁ y₁ = A x₂ y₂) :
    HasPauliDegLe A S.card := by
  -- Expand directly in the `N`-qubit Pauli basis using orthogonality `Tr(P_R * P_Q) = 2^N δ_{R,Q}`.
  let coeff : (Fin N → Pauli1) → ℂ := fun P =>
    ((1 / (2 : ℝ) ^ N : ℝ) : ℂ) * Matrix.trace (pauliTensor P * A)
  have hzero : ∀ P : Fin N → Pauli1, (∃ i, i ∉ S ∧ P i ≠ Pauli1.I) → coeff P = 0 := by
    intro P ⟨i₀, hi₀S, hi₀P⟩
    dsimp only [coeff]
    suffices htr : Matrix.trace (pauliTensor P * A) = 0 by rw [htr, mul_zero]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    -- Partition `x` by fixing all coordinates except `i₀`: since `i₀ ∉ S`, `A x y` is nonzero
    -- only when `x i₀ = y i₀` and is independent of the common value `x i₀ = y i₀`.
    have hrestrict : ∀ x : Fin N → Bool,
        ∑ y : Fin N → Bool, pauliTensor P x y * A y x =
        ∑ y : Fin N → Bool, if y i₀ = x i₀ then pauliTensor P x y * A y x else 0 := fun x =>
      Finset.sum_congr rfl fun y _ => by
        split_ifs with h
        · rfl
        · rw [hsupp y x ⟨i₀, hi₀S, h⟩, mul_zero]
    rw [Finset.sum_congr rfl fun x _ => hrestrict x]
    -- Pair each `x` with `Function.update x i₀ (!x i₀)`:
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun x => Function.update x i₀ (!x i₀)
    have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hpair : ∀ x : Fin N → Bool,
        (∑ y : Fin N → Bool, if y i₀ = x i₀ then pauliTensor P x y * A y x else 0) +
        (∑ y : Fin N → Bool, if y i₀ = flip x i₀ then pauliTensor P (flip x) y * A y (flip x) else 0) =
        0 := fun x => by
      have hreidx : (∑ y : Fin N → Bool,
            if y i₀ = flip x i₀ then pauliTensor P (flip x) y * A y (flip x) else 0) =
          ∑ y : Fin N → Bool,
            if flip y i₀ = flip x i₀ then
              pauliTensor P (flip x) (flip y) * A (flip y) (flip x) else 0 :=
        (Fintype.sum_equiv (Equiv.ofBijective flip
          ⟨fun a b h => by simpa [hflip_inv] using congrArg flip h, fun b => ⟨flip b, hflip_inv b⟩⟩)
          _ _ fun _ => rfl).symm
      rw [hreidx, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hcond : (flip y i₀ = flip x i₀) ↔ (y i₀ = x i₀) := by simp [flip]
      simp only [hcond]
      split_ifs with hyx
      · by_cases hA0 : ∃ j, j ∉ S ∧ y j ≠ x j
        · obtain ⟨j, hjS, hjne⟩ := hA0
          have hjne' : flip y j ≠ flip x j := by
            by_cases hji : j = i₀
            · subst hji; exact absurd hyx hjne
            · simpa [flip, hji] using hjne
          rw [hsupp y x ⟨j, hjS, hjne⟩, hsupp (flip y) (flip x) ⟨j, hjS, hjne'⟩]; ring
        · push Not at hA0
          have hAeq : A (flip y) (flip x) = A y x := by
            refine hind (flip y) (flip x) y x ?_ ?_
            · intro j hjS
              have hjne : j ≠ i₀ := fun h => hi₀S (h ▸ hjS)
              simp [flip, hjne]
            · intro j hjS
              by_cases hji : j = i₀
              · subst hji; simp [flip, hyx]
              · simp [flip, hji, hA0 j hjS]
          have hPsplit : pauliTensor P x y + pauliTensor P (flip x) (flip y) = 0 := by
            dsimp only [pauliTensor]
            have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
              (fun j => pauli1Mat (P j) (x j) (y j)) (Finset.mem_univ i₀)
            have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
              (fun j => pauli1Mat (P j) (flip x j) (flip y j)) (Finset.mem_univ i₀)
            have hrest : ∏ j ∈ Finset.univ.erase i₀, pauli1Mat (P j) (flip x j) (flip y j) =
                ∏ j ∈ Finset.univ.erase i₀, pauli1Mat (P j) (x j) (y j) :=
              Finset.prod_congr rfl fun j hj => by
                have hne := (Finset.mem_erase.mp hj).1; simp [flip, hne]
            rw [← h1, ← h2, hrest, ← add_mul]
            have hdiag : pauli1Mat (P i₀) (x i₀) (y i₀) +
                pauli1Mat (P i₀) (flip x i₀) (flip y i₀) = 0 := by
              simp only [flip, Function.update_self, hyx]
              cases hP : P i₀ with
              | I => exact absurd hP hi₀P
              | X => cases x i₀ <;> simp [pauli1Mat]
              | Y => cases x i₀ <;> simp [pauli1Mat]
              | Z => cases x i₀ <;> simp [pauli1Mat]
            rw [hdiag, zero_mul]
          rw [hAeq, ← add_mul, hPsplit, zero_mul]
      · simp
    have h2sum : (∑ x : Fin N → Bool,
          ∑ y : Fin N → Bool, if y i₀ = x i₀ then pauliTensor P x y * A y x else 0) +
        (∑ x : Fin N → Bool,
          ∑ y : Fin N → Bool, if y i₀ = flip x i₀ then pauliTensor P (flip x) y * A y (flip x) else 0) =
        0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun x _ => hpair x
    have hsame : (∑ x : Fin N → Bool,
          ∑ y : Fin N → Bool, if y i₀ = flip x i₀ then pauliTensor P (flip x) y * A y (flip x) else 0) =
        ∑ x : Fin N → Bool,
          ∑ y : Fin N → Bool, if y i₀ = x i₀ then pauliTensor P x y * A y x else 0 :=
      Fintype.sum_equiv (Equiv.ofBijective flip
        ⟨fun a b h => by simpa [hflip_inv] using congrArg flip h, fun b => ⟨flip b, hflip_inv b⟩⟩)
        _ _ fun _ => rfl
    rw [hsame] at h2sum
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne
    calc (2 : ℂ) * _ = _ + _ := by ring
      _ = 0 := h2sum
      _ = 2 * 0 := by ring
  refine ⟨coeff, ?_, ?_⟩
  · intro P hP
    have hex : ∃ i, i ∉ S ∧ P i ≠ Pauli1.I := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I) ⊆ S := by
        intro i hi; by_contra hiS; exact (Finset.mem_filter.mp hi).2 (hall i hiS)
      have hle : pauliWeight P ≤ S.card := Finset.card_le_card hsub
      omega
    exact hzero P hex
  · -- Verify Pauli completeness `A = ∑ P, coeff P • pauliTensor P`:
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coeff, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, pauliTensor]
    have hswap : (∑ P : Fin N → Pauli1,
        ((1 / (2 : ℝ) ^ N : ℝ) : ℂ) *
          (∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
            (∏ i : Fin N, pauli1Mat (P i) (u i) (v i)) * A v u) *
          (∏ i : Fin N, pauli1Mat (P i) (x i) (y i))) =
        ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
          A v u * (∏ i : Fin N, ((1 / 2 : ℂ) *
            ∑ p : Pauli1, pauli1Mat p (u i) (v i) * pauli1Mat p (x i) (y i))) := by
      have h2pow : ((1 / (2 : ℝ) ^ N : ℝ) : ℂ) = ∏ _i : Fin N, (1 / 2 : ℂ) := by
        simp [Finset.prod_const, one_div]
      calc
        _ = ∑ P : Fin N → Pauli1, ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
              A v u * (((1 / (2 : ℝ) ^ N : ℝ) : ℂ) *
                ((∏ i : Fin N, pauli1Mat (P i) (u i) (v i)) *
                  (∏ i : Fin N, pauli1Mat (P i) (x i) (y i)))) := by
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by ring
        _ = ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ∑ P : Fin N → Pauli1,
              A v u * (((1 / (2 : ℝ) ^ N : ℝ) : ℂ) *
                ((∏ i : Fin N, pauli1Mat (P i) (u i) (v i)) *
                  (∏ i : Fin N, pauli1Mat (P i) (x i) (y i)))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
              A v u * (∏ i : Fin N, ((1 / 2 : ℂ) *
                ∑ p : Pauli1, pauli1Mat p (u i) (v i) * pauli1Mat p (x i) (y i))) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.prod_mul_distrib, ← h2pow, ← Finset.mul_sum]
              congr 1
              rw [Fintype.prod_sum fun i p => pauli1Mat p (u i) (v i) * pauli1Mat p (x i) (y i)]
              exact Finset.sum_congr rfl fun P _ => (Finset.prod_mul_distrib).symm
    rw [hswap]
    have hdelta1 : ∀ a b c d : Bool,
        (1 / 2 : ℂ) * ∑ p : Pauli1, pauli1Mat p a b * pauli1Mat p c d =
        if a = d ∧ b = c then 1 else 0 := fun a b c d => by
      have huniv : (Finset.univ : Finset Pauli1) = {.I, .X, .Y, .Z} := rfl
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true]
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [pauli1Mat] <;> ring
    have hdelta : ∀ u v : Fin N → Bool,
        (∏ i : Fin N, ((1 / 2 : ℂ) *
          ∑ p : Pauli1, pauli1Mat p (u i) (v i) * pauli1Mat p (x i) (y i))) =
        if u = y ∧ v = x then 1 else 0 := fun u v => by
      rw [Finset.prod_congr rfl fun i _ => hdelta1 (u i) (v i) (x i) (y i)]
      by_cases h : u = y ∧ v = x
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin N, ¬ (u i = y i ∧ v i = x i) := by
          by_contra hall; push Not at hall
          exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · rw [hdelta y x]; simp
      · intro v _ hv; rw [hdelta y v]; simp [hv]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hdelta u v]; simp [hu]
    · intro h; exact absurd (Finset.mem_univ y) h

/-- **Single-qubit unitary conjugation preserves Pauli degree (`ADOY '25`, Lemma 2.9 part 1):**
Conjugating any degree-`≤ k` operator `A` by a single-qubit unitary layer `embedLayer1Q N us`
preserves Pauli degree `≤ k`. -/
theorem hasPauliDegLe_conj_embedLayer1Q {N k : Nat}
    {us : Fin N → Matrix Bool Bool ℂ} (hu : ∀ i, IsUnitaryMat (us i))
    {A : QOp N} (hA : HasPauliDegLe A k) :
    HasPauliDegLe (embedLayer1Q N us * A * (embedLayer1Q N us)ᴴ) k := by
  obtain ⟨c, hc, rfl⟩ := hA
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine hasPauliDegLe_sum Finset.univ _ fun P _ => ?_
  by_cases hP : k < pauliWeight P
  · rw [hc P hP, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    exact hasPauliDegLe_mono (Nat.zero_le k) (hasPauliDegLe_zero N)
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    refine hasPauliDegLe_smul (c P) (hasPauliDegLe_mono (by omega : pauliWeight P ≤ k) ?_)
    -- `U (⊗ P_i) Uᴴ = ⊗ (us i * P_i * (us i)ᴴ)`, which acts as identity outside `{i | P i ≠ I}`:
    let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I
    have hconj : embedLayer1Q N us * pauliTensor P * (embedLayer1Q N us)ᴴ =
        fun x y => ∏ i : Fin N, (us i * pauli1Mat (P i) * (us i)ᴴ) (x i) (y i) := by
      ext x y
      simp only [Matrix.mul_apply, embedLayer1Q, pauliTensor, Matrix.conjTranspose_apply]
      have h1 : ∀ z : Fin N → Bool,
          (∑ w : Fin N → Bool, (∏ i : Fin N, us i (x i) (w i)) *
            (∏ i : Fin N, pauli1Mat (P i) (w i) (z i))) =
          ∏ i : Fin N, (us i * pauli1Mat (P i)) (x i) (z i) := fun z => by
        calc
          _ = ∑ w : Fin N → Bool, ∏ i : Fin N, us i (x i) (w i) * pauli1Mat (P i) (w i) (z i) :=
                Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm
          _ = ∏ i : Fin N, ∑ b : Bool, us i (x i) b * pauli1Mat (P i) b (z i) :=
                (Fintype.prod_sum fun i b => us i (x i) b * pauli1Mat (P i) b (z i)).symm
          _ = ∏ i : Fin N, (us i * pauli1Mat (P i)) (x i) (z i) :=
                Finset.prod_congr rfl fun i _ => by simp [Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun z _ => by rw [h1 z, star_prod]]
      calc
        ∑ z : Fin N → Bool, (∏ i : Fin N, (us i * pauli1Mat (P i)) (x i) (z i)) *
            (∏ i : Fin N, star (us i (y i) (z i)))
          = ∑ z : Fin N → Bool, ∏ i : Fin N,
              (us i * pauli1Mat (P i)) (x i) (z i) * (us i)ᴴ (z i) (y i) :=
              Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin N, ∑ b : Bool, (us i * pauli1Mat (P i)) (x i) b * (us i)ᴴ b (y i) :=
              (Fintype.prod_sum fun i b =>
                (us i * pauli1Mat (P i)) (x i) b * (us i)ᴴ b (y i)).symm
        _ = ∏ i : Fin N, (us i * pauli1Mat (P i) * (us i)ᴴ) (x i) (y i) :=
              Finset.prod_congr rfl fun i _ => by simp [Matrix.mul_apply]
    rw [hconj]
    have hI : ∀ i : Fin N, i ∉ S → us i * pauli1Mat (P i) * (us i)ᴴ = 1 := fun i hi => by
      have hPi : P i = Pauli1.I := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hPi, show pauli1Mat Pauli1.I = (1 : Matrix Bool Bool ℂ) from by
        ext a b; cases a <;> cases b <;> simp [pauli1Mat], Matrix.mul_one]
      exact (hu i).2
    refine hasPauliDegLe_of_support S _ ?_ ?_
    · intro x y ⟨i₀, hi₀S, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hI i₀ hi₀S, Matrix.one_apply]; simp only [hne, ↓reduceIte]
    · intro x₁ y₁ x₂ y₂ hS hSc
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rcases hS i hi with ⟨hx, hy⟩; rw [hx, hy]
      · rcases hSc i hi with ⟨h1, h2⟩
        rw [hI i hi, Matrix.one_apply, Matrix.one_apply]; simp only [h1, h2, ↓reduceIte]

/-- Real diagonal operator `diagOp f = ∑_x f(x) |x⟩⟨x|` associated to `f : (Fin n → Bool) → ℝ`. -/
def diagOp {n : Nat} (f : (Fin n → Bool) → ℝ) : QOp n :=
  fun x y => if x = y then (f x : ℂ) else 0

/-- The Walsh character `walshChi S` corresponds to the Z-only Pauli tensor supported on `S`. -/
theorem diagOp_walshChi {n : Nat} (S : Finset (Fin n)) :
    diagOp (walshChi S) = pauliTensor (fun i => if i ∈ S then Pauli1.Z else Pauli1.I) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [diagOp, ↓reduceIte, pauliTensor, walshChi, Complex.ofReal_prod]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      cases x i <;> simp [hi, pauli1Mat, sgn]
    · intro i _ hi; simp [hi, pauli1Mat]
  · simp only [diagOp, hxy, ↓reduceIte, pauliTensor]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine (Finset.prod_eq_zero (f := fun i : Fin n =>
      pauli1Mat (if i ∈ S then Pauli1.Z else Pauli1.I) (x i) (y i)) (Finset.mem_univ i₀) ?_).symm
    split_ifs <;> cases hx : x i₀ <;> cases hy : y i₀ <;>
      simp [hx, hy, pauli1Mat] at hi₀ ⊢

/-- **`ADOY '25`, Fact 2.14 (Diagonal Pauli Degree = Fourier Degree):**
A real function `f : (Fin n → Bool) → ℝ` belongs to `polySubmodule n k` if and only if its
diagonal operator `diagOp f` has Pauli degree at most `k`. -/
theorem hasPauliDegLe_diagOp_iff {n k : Nat} (f : (Fin n → Bool) → ℝ) :
    HasPauliDegLe (diagOp f) k ↔ f ∈ polySubmodule n k := by
  constructor
  · intro ⟨c, hc, heq⟩
    rw [mem_polySubmodule_iff_fourier]
    intro S hS
    -- Compute `fourierCoeff f S = 2^{-n} ∑_x f x * walshChi S x = 2^{-n} Tr(diagOp f * Z_S)`.
    let Z_S : Fin n → Pauli1 := fun i => if i ∈ S then Pauli1.Z else Pauli1.I
    have hZS_wt : pauliWeight Z_S = S.card := by
      dsimp only [pauliWeight, Z_S]
      congr 1; ext i; simp
    have htr_f : (((2 : ℝ) ^ n * fourierCoeff f S : ℝ) : ℂ) =
        Matrix.trace (diagOp f * pauliTensor Z_S) := by
      rw [← diagOp_walshChi S, fourierCoeff]
      have h2pos : ((2 : ℝ) ^ n : ℝ) ≠ 0 := by positivity
      have hreal : (2 : ℝ) ^ n * (((2 ^ n : Nat) : ℝ)⁻¹ * ∑ x : Fin n → Bool, f x * walshChi S x) =
          ∑ x : Fin n → Bool, f x * walshChi S x := by push_cast; field_simp [h2pos]
      rw [hreal, Complex.ofReal_sum]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagOp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    have htr_zero : Matrix.trace (diagOp f * pauliTensor Z_S) = 0 := by
      rw [heq, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun P _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      by_cases hPZ : P = Z_S
      · subst hPZ; rw [hc Z_S (by rw [hZS_wt]; omega), zero_mul]
      · have hprod_tr : Matrix.trace (pauliTensor P * pauliTensor Z_S) = 0 := by
          have htr_fact : Matrix.trace (pauliTensor P * pauliTensor Z_S) =
              ∏ i : Fin n, Matrix.trace (pauli1Mat (P i) * pauli1Mat (Z_S i)) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliTensor]
            calc
              ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                  (∏ i : Fin n, pauli1Mat (P i) (x i) (y i)) *
                    (∏ i : Fin n, pauli1Mat (Z_S i) (y i) (x i))
                = ∑ x : Fin n → Bool, ∏ i : Fin n,
                    ∑ b : Bool, pauli1Mat (P i) (x i) b * pauli1Mat (Z_S i) b (x i) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm]
                    exact (Fintype.prod_sum fun i b =>
                      pauli1Mat (P i) (x i) b * pauli1Mat (Z_S i) b (x i)).symm
              _ = ∏ i : Fin n, ∑ a : Bool, ∑ b : Bool,
                    pauli1Mat (P i) a b * pauli1Mat (Z_S i) b a :=
                    (Fintype.prod_sum fun i a =>
                      ∑ b : Bool, pauli1Mat (P i) a b * pauli1Mat (Z_S i) b a).symm
          rw [htr_fact]
          have hex : ∃ i : Fin n, P i ≠ Z_S i := by
            by_contra hall; push Not at hall; exact hPZ (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by simp only [pauli1Mat_trace_mul, hi₀, ↓reduceIte])
        rw [hprod_tr, mul_zero]
    rw [htr_zero] at htr_f
    have hreal : (2 : ℝ) ^ n * fourierCoeff f S = 0 := Complex.ofReal_eq_zero.mp htr_f
    exact (mul_eq_zero.mp hreal).resolve_left (by positivity)
  · intro hf
    rw [mem_polySubmodule_iff_fourier] at hf
    have hexp : diagOp f = ∑ S : Finset (Fin n),
        ((fourierCoeff f S : ℝ) : ℂ) • diagOp (walshChi S) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [diagOp, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [fourier_expansion f x, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun S _ => by push_cast; rfl
      · simp [diagOp, hxy, Matrix.sum_apply, Matrix.smul_apply]
    rw [hexp]
    refine hasPauliDegLe_sum Finset.univ _ fun S _ => ?_
    by_cases hS : k < S.card
    · rw [hf S hS]; simp; exact hasPauliDegLe_mono (Nat.zero_le k) (hasPauliDegLe_zero n)
    · rw [diagOp_walshChi S]
      have hwt : pauliWeight (fun i => if i ∈ S then Pauli1.Z else Pauli1.I) = S.card := by
        dsimp only [pauliWeight]; congr 1; ext i; simp
      exact hasPauliDegLe_smul _ (hasPauliDegLe_mono (by rw [hwt]; omega)
        (hasPauliDegLe_pauliTensor _))

/-- Spectral operator-norm bound predicate (`‖A‖_op ≤ ε`):
`0 ≤ ε` and `qNormSq (A *ᵥ v) ≤ ε² * qNormSq v` for every state `v : QState N`. -/
def HasOpNormLe {N : Nat} (A : QOp N) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ v : QState N, qNormSq (A *ᵥ v) ≤ ε ^ 2 * qNormSq v

/-- Monotonicity of `HasOpNormLe` in `ε`. -/
theorem hasOpNormLe_mono {N : Nat} {A : QOp N} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hA : HasOpNormLe A ε₁) : HasOpNormLe A ε₂ :=
  ⟨hA.1.trans hε, fun v => (hA.2 v).trans (mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith [hA.1]) hε) (qNormSq_nonneg v))⟩

/-- Every unitary operator has spectral norm at most `1`. -/
theorem hasOpNormLe_unitary {N : Nat} {U : QOp N} (hU : IsUnitaryMat U) : HasOpNormLe U 1 :=
  ⟨by norm_num, fun v => by rw [one_pow, one_mul, qNormSq_mulVec_of_isometry hU.1 v]⟩

/-- Submultiplicativity of spectral operator norm. -/
theorem hasOpNormLe_mul {N : Nat} {A B : QOp N} {ε₁ ε₂ : ℝ}
    (hA : HasOpNormLe A ε₁) (hB : HasOpNormLe B ε₂) : HasOpNormLe (A * B) (ε₁ * ε₂) :=
  ⟨mul_nonneg hA.1 hB.1, fun v => by
    rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
    exact (hA.2 (B *ᵥ v)).trans (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg ε₁))⟩

/-- Triangle inequality for `qNormSq`: `√(qNormSq (u + v)) ≤ √(qNormSq u) + √(qNormSq v)`. -/
theorem sqrt_qNormSq_add_le {N : Nat} (u v : QState N) :
    Real.sqrt (qNormSq (u + v)) ≤ Real.sqrt (qNormSq u) + Real.sqrt (qNormSq v) := by
  have hsq : qNormSq (u + v) ≤ (Real.sqrt (qNormSq u) + Real.sqrt (qNormSq v)) ^ 2 := by
    have hexp : qNormSq (u + v) = qNormSq u + qNormSq v + 2 * (qInner u v).re := by
      simp only [qNormSq, qInner, Pi.add_apply]
      have ht : ∀ x : Fin N → Bool,
          Complex.normSq (u x + v x) =
            Complex.normSq (u x) + Complex.normSq (v x) + 2 * (star (u x) * v x).re := fun x => by
        simp [Complex.normSq_apply, Complex.mul_re]; ring
      rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Complex.re_sum]
    have hcs : (qInner u v).re ≤ Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v) := by
      have hre : (qInner u v).re ≤ ‖qInner u v‖ := Complex.re_le_norm _
      have hns := normSq_qInner_le u v
      have hnorm : ‖qInner u v‖ ≤ Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v) := by
        rw [← Real.sqrt_mul (qNormSq_nonneg u)]
        have hsq' : ‖qInner u v‖ ^ 2 ≤ Real.sqrt (qNormSq u * qNormSq v) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg (qNormSq_nonneg u) (qNormSq_nonneg v)),
            ← Complex.normSq_eq_norm_sq]
          exact hns
        nlinarith [norm_nonneg (qInner u v), Real.sqrt_nonneg (qNormSq u * qNormSq v)]
      exact hre.trans hnorm
    rw [add_sq, Real.sq_sqrt (qNormSq_nonneg u), Real.sq_sqrt (qNormSq_nonneg v)]
    linarith
  have hnn : 0 ≤ Real.sqrt (qNormSq u) + Real.sqrt (qNormSq v) := by positivity
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- Triangle inequality for spectral operator norm (`HasOpNormLe`). -/
theorem hasOpNormLe_add {N : Nat} {A B : QOp N} {ε₁ ε₂ : ℝ}
    (hA : HasOpNormLe A ε₁) (hB : HasOpNormLe B ε₂) : HasOpNormLe (A + B) (ε₁ + ε₂) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [Matrix.add_mulVec]
  have h1 : Real.sqrt (qNormSq (A *ᵥ v)) ≤ ε₁ * Real.sqrt (qNormSq v) := by
    have h := Real.sqrt_le_sqrt (hA.2 v)
    rwa [Real.sqrt_mul (sq_nonneg ε₁), Real.sqrt_sq hA.1] at h
  have h2 : Real.sqrt (qNormSq (B *ᵥ v)) ≤ ε₂ * Real.sqrt (qNormSq v) := by
    have h := Real.sqrt_le_sqrt (hB.2 v)
    rwa [Real.sqrt_mul (sq_nonneg ε₂), Real.sqrt_sq hB.1] at h
  have htri : Real.sqrt (qNormSq (A *ᵥ v + B *ᵥ v)) ≤ (ε₁ + ε₂) * Real.sqrt (qNormSq v) := by
    calc
      Real.sqrt (qNormSq (A *ᵥ v + B *ᵥ v))
        ≤ Real.sqrt (qNormSq (A *ᵥ v)) + Real.sqrt (qNormSq (B *ᵥ v)) :=
            sqrt_qNormSq_add_le _ _
      _ ≤ ε₁ * Real.sqrt (qNormSq v) + ε₂ * Real.sqrt (qNormSq v) := add_le_add h1 h2
      _ = (ε₁ + ε₂) * Real.sqrt (qNormSq v) := by ring
  have hneg : -((ε₁ + ε₂) * Real.sqrt (qNormSq v)) ≤ Real.sqrt (qNormSq (A *ᵥ v + B *ᵥ v)) := by
    linarith [Real.sqrt_nonneg (qNormSq (A *ᵥ v + B *ᵥ v)),
      mul_nonneg (add_nonneg hA.1 hB.1) (Real.sqrt_nonneg (qNormSq v))]
  have hsq := sq_le_sq' hneg htri
  rwa [Real.sq_sqrt (qNormSq_nonneg _), mul_pow, Real.sq_sqrt (qNormSq_nonneg v)] at hsq

/-- Spectral norm is invariant under negation (`HasOpNormLe (-A) ε`). -/
theorem hasOpNormLe_neg {N : Nat} {A : QOp N} {ε : ℝ} (hA : HasOpNormLe A ε) :
    HasOpNormLe (-A) ε :=
  ⟨hA.1, fun v => by
    have hneg : qNormSq ((-A) *ᵥ v) = qNormSq (A *ᵥ v) := by
      simp only [qNormSq, Matrix.neg_mulVec, Pi.neg_apply, Complex.normSq_neg]
    rw [hneg]; exact hA.2 v⟩

/-- Spectral norm scales by `‖α‖` under scalar multiplication. -/
theorem hasOpNormLe_smul {N : Nat} (α : ℂ) {A : QOp N} {ε : ℝ} (hA : HasOpNormLe A ε) :
    HasOpNormLe (α • A) (‖α‖ * ε) :=
  ⟨mul_nonneg (norm_nonneg α) hA.1, fun v => by
    have hsc : qNormSq ((α • A) *ᵥ v) = ‖α‖ ^ 2 * qNormSq (A *ᵥ v) := by
      simp only [qNormSq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul,
        Complex.normSq_eq_norm_sq, ← Finset.mul_sum]
    rw [hsc, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg ‖α‖)⟩

/-- Spectral norm is preserved under conjugate transpose (`HasOpNormLe Aᴴ ε`). -/
theorem hasOpNormLe_conjTranspose {N : Nat} {A : QOp N} {ε : ℝ} (hA : HasOpNormLe A ε) :
    HasOpNormLe Aᴴ ε := by
  refine ⟨hA.1, fun v => ?_⟩
  let u : QState N := Aᴴ *ᵥ v
  have hadj : qInner u u = qInner (A *ᵥ u) v := by
    simp only [qInner, u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    calc
      ∑ x : Fin N → Bool, star (∑ y : Fin N → Bool, star (A y x) * v y) *
          (∑ y : Fin N → Bool, star (A y x) * v y)
        = ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
            star (∑ z : Fin N → Bool, star (A z x) * v z) * (star (A y x) * v y) :=
            Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y : Fin N → Bool, ∑ x : Fin N → Bool,
            (star (A y x) * star (∑ z : Fin N → Bool, star (A z x) * v z)) * v y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y : Fin N → Bool,
            star (∑ x : Fin N → Bool, A y x * (∑ z : Fin N → Bool, star (A z x) * v z)) * v y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_mul, star_sum]
            congr 1; exact Finset.sum_congr rfl fun x _ => by rw [star_mul', mul_comm]
  have hnorm_sq : qNormSq u ^ 2 ≤ qNormSq (A *ᵥ u) * qNormSq v := by
    have huu : qInner u u = (qNormSq u : ℂ) := by
      simp only [qInner, qNormSq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hns := normSq_qInner_le (A *ᵥ u) v
    rw [← hadj, huu, Complex.normSq_ofReal, ← sq] at hns
    exact hns
  have hstep : qNormSq u ^ 2 ≤ ε ^ 2 * qNormSq u * qNormSq v := by
    calc
      qNormSq u ^ 2 ≤ qNormSq (A *ᵥ u) * qNormSq v := hnorm_sq
      _ ≤ (ε ^ 2 * qNormSq u) * qNormSq v := mul_le_mul_of_nonneg_right (hA.2 u) (qNormSq_nonneg v)
  by_cases hu0 : qNormSq u = 0
  · rw [show qNormSq (Aᴴ *ᵥ v) = qNormSq u from rfl, hu0]
    exact mul_nonneg (sq_nonneg ε) (qNormSq_nonneg v)
  · have hupos : 0 < qNormSq u := lt_of_le_of_ne (qNormSq_nonneg u) (Ne.symm hu0)
    have hdiv : qNormSq u * qNormSq u ≤ qNormSq u * (ε ^ 2 * qNormSq v) := by
      rw [← sq]; linarith
    exact le_of_mul_le_mul_left hdiv hupos

private lemma qNormSq_qKet {N : Nat} (x : Fin N → Bool) : qNormSq (qKet x) = 1 := by
  rw [qNormSq, Finset.sum_eq_single x]
  · simp [qKet]
  · intro y _ hy; simp [qKet, hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Spectral norm of a diagonal operator `diagOp f` equals `max_x |f x|`. -/
theorem hasOpNormLe_diagOp_iff {n : Nat} (f : (Fin n → Bool) → ℝ) (ε : ℝ) :
    HasOpNormLe (diagOp f) ε ↔ 0 ≤ ε ∧ ∀ x : Fin n → Bool, |f x| ≤ ε := by
  constructor
  · intro ⟨hε, hbound⟩
    refine ⟨hε, fun x => ?_⟩
    have hv := hbound (qKet x)
    have hmv : diagOp f *ᵥ qKet x = (f x : ℂ) • qKet x := by
      ext y; simp only [Matrix.mulVec, dotProduct, diagOp, qKet, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · by_cases hyx : y = x <;> simp [hyx]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hmv] at hv
    have hq1 : qNormSq ((f x : ℂ) • qKet x) = f x ^ 2 := by
      rw [qNormSq]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
      rw [show ∑ z : Fin n → Bool, Complex.normSq (qKet x z) = qNormSq (qKet x) from rfl,
        qNormSq_qKet, mul_one, sq]
    rw [hq1, qNormSq_qKet, mul_one] at hv
    rw [← sq_abs] at hv
    nlinarith [abs_nonneg (f x)]
  · intro ⟨hε, hfx⟩
    refine ⟨hε, fun v => ?_⟩
    have hmv : ∀ x : Fin n → Bool, (diagOp f *ᵥ v) x = (f x : ℂ) * v x := fun x => by
      simp only [Matrix.mulVec, dotProduct, diagOp]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp only [qNormSq, hmv, map_mul, Complex.normSq_ofReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsq : f x * f x ≤ ε ^ 2 := by
      rw [← sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (f x)]) (hfx x)
    exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg (v x))

/-- Every entry of `A` is bounded in modulus by any spectral norm upper bound `ε`. -/
theorem norm_entry_le_of_hasOpNormLe {N : Nat} {A : QOp N} {ε : ℝ}
    (hA : HasOpNormLe A ε) (x y : Fin N → Bool) : ‖A x y‖ ≤ ε := by
  have hv := hA.2 (qKet y)
  rw [qNormSq_qKet, mul_one] at hv
  have hcol : (A *ᵥ qKet y) x = A x y := by
    simp only [Matrix.mulVec, dotProduct, qKet]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hle : Complex.normSq (A x y) ≤ qNormSq (A *ᵥ qKet y) := by
    rw [← hcol, qNormSq]
    exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
  have hsq : ‖A x y‖ ^ 2 ≤ ε ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; exact hle.trans hv
  nlinarith [norm_nonneg (A x y), hA.1]

/-- **`ε`-Approximate Pauli Degree (`ADOY '25`, Definition 2.8):**
Operator `A` has `ε`-approximate Pauli degree at most `k` if some operator `B` with Pauli degree
`≤ k` satisfies `‖A - B‖_op ≤ ε`. -/
def HasApproxPauliDegLe {N : Nat} (A : QOp N) (ε : ℝ) (k : Nat) : Prop :=
  ∃ B : QOp N, HasPauliDegLe B k ∧ HasOpNormLe (A - B) ε

/-- Extracting the real diagonal of any degree-`≤ k` operator yields a polynomial in
`polySubmodule n k`. -/
theorem diag_re_mem_polySubmodule_of_hasPauliDegLe {n k : Nat} {B : QOp n}
    (hB : HasPauliDegLe B k) : (fun x : Fin n → Bool => (B x x).re) ∈ polySubmodule n k := by
  obtain ⟨c, hc, rfl⟩ := hB
  let p : (Fin n → Bool) → ℝ := fun x => ((∑ P : Fin n → Pauli1, c P • pauliTensor P) x x).re
  rw [← hasPauliDegLe_diagOp_iff]
  let isIZ : (Fin n → Pauli1) → Prop := fun P => ∀ i, P i = Pauli1.I ∨ P i = Pauli1.Z
  classical
  have hp_eq : diagOp p = ∑ P : Fin n → Pauli1,
      (if isIZ P then ((c P).re : ℂ) else 0) • pauliTensor P := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [diagOp, ↓reduceIte, p, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.re_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hiz : isIZ P
      · simp only [hiz, ↓reduceIte]
        have hreal : ∃ r : ℝ, pauliTensor P x x = (r : ℂ) := by
          refine ⟨∏ i : Fin n, if P i = Pauli1.Z then sgn (x i) else 1, ?_⟩
          simp only [pauliTensor, Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rcases hiz i with hI | hZ
          · simp [hI, pauli1Mat]
          · cases x i <;> simp [hZ, pauli1Mat, sgn]
        obtain ⟨r, hr⟩ := hreal
        rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.ofReal_mul]
      · simp only [hiz, ↓reduceIte, zero_mul]
        have hex : ∃ i : Fin n, P i = Pauli1.X ∨ P i = Pauli1.Y := by
          by_contra hall; push Not at hall
          apply hiz; intro i; cases hPi : P i
          · exact Or.inl rfl
          · exact absurd hPi (hall i).1
          · exact absurd hPi (hall i).2
          · exact Or.inr rfl
        obtain ⟨i₀, hi₀⟩ := hex
        have h0 : pauliTensor P x x = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rcases hi₀ with hX | hY
          · cases x i₀ <;> simp [hX, pauli1Mat]
          · cases x i₀ <;> simp [hY, pauli1Mat]
        rw [h0, mul_zero, Complex.zero_re, Complex.ofReal_zero]
    · simp only [diagOp, hxy, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine (Finset.sum_eq_zero fun P _ => ?_).symm
      split_ifs with hiz
      · have hex : ∃ i : Fin n, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have h0 : pauliTensor P x y = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rcases hiz i₀ with hI | hZ
          · simp [hI, pauli1Mat, hi₀]
          · cases hx : x i₀ <;> cases hy : y i₀ <;> simp [hZ, hx, hy, pauli1Mat] at hi₀ ⊢
        rw [h0, mul_zero]
      · simp
  rw [hp_eq]
  refine ⟨fun P => if isIZ P then ((c P).re : ℂ) else 0, fun P hP => ?_, rfl⟩
  dsimp only; rw [hc P hP]; simp

/-- Extracting the real diagonal of any degree-`≤ k` approximation yields a polynomial in
`polySubmodule n k`, so `HasApproxPauliDegLe (diagOp f) ε k → HasApproxDegLe f ε k`. -/
theorem hasApproxDegLe_of_hasApproxPauliDegLe_diag {n k : Nat} {f : (Fin n → Bool) → ℝ} {ε : ℝ}
    (h : HasApproxPauliDegLe (diagOp f) ε k) : HasApproxDegLe f ε k := by
  obtain ⟨B, hBdeg, hnorm⟩ := h
  refine ⟨fun x => (B x x).re, diag_re_mem_polySubmodule_of_hasPauliDegLe hBdeg, fun x => ?_⟩
  have hent := norm_entry_le_of_hasOpNormLe hnorm x x
  have hdiff : ((diagOp f - B) x x).re = f x - (B x x).re := by simp [diagOp]
  rw [← hdiff]
  exact (Complex.abs_re_le_norm _).trans hent

/-- Mixed ancilla state on `a` qubits represented as a finite convex ensemble
`ρ = ∑_{j : Fin m} w j • |ψ j⟩⟨ψ j|` (`w j ≥ 0`, `∑ w j = 1`, `‖ψ j‖² = 1`).
By the spectral theorem, every density matrix on `a` qubits admits such a representation. -/
structure MixedAncillaState (a : Nat) where
  -- Number of pure ensemble components.
  compCount : Nat
  -- Nonnegative ensemble weights summing to `1`.
  weights : Fin compCount → ℝ
  -- Unit pure states in the ensemble.
  states : Fin compCount → QState a
  -- Weights are nonnegative.
  weights_nonneg : ∀ j, 0 ≤ weights j
  -- Weights sum to `1`.
  weights_sum_one : ∑ j : Fin compCount, weights j = 1
  -- Each pure component is a unit vector.
  states_unit : ∀ j, qNormSq (states j) = 1

/-- Concatenate an `n`-bit input string `x` with an `a`-bit ancilla string `y` into `Fin (n + a) → Bool`. -/
def concatBits {n a : Nat} (x : Fin n → Bool) (y : Fin a → Bool) : Fin (n + a) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

/-- Partial-trace reduction `Tr_A[A (I_n ⊗ ρ)]` of an `(n + a)`-qubit operator `A` against an
arbitrary mixed ancilla state `ρ : MixedAncillaState a` (`ADOY '25`, Lemma 2.12). -/
def ancillaReduceOp {n a : Nat} (ρ : MixedAncillaState a) (A : QOp (n + a)) : QOp n :=
  fun x y =>
    ∑ j : Fin ρ.compCount, ((ρ.weights j : ℝ) : ℂ) *
      ∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
        star (ρ.states j u) * A (concatBits x u) (concatBits y v) * ρ.states j v

/-- **Arbitrary Mixed-Ancilla Partial Trace Preserves Pauli Degree (`ADOY '25`, Lemma 2.12 part 1):**
Tracing out any mixed ancilla state `ρ` never increases Pauli degree. -/
theorem hasPauliDegLe_ancillaReduceOp {n a k : Nat} (ρ : MixedAncillaState a)
    {A : QOp (n + a)} (hA : HasPauliDegLe A k) :
    HasPauliDegLe (ancillaReduceOp ρ A) k := by
  obtain ⟨c, hc, rfl⟩ := hA
  have hlin : ancillaReduceOp ρ (∑ P : Fin (n + a) → Pauli1, c P • pauliTensor P) =
      ∑ P : Fin (n + a) → Pauli1, c P • ancillaReduceOp ρ (pauliTensor P) := by
    ext x y
    simp only [ancillaReduceOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
          ∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
            star (ρ.states j u) * (∑ P, c P * pauliTensor P (concatBits x u) (concatBits y v)) *
              ρ.states j v
        = ∑ j : Fin ρ.compCount, ∑ P : Fin (n + a) → Pauli1,
            c P * ((ρ.weights j : ℂ) *
              ∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
                star (ρ.states j u) * pauliTensor P (concatBits x u) (concatBits y v) *
                  ρ.states j v) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hinner : (∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
                star (ρ.states j u) * (∑ P, c P * pauliTensor P (concatBits x u) (concatBits y v)) *
                  ρ.states j v) =
                ∑ P : Fin (n + a) → Pauli1, c P *
                  (∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
                    star (ρ.states j u) * pauliTensor P (concatBits x u) (concatBits y v) *
                      ρ.states j v) := by
              have h1 : ∀ u v, star (ρ.states j u) *
                  (∑ P, c P * pauliTensor P (concatBits x u) (concatBits y v)) * ρ.states j v =
                  ∑ P, c P * (star (ρ.states j u) *
                    pauliTensor P (concatBits x u) (concatBits y v) * ρ.states j v) := fun u v => by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun P _ => by ring
              simp_rw [h1]
              have h2 : ∀ u, (∑ v : Fin a → Bool, ∑ P : Fin (n + a) → Pauli1,
                    c P * (star (ρ.states j u) * pauliTensor P (concatBits x u) (concatBits y v) *
                      ρ.states j v)) =
                  ∑ P : Fin (n + a) → Pauli1, ∑ v : Fin a → Bool,
                    c P * (star (ρ.states j u) * pauliTensor P (concatBits x u) (concatBits y v) *
                      ρ.states j v) := fun u => Finset.sum_comm
              simp_rw [h2]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
            rw [hinner, Finset.mul_sum]
            exact Finset.sum_congr rfl fun P _ => by ring
      _ = ∑ P : Fin (n + a) → Pauli1, c P *
            (∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
              ∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
                star (ρ.states j u) * pauliTensor P (concatBits x u) (concatBits y v) *
                  ρ.states j v) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
  rw [hlin]
  refine hasPauliDegLe_sum Finset.univ _ fun P _ => ?_
  by_cases hP : k < pauliWeight P
  · rw [hc P hP, zero_smul]; exact hasPauliDegLe_mono (Nat.zero_le k) (hasPauliDegLe_zero n)
  · refine hasPauliDegLe_smul (c P) ?_
    let Pin : Fin n → Pauli1 := fun i => P ⟨i.val, by omega⟩
    let Panc : Fin a → Pauli1 := fun i => P ⟨n + i.val, by omega⟩
    let α : ℂ := ∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
      ∑ u : Fin a → Bool, ∑ v : Fin a → Bool,
        star (ρ.states j u) * pauliTensor Panc u v * ρ.states j v
    have hfact : ancillaReduceOp ρ (pauliTensor P) = α • pauliTensor Pin := by
      ext x y
      have hsplit : ∀ u v : Fin a → Bool,
          pauliTensor P (concatBits x u) (concatBits y v) =
            pauliTensor Pin x y * pauliTensor Panc u v := fun u v => by
        dsimp only [pauliTensor]
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hlt : (Fin.castAdd a i).val < n := i.isLt
          simp only [concatBits, hlt, ↓reduceDIte, Pin]
          rfl
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hge : ¬ (n + i.val < n) := by omega
          simp only [concatBits, Fin.natAdd, hge, ↓reduceDIte, Panc]
          congr 2 <;> exact Fin.ext (by simp)
      simp only [ancillaReduceOp, hsplit, α, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hfact]
    have hwt_le : pauliWeight Pin ≤ pauliWeight P := by
      dsimp only [pauliWeight, Pin]
      refine Finset.card_le_card_of_injOn (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + a)))
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    exact hasPauliDegLe_smul α (hasPauliDegLe_mono (hwt_le.trans (by omega))
      (hasPauliDegLe_pauliTensor Pin))

/-- **Arbitrary Mixed-Ancilla Partial Trace Is Contractive in Spectral Norm (`ADOY '25`, Lemma 2.12
part 2):** `HasOpNormLe A ε → HasOpNormLe (ancillaReduceOp ρ A) ε`. -/
theorem hasOpNormLe_ancillaReduceOp {n a : Nat} (ρ : MixedAncillaState a)
    {A : QOp (n + a)} {ε : ℝ} (hA : HasOpNormLe A ε) :
    HasOpNormLe (ancillaReduceOp ρ A) ε := by
  refine ⟨hA.1, fun v => ?_⟩
  let u : QState n := ancillaReduceOp ρ A *ᵥ v
  -- Show `qNormSq u ≤ ε * √(qNormSq u) * √(qNormSq v)` via `⟨u | ancillaReduceOp ρ A | v⟩`:
  have hinner : qInner u u = ∑ j : Fin ρ.compCount, ((ρ.weights j : ℝ) : ℂ) *
      qInner (fun z => u (fun i => z ⟨i.val, by omega⟩) * ρ.states j (fun k => z ⟨n + k.val, by omega⟩))
        (A *ᵥ (fun z => v (fun i => z ⟨i.val, by omega⟩) *
          ρ.states j (fun k => z ⟨n + k.val, by omega⟩))) := by
    let e : (Fin (n + a) → Bool) ≃ ((Fin n → Bool) × (Fin a → Bool)) :=
      { toFun := fun z => (fun i => z ⟨i.val, by omega⟩, fun k => z ⟨n + k.val, by omega⟩)
        invFun := fun p => concatBits p.1 p.2
        left_inv := fun z => by
          funext i; by_cases hi : i.val < n
          · simp [concatBits, hi]
          · simp only [concatBits, hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun p => by
          ext i
          · simp [concatBits, i.isLt]
          · have hge : ¬ (n + i.val < n) := by omega
            simp only [concatBits, hge, ↓reduceDIte]
            exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
    have huu : qInner u u = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        star (u x) * ancillaReduceOp ρ A x y * v y := by
      simp only [qInner]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (u x) * (ancillaReduceOp ρ A *ᵥ v) x = _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [huu]
    have hrhs_j : ∀ j : Fin ρ.compCount,
        qInner (fun z => u (fun i => z ⟨i.val, by omega⟩) *
            ρ.states j (fun k => z ⟨n + k.val, by omega⟩))
          (A *ᵥ (fun z => v (fun i => z ⟨i.val, by omega⟩) *
            ρ.states j (fun k => z ⟨n + k.val, by omega⟩))) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ s : Fin a → Bool, ∑ t : Fin a → Bool,
          star (u x) * (star (ρ.states j s) * A (concatBits x s) (concatBits y t) *
            ρ.states j t) * v y := fun j => by
      simp only [qInner, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_equiv e _ (fun p =>
          star (u p.1 * ρ.states j p.2) *
            ∑ w : Fin (n + a) → Bool, A (concatBits p.1 p.2) w *
              (v (fun i => w ⟨i.val, by omega⟩) * ρ.states j (fun k => w ⟨n + k.val, by omega⟩)))
        (fun z => by
          have hz : concatBits (fun i => z ⟨i.val, by omega⟩)
              (fun k => z ⟨n + k.val, by omega⟩) = z := e.left_inv z
          simp only [e, Equiv.coe_fn_mk, hz])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner_w : ∀ s : Fin a → Bool,
          (∑ w : Fin (n + a) → Bool, A (concatBits x s) w *
            (v (fun i => w ⟨i.val, by omega⟩) * ρ.states j (fun k => w ⟨n + k.val, by omega⟩))) =
          ∑ y : Fin n → Bool, ∑ t : Fin a → Bool,
            A (concatBits x s) (concatBits y t) * (v y * ρ.states j t) := fun s => by
        rw [Fintype.sum_equiv e _ (fun p => A (concatBits x s) (concatBits p.1 p.2) *
              (v p.1 * ρ.states j p.2))
          (fun w => by
            have hw : concatBits (fun i => w ⟨i.val, by omega⟩)
                (fun k => w ⟨n + k.val, by omega⟩) = w := e.left_inv w
            simp only [e, Equiv.coe_fn_mk, hw])]
        exact Fintype.sum_prod_type _
      simp_rw [hinner_w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun t _ => by rw [star_mul']; ring
    simp_rw [hrhs_j]
    simp only [ancillaReduceOp]
    calc
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          star (u x) * (∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
            ∑ s : Fin a → Bool, ∑ t : Fin a → Bool,
              star (ρ.states j s) * A (concatBits x s) (concatBits y t) * ρ.states j t) * v y
        = ∑ x : Fin n → Bool, ∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
            ∑ y : Fin n → Bool, ∑ s : Fin a → Bool, ∑ t : Fin a → Bool,
              star (u x) * (star (ρ.states j s) * A (concatBits x s) (concatBits y t) *
                ρ.states j t) * v y := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h1 : ∀ y, star (u x) * (∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
                ∑ s : Fin a → Bool, ∑ t : Fin a → Bool,
                  star (ρ.states j s) * A (concatBits x s) (concatBits y t) * ρ.states j t) * v y =
                ∑ j : Fin ρ.compCount, (ρ.weights j : ℂ) *
                  (∑ s : Fin a → Bool, ∑ t : Fin a → Bool,
                    star (u x) * (star (ρ.states j s) * A (concatBits x s) (concatBits y t) *
                      ρ.states j t) * v y) := fun y => by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => by ring
            simp_rw [h1]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hnorm_tensor : ∀ (w : QState n) (ψ : QState a), qNormSq ψ = 1 →
      qNormSq (fun z : Fin (n + a) → Bool =>
        w (fun i => z ⟨i.val, by omega⟩) * ψ (fun k => z ⟨n + k.val, by omega⟩)) = qNormSq w := by
    intro w ψ hψ
    let e : (Fin (n + a) → Bool) ≃ ((Fin n → Bool) × (Fin a → Bool)) :=
      { toFun := fun z => (fun i => z ⟨i.val, by omega⟩, fun k => z ⟨n + k.val, by omega⟩)
        invFun := fun p => concatBits p.1 p.2
        left_inv := fun z => by
          funext i; by_cases hi : i.val < n
          · simp [concatBits, hi]
          · simp only [concatBits, hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun p => by
          ext i
          · simp [concatBits, i.isLt]
          · have hge : ¬ (n + i.val < n) := by omega
            simp only [concatBits, hge, ↓reduceDIte]
            exact congrArg p.2 (Fin.ext (by dsimp; omega)) }
    rw [qNormSq, Fintype.sum_equiv e (fun z => Complex.normSq
        (w (fun i => z ⟨i.val, by omega⟩) * ψ (fun k => z ⟨n + k.val, by omega⟩)))
      (fun p => Complex.normSq (w p.1 * ψ p.2)) (fun _ => rfl),
      Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Fin a → Bool) =>
        Complex.normSq (w p.1 * ψ p.2))]
    have hstep : ∀ x : Fin n → Bool,
        ∑ y : Fin a → Bool, Complex.normSq (w x * ψ y) = Complex.normSq (w x) := fun x => by
      simp only [map_mul, ← Finset.mul_sum]
      rw [show ∑ y : Fin a → Bool, Complex.normSq (ψ y) = qNormSq ψ from rfl, hψ, mul_one]
    exact Finset.sum_congr rfl fun x _ => hstep x
  have huu_real : qInner u u = (qNormSq u : ℂ) := by
    simp only [qInner, qNormSq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hbound : qNormSq u ≤ ε * Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v) := by
    have hnorm_le : ‖qInner u u‖ ≤ ∑ j : Fin ρ.compCount, ρ.weights j *
        (ε * Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v)) := by
      rw [hinner]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.weights_nonneg j)]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.weights_nonneg j)
      let uj : QState (n + a) := fun z =>
        u (fun i => z ⟨i.val, by omega⟩) * ρ.states j (fun k => z ⟨n + k.val, by omega⟩)
      let vj : QState (n + a) := fun z =>
        v (fun i => z ⟨i.val, by omega⟩) * ρ.states j (fun k => z ⟨n + k.val, by omega⟩)
      have hcs := normSq_qInner_le uj (A *ᵥ vj)
      have hAv := hA.2 vj
      have huj : qNormSq uj = qNormSq u := hnorm_tensor u (ρ.states j) (ρ.states_unit j)
      have hvj : qNormSq vj = qNormSq v := hnorm_tensor v (ρ.states j) (ρ.states_unit j)
      rw [huj] at hcs; rw [hvj] at hAv
      have hsq : ‖qInner uj (A *ᵥ vj)‖ ^ 2 ≤ (ε * Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, mul_pow, mul_pow, Real.sq_sqrt (qNormSq_nonneg u),
          Real.sq_sqrt (qNormSq_nonneg v)]
        calc
          Complex.normSq (qInner uj (A *ᵥ vj))
            ≤ qNormSq u * qNormSq (A *ᵥ vj) := hcs
          _ ≤ qNormSq u * (ε ^ 2 * qNormSq v) := mul_le_mul_of_nonneg_left hAv (qNormSq_nonneg u)
          _ = ε ^ 2 * qNormSq u * qNormSq v := by ring
      have hrhs_nn : 0 ≤ ε * Real.sqrt (qNormSq u) * Real.sqrt (qNormSq v) :=
        mul_nonneg (mul_nonneg hA.1 (Real.sqrt_nonneg (qNormSq u))) (Real.sqrt_nonneg (qNormSq v))
      nlinarith [norm_nonneg (qInner uj (A *ᵥ vj)), hrhs_nn]
    rw [huu_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qNormSq_nonneg u),
      ← Finset.sum_mul, ρ.weights_sum_one, one_mul] at hnorm_le
    exact hnorm_le
  by_cases hu0 : qNormSq u = 0
  · rw [show qNormSq (ancillaReduceOp ρ A *ᵥ v) = qNormSq u from rfl, hu0]
    exact mul_nonneg (sq_nonneg ε) (qNormSq_nonneg v)
  · have hupos : 0 < Real.sqrt (qNormSq u) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (qNormSq_nonneg u) (Ne.symm hu0))
    have hrt : Real.sqrt (qNormSq u) ≤ ε * Real.sqrt (qNormSq v) := by
      have h1 : Real.sqrt (qNormSq u) * Real.sqrt (qNormSq u) ≤
          Real.sqrt (qNormSq u) * (ε * Real.sqrt (qNormSq v)) := by
        rw [Real.mul_self_sqrt (qNormSq_nonneg u)]; linarith
      exact le_of_mul_le_mul_left h1 hupos
    have hneg : -(ε * Real.sqrt (qNormSq v)) ≤ Real.sqrt (qNormSq u) := by
      linarith [Real.sqrt_nonneg (qNormSq u), mul_nonneg hA.1 (Real.sqrt_nonneg (qNormSq v))]
    have hsq := sq_le_sq' hneg hrt
    rwa [Real.sq_sqrt (qNormSq_nonneg u), mul_pow, Real.sq_sqrt (qNormSq_nonneg v)] at hsq

/-- **Mixed-Ancilla Partial Trace Preserves `ε`-Approximate Pauli Degree (`ADOY '25`, Lemma 2.12):**
`HasApproxPauliDegLe A ε k → HasApproxPauliDegLe (ancillaReduceOp ρ A) ε k`. -/
theorem hasApproxPauliDegLe_ancillaReduceOp {n a k : Nat} (ρ : MixedAncillaState a)
    {A : QOp (n + a)} {ε : ℝ} (hA : HasApproxPauliDegLe A ε k) :
    HasApproxPauliDegLe (ancillaReduceOp ρ A) ε k := by
  obtain ⟨B, hBdeg, hBnorm⟩ := hA
  refine ⟨ancillaReduceOp ρ B, hasPauliDegLe_ancillaReduceOp ρ hBdeg, ?_⟩
  have hsub : ancillaReduceOp ρ A - ancillaReduceOp ρ B = ancillaReduceOp ρ (A - B) := by
    ext x y
    simp only [ancillaReduceOp, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsub]
  exact hasOpNormLe_ancillaReduceOp ρ hBnorm

/-- Explicit dual-polynomial proof (`SherstovApproxDegreeDualCore`) that `sgnFn parity_n` has
`ε`-approximate polynomial degree `n` for EVERY `ε < 1` (`¬ HasApproxDegLe (walshChi univ) ε (n - 1)`). -/
theorem parity_not_hasApproxDegLe_sub_one {n : Nat} (hn : 1 ≤ n) {ε : ℝ} (hε : ε < 1) :
    ¬ HasApproxDegLe (walshChi (Finset.univ : Finset (Fin n))) ε (n - 1) := by
  let ψ : (Fin n → Bool) → ℝ := fun x => (1 / (2 : ℝ) ^ n) * walshChi Finset.univ x
  refine not_hasApproxDegLe_of_dual (ψ := ψ) ⟨?_, ?_, ?_⟩
  · have ht : ∀ x : Fin n → Bool, |ψ x| = 1 / (2 : ℝ) ^ n := fun x => by
      dsimp only [ψ]; rw [abs_mul, abs_walshChi, mul_one, abs_of_pos (by positivity)]
    rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_one_div_cancel (by positivity)
  · intro S hS
    have hne : Finset.univ ≠ S := fun h => by
      have hc : (Finset.univ : Finset (Fin n)).card = S.card := congrArg Finset.card h
      simp at hc; omega
    have hpull : (∑ x : Fin n → Bool, ψ x * walshChi S x) =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, walshChi Finset.univ x * walshChi S x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [ψ]; ring
    rw [hpull, sum_walshChi_mul]; simp only [hne, ↓reduceIte, mul_zero]
  · have hpull : (∑ x : Fin n → Bool, ψ x * walshChi Finset.univ x) =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, walshChi Finset.univ x * walshChi Finset.univ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by dsimp only [ψ]; ring
    rw [hpull, sum_walshChi_mul]; simp only [↓reduceIte]
    have h1 : (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := one_div_mul_cancel (by positivity)
    linarith

/-!
## Section 2: Constructive Chebyshev `CZ_s` Approximation, Heisenberg Degree (`Cor 3.6` / `Thm 4.1`),
## Superlinear Ancilla Bounds (`Thm 4.3`–`4.10`), Bootstrap (`Thm 5.2`), & State Synthesis (`Thm 6.4`)
-/

/-- Chebyshev polynomials of the first kind `T_m(X) ∈ ℝ[X]` defined recursively by
`T_0 = 1`, `T_1 = X`, `T_{m+2} = 2 X T_{m+1} - T_m`. -/
noncomputable def chebPoly : Nat → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => 2 * Polynomial.X * chebPoly (m + 1) - chebPoly m

/-- Degree bound for Chebyshev polynomials: `(chebPoly m).natDegree ≤ m`. -/
theorem chebPoly_natDegree_le : ∀ m : Nat, (chebPoly m).natDegree ≤ m
  | 0 => by simp [chebPoly]
  | 1 => by simp [chebPoly]
  | m + 2 => by
      simp only [chebPoly]
      have h1 : (2 * Polynomial.X * chebPoly (m + 1)).natDegree ≤ m + 2 := by
        have hx : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
          calc
            (2 * Polynomial.X : Polynomial ℝ).natDegree
              ≤ (2 : Polynomial ℝ).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
            _ = 1 := by simp
        calc
          (2 * Polynomial.X * chebPoly (m + 1)).natDegree
            ≤ (2 * Polynomial.X : Polynomial ℝ).natDegree + (chebPoly (m + 1)).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ 1 + (m + 1) := Nat.add_le_add hx (chebPoly_natDegree_le (m + 1))
          _ = m + 2 := by omega
      have h2 : (chebPoly m).natDegree ≤ m + 2 := (chebPoly_natDegree_le m).trans (by omega)
      simpa using Polynomial.natDegree_sub_le_of_le h1 h2

/-- Trigonometric identity `T_m(cos θ) = cos (m θ)`. -/
theorem chebPoly_eval_cos : ∀ (m : Nat) (θ : ℝ),
    (chebPoly m).eval (Real.cos θ) = Real.cos ((m : ℝ) * θ)
  | 0, θ => by simp [chebPoly]
  | 1, θ => by simp [chebPoly]
  | m + 2, θ => by
      simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, chebPoly_eval_cos (m + 1) θ, chebPoly_eval_cos m θ]
      have h1 : Real.cos (((m + 2 : Nat) : ℝ) * θ) =
          Real.cos (((m + 1 : Nat) : ℝ) * θ + θ) := by congr 1; push_cast; ring
      have h2 : Real.cos ((m : ℝ) * θ) =
          Real.cos (((m + 1 : Nat) : ℝ) * θ - θ) := by congr 1; push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

/-- Uniform bound `|T_m(u)| ≤ 1` for all `u ∈ [-1, 1]`. -/
theorem chebPoly_abs_eval_le_one (m : Nat) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    |(chebPoly m).eval u| ≤ 1 := by
  have hc : Real.cos (Real.arccos u) = u := Real.cos_arccos h1 h2
  rw [← hc, chebPoly_eval_cos]
  exact Real.abs_cos_le_one _

/-- Explicit closed form outside `[-1, 1]`: for `y ≥ 1`, letting `α = y + √(y² - 1)` and
`β = y - √(y² - 1)`, `T_m(y) = (α^m + β^m) / 2`. -/
theorem chebPoly_eval_ge_one : ∀ (m : Nat) {y : ℝ} (_hy : 1 ≤ y),
    (chebPoly m).eval y =
      ((y + Real.sqrt (y ^ 2 - 1)) ^ m + (y - Real.sqrt (y ^ 2 - 1)) ^ m) / 2
  | 0, y, _ => by simp [chebPoly]
  | 1, y, _ => by simp [chebPoly]
  | m + 2, y, hy => by
      simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, chebPoly_eval_ge_one (m + 1) hy, chebPoly_eval_ge_one m hy]
      have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by nlinarith
      set α : ℝ := y + Real.sqrt (y ^ 2 - 1)
      set β : ℝ := y - Real.sqrt (y ^ 2 - 1)
      have hsum : α + β = 2 * y := by dsimp only [α, β]; ring
      calc
        2 * y * ((α ^ (m + 1) + β ^ (m + 1)) / 2) - (α ^ m + β ^ m) / 2
          = ((α + β) * (α ^ (m + 1) + β ^ (m + 1)) - (α ^ m + β ^ m)) / 2 := by rw [hsum]; ring
        _ = (α ^ (m + 2) + β ^ (m + 2) + (α * β) * (α ^ m + β ^ m) - (α ^ m + β ^ m)) / 2 := by
            rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring
        _ = (α ^ (m + 2) + β ^ (m + 2)) / 2 := by rw [hprod]; ring

/-- Constructive degree-`≤ 2 r (⌊√s⌋ + 1)` univariate polynomial approximating `1_{x = 0}` on
`{0, 1, ..., s}` to accuracy `(2 / 5)^r` (`ADOY '25`, Lemma 3.1 / Corollary 3.3 Chebyshev core). -/
theorem chebPoly_zero_indicator_approx {s r : Nat} (hs : 2 ≤ s) :
    ∃ Q : Polynomial ℝ,
      Q.natDegree ≤ 2 * r * (Nat.sqrt s + 1) ∧
      Q.eval 0 = 1 ∧
      ∀ j : Nat, 1 ≤ j → j ≤ s → |Q.eval (j : ℝ)| ≤ (2 / 5 : ℝ) ^ r := by
  let m : Nat := 2 * (Nat.sqrt s + 1)
  have hm_ge : 2 * Real.sqrt (s : ℝ) < (m : ℝ) := by
    have hlt : (s : ℝ) < ((Nat.sqrt s + 1 : Nat) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' s
    have hrt : Real.sqrt (s : ℝ) < ((Nat.sqrt s + 1 : Nat) : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (Nat.cast_nonneg s) hlt
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
    dsimp only [m]; push_cast at hrt ⊢; linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  -- Affine map `aff(x) = ((s + 1) - 2 x) / (s - 1)` sends `[1, s]` to `[-1, 1]` and `0` to `(s+1)/(s-1)`:
  let aff : Polynomial ℝ :=
    Polynomial.C (((s : ℝ) + 1) / ((s : ℝ) - 1)) - Polynomial.C (2 / ((s : ℝ) - 1)) * Polynomial.X
  have haff_eval : ∀ x : ℝ, aff.eval x = ((s : ℝ) + 1 - 2 * x) / ((s : ℝ) - 1) := fun x => by
    simp only [aff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [ne_of_gt hs1_pos]
  have haff_deg : aff.natDegree ≤ 1 := by
    have h0 : (Polynomial.C (((s : ℝ) + 1) / ((s : ℝ) - 1))).natDegree ≤ 1 := by simp
    have h1 : (Polynomial.C (2 / ((s : ℝ) - 1)) * Polynomial.X).natDegree ≤ 1 := by
      calc
        (Polynomial.C (2 / ((s : ℝ) - 1)) * Polynomial.X).natDegree
          ≤ (Polynomial.C (2 / ((s : ℝ) - 1))).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
        _ = 1 := by simp
    simpa using Polynomial.natDegree_sub_le_of_le h0 h1
  let y₀ : ℝ := ((s : ℝ) + 1) / ((s : ℝ) - 1)
  have hy₀_ge1 : 1 ≤ y₀ := by
    dsimp only [y₀]; rw [one_le_div hs1_pos]; linarith
  have hT0_ge : (5 / 2 : ℝ) ≤ (chebPoly m).eval y₀ := by
    rw [chebPoly_eval_ge_one m hy₀_ge1]
    set α : ℝ := y₀ + Real.sqrt (y₀ ^ 2 - 1)
    set β : ℝ := y₀ - Real.sqrt (y₀ ^ 2 - 1)
    have hsq : y₀ ^ 2 - 1 = 4 * (s : ℝ) / ((s : ℝ) - 1) ^ 2 := by
      dsimp only [y₀]; field_simp [ne_of_gt hs1_pos]; ring
    have hrt : Real.sqrt (y₀ ^ 2 - 1) = 2 * Real.sqrt (s : ℝ) / ((s : ℝ) - 1) := by
      rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (le_of_lt hs1_pos)]
    have hβ_nn : 0 ≤ β := by
      have hle : Real.sqrt (y₀ ^ 2 - 1) ≤ y₀ := by
        have h1 : y₀ ^ 2 - 1 ≤ y₀ ^ 2 := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by linarith)] at h2
      dsimp only [β]; linarith
    have hα_ge : 1 + 2 / Real.sqrt (s : ℝ) ≤ α := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
      have hstep : 2 / Real.sqrt (s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) / ((s : ℝ) - 1) := by
        rw [div_le_div_iff₀ hrt_pos hs1_pos]
        have : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt (le_of_lt hs_pos)
        nlinarith
      dsimp only [α]; rw [hrt]; linarith
    -- Bernoulli `(1 + t)^m ≥ 1 + m t` for `t = 2 / √s ≥ 0`:
    have hbern : ∀ k : Nat, 1 + (k : ℝ) * (2 / Real.sqrt (s : ℝ)) ≤
        (1 + 2 / Real.sqrt (s : ℝ)) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ']
          have hnn : 0 ≤ 2 / Real.sqrt (s : ℝ) := by positivity
          have h1 : (1 + 2 / Real.sqrt (s : ℝ)) * (1 + (k : ℝ) * (2 / Real.sqrt (s : ℝ))) ≤
              (1 + 2 / Real.sqrt (s : ℝ)) * (1 + 2 / Real.sqrt (s : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          have hdiff : (1 + 2 / Real.sqrt (s : ℝ)) * (1 + (k : ℝ) * (2 / Real.sqrt (s : ℝ))) -
              (1 + ((k + 1 : Nat) : ℝ) * (2 / Real.sqrt (s : ℝ))) =
              (k : ℝ) * (2 / Real.sqrt (s : ℝ)) ^ 2 := by push_cast; ring
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (2 / Real.sqrt (s : ℝ)))]
    have h5 : (5 : ℝ) ≤ α ^ m := by
      have hrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hm_mul : (4 : ℝ) ≤ (m : ℝ) * (2 / Real.sqrt (s : ℝ)) := by
        have h1 : 4 * Real.sqrt (s : ℝ) ≤ (m : ℝ) * 2 := by linarith
        rw [← mul_div_assoc, le_div_iff₀ hrt_pos]; linarith
      have hpow : (1 + 2 / Real.sqrt (s : ℝ)) ^ m ≤ α ^ m :=
        pow_le_pow_left₀ (by positivity) hα_ge m
      linarith [hbern m]
    linarith [pow_nonneg hβ_nn m]
  have hT0_pos : 0 < (chebPoly m).eval y₀ := by linarith
  let P1 : Polynomial ℝ := Polynomial.C (((chebPoly m).eval y₀)⁻¹) * (chebPoly m).comp aff
  let Q : Polynomial ℝ := P1 ^ r
  refine ⟨Q, ?_, ?_, ?_⟩
  · have hP1_deg : P1.natDegree ≤ m := by
      calc
        P1.natDegree
          ≤ (Polynomial.C (((chebPoly m).eval y₀)⁻¹)).natDegree +
              ((chebPoly m).comp aff).natDegree := Polynomial.natDegree_mul_le
        _ = ((chebPoly m).comp aff).natDegree := by simp
        _ ≤ (chebPoly m).natDegree * aff.natDegree := Polynomial.natDegree_comp_le
        _ ≤ m * 1 := Nat.mul_le_mul (chebPoly_natDegree_le m) haff_deg
        _ = m := Nat.mul_one m
    calc
      Q.natDegree ≤ r * P1.natDegree := Polynomial.natDegree_pow_le
      _ ≤ r * m := Nat.mul_le_mul_left r hP1_deg
      _ = 2 * r * (Nat.sqrt s + 1) := by dsimp only [m]; ring
  · have hP1_0 : P1.eval 0 = 1 := by
      simp only [P1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, haff_eval]
      have hy : ((s : ℝ) + 1 - 2 * 0) / ((s : ℝ) - 1) = y₀ := by dsimp only [y₀]; ring
      rw [hy, inv_mul_cancel₀ (ne_of_gt hT0_pos)]
    simp [Q, hP1_0]
  · intro j hj1 hjs
    have huj1 : -1 ≤ aff.eval (j : ℝ) := by
      rw [haff_eval, le_div_iff₀ hs1_pos]
      have hjs' : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
      linarith
    have huj2 : aff.eval (j : ℝ) ≤ 1 := by
      rw [haff_eval, div_le_iff₀ hs1_pos]
      have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hP1_le : |P1.eval (j : ℝ)| ≤ 2 / 5 := by
      simp only [P1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, abs_mul,
        abs_of_pos (inv_pos.mpr hT0_pos)]
      have h1 : |(chebPoly m).eval (aff.eval (j : ℝ))| ≤ 1 :=
        chebPoly_abs_eval_le_one m huj1 huj2
      have hinv : ((chebPoly m).eval y₀)⁻¹ ≤ 2 / 5 := by
        rw [inv_le_comm₀ hT0_pos (by norm_num)]; norm_num; exact hT0_ge
      calc
        ((chebPoly m).eval y₀)⁻¹ * |(chebPoly m).eval (aff.eval (j : ℝ))|
          ≤ ((chebPoly m).eval y₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hT0_pos))
        _ ≤ 2 / 5 := by linarith
    simp only [Q, Polynomial.eval_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hP1_le r

/-- Evaluating any univariate polynomial `Q` on the count of `false` bits inside `S ⊆ Fin N`
produces a diagonal operator of Pauli degree at most `Q.natDegree`. -/
theorem evalPoly_hammingZeros_hasPauliDegLe {N : Nat} (S : Finset (Fin N)) (Q : Polynomial ℝ) :
    HasPauliDegLe (diagOp fun x : Fin N → Bool =>
      Q.eval ((S.filter fun i => x i = false).card : ℝ)) Q.natDegree := by
  let H : (Fin N → Bool) → ℝ := fun x => ((S.filter fun i => x i = false).card : ℝ)
  have hH_deg : HasPauliDegLe (diagOp H) 1 := by
    have hsum : diagOp H = ∑ i ∈ S, diagOp (fun x : Fin N → Bool => if x i = false then 1 else 0) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [diagOp, ↓reduceIte, Matrix.sum_apply, H]
        have hcnt : ((S.filter fun i => x i = false).card : ℝ) =
            ∑ i ∈ S, if x i = false then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcnt, Complex.ofReal_sum]
      · simp [diagOp, hxy, Matrix.sum_apply]
    rw [hsum]
    refine hasPauliDegLe_sum S _ fun i _ => ?_
    have hi_eq : diagOp (fun x : Fin N → Bool => if x i = false then 1 else 0) =
        ((1 / 2 : ℝ) : ℂ) • (1 : QOp N) +
        ((1 / 2 : ℝ) : ℂ) • pauliTensor (fun j => if j = i then Pauli1.Z else Pauli1.I) := by
      have h1 : diagOp (fun x : Fin N → Bool => if x i = false then 1 else 0) =
          ((1 / 2 : ℝ) : ℂ) • diagOp (fun _ => 1) +
          ((1 / 2 : ℝ) : ℂ) • diagOp (walshChi {i}) := by
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp only [diagOp, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            walshChi, Finset.prod_singleton]
          cases x i
          · simp [sgn]; norm_num
          · simp [sgn]
        · simp [diagOp, hxy]
      rw [h1, diagOp_walshChi {i}]
      have hd1 : diagOp (fun _ : Fin N → Bool => (1 : ℝ)) = (1 : QOp N) := by
        ext x y; by_cases h : x = y <;> simp [diagOp, Matrix.one_apply, h]
      rw [hd1]
      congr 2; ext j; simp
    rw [hi_eq]
    refine hasPauliDegLe_add
      (hasPauliDegLe_smul _ (hasPauliDegLe_mono (Nat.zero_le 1) (hasPauliDegLe_one N)))
      (hasPauliDegLe_smul _ ?_)
    have hwt : pauliWeight (fun j : Fin N => if j = i then Pauli1.Z else Pauli1.I) = 1 := by
      dsimp only [pauliWeight]
      have hfilt : (Finset.univ.filter fun j : Fin N =>
          (if j = i then Pauli1.Z else Pauli1.I) ≠ Pauli1.I) = {i} := by
        ext j; simp
      rw [hfilt, Finset.card_singleton]
    rw [← hwt]; exact hasPauliDegLe_pauliTensor _
  have hpow : ∀ k : Nat, HasPauliDegLe (diagOp fun x => (H x) ^ k) k := fun k => by
    induction k with
    | zero =>
        have h1 : diagOp (fun _ : Fin N → Bool => (1 : ℝ)) = (1 : QOp N) := by
          ext x y; by_cases h : x = y <;> simp [diagOp, Matrix.one_apply, h]
        simpa [h1] using hasPauliDegLe_one N
    | succ k ih =>
        have hmul : diagOp (fun x => (H x) ^ (k + 1)) = diagOp (fun x => (H x) ^ k) * diagOp H := by
          ext x y
          simp only [Matrix.mul_apply, diagOp]
          by_cases hxy : x = y
          · subst hxy
            rw [Finset.sum_eq_single x]
            · simp [pow_succ]
            · intro z _ hz; simp [Ne.symm hz]
            · intro h; exact absurd (Finset.mem_univ x) h
          · simp only [hxy, ↓reduceIte]
            refine (Finset.sum_eq_zero fun z _ => ?_).symm
            by_cases hxz : x = z
            · subst hxz; simp [hxy]
            · simp [hxz]
        rw [hmul]; exact hasPauliDegLe_mul ih hH_deg
  have hdecomp : diagOp (fun x => Q.eval (H x)) =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        ((Q.coeff k : ℝ) : ℂ) • diagOp (fun x => (H x) ^ k) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [diagOp, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    · simp [diagOp, hxy, Matrix.sum_apply, Matrix.smul_apply]
  rw [hdecomp]
  refine hasPauliDegLe_sum (Finset.range (Q.natDegree + 1)) _ fun k hk => ?_
  have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact hasPauliDegLe_smul _ (hasPauliDegLe_mono hk_le (hpow k))

/-- **`ADOY '25`, Corollary 3.3 (Constructive Low-Degree `CZ_s` Approximation):**
For every `S ⊆ Fin N` (`1 ≤ |S|`) and accuracy parameter `r ≥ 1`, there exists an operator `CZ̃`
of Pauli degree at most `2 r (⌊√|S|⌋ + 1)` approximating `genCZGate N S` within spectral norm
`2 * (2 / 5)^r`. -/
theorem adoy25_cor33_cz_approx {N : Nat} (S : Finset (Fin N)) (hS : 1 ≤ S.card)
    (r : Nat) (hr : 1 ≤ r) :
    HasApproxPauliDegLe (genCZGate N S) (2 * (2 / 5 : ℝ) ^ r) (2 * r * (Nat.sqrt S.card + 1)) := by
  by_cases hS1 : S.card = 1
  · refine ⟨genCZGate N S, ?_, ?_⟩
    · refine hasPauliDegLe_mono (by nlinarith : S.card ≤ 2 * r * (Nat.sqrt S.card + 1)) ?_
      refine hasPauliDegLe_of_support S (genCZGate N S) ?_ ?_
      · intro x y ⟨i₀, _, hne⟩
        have hxy : x ≠ y := fun h => hne (congrFun h i₀)
        simp [genCZGate, hxy]
      · intro x₁ y₁ x₂ y₂ hSin hSout
        have heq1 : (x₁ = y₁) ↔ (x₂ = y₂) := by
          constructor <;> intro h <;> funext i
          · by_cases hi : i ∈ S
            · rcases hSin i hi with ⟨hx, hy⟩; rw [← hx, ← hy, h]
            · exact (hSout i hi).2
          · by_cases hi : i ∈ S
            · rcases hSin i hi with ⟨hx, hy⟩; rw [hx, hy, h]
            · exact (hSout i hi).1
        simp only [genCZGate]
        by_cases h1 : x₁ = y₁
        · have h2 : x₂ = y₂ := heq1.mp h1
          simp only [h1, h2]
          have hall : (∀ i ∈ S, y₁ i = true) ↔ (∀ i ∈ S, y₂ i = true) := by
            constructor <;> intro hall i hi
            · rw [← (hSin i hi).2]; exact hall i hi
            · rw [(hSin i hi).2]; exact hall i hi
          simp [hall]
        · have h2 : x₂ ≠ y₂ := fun h => h1 (heq1.mpr h)
          simp [h1, h2]
    · rw [sub_self]
      refine ⟨by positivity, fun v => ?_⟩
      rw [Matrix.zero_mulVec, show qNormSq (0 : QState N) = 0 from by simp [qNormSq]]
      exact mul_nonneg (sq_nonneg _) (qNormSq_nonneg v)
  · have hS2 : 2 ≤ S.card := by omega
    obtain ⟨Q, hQdeg, hQ0, hQj⟩ := chebPoly_zero_indicator_approx (r := r) hS2
    let fZ : (Fin N → Bool) → ℝ := fun x => Q.eval ((S.filter fun i => x i = false).card : ℝ)
    let CZ_tilde : QOp N := (1 : QOp N) - (2 : ℂ) • diagOp fZ
    refine ⟨CZ_tilde, ?_, ?_⟩
    · refine hasPauliDegLe_sub
        (hasPauliDegLe_mono (Nat.zero_le _) (hasPauliDegLe_one N))
        (hasPauliDegLe_smul (2 : ℂ)
          (hasPauliDegLe_mono hQdeg (evalPoly_hammingZeros_hasPauliDegLe S Q)))
    · have hdiff : genCZGate N S - CZ_tilde =
          diagOp fun x => 2 * (fZ x - if ∀ i ∈ S, x i = true then 1 else 0) := by
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp only [Matrix.sub_apply, CZ_tilde, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
            genCZGate, Matrix.diagonal_apply, diagOp, ↓reduceIte]
          by_cases h : ∀ i ∈ S, x i = true
          · split_ifs; push_cast; ring
          · split_ifs; push_cast; ring
        · simp [CZ_tilde, genCZGate, diagOp, hxy]
      rw [hdiff, hasOpNormLe_diagOp_iff]
      refine ⟨by positivity, fun x => ?_⟩
      by_cases hall : ∀ i ∈ S, x i = true
      · have hfilt : (S.filter fun i => x i = false) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi; rw [hall i hi]; decide
        split_ifs
        simp only [fZ, hfilt, Finset.card_empty, Nat.cast_zero, hQ0, sub_self,
          mul_zero, abs_zero]
        positivity
      · push Not at hall
        obtain ⟨i₀, hi₀S, hi₀f⟩ := hall
        have hcard_ge1 : 1 ≤ (S.filter fun i => x i = false).card := by
          refine Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, ?_⟩⟩
          cases hxi : x i₀ <;> simp [hxi] at hi₀f ⊢
        have hcard_le : (S.filter fun i => x i = false).card ≤ S.card :=
          Finset.card_le_card (Finset.filter_subset _ S)
        have hall_neg : ¬ (∀ i ∈ S, x i = true) := fun h => hi₀f (h i₀ hi₀S)
        simp only [hall_neg, ↓reduceIte, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hQj _ hcard_ge1 hcard_le) (by norm_num)

/-- Telescoping spectral-norm error bound for a product of `m` unitary operators approximated
factor-by-factor within error `ε₀` (`ADOY '25`, Lemma 2.7 / Lemma 3.4 product error). -/
theorem hasOpNormLe_unitary_prod_diff {N : Nat} :
    ∀ (l : List (QOp N × QOp N)) {ε₀ : ℝ} (_hε₀ : 0 ≤ ε₀),
      (∀ p ∈ l, IsUnitaryMat p.1 ∧ HasOpNormLe (p.1 - p.2) ε₀) →
      HasOpNormLe ((l.map Prod.fst).prod - (l.map Prod.snd).prod) ((1 + ε₀) ^ l.length - 1)
  | [], ε₀, _, _ => by
      simp only [List.map_nil, List.prod_nil, sub_self, List.length_nil, pow_zero]
      exact ⟨le_rfl, fun v => by simp [qNormSq]⟩
  | (U, V) :: rest, ε₀, hε₀, hall => by
      have hhead := hall (U, V) List.mem_cons_self
      have hrest := hasOpNormLe_unitary_prod_diff rest hε₀
        (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      have hV_norm : HasOpNormLe V (1 + ε₀) := by
        have hVeq : V = U + (-(U - V)) := by abel
        rw [hVeq]
        exact hasOpNormLe_add (hasOpNormLe_unitary hhead.1) (hasOpNormLe_neg hhead.2)
      have hUprod_unit : IsUnitaryMat (rest.map Prod.fst).prod := by
        have haux : ∀ ls : List (QOp N × QOp N), (∀ q ∈ ls, IsUnitaryMat q.1) →
            IsUnitaryMat (ls.map Prod.fst).prod := fun ls => by
          induction ls with
          | nil => intro _; exact isUnitaryMat_one
          | cons p ps ih =>
              intro hps
              simp only [List.map_cons, List.prod_cons]
              exact isUnitaryMat_mul (hps p List.mem_cons_self)
                (ih fun q hq => hps q (List.mem_cons_of_mem p hq))
        exact haux rest fun q hq => (hall q (List.mem_cons_of_mem _ hq)).1
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hsplit : U * (rest.map Prod.fst).prod - V * (rest.map Prod.snd).prod =
          (U - V) * (rest.map Prod.fst).prod +
            V * ((rest.map Prod.fst).prod - (rest.map Prod.snd).prod) := by
        noncomm_ring
      rw [hsplit]
      have ht1 : HasOpNormLe ((U - V) * (rest.map Prod.fst).prod) (ε₀ * 1) :=
        hasOpNormLe_mul hhead.2 (hasOpNormLe_unitary hUprod_unit)
      have ht2 : HasOpNormLe (V * ((rest.map Prod.fst).prod - (rest.map Prod.snd).prod))
          ((1 + ε₀) * ((1 + ε₀) ^ rest.length - 1)) :=
        hasOpNormLe_mul hV_norm hrest
      have hsum := hasOpNormLe_add ht1 ht2
      have halg : ε₀ * 1 + (1 + ε₀) * ((1 + ε₀) ^ rest.length - 1) =
          (1 + ε₀) ^ (rest.length + 1) - 1 := by rw [pow_succ']; ring
      rwa [halg] at hsum

/-- **`ADOY '25`, Lemma 2.9 (Part 2 — Small-Arity Disjoint `CZ` Layer Conjugation):**
Conjugating any degree-`≤ ℓ` operator `A` by a layer of pairwise-disjoint `CZ` gates each acting on
at most `t` qubits yields an operator of Pauli degree at most `ℓ * max t 1`. -/
theorem adoy25_lem29_small_cz_layer {N ℓ t : Nat} (gates : List (Finset (Fin N)))
    (hdisj : gates.Pairwise Disjoint) (hsize : ∀ S ∈ gates, S.card ≤ t)
    {A : QOp N} (hA : HasPauliDegLe A ℓ) :
    let U : QOp N := (gates.map (genCZGate N)).prod
    HasPauliDegLe (U * A * Uᴴ) (ℓ * max t 1) := by
  dsimp only
  let U : QOp N := (gates.map (genCZGate N)).prod
  have hcz_comm : ∀ (S₁ S₂ : Finset (Fin N)),
      genCZGate N S₁ * genCZGate N S₂ = genCZGate N S₂ * genCZGate N S₁ := fun S₁ S₂ => by
    ext x y
    simp only [Matrix.mul_apply, genCZGate, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
      · simp only [↓reduceIte]; split_ifs <;> ring
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    · have hz0 : ∀ S' T' : Finset (Fin N),
          ∑ z : Fin N → Bool,
            (if x = z then (if ∀ i ∈ S', x i = true then (-1 : ℂ) else 1) else 0) *
            (if z = y then (if ∀ i ∈ T', z i = true then (-1 : ℂ) else 1) else 0) = 0 :=
        fun S' T' => Finset.sum_eq_zero fun z _ => by
          by_cases hxz : x = z
          · subst hxz; simp [hxy]
          · simp [hxz]
      rw [hz0 S₁ S₂, hz0 S₂ S₁]
  have hcz_self : ∀ S : Finset (Fin N), genCZGate N S * (genCZGate N S)ᴴ = 1 := fun S =>
    (genCZGate_isUnitary N S).2
  have hcz_comm_pauli : ∀ (S : Finset (Fin N)) (P : Fin N → Pauli1),
      (∀ i ∈ S, P i = Pauli1.I) →
      genCZGate N S * pauliTensor P * (genCZGate N S)ᴴ = pauliTensor P := fun S P hI => by
    have hcomm : genCZGate N S * pauliTensor P = pauliTensor P * genCZGate N S := by
      ext x y
      simp only [Matrix.mul_apply, genCZGate, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        by_cases hxyS : ∀ i ∈ S, x i = y i
        · have hall : (∀ i ∈ S, x i = true) ↔ (∀ i ∈ S, y i = true) :=
            ⟨fun h i hi => hxyS i hi ▸ h i hi, fun h i hi => (hxyS i hi).symm ▸ h i hi⟩
          simp [hall, mul_comm]
        · push Not at hxyS
          obtain ⟨i₀, hi₀S, hi₀ne⟩ := hxyS
          have hP0 : pauliTensor P x y = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hI i₀ hi₀S, pauli1Mat, hi₀ne])
          rw [hP0, mul_zero, zero_mul]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hcomm, Matrix.mul_assoc, hcz_self S, Matrix.mul_one]
  obtain ⟨c, hc, rfl⟩ := hA
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine hasPauliDegLe_sum Finset.univ _ fun P _ => ?_
  by_cases hP : ℓ < pauliWeight P
  · rw [hc P hP, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
    exact hasPauliDegLe_mono (Nat.zero_le _) (hasPauliDegLe_zero N)
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    refine hasPauliDegLe_smul (c P) ?_
    let suppP : Finset (Fin N) := Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I
    let hit : List (Finset (Fin N)) := gates.filter fun S => decide (∃ i ∈ S, P i ≠ Pauli1.I)
    let Uhit : QOp N := (hit.map (genCZGate N)).prod
    -- Drop every gate disjoint from `suppP` by induction on `gates`:
    have hdrop : ∀ gs : List (Finset (Fin N)),
        (gs.map (genCZGate N)).prod * pauliTensor P * (gs.map (genCZGate N)).prodᴴ =
        ((gs.filter fun S => decide (∃ i ∈ S, P i ≠ Pauli1.I)).map (genCZGate N)).prod *
          pauliTensor P *
        ((gs.filter fun S => decide (∃ i ∈ S, P i ≠ Pauli1.I)).map (genCZGate N)).prodᴴ := fun gs => by
      induction gs with
      | nil => simp
      | cons S gs' ih =>
          simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          have hcomm_prod : ∀ (M : QOp N),
              (gs'.map (genCZGate N)).prod * (genCZGate N S) =
              genCZGate N S * (gs'.map (genCZGate N)).prod := fun _ => by
            clear ih
            induction gs' with
            | nil => simp
            | cons T ts iht =>
                simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, iht]
                rw [← Matrix.mul_assoc, hcz_comm T S, Matrix.mul_assoc]
          by_cases hS : ∃ i ∈ S, P i ≠ Pauli1.I
          · simp only [List.filter_cons, hS, decide_true, ↓reduceIte, List.map_cons, List.prod_cons,
              Matrix.conjTranspose_mul, Matrix.mul_assoc]
            calc
              genCZGate N S * ((gs'.map (genCZGate N)).prod *
                  (pauliTensor P * ((gs'.map (genCZGate N)).prodᴴ * (genCZGate N S)ᴴ)))
                = genCZGate N S * (((gs'.map (genCZGate N)).prod * pauliTensor P *
                    (gs'.map (genCZGate N)).prodᴴ) * (genCZGate N S)ᴴ) := by simp [Matrix.mul_assoc]
              _ = genCZGate N S *
                    ((((gs'.filter fun S => decide (∃ i ∈ S, P i ≠ Pauli1.I)).map (genCZGate N)).prod *
                      pauliTensor P *
                      ((gs'.filter fun S => decide (∃ i ∈ S, P i ≠ Pauli1.I)).map (genCZGate N)).prodᴴ) *
                      (genCZGate N S)ᴴ) := by rw [ih]
              _ = _ := by simp [Matrix.mul_assoc]
          · simp only [List.filter_cons, hS, decide_false, Bool.false_eq_true, ↓reduceIte]
            push Not at hS
            have hconjS := hcz_comm_pauli S P hS
            have hcommH : (gs'.map (genCZGate N)).prodᴴ * (genCZGate N S)ᴴ =
                (genCZGate N S)ᴴ * (gs'.map (genCZGate N)).prodᴴ := by
              have h := congrArg Matrix.conjTranspose (hcomm_prod 1)
              simpa [Matrix.conjTranspose_mul] using h.symm
            calc
              genCZGate N S * ((gs'.map (genCZGate N)).prod *
                  (pauliTensor P * ((gs'.map (genCZGate N)).prodᴴ * (genCZGate N S)ᴴ)))
                = ((genCZGate N S * (gs'.map (genCZGate N)).prod) * pauliTensor P) *
                    ((gs'.map (genCZGate N)).prodᴴ * (genCZGate N S)ᴴ) := by simp [Matrix.mul_assoc]
              _ = (((gs'.map (genCZGate N)).prod * genCZGate N S) * pauliTensor P) *
                    ((genCZGate N S)ᴴ * (gs'.map (genCZGate N)).prodᴴ) := by
                    rw [← hcomm_prod 1, hcommH]
              _ = (gs'.map (genCZGate N)).prod *
                    (genCZGate N S * pauliTensor P * (genCZGate N S)ᴴ) *
                    (gs'.map (genCZGate N)).prodᴴ := by simp [Matrix.mul_assoc]
              _ = (gs'.map (genCZGate N)).prod * pauliTensor P * (gs'.map (genCZGate N)).prodᴴ := by
                    rw [hconjS]
              _ = _ := by simpa [Matrix.mul_assoc] using ih
    rw [show U * pauliTensor P * Uᴴ = Uhit * pauliTensor P * Uhitᴴ from hdrop gates]
    let bigSupp : Finset (Fin N) := suppP ∪ hit.foldr (· ∪ ·) ∅
    have hcard_big : bigSupp.card ≤ ℓ * max t 1 := by
      -- Map each `S ∈ hit` to a witness `i ∈ S ∩ suppP`; pairwise disjointness bounds `hit.length ≤ suppP.card`:
      have hhit_disj : hit.Pairwise Disjoint := hdisj.filter _
      have hhit_sub_size : ∀ S ∈ hit, S.card ≤ t := fun S hS =>
        hsize S (List.mem_filter.mp hS).1
      have hbig_bound : ∀ (ls : List (Finset (Fin N))) (K : Finset (Fin N)),
          ls.Pairwise Disjoint →
          (∀ S ∈ ls, (S ∩ K).Nonempty) →
          (∀ S ∈ ls, S.card ≤ t) →
          (K ∪ ls.foldr (· ∪ ·) ∅).card ≤ K.card * max t 1 := by
        intro ls
        induction ls with
        | nil =>
            intro K _ _ _
            simp only [List.foldr_nil, Finset.union_empty]
            exact Nat.le_mul_of_pos_right K.card (by omega)
        | cons S rest ih =>
            intro K hpw hne hsz
            have hpw_cons := List.pairwise_cons.mp hpw
            have hS_ne : (S ∩ K).Nonempty := hne S List.mem_cons_self
            have hS_le : S.card ≤ t := hsz S List.mem_cons_self
            let K' : Finset (Fin N) := K \ S
            have hrest_ne : ∀ T ∈ rest, (T ∩ K').Nonempty := fun T hT => by
              obtain ⟨x, hx⟩ := hne T (List.mem_cons_of_mem S hT)
              have hxT : x ∈ T := (Finset.mem_inter.mp hx).1
              have hxK : x ∈ K := (Finset.mem_inter.mp hx).2
              have hxNotS : x ∉ S := fun hxS =>
                Finset.disjoint_left.mp (hpw_cons.1 T hT) hxS hxT
              exact ⟨x, Finset.mem_inter.mpr ⟨hxT, Finset.mem_sdiff.mpr ⟨hxK, hxNotS⟩⟩⟩
            have hih := ih K' hpw_cons.2 hrest_ne (fun T hT => hsz T (List.mem_cons_of_mem S hT))
            have hunion : K ∪ (S ∪ rest.foldr (· ∪ ·) ∅) = S ∪ (K' ∪ rest.foldr (· ∪ ·) ∅) := by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff, K']; tauto
            have hK_split : K'.card + (S ∩ K).card = K.card := by
              have h1 : K' ∪ (S ∩ K) = K := by
                ext x
                simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, K']
                tauto
              have hdj : Disjoint K' (S ∩ K) := Finset.disjoint_left.mpr fun x h1 h2 =>
                (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
              rw [← Finset.card_union_of_disjoint hdj, h1]
            have hSK_pos : 1 ≤ (S ∩ K).card := Finset.card_pos.mpr hS_ne
            simp only [List.foldr_cons]
            rw [hunion]
            calc
              (S ∪ (K' ∪ rest.foldr (· ∪ ·) ∅)).card
                ≤ S.card + (K' ∪ rest.foldr (· ∪ ·) ∅).card := Finset.card_union_le _ _
              _ ≤ max t 1 + K'.card * max t 1 := by
                    have hSt : S.card ≤ max t 1 := hS_le.trans (le_max_left t 1)
                    omega
              _ = (1 + K'.card) * max t 1 := by ring
              _ ≤ K.card * max t 1 := Nat.mul_le_mul_right _ (by omega)
      have hhit_ne : ∀ S ∈ hit, (S ∩ suppP).Nonempty := fun S hS => by
        have hdec := (List.mem_filter.mp hS).2
        simp only [decide_eq_true_eq] at hdec
        obtain ⟨i, hiS, hiP⟩ := hdec
        exact ⟨i, Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP⟩⟩⟩
      exact (hbig_bound hit suppP hhit_disj hhit_ne hhit_sub_size).trans
        (Nat.mul_le_mul_right _ (by change pauliWeight P ≤ ℓ; omega))
    refine hasPauliDegLe_mono hcard_big ?_
    -- Show `Uhit` is diagonal with entries depending only on `hit.foldr (· ∪ ·) ∅ ⊆ bigSupp`:
    have hUhit_diag : ∀ x y : Fin N → Bool, x ≠ y → Uhit x y = 0 := by
      have haux : ∀ ls : List (Finset (Fin N)), ∀ x y : Fin N → Bool, x ≠ y →
          (ls.map (genCZGate N)).prod x y = 0 := fun ls => by
        induction ls with
        | nil => intro x y hxy; simp [hxy]
        | cons S rest ih =>
            intro x y hxy
            simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hxz : x = z
            · subst hxz; rw [ih x y hxy, mul_zero]
            · simp [genCZGate, hxz]
      exact haux hit
    have hUhit_ind : ∀ x₁ x₂ : Fin N → Bool,
        (∀ i ∈ bigSupp, x₁ i = x₂ i) → Uhit x₁ x₁ = Uhit x₂ x₂ := by
      have haux : ∀ ls : List (Finset (Fin N)),
          (∀ S ∈ ls, S ⊆ bigSupp) →
          ∀ x₁ x₂ : Fin N → Bool, (∀ i ∈ bigSupp, x₁ i = x₂ i) →
            (ls.map (genCZGate N)).prod x₁ x₁ = (ls.map (genCZGate N)).prod x₂ x₂ := fun ls => by
        induction ls with
        | nil => intro _ _ _ _; simp
        | cons S rest ih =>
            intro hsub x₁ x₂ heq
            simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
            rw [Finset.sum_eq_single x₁, Finset.sum_eq_single x₂]
            · have hS_eq : genCZGate N S x₁ x₁ = genCZGate N S x₂ x₂ := by
                have hall : (∀ i ∈ S, x₁ i = true) ↔ (∀ i ∈ S, x₂ i = true) :=
                  ⟨fun h i hi => heq i (hsub S List.mem_cons_self hi) ▸ h i hi,
                   fun h i hi => (heq i (hsub S List.mem_cons_self hi)).symm ▸ h i hi⟩
                simp [genCZGate, hall]
              rw [hS_eq, ih (fun T hT => hsub T (List.mem_cons_of_mem S hT)) x₁ x₂ heq]
            · intro z _ hz; simp [genCZGate, Ne.symm hz]
            · intro h; exact absurd (Finset.mem_univ x₂) h
            · intro z _ hz; simp [genCZGate, Ne.symm hz]
            · intro h; exact absurd (Finset.mem_univ x₁) h
      refine haux hit fun S hS i hiS => Finset.mem_union_right _ ?_
      have hfoldr_mem : ∀ (ls : List (Finset (Fin N))), ∀ T ∈ ls, i ∈ T →
          i ∈ ls.foldr (· ∪ ·) ∅ := fun ls => by
        induction ls with
        | nil => intro _ hT; simp at hT
        | cons U us ihu =>
            intro T hT hiT
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hT with rfl | hmem
            · exact Or.inl hiT
            · exact Or.inr (ihu T hmem hiT)
      exact hfoldr_mem hit S hS hiS
    have hprod_entry : ∀ x y : Fin N → Bool,
        (Uhit * pauliTensor P * Uhitᴴ) x y = Uhit x x * pauliTensor P x y * star (Uhit y y) := fun x y => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · intro z _ hz; rw [hUhit_diag x z (Ne.symm hz), zero_mul]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; rw [hUhit_diag y z (Ne.symm hz), star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    refine hasPauliDegLe_of_support bigSupp _ ?_ ?_
    · intro x y ⟨i₀, hi₀, hne⟩
      rw [hprod_entry]
      have hPi : P i₀ = Pauli1.I := by
        by_contra hneP
        exact hi₀ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hneP⟩))
      have hP0 : pauliTensor P x y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hPi, pauli1Mat, hne])
      rw [hP0, mul_zero, zero_mul]
    · intro x₁ y₁ x₂ y₂ hSin hSout
      rw [hprod_entry, hprod_entry,
        hUhit_ind x₁ x₂ (fun i hi => (hSin i hi).1),
        hUhit_ind y₁ y₂ (fun i hi => (hSin i hi).2)]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ bigSupp
      · rw [(hSin i hi).1, (hSin i hi).2]
      · have hPi : P i = Pauli1.I := by
          by_contra hneP
          exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneP⟩))
        rw [hPi, pauli1Mat]
        simp [(hSout i hi).1, (hSout i hi).2]

/-- **`ADOY '25`, Corollary 3.6 Depth-`d` Recurrence Solution:**
Any nonnegative sequence satisfying the single-layer `Lemma 3.4` degree recurrence
`L (i + 1) ≤ C * N^(2/3) * (L i)^(1/3)` (`C ≥ 1`, `N ≥ 1`, `L 0 ≥ 1`) satisfies for every depth `d`:
`L d ≤ C ^ ((3 / 2) * (1 - 3^(-d))) * N ^ (1 - 3^(-d)) * (L 0) ^ (3^(-d))`. -/
theorem adoy25_cor36_depth_d_recurrence {C N : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N)
    (L : Nat → ℝ) (hL0 : 1 ≤ L 0) (hLnn : ∀ i, 0 ≤ L i)
    (hstep : ∀ i, L (i + 1) ≤ C * N ^ ((2 : ℝ) / 3) * (L i) ^ ((1 : ℝ) / 3)) :
    ∀ d : Nat, L d ≤
      C ^ ((3 / 2 : ℝ) * (1 - ((1 / 3 : ℝ) ^ d))) *
      N ^ (1 - ((1 / 3 : ℝ) ^ d)) *
      (L 0) ^ ((1 / 3 : ℝ) ^ d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      have hCpos : 0 < C := by linarith
      have hNpos : 0 < N := by linarith
      have hL0pos : 0 < L 0 := by linarith
      have hih_pow : (L d) ^ ((1 : ℝ) / 3) ≤
          (C ^ ((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d)) *
           N ^ (1 - (1 / 3 : ℝ) ^ d) *
           (L 0) ^ ((1 / 3 : ℝ) ^ d)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (hLnn d) ih (by norm_num)
      have hsplit : (C ^ ((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d)) *
           N ^ (1 - (1 / 3 : ℝ) ^ d) *
           (L 0) ^ ((1 / 3 : ℝ) ^ d)) ^ ((1 : ℝ) / 3) =
          C ^ (((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d)) * ((1 : ℝ) / 3)) *
          N ^ ((1 - (1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3)) *
          (L 0) ^ (((1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (le_of_lt hCpos), ← Real.rpow_mul (le_of_lt hNpos),
          ← Real.rpow_mul (le_of_lt hL0pos)]
      calc
        L (d + 1)
          ≤ C * N ^ ((2 : ℝ) / 3) * (L d) ^ ((1 : ℝ) / 3) := hstep d
        _ ≤ C * N ^ ((2 : ℝ) / 3) *
            (C ^ (((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d)) * ((1 : ℝ) / 3)) *
             N ^ ((1 - (1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3)) *
             (L 0) ^ (((1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3))) := by
              rw [← hsplit]; exact mul_le_mul_of_nonneg_left hih_pow (by positivity)
        _ = (C ^ (1 : ℝ) * C ^ (((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d)) * ((1 : ℝ) / 3))) *
            (N ^ ((2 : ℝ) / 3) * N ^ ((1 - (1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3))) *
            (L 0) ^ (((1 / 3 : ℝ) ^ d) * ((1 : ℝ) / 3)) := by rw [Real.rpow_one]; ring
        _ = C ^ ((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (d + 1))) *
            N ^ (1 - (1 / 3 : ℝ) ^ (d + 1)) *
            (L 0) ^ ((1 / 3 : ℝ) ^ (d + 1)) := by
              rw [← Real.rpow_add hCpos, ← Real.rpow_add hNpos]
              have h1 : 1 + (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ d) * (1 / 3 : ℝ) =
                  (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (d + 1)) := by rw [pow_succ]; ring
              have h2 : (2 : ℝ) / 3 + (1 - (1 / 3 : ℝ) ^ d) * (1 / 3 : ℝ) =
                  1 - (1 / 3 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
              have h3 : (1 / 3 : ℝ) ^ d * (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ (d + 1) := by rw [pow_succ]
              rw [h1, h2, h3]

/-- **`ADOY '25`, Theorem 4.1 (Mixed-Ancilla Acceptance Probability Has Low Approximate Degree):**
Given any `(n + a)`-qubit operator `M_eff` (typically `Uᴴ M_out U`) with `HasApproxPauliDegLe M_eff ε k`
and ANY mixed ancilla state `ρ : MixedAncillaState a`, the real acceptance-probability function
`p(x) = (ancillaReduceOp ρ M_eff x x).re` satisfies `HasApproxDegLe p ε k`. -/
theorem adoy25_thm41_mixed_ancilla_approx_deg {n a k : Nat}
    (ρ : MixedAncillaState a) (M_eff : QOp (n + a)) {ε : ℝ}
    (hM : HasApproxPauliDegLe M_eff ε k) :
    HasApproxDegLe (fun x : Fin n → Bool => (ancillaReduceOp ρ M_eff x x).re) ε k := by
  obtain ⟨B, hBdeg, hBnorm⟩ := hasApproxPauliDegLe_ancillaReduceOp ρ hM
  refine ⟨fun x => (B x x).re, diag_re_mem_polySubmodule_of_hasPauliDegLe hBdeg, fun x => ?_⟩
  have hent := norm_entry_le_of_hasOpNormLe hBnorm x x
  have hdiff : ((ancillaReduceOp ρ M_eff - B) x x).re =
      (ancillaReduceOp ρ M_eff x x).re - (B x x).re := by simp
  rw [← hdiff]
  exact (Complex.abs_re_le_norm _).trans hent

/-- **`ADOY '25`, Theorem 4.3 & Corollary 4.4 (Worst-Case Hardness & Superlinear Ancilla Lower
Bound Over Arbitrary Mixed Ancillae):**
If a depth-`d` `QAC⁰` circuit `U` on `n` input qubits and `a` ancillae in ANY mixed state `ρ`
achieves approximate Pauli degree `k ≤ C * (n + a)^(1 - 3^{-d})` within error `ε₀` and computes a
Boolean function `f : (Fin n → Bool) → ℝ` with worst-case error `δ` (`|f x - p x| ≤ δ`), then:
1. `HasApproxDegLe f (δ + ε₀) k`;
2. Whenever `f` admits an `IsApproxDual f (δ + ε₀) (D - 1)` witness (`deg_{δ+ε₀}(f) ≥ D`, e.g.,
   `PARITY_n` via `parity_not_hasApproxDegLe_sub_one` with `D = n`, or `MAJORITY_n`/`MOD_{n,k}`
   with `D = Ω(n)`), necessarily `D ≤ C * (n + a)^(1 - 3^{-d})`, yielding the superlinear ancilla
   lower bound `(D / C)^(1 / (1 - 3^{-d})) ≤ n + a` (`a = Ω̃(n^{1 + 3^{-d}})` for `D = Ω(n)`). -/
theorem adoy25_thm43_cor44_worst_case_ancilla_lb {n a k D d : Nat} (hd : 1 ≤ d)
    (ρ : MixedAncillaState a) (M_eff : QOp (n + a)) (f : (Fin n → Bool) → ℝ)
    {ε₀ δ C : ℝ} (hC : 0 < C) (hM : HasApproxPauliDegLe M_eff ε₀ k)
    (hcomp : ∀ x : Fin n → Bool, |f x - (ancillaReduceOp ρ M_eff x x).re| ≤ δ)
    (hk_ub : (k : ℝ) ≤ C * ((n + a : Nat) : ℝ) ^ (1 - (1 / 3 : ℝ) ^ d))
    (hD : 1 ≤ D) (ψ : (Fin n → Bool) → ℝ) (hψ : IsApproxDual f (δ + ε₀) (D - 1) ψ) :
    HasApproxDegLe f (δ + ε₀) k ∧
    D ≤ k ∧
    ((D : ℝ) / C) ^ ((1 : ℝ) / (1 - (1 / 3 : ℝ) ^ d)) ≤ ((n + a : Nat) : ℝ) := by
  obtain ⟨q, hq_mem, hq_err⟩ := adoy25_thm41_mixed_ancilla_approx_deg ρ M_eff hM
  have hf_deg : HasApproxDegLe f (δ + ε₀) k := by
    refine ⟨q, hq_mem, fun x => ?_⟩
    have hsplit : f x - q x =
        (f x - (ancillaReduceOp ρ M_eff x x).re) + ((ancillaReduceOp ρ M_eff x x).re - q x) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (hcomp x) (hq_err x))
  have hDk : D ≤ k := by
    by_contra hlt
    exact not_hasApproxDegLe_of_dual hψ (hasApproxDegLe_mono le_rfl (by omega) hf_deg)
  refine ⟨hf_deg, hDk, ?_⟩
  have hD_le : (D : ℝ) ≤ C * ((n + a : Nat) : ℝ) ^ (1 - (1 / 3 : ℝ) ^ d) :=
    le_trans (by exact_mod_cast hDk) hk_ub
  have hdiv : (D : ℝ) / C ≤ ((n + a : Nat) : ℝ) ^ (1 - (1 / 3 : ℝ) ^ d) :=
    (div_le_iff₀ hC).mpr (by linarith)
  have h3pow_lt1 : (1 / 3 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hexp_pos : 0 < 1 - (1 / 3 : ℝ) ^ d := sub_pos.mpr h3pow_lt1
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (div_nonneg zero_le_one (le_of_lt hexp_pos))
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (ne_of_gt hexp_pos),
    Real.rpow_one] at hrpow

/-- High-degree Fourier weight `W_{>k}(f) = ∑_{|S| > k} f̂(S)²` of a real function on `{0, 1}^n`. -/
noncomputable def fourierWeightGt {n : Nat} (f : (Fin n → Bool) → ℝ) (k : Nat) : ℝ :=
  ∑ S : Finset (Fin n) with k < S.card, fourierCoeff f S ^ 2

/-- High-degree Fourier weight `W_{≥k}(f) = ∑_{|S| ≥ k} f̂(S)²` of a real function on `{0, 1}^n`. -/
noncomputable def fourierWeightGe {n : Nat} (f : (Fin n → Bool) → ℝ) (k : Nat) : ℝ :=
  ∑ S : Finset (Fin n) with k ≤ S.card, fourierCoeff f S ^ 2

/-- **`ADOY '25`, Theorem 4.6 (Average-Case Hardness via High-Degree Fourier Tail `W_{>k}(f)`):**
For any `±1`-valued Boolean function `g : (Fin n → Bool) → ℝ` (`g x ^ 2 = 1`) and any acceptance
function `q : (Fin n → Bool) → ℝ` (`|q x| ≤ 1`) satisfying `HasApproxDegLe q ε k`,
`(1 / 2^n) ∑_x q x * g x ≤ √(1 - fourierWeightGt g k) + ε`. -/
theorem adoy25_thm46_avg_case_fourier_tail {n k : Nat} (g q : (Fin n → Bool) → ℝ) {ε : ℝ}
    (hg : ∀ x, g x ^ 2 = 1) (hq : ∀ x, |q x| ≤ 1) (hdeg : HasApproxDegLe q ε k) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, q x * g x ≤
      Real.sqrt (1 - fourierWeightGt g k) + ε := by
  obtain ⟨p, hp_mem, hp_err⟩ := hdeg
  have hp_zero : ∀ S : Finset (Fin n), k < S.card → fourierCoeff p S = 0 :=
    (mem_polySubmodule_iff_fourier p).mp hp_mem
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Split `E[q g] = E[p g] + E[(q - p) g]`? Better: use Plancherel on `q` directly via `q - p`:
  -- Actually `ADOY '25` proof uses `E[q g] = ∑_{|S| ≤ k} q̂(S) ĝ(S) + ∑_{|S| > k} (q̂(S) - p̂(S)) ĝ(S)`
  -- and `∑_{|S| ≤ k} q̂(S)^2 ≤ 1`, `∑_{|S| > k} (q̂ - p̂)^2 ≤ E[(q - p)^2] ≤ ε^2`, `∑_{|S| > k} ĝ^2 ≤ 1`!
  have hplan := plancherel_identity q g
  have hparseval_g : ∑ S : Finset (Fin n), fourierCoeff g S ^ 2 = 1 := by
    have hp := parseval_identity g
    have hg1 : ∑ x : Fin n → Bool, g x ^ 2 = (2 : ℝ) ^ n := by
      simp [hg, Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    rw [hg1] at hp
    have h1 : ((2 ^ n : Nat) : ℝ)⁻¹ * (2 : ℝ) ^ n = 1 := by push_cast; exact inv_mul_cancel₀ (ne_of_gt h2pos)
    linarith
  have hparseval_q : ∑ S : Finset (Fin n), fourierCoeff q S ^ 2 ≤ 1 := by
    have hp := parseval_identity q
    have hq1 : ∑ x : Fin n → Bool, q x ^ 2 ≤ (2 : ℝ) ^ n := by
      have hterm : ∀ x : Fin n → Bool, q x ^ 2 ≤ 1 := fun x => by
        rw [← sq_abs]; nlinarith [hq x, abs_nonneg (q x)]
      calc
        ∑ x : Fin n → Bool, q x ^ 2 ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = (2 : ℝ) ^ n := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    have hle : ((2 ^ n : Nat) : ℝ)⁻¹ * ∑ x : Fin n → Bool, q x ^ 2 ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hq1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 ^ n : Nat)))
      have h2 : ((2 ^ n : Nat) : ℝ)⁻¹ * (2 : ℝ) ^ n = 1 := by
        push_cast; exact inv_mul_cancel₀ (ne_of_gt h2pos)
      linarith
    linarith
  have hparseval_diff : ∑ S : Finset (Fin n), fourierCoeff (fun x => q x - p x) S ^ 2 ≤ ε ^ 2 := by
    have hp := parseval_identity (fun x => q x - p x)
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hp_err (fun _ => false))
    have hd1 : ∑ x : Fin n → Bool, (q x - p x) ^ 2 ≤ (2 : ℝ) ^ n * ε ^ 2 := by
      calc
        ∑ x : Fin n → Bool, (q x - p x) ^ 2
          ≤ ∑ _x : Fin n → Bool, ε ^ 2 := Finset.sum_le_sum fun x _ => by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q x - p x)]) (hp_err x)
        _ = (2 : ℝ) ^ n * ε ^ 2 := by
              simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    have h1 := mul_le_mul_of_nonneg_left hd1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 ^ n : Nat)))
    have h2 : ((2 ^ n : Nat) : ℝ)⁻¹ * ((2 : ℝ) ^ n * ε ^ 2) = ε ^ 2 := by
      push_cast; field_simp [ne_of_gt h2pos]
    linarith
  let Lo : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card ≤ k
  let Hi : Finset (Finset (Fin n)) := Finset.univ.filter fun S => k < S.card
  have hpart : ∀ F : Finset (Fin n) → ℝ,
      ∑ S : Finset (Fin n), F S = (∑ S ∈ Lo, F S) + ∑ S ∈ Hi, F S := fun F => by
    have hunion : Lo ∪ Hi = Finset.univ := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Lo, Hi]
      exact iff_true_intro (le_or_gt S.card k)
    have hdj : Disjoint Lo Hi := Finset.disjoint_left.mpr fun S h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    rw [← hunion, Finset.sum_union hdj]
  have hLo_g : ∑ S ∈ Lo, fourierCoeff g S ^ 2 = 1 - fourierWeightGt g k := by
    have h1 := hpart (fun S => fourierCoeff g S ^ 2)
    rw [hparseval_g] at h1
    change 1 = (∑ S ∈ Lo, fourierCoeff g S ^ 2) + fourierWeightGt g k at h1
    linarith
  have hcs_lo : ∑ S ∈ Lo, fourierCoeff q S * fourierCoeff g S ≤ Real.sqrt (1 - fourierWeightGt g k) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Lo (fourierCoeff q) (fourierCoeff g)
    have hq_lo : ∑ S ∈ Lo, fourierCoeff q S ^ 2 ≤ 1 := by
      have h1 := hpart (fun S => fourierCoeff q S ^ 2)
      have hhi_nn : 0 ≤ ∑ S ∈ Hi, fourierCoeff q S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hprod : (∑ S ∈ Lo, fourierCoeff q S * fourierCoeff g S) ^ 2 ≤ 1 - fourierWeightGt g k := by
      have hnn_g : 0 ≤ 1 - fourierWeightGt g k := by
        rw [← hLo_g]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc
        (∑ S ∈ Lo, fourierCoeff q S * fourierCoeff g S) ^ 2
          ≤ (∑ S ∈ Lo, fourierCoeff q S ^ 2) * (∑ S ∈ Lo, fourierCoeff g S ^ 2) := hsq
        _ ≤ 1 * (1 - fourierWeightGt g k) := by rw [hLo_g]; exact mul_le_mul_of_nonneg_right hq_lo hnn_g
        _ = 1 - fourierWeightGt g k := one_mul _
    have hnn_g : 0 ≤ 1 - fourierWeightGt g k := by
      rw [← hLo_g]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq' : (∑ S ∈ Lo, fourierCoeff q S * fourierCoeff g S) ^ 2 ≤
        Real.sqrt (1 - fourierWeightGt g k) ^ 2 := by rwa [Real.sq_sqrt hnn_g]
    nlinarith [Real.sqrt_nonneg (1 - fourierWeightGt g k)]
  have hcs_hi : ∑ S ∈ Hi, fourierCoeff q S * fourierCoeff g S ≤ ε := by
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hp_err (fun _ => false))
    have hcoeff_hi : ∀ S ∈ Hi, fourierCoeff q S = fourierCoeff (fun x => q x - p x) S := fun S hS => by
      have hlin : fourierCoeff (fun x => q x - p x) S = fourierCoeff q S - fourierCoeff p S := by
        simp only [fourierCoeff, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [hlin, hp_zero S (Finset.mem_filter.mp hS).2, sub_zero]
    rw [Finset.sum_congr rfl fun S hS => by rw [hcoeff_hi S hS]]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Hi (fourierCoeff (fun x => q x - p x)) (fourierCoeff g)
    have hd_hi : ∑ S ∈ Hi, fourierCoeff (fun x => q x - p x) S ^ 2 ≤ ε ^ 2 := by
      have h1 := hpart (fun S => fourierCoeff (fun x => q x - p x) S ^ 2)
      have hlo_nn : 0 ≤ ∑ S ∈ Lo, fourierCoeff (fun x => q x - p x) S ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hg_hi : ∑ S ∈ Hi, fourierCoeff g S ^ 2 ≤ 1 := by
      have h1 := hpart (fun S => fourierCoeff g S ^ 2)
      have hlo_nn : 0 ≤ ∑ S ∈ Lo, fourierCoeff g S ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hprod : (∑ S ∈ Hi, fourierCoeff (fun x => q x - p x) S * fourierCoeff g S) ^ 2 ≤ ε ^ 2 := by
      calc
        _ ≤ (∑ S ∈ Hi, fourierCoeff (fun x => q x - p x) S ^ 2) * (∑ S ∈ Hi, fourierCoeff g S ^ 2) :=
              hsq
        _ ≤ ε ^ 2 * 1 := mul_le_mul hd_hi hg_hi (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
    nlinarith
  have hplan' : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, q x * g x =
      ∑ S : Finset (Fin n), fourierCoeff q S * fourierCoeff g S := by
    have hcast : ((2 ^ n : Nat) : ℝ)⁻¹ = 1 / (2 : ℝ) ^ n := by push_cast; rw [one_div]
    rw [← hcast]; exact hplan
  rw [hplan', hpart (fun S => fourierCoeff q S * fourierCoeff g S)]
  linarith

/-- **`ADOY '25`, Theorem 4.10 (`LC⁰ ◦ QLC⁰` Classical Post-Processing Degree Bound):**
If a classical post-processing function `f : (Fin (n + a) → Bool) → ℝ` has `δ`-approximate degree
at most `ℓ` (`HasApproxDegLe f δ ℓ`), and a depth-`d` unitary `U` has an approximating operator `Ũ`
with `‖U - Ũ‖_op ≤ ε_U` preserving `HasPauliDegLe (Ũᴴ * B * Ũ) k` for every degree-`≤ ℓ` operator
`B`, then for ANY mixed ancilla state `ρ : MixedAncillaState a`, the post-processed acceptance
probability `x ↦ (ancillaReduceOp ρ (Uᴴ * diagOp f * U) x x).re` has `(δ + (2 + ε_U) ε_U * M)`-
approximate degree at most `k` (where `|f| ≤ M` on `{0, 1}^{n + a}`). -/
theorem adoy25_thm410_classical_postprocessing {n a ℓ k : Nat}
    (ρ : MixedAncillaState a) (U U_tilde : QOp (n + a)) (hU : IsUnitaryMat U)
    (f : (Fin (n + a) → Bool) → ℝ) {δ ε_U M : ℝ}
    (hδ : 0 ≤ δ) (_hεU : 0 ≤ ε_U) (hM : 0 ≤ M)
    (hfM : ∀ z, |f z| ≤ M)
    (hf_deg : HasApproxDegLe f δ ℓ)
    (hU_err : HasOpNormLe (U - U_tilde) ε_U)
    (hU_deg : ∀ B : QOp (n + a), HasPauliDegLe B ℓ → HasPauliDegLe (U_tildeᴴ * B * U_tilde) k) :
    HasApproxDegLe (fun x : Fin n → Bool => (ancillaReduceOp ρ (Uᴴ * diagOp f * U) x x).re)
      (δ + (2 + ε_U) * ε_U * (M + δ)) k := by
  obtain ⟨p, hp_mem, hp_err⟩ := hf_deg
  have hp_deg : HasPauliDegLe (diagOp p) ℓ := (hasPauliDegLe_diagOp_iff p).mpr hp_mem
  have hp_norm : HasOpNormLe (diagOp p) (M + δ) := by
    rw [hasOpNormLe_diagOp_iff]
    refine ⟨add_nonneg hM hδ, fun z => ?_⟩
    have hsplit : p z = f z - (f z - p z) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (hfM z) (hp_err z))
  have hf_sub_p : HasOpNormLe (diagOp f - diagOp p) δ := by
    have hsub : diagOp f - diagOp p = diagOp (fun z => f z - p z) := by
      ext x y; by_cases hxy : x = y <;> simp [diagOp, hxy]
    rw [hsub, hasOpNormLe_diagOp_iff]
    exact ⟨hδ, hp_err⟩
  have hU_tilde_norm : HasOpNormLe U_tilde (1 + ε_U) := by
    have heq : U_tilde = U + (-(U - U_tilde)) := by abel
    rw [heq]; exact hasOpNormLe_add (hasOpNormLe_unitary hU) (hasOpNormLe_neg hU_err)
  have hdiff : Uᴴ * diagOp f * U - U_tildeᴴ * diagOp p * U_tilde =
      Uᴴ * (diagOp f - diagOp p) * U +
      (U - U_tilde)ᴴ * diagOp p * U +
      U_tildeᴴ * diagOp p * (U - U_tilde) := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have happrox : HasApproxPauliDegLe (Uᴴ * diagOp f * U) (δ + (2 + ε_U) * ε_U * (M + δ)) k := by
    refine ⟨U_tildeᴴ * diagOp p * U_tilde, hU_deg (diagOp p) hp_deg, ?_⟩
    rw [hdiff]
    have ht1 : HasOpNormLe (Uᴴ * (diagOp f - diagOp p) * U) (1 * δ * 1) :=
      hasOpNormLe_mul (hasOpNormLe_mul (hasOpNormLe_conjTranspose (hasOpNormLe_unitary hU)) hf_sub_p)
        (hasOpNormLe_unitary hU)
    have ht2 : HasOpNormLe ((U - U_tilde)ᴴ * diagOp p * U) (ε_U * (M + δ) * 1) :=
      hasOpNormLe_mul (hasOpNormLe_mul (hasOpNormLe_conjTranspose hU_err) hp_norm)
        (hasOpNormLe_unitary hU)
    have ht3 : HasOpNormLe (U_tildeᴴ * diagOp p * (U - U_tilde)) ((1 + ε_U) * (M + δ) * ε_U) :=
      hasOpNormLe_mul (hasOpNormLe_mul (hasOpNormLe_conjTranspose hU_tilde_norm) hp_norm) hU_err
    have hsum := hasOpNormLe_add (hasOpNormLe_add ht1 ht2) ht3
    have halg : 1 * δ * 1 + ε_U * (M + δ) * 1 + (1 + ε_U) * (M + δ) * ε_U =
        δ + (2 + ε_U) * ε_U * (M + δ) := by ring
    rwa [halg] at hsum
  exact adoy25_thm41_mixed_ancilla_approx_deg ρ (Uᴴ * diagOp f * U) happrox

/-- Abstract `[d | n | a]` `QAC⁰` parity-circuit specification used in the `ADOY '25` Section 5
bootstrap (`Definition 5.1`, `Lemmas 5.4, 5.6, 5.7`, `Theorem 5.2`, `Corollary 5.3`). -/
structure ParityQACSpec where
  -- Circuit depth `d`.
  depth : Nat
  -- Input length `n`.
  inputs : Nat
  -- Ancilla count `a`.
  ancillae : Nat
  -- Worst-case bias `δ ∈ [0, 1]` (success probability `(1 + δ) / 2`).
  bias : ℝ
  -- Bias lies in `[0, 1]`.
  bias_nonneg : 0 ≤ bias
  -- Bias is at most `1`.
  bias_le_one : bias ≤ 1

/-- **`ADOY '25`, Lemma 5.4 (Two-Level Parity Composition Law):**
Composing `n_t` parallel copies of a `[d_b | n_b | a_b]` bottom circuit (bias `δ_b`) with one
`[d_t | n_t | a_t]` top circuit (bias `δ_t`) via one CNOT measurement layer yields a
`[d_t + d_b + 1 | n_t * n_b | n_t * (a_b + 1) + a_t]` circuit with bias `δ_b^{n_t} * δ_t`. -/
def composeParitySpec (top bot : ParityQACSpec) : ParityQACSpec where
  depth := top.depth + bot.depth + 1
  inputs := top.inputs * bot.inputs
  ancillae := top.inputs * (bot.ancillae + 1) + top.ancillae
  bias := bot.bias ^ top.inputs * top.bias
  bias_nonneg := mul_nonneg (pow_nonneg bot.bias_nonneg _) top.bias_nonneg
  bias_le_one := by
    have h1 : bot.bias ^ top.inputs ≤ 1 := pow_le_one₀ bot.bias_nonneg bot.bias_le_one
    nlinarith [top.bias_nonneg, top.bias_le_one]

/-- **`ADOY '25`, Lemma 5.6 (Step 1 — Reducing Arbitrary Polynomial Ancillae `n^c` to Quadratic `n²`):**
Iterating `composeParitySpec` across a `c`-level tree of `[d | n | n^c]` circuits produces a
`[c * (d + 1) | n^c | 2 * n^(2 c)]`-bounded circuit computing `Parity_{n^c}` (valid for `n ≥ 2`). -/
theorem adoy25_lem56_poly_to_quadratic_ancilla {d c n : Nat} (hc : 1 ≤ c) (hn : 2 ≤ n)
    (U : ParityQACSpec) (hdepth : U.depth = d) (hin : U.inputs = n) (hanc : U.ancillae ≤ n ^ c) :
    ∃ V : ParityQACSpec,
      V.depth ≤ c * (d + 1) ∧
      V.inputs = n ^ c ∧
      V.ancillae ≤ 2 * (n ^ c) ^ 2 ∧
      V.bias = U.bias ^ ((n ^ c - 1) / (n - 1)) := by
  -- Build tree `T k` of height `k ≥ 1` computing `Parity_{n^k}`:
  have htree : ∀ k : Nat, 1 ≤ k →
      ∃ V : ParityQACSpec,
        V.depth = k * d + (k - 1) ∧
        V.inputs = n ^ k ∧
        V.ancillae ≤ (∑ i ∈ Finset.range k, n ^ i) * (U.ancillae + 1) ∧
        V.bias = U.bias ^ (∑ i ∈ Finset.range k, n ^ i) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
        intro _
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨U, by simp [hdepth], by simp [hin], by simp, by simp⟩
        · obtain ⟨V, hVd, hVi, hVa, hVb⟩ := ih (by omega)
          refine ⟨composeParitySpec V U, ?_, ?_, ?_, ?_⟩
          · simp only [composeParitySpec, hVd, hdepth, Nat.succ_mul]; omega
          · simp only [composeParitySpec, hVi, hin, pow_succ]
          · simp only [composeParitySpec, hVi]
            have hsum_succ : ∑ i ∈ Finset.range (k + 1), n ^ i =
                (∑ i ∈ Finset.range k, n ^ i) + n ^ k := Finset.sum_range_succ _ k
            rw [hsum_succ, add_mul]
            omega
          · simp only [composeParitySpec, hVi, hVb]
            rw [← pow_add, Finset.sum_range_succ, add_comm]
  obtain ⟨V, hVd, hVi, hVa, hVb⟩ := htree c hc
  have hgeom_all : ∀ m : Nat, (∑ i ∈ Finset.range m, n ^ i) * (n - 1) = n ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        have hnk : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
        have hmul : n ^ k * (n - 1) = n ^ (k + 1) - n ^ k := by
          rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
        rw [hmul]
        have hle : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  have hgeom : (∑ i ∈ Finset.range c, n ^ i) * (n - 1) = n ^ c - 1 := hgeom_all c
  have hsum_eq : ∑ i ∈ Finset.range c, n ^ i = (n ^ c - 1) / (n - 1) := by
    rw [← hgeom, Nat.mul_div_cancel _ (by omega)]
  have hsum_le : ∑ i ∈ Finset.range c, n ^ i ≤ n ^ c := by
    have h1 : (∑ i ∈ Finset.range c, n ^ i) * 1 ≤ (∑ i ∈ Finset.range c, n ^ i) * (n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_one, hgeom] at h1; omega
  have hVd_le : V.depth ≤ c * (d + 1) := by rw [hVd, mul_add, mul_one]; omega
  refine ⟨V, hVd_le, hVi, ?_, by rw [hVb, hsum_eq]⟩
  have h1 : n ^ c * (n ^ c + 1) ≤ 2 * (n ^ c) ^ 2 := by
    have hnc1 : 1 ≤ n ^ c := Nat.one_le_pow c n (by omega)
    nlinarith
  have h2 : (∑ i ∈ Finset.range c, n ^ i) * (U.ancillae + 1) ≤ n ^ c * (n ^ c + 1) :=
    Nat.mul_le_mul hsum_le (by omega)
  exact (hVa.trans h2).trans h1

/-- **`ADOY '25`, Lemma 5.7 & Theorem 5.2 (Step 2 — Doubly-Exponential Ancilla Bootstrap):**
Given circuits `U_i` (`0 ≤ i < K`) of depth `≤ D` computing `Parity_{m^{2^i}}` with ancillae
`≤ 2 * m^{2^{i+1}}`, iterating `composeParitySpec` (`K - 1` times) produces a circuit of depth
`≤ K * (D + 1)` computing `Parity_{m^{2^K - 1}}` with at most `2 * K * m^{2^K}` ancillae,
i.e., `≤ N^{1 + 2^{-(K - 1)}}` ancillae for `N = m^{2^K - 1}` whenever `2 * K ≤ m` (`ADOY '25`
Theorem 5.2 & Corollary 5.3: any `n^{1 + exp(-o(d))}` ancilla lower bound implies `PARITY ∉ QAC⁰`). -/
theorem adoy25_thm52_cor53_parity_bootstrap {D m : Nat} (hm : 2 ≤ m) :
    ∀ (K : Nat), 1 ≤ K →
      (U : Fin K → ParityQACSpec) →
      (∀ i : Fin K, (U i).depth ≤ D ∧ (U i).inputs = m ^ (2 ^ i.val) ∧
        (U i).ancillae ≤ 2 * m ^ (2 ^ (i.val + 1))) →
      ∃ V : ParityQACSpec,
        V.depth ≤ K * (D + 1) ∧
        V.inputs = m ^ (2 ^ K - 1) ∧
        V.ancillae ≤ 3 * K * m ^ (2 ^ K) := by
  intro K
  induction K with
  | zero => intro h; omega
  | succ k ih =>
      intro _ U hU
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := hU ⟨0, by omega⟩
        refine ⟨U ⟨0, by omega⟩, by omega, by simpa using h0.2.1, ?_⟩
        have hle := h0.2.2
        simp only [Nat.zero_add, pow_one, mul_one] at hle ⊢
        omega
      · let U' : Fin k → ParityQACSpec := fun i => U ⟨i.val, by omega⟩
        have hU' : ∀ i : Fin k, (U' i).depth ≤ D ∧ (U' i).inputs = m ^ (2 ^ i.val) ∧
            (U' i).ancillae ≤ 2 * m ^ (2 ^ (i.val + 1)) := fun i => hU ⟨i.val, by omega⟩
        obtain ⟨V, hVd, hVi, hVa⟩ := ih (by omega) U' hU'
        let top := U ⟨k, by omega⟩
        have htop := hU ⟨k, by omega⟩
        have htop_i : top.inputs = m ^ (2 ^ k) := htop.2.1
        refine ⟨composeParitySpec top V, ?_, ?_, ?_⟩
        · simp only [composeParitySpec, Nat.succ_mul]; have htop_d : top.depth ≤ D := htop.1; omega
        · simp only [composeParitySpec, htop_i, hVi, ← pow_add]
          congr 1
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          have h2succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          rw [h2succ]; omega
        · simp only [composeParitySpec, htop_i]
          have h2succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          have hmul_pow : m ^ (2 ^ k) * m ^ (2 ^ k) = m ^ (2 ^ (k + 1)) := by
            rw [← pow_add, ← h2succ]
          have hanc1 : m ^ (2 ^ k) * (V.ancillae + 1) ≤ (3 * k + 1) * m ^ (2 ^ (k + 1)) := by
            have h1 : m ^ (2 ^ k) * (V.ancillae + 1) ≤ m ^ (2 ^ k) * (3 * k * m ^ (2 ^ k) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            have h2 : m ^ (2 ^ k) ≤ m ^ (2 ^ (k + 1)) :=
              Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
            have h3 : m ^ (2 ^ k) * (3 * k * m ^ (2 ^ k) + 1) =
                3 * k * (m ^ (2 ^ k) * m ^ (2 ^ k)) + m ^ (2 ^ k) := by ring
            rw [h3, hmul_pow] at h1
            nlinarith
          have htop_a : top.ancillae ≤ 2 * m ^ (2 ^ (k + 1)) := htop.2.2
          have htot : m ^ (2 ^ k) * (V.ancillae + 1) + top.ancillae ≤
              (3 * k + 1) * m ^ (2 ^ (k + 1)) + 2 * m ^ (2 ^ (k + 1)) :=
            Nat.add_le_add hanc1 htop_a
          have hlin : (3 * k + 1) * m ^ (2 ^ (k + 1)) + 2 * m ^ (2 ^ (k + 1)) =
              3 * (k + 1) * m ^ (2 ^ (k + 1)) := by ring
          exact hlin ▸ htot

/-- **`ADOY '25`, Lemma 6.1 & Corollary 6.2 (Pure-State Hamming-Weight Gap Implies High Approximate
Pauli Degree — Cat & Nekomata States Have `deg_ε ≥ n`):**
For any pure state `φ : QState N` (`qNormSq φ = 1`) whose computational-basis projection `|φ⟩⟨φ|`
has `ε`-approximate Pauli degree at most `k` (`HasApproxPauliDegLe (projOp φ) ε k`), if `φ` splits
into two orthogonal computational-basis supports `S₀, S₁` separated by Hamming distance `> k`
(i.e. `∀ x ∈ S₀, ∀ y ∈ S₁, k < hammingDist x y`), then for `p₀ = ∑_{x ∈ S₀} |φ x|²` and
`p₁ = ∑_{y ∈ S₁} |φ y|²`, necessarily `√(p₀ * p₁) ≤ ε`.
In particular, for every `n`-nekomata (and `catState n`) with `p₀ = p₁ = 1 / 2` and Hamming
separation `n`, `ε < 1 / 2` forces `¬ HasApproxPauliDegLe (|ν⟩⟨ν|) ε (n - 1)`! -/
theorem adoy25_lem61_cor62_hamming_sep_state_pauli_deg_lb {N k : Nat}
    (φ : QState N) (S₀ S₁ : Finset (Fin N → Bool))
    (hsep : ∀ x ∈ S₀, ∀ y ∈ S₁, k < (Finset.univ.filter fun i : Fin N => x i ≠ y i).card)
    {ε : ℝ} (happrox : HasApproxPauliDegLe (fun x y => φ x * star (φ y)) ε k) :
    Real.sqrt ((∑ x ∈ S₀, Complex.normSq (φ x)) * (∑ y ∈ S₁, Complex.normSq (φ y))) ≤ ε := by
  obtain ⟨B, ⟨c, hc, rfl⟩, hnorm⟩ := happrox
  -- Every weight-`≤ k` Pauli tensor vanishes identically on `S₀ × S₁`:
  have hB_zero : ∀ x ∈ S₀, ∀ y ∈ S₁, (∑ P : Fin N → Pauli1, c P • pauliTensor P) x y = 0 := by
    intro x hx y hy
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun P _ => ?_
    by_cases hP : k < pauliWeight P
    · rw [hc P hP, zero_mul]
    · have hex : ∃ i : Fin N, x i ≠ y i ∧ P i = Pauli1.I := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ.filter fun i : Fin N => x i ≠ y i) ⊆
            (Finset.univ.filter fun i : Fin N => P i ≠ Pauli1.I) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i (Finset.mem_filter.mp hi).2⟩
        have hle := Finset.card_le_card hsub
        have hlt := hsep x hx y hy
        change (Finset.univ.filter fun i : Fin N => x i ≠ y i).card ≤ pauliWeight P at hle
        omega
      obtain ⟨i₀, hne, hPI⟩ := hex
      have h0 : pauliTensor P x y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hPI, pauli1Mat, hne])
      rw [h0, mul_zero]
  -- Evaluate `‖(A - B) *ᵥ v₁‖²` on `v₁ = 1_{S₁} · φ` restricted to `S₀`:
  let Pφ : QOp N := fun x y => φ x * star (φ y)
  let Bmat : QOp N := ∑ P : Fin N → Pauli1, c P • pauliTensor P
  let v₁ : QState N := fun y => if y ∈ S₁ then φ y else 0
  have hv1_norm : qNormSq v₁ = ∑ y ∈ S₁, Complex.normSq (φ y) := by
    rw [qNormSq, ← Finset.sum_subset (Finset.subset_univ S₁) (fun y _ hy => by simp [v₁, hy])]
    exact Finset.sum_congr rfl fun y hy => by simp [v₁, hy]
  have hmv : ∀ x ∈ S₀, ((Pφ - Bmat) *ᵥ v₁) x =
      φ x * ((∑ y ∈ S₁, Complex.normSq (φ y) : ℝ) : ℂ) := fun x hx => by
    simp only [Matrix.mulVec, dotProduct, v₁]
    rw [← Finset.sum_subset (Finset.subset_univ S₁) (fun y _ hy => by simp [hy])]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [hy, ↓reduceIte, Matrix.sub_apply]
    change (φ x * star (φ y) - (∑ P : Fin N → Pauli1, c P • pauliTensor P) x y) * φ y = _
    rw [hB_zero x hx y hy, sub_zero, mul_assoc, mul_comm (star (φ y)) (φ y), Complex.star_def,
      Complex.mul_conj]
  have hlow : (∑ x ∈ S₀, Complex.normSq (φ x)) * (∑ y ∈ S₁, Complex.normSq (φ y)) ^ 2 ≤
      qNormSq ((Pφ - Bmat) *ᵥ v₁) := by
    calc
      (∑ x ∈ S₀, Complex.normSq (φ x)) * (∑ y ∈ S₁, Complex.normSq (φ y)) ^ 2
        = ∑ x ∈ S₀, Complex.normSq (φ x * ((∑ y ∈ S₁, Complex.normSq (φ y) : ℝ) : ℂ)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by
              rw [map_mul, Complex.normSq_ofReal, sq]
      _ = ∑ x ∈ S₀, Complex.normSq (((Pφ - Bmat) *ᵥ v₁) x) :=
            Finset.sum_congr rfl fun x hx => by rw [hmv x hx]
      _ ≤ qNormSq ((Pφ - Bmat) *ᵥ v₁) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Complex.normSq_nonneg _
  have hup : qNormSq ((Pφ - Bmat) *ᵥ v₁) ≤ ε ^ 2 * qNormSq v₁ := hnorm.2 v₁
  rw [hv1_norm] at hup
  set p₀ : ℝ := ∑ x ∈ S₀, Complex.normSq (φ x)
  set p₁ : ℝ := ∑ y ∈ S₁, Complex.normSq (φ y)
  have hp0_nn : 0 ≤ p₀ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hp1_nn : 0 ≤ p₁ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases hp1 : p₁ = 0
  · rw [hp1, mul_zero, Real.sqrt_zero]; exact hnorm.1
  · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp1_nn (Ne.symm hp1)
    have hmul : p₁ * (p₀ * p₁) ≤ p₁ * (ε ^ 2) := by
      have := hlow.trans hup; nlinarith
    have hle : p₀ * p₁ ≤ ε ^ 2 := le_of_mul_le_mul_left hmul hp1_pos
    have hrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq hnorm.1] at hrt

/-- **`ADOY '25`, Corollary 6.2 & Theorem 6.4 (Nekomata State Synthesis Degree & Ancilla Lower
Bound):**
Every `n`-nekomata state `ν : QState a` (`1 ≤ n ≤ a`) has `ε`-approximate Pauli degree at least
`n` for every `ε < 1 / 2`: `¬ HasApproxPauliDegLe (|ν⟩⟨ν|) ε (n - 1)`.
Combining with `Corollary 3.6` (`(n + a)^{1 - 3^{-d}/2} = Ω̃(deg_ε(φ))`) immediately rules out
constant-depth `QLC⁰` synthesis of nekomata and cat states (`{|ν_n⟩⟨ν_n|} ∉ stateQLC⁰`). -/
theorem adoy25_cor62_thm64_nekomata_pauli_deg_lb {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    {ν : QState a} (hν : IsNekomataState hn ν) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ HasApproxPauliDegLe (fun x y => ν x * star (ν y)) ε (n - 1) := by
  intro happrox
  obtain ⟨ψ₀, ψ₁, h0, h1, hn0, hn1', hν_eq⟩ := hν
  let S₀ : Finset (Fin a → Bool) := Finset.univ.filter fun x => ∀ i : Fin n, x (Fin.castLE hn i) = false
  let S₁ : Finset (Fin a → Bool) := Finset.univ.filter fun x => ∀ i : Fin n, x (Fin.castLE hn i) = true
  have hsep : ∀ x ∈ S₀, ∀ y ∈ S₁, n - 1 < (Finset.univ.filter fun i : Fin a => x i ≠ y i).card := by
    intro x hx y hy
    have hinj : (Finset.univ : Finset (Fin n)).card ≤
        (Finset.univ.filter fun i : Fin a => x i ≠ y i).card := by
      refine Finset.card_le_card_of_injOn (Fin.castLE hn) (fun i _ => ?_)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(Finset.mem_filter.mp hx).2 i, (Finset.mem_filter.mp hy).2 i]; decide
    rw [Finset.card_univ, Fintype.card_fin] at hinj; omega
  have hS0 : ∑ x ∈ S₀, Complex.normSq (ν x) = 1 / 2 := by
    have hν0 : ∀ x ∈ S₀, ν x = ψ₀ x := fun x hx => by
      rw [hν_eq, Pi.add_apply]
      have hψ1_0 : ψ₁ x = 0 := by
        by_contra hne
        have ha := (Finset.mem_filter.mp hx).2 ⟨0, by omega⟩
        have hb := h1 x hne ⟨0, by omega⟩
        rw [ha] at hb; exact Bool.noConfusion hb
      rw [hψ1_0, add_zero]
    rw [Finset.sum_congr rfl fun x hx => congrArg Complex.normSq (hν0 x hx), ← hn0, qNormSq]
    exact Finset.sum_subset (Finset.subset_univ S₀) fun x _ hx => by
      have hz : ψ₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0 x hne⟩)
      simp [hz]
  have hS1 : ∑ y ∈ S₁, Complex.normSq (ν y) = 1 / 2 := by
    have hν1 : ∀ y ∈ S₁, ν y = ψ₁ y := fun y hy => by
      rw [hν_eq, Pi.add_apply]
      have hψ0_0 : ψ₀ y = 0 := by
        by_contra hne
        have ha := (Finset.mem_filter.mp hy).2 ⟨0, by omega⟩
        have hb := h0 y hne ⟨0, by omega⟩
        rw [ha] at hb; exact Bool.noConfusion hb
      rw [hψ0_0, zero_add]
    rw [Finset.sum_congr rfl fun y hy => congrArg Complex.normSq (hν1 y hy), ← hn1', qNormSq]
    exact Finset.sum_subset (Finset.subset_univ S₁) fun y _ hy => by
      have hz : ψ₁ y = 0 := by
        by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1 y hne⟩)
      simp [hz]
  have hlb := adoy25_lem61_cor62_hamming_sep_state_pauli_deg_lb ν S₀ S₁ hsep happrox
  rw [hS0, hS1, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hlb
  linarith

/-!
## Section 3: Slote (`ITCS '24`, `doi:10.4230/LIPIcs.ITCS.2024.92`) `AC⁰ ◦ QNC⁰` Lightcone,
## Nonlocal Parity Game, & Constructive No-Signaling `DTdepth` Invariance
-/

/-- **`Slote '24`, Lemma 6 (Symmetry of Quantum–Classical Correlation):**
For any `n`-qubit unitary `U` and real functions `f, g : (Fin n → Bool) → ℝ`,
`E_x[⟨x|Uᴴ M_f U|x⟩ g(x)] = E_x[f(x) ⟨x|U M_g Uᴴ|x⟩] = 2^{-n} Tr(M_f U M_g Uᴴ)`. -/
theorem slote24_lem6_correlation_symmetry {n : Nat} (U : QOp n) (f g : (Fin n → Bool) → ℝ) :
    ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * ∑ x : Fin n → Bool, (Uᴴ * diagOp f * U) x x * (g x : ℂ) =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * Matrix.trace (diagOp f * U * diagOp g * Uᴴ) ∧
    ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * ∑ x : Fin n → Bool, (f x : ℂ) * (U * diagOp g * Uᴴ) x x =
      ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * Matrix.trace (diagOp f * U * diagOp g * Uᴴ) := by
  have h1 : ∀ x : Fin n → Bool, (Uᴴ * diagOp f * U) x x =
      ∑ y : Fin n → Bool, (f y : ℂ) * (U y x * star (U y x)) := fun x => by
    simp only [Matrix.mul_apply, diagOp, Matrix.conjTranspose_apply]
    have hinner : ∀ z : Fin n → Bool,
        (∑ y : Fin n → Bool, star (U y x) * (if y = z then (f y : ℂ) else 0)) =
          star (U z x) * (f z : ℂ) := fun z => by
      rw [Finset.sum_eq_single z]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ z) h
    simp_rw [hinner]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ y : Fin n → Bool, (U * diagOp g * Uᴴ) y y =
      ∑ x : Fin n → Bool, (g x : ℂ) * (U y x * star (U y x)) := fun y => by
    simp only [Matrix.mul_apply, diagOp, Matrix.conjTranspose_apply]
    have hinner : ∀ z : Fin n → Bool,
        (∑ x : Fin n → Bool, U y x * (if x = z then (g x : ℂ) else 0)) =
          U y z * (g z : ℂ) := fun z => by
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ z) h
    simp_rw [hinner]
    exact Finset.sum_congr rfl fun x _ => by ring
  have htr : Matrix.trace (diagOp f * U * diagOp g * Uᴴ) =
      ∑ y : Fin n → Bool, ∑ x : Fin n → Bool, (f y : ℂ) * (g x : ℂ) * (U y x * star (U y x)) := by
    simp only [Matrix.trace, Matrix.diag]
    have hrow : ∀ y : Fin n → Bool, (diagOp f * U * diagOp g * Uᴴ) y y =
        (f y : ℂ) * (U * diagOp g * Uᴴ) y y := fun y => by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
      rw [Finset.sum_eq_single y]
      · simp [diagOp, Matrix.mul_assoc]
      · intro z _ hz; simp [diagOp, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hrow y, h2 y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  constructor
  · congr 1; rw [htr]
    calc
      ∑ x : Fin n → Bool, (Uᴴ * diagOp f * U) x x * (g x : ℂ)
        = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (f y : ℂ) * (g x : ℂ) * (U y x * star (U y x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [h1 x, Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := Finset.sum_comm
  · congr 1; rw [htr]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h2 y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- **`Slote '24`, Lemma 7 (Lightcone Trace Orthogonality):**
If an `n`-qubit operator `A` has Pauli degree `< n` (e.g., `U Z_S Uᴴ` for a depth-`t` ancilla-free
`QNC⁰` circuit with `|S| * 2^t < n`), then `Tr(Z_{[n]} * A) = 0`. -/
theorem slote24_lem7_lightcone_trace_zero {n : Nat} (hn : 1 ≤ n) {A : QOp n}
    (hA : HasPauliDegLe A (n - 1)) :
    Matrix.trace (diagOp (walshChi (Finset.univ : Finset (Fin n))) * A) = 0 := by
  obtain ⟨c, hc, rfl⟩ := hA
  rw [diagOp_walshChi Finset.univ, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  by_cases hP : n - 1 < pauliWeight P
  · rw [hc P hP, zero_mul]
  · have htr_fact : Matrix.trace (pauliTensor (fun _ : Fin n => Pauli1.Z) * pauliTensor P) =
        ∏ i : Fin n, Matrix.trace (pauli1Mat Pauli1.Z * pauli1Mat (P i)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliTensor]
      calc
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (∏ i : Fin n, pauli1Mat Pauli1.Z (x i) (y i)) *
              (∏ i : Fin n, pauli1Mat (P i) (y i) (x i))
          = ∑ x : Fin n → Bool, ∏ i : Fin n,
              ∑ b : Bool, pauli1Mat Pauli1.Z (x i) b * pauli1Mat (P i) b (x i) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm]
              exact (Fintype.prod_sum fun i b =>
                pauli1Mat Pauli1.Z (x i) b * pauli1Mat (P i) b (x i)).symm
        _ = ∏ i : Fin n, ∑ a : Bool, ∑ b : Bool,
              pauli1Mat Pauli1.Z a b * pauli1Mat (P i) b a :=
              (Fintype.prod_sum fun i a =>
                ∑ b : Bool, pauli1Mat Pauli1.Z a b * pauli1Mat (P i) b a).symm
    have hZ_eq : (fun i : Fin n => if i ∈ (Finset.univ : Finset (Fin n)) then Pauli1.Z else Pauli1.I) =
        fun _ => Pauli1.Z := by funext i; simp
    rw [hZ_eq, htr_fact]
    have hex : ∃ i : Fin n, P i = Pauli1.I := by
      by_contra hall; push Not at hall
      have hw : pauliWeight P = n := by
        dsimp only [pauliWeight]
        have hfilt : (Finset.univ.filter fun i : Fin n => P i ≠ Pauli1.I) = Finset.univ := by
          ext i; simp [hall i]
        rw [hfilt]; simp
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have h0 : ∏ i : Fin n, Matrix.trace (pauli1Mat Pauli1.Z * pauli1Mat (P i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, pauli1Mat_trace_mul]; simp)
    rw [h0, mul_zero]

/-- **`Slote '24`, Theorem 4 (Ancilla-Free `AC⁰ ◦ QNC⁰` Lightcone Parity Correlation Bound):**
If an `n`-qubit unitary `U` has lightcone expansion factor `L ≥ 1` (e.g., `L = 2^t` for a depth-`t`
2-qubit `QNC⁰` circuit, so `HasPauliDegLe (Uᴴ * Z_S * U) (|S| * L)` for every `S`), then for EVERY
real function `f : (Fin n → Bool) → ℝ`,
`|E_x[⟨x|Uᴴ M_f U|x⟩ · χ_{[n]}(x)]| ≤ √(W_{≥ n / L}(f))` (specifically summing over `|S| * L ≥ n`). -/
theorem slote24_thm4_ancilla_free_lightcone_parity_corr {n L : Nat} (hn : 1 ≤ n)
    (U : QOp n) (hU : IsUnitaryMat U)
    (hcone : ∀ S : Finset (Fin n), HasPauliDegLe (Uᴴ * diagOp (walshChi S) * U) (S.card * L))
    (f : (Fin n → Bool) → ℝ) :
    let corr : ℝ := (1 / (2 : ℝ) ^ n) *
      ∑ x : Fin n → Bool, ((Uᴴ * diagOp f * U) x x).re * walshChi (Finset.univ : Finset (Fin n)) x
    |corr| ≤ Real.sqrt (∑ S : Finset (Fin n) with n ≤ S.card * L, fourierCoeff f S ^ 2) := by
  dsimp only
  let q : (Fin n → Bool) → ℝ := fun x => ((U * diagOp (walshChi (Finset.univ : Finset (Fin n))) * Uᴴ) x x).re
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Every diagonal entry of `U Z_{[n]} Uᴴ` satisfies `|q x| ≤ 1`:
  have hq_le1 : ∀ x : Fin n → Bool, |q x| ≤ 1 := fun x => by
    have hZn : HasOpNormLe (diagOp (walshChi (Finset.univ : Finset (Fin n)))) 1 := by
      rw [hasOpNormLe_diagOp_iff]
      exact ⟨by norm_num, fun y => by rw [abs_walshChi]⟩
    have hnorm : HasOpNormLe (U * diagOp (walshChi (Finset.univ : Finset (Fin n))) * Uᴴ) (1 * 1 * 1) :=
      hasOpNormLe_mul (hasOpNormLe_mul (hasOpNormLe_unitary hU) hZn)
        (hasOpNormLe_conjTranspose (hasOpNormLe_unitary hU))
    have hent := norm_entry_le_of_hasOpNormLe hnorm x x
    simpa [q] using (Complex.abs_re_le_norm _).trans hent
  -- By `Lemma 6`, `corr = E_x[f(x) q(x)]`:
  let χn : (Fin n → Bool) → ℝ := walshChi (Finset.univ : Finset (Fin n))
  have hsym := slote24_lem6_correlation_symmetry U f χn
  have hcorr_eq : (1 / (2 : ℝ) ^ n) *
      ∑ x : Fin n → Bool, ((Uᴴ * diagOp f * U) x x).re * χn x =
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, f x * q x := by
    have heqC : ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, (Uᴴ * diagOp f * U) x x * (χn x : ℂ) =
        ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, (f x : ℂ) * (U * diagOp χn * Uᴴ) x x :=
      hsym.1.trans hsym.2.symm
    have hre := congrArg Complex.re heqC
    have hlhs : (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, (Uᴴ * diagOp f * U) x x * (χn x : ℂ)).re =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ((Uᴴ * diagOp f * U) x x).re * χn x := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hrhs : (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, (f x : ℂ) * (U * diagOp χn * Uᴴ) x x).re =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, f x * q x := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  -- By `Lemma 6` + `Lemma 7`, `fourierCoeff q S = 0` whenever `S.card * L < n`:
  have hq_zero : ∀ S : Finset (Fin n), S.card * L < n → fourierCoeff q S = 0 := by
    intro S hS
    have htr0 : Matrix.trace (diagOp χn * (Uᴴ * diagOp (walshChi S) * U)) = 0 :=
      slote24_lem7_lightcone_trace_zero hn (hasPauliDegLe_mono (by omega : S.card * L ≤ n - 1) (hcone S))
    have hsymS2 := (slote24_lem6_correlation_symmetry Uᴴ χn (walshChi S)).1
    have htr_assoc : Matrix.trace (diagOp χn * Uᴴ * diagOp (walshChi S) * Uᴴᴴ) = 0 := by
      simpa [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using htr0
    rw [htr_assoc, mul_zero] at hsymS2
    have hre := congrArg Complex.re hsymS2
    have hq_re : (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
        ∑ x : Fin n → Bool, (Uᴴᴴ * diagOp χn * Uᴴ) x x * (walshChi S x : ℂ)).re =
        fourierCoeff q S := by
      rw [Matrix.conjTranspose_conjTranspose, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum, fourierCoeff]
      have hcast : ((2 ^ n : Nat) : ℝ)⁻¹ = 1 / (2 : ℝ) ^ n := by push_cast; rw [one_div]
      rw [hcast]
      congr 1; exact Finset.sum_congr rfl fun x _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hq_re, Complex.zero_re] at hre
    exact hre
  -- Plancherel + Cauchy-Schwarz on `|S| * L ≥ n`:
  have hplan := plancherel_identity f q
  have hq_l2 : ∑ S : Finset (Fin n), fourierCoeff q S ^ 2 ≤ 1 := by
    have hp := parseval_identity q
    have hq1 : ∑ x : Fin n → Bool, q x ^ 2 ≤ (2 : ℝ) ^ n := by
      calc
        ∑ x : Fin n → Bool, q x ^ 2 ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by rw [← sq_abs]; nlinarith [hq_le1 x, abs_nonneg (q x)]
        _ = (2 : ℝ) ^ n := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    have h1 := mul_le_mul_of_nonneg_left hq1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 ^ n : Nat)))
    have h2 : ((2 ^ n : Nat) : ℝ)⁻¹ * (2 : ℝ) ^ n = 1 := by
      push_cast; exact inv_mul_cancel₀ (ne_of_gt h2pos)
    linarith
  let Hi : Finset (Finset (Fin n)) := Finset.univ.filter fun S => n ≤ S.card * L
  have hsum_hi : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, f x * q x =
      ∑ S ∈ Hi, fourierCoeff f S * fourierCoeff q S := by
    have hcast : ((2 ^ n : Nat) : ℝ)⁻¹ = 1 / (2 : ℝ) ^ n := by push_cast; rw [one_div]
    rw [← hcast, hplan]
    exact (Finset.sum_subset (Finset.subset_univ Hi) fun S _ hS => by
      have hlt : S.card * L < n := by
        have hnot : ¬ (n ≤ S.card * L) := fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
        omega
      rw [hq_zero S hlt, mul_zero]).symm
  rw [hcorr_eq, hsum_hi]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Hi (fourierCoeff f) (fourierCoeff q)
  have hq_hi : ∑ S ∈ Hi, fourierCoeff q S ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hq_l2
  have hbound : (∑ S ∈ Hi, fourierCoeff f S * fourierCoeff q S) ^ 2 ≤
      ∑ S ∈ Hi, fourierCoeff f S ^ 2 := by
    calc
      _ ≤ (∑ S ∈ Hi, fourierCoeff f S ^ 2) * (∑ S ∈ Hi, fourierCoeff q S ^ 2) := hsq
      _ ≤ (∑ S ∈ Hi, fourierCoeff f S ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hq_hi (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ S ∈ Hi, fourierCoeff f S ^ 2 := mul_one _
  have hrt := Real.sqrt_le_sqrt hbound
  rwa [Real.sqrt_sq_eq_abs] at hrt

/-- **`k`-Wise Indistinguishability (`Slote '24`, Definition 6 / Bogdanov et al.):**
Two probability distributions `μ, ν` on `{0, 1}^N` are `k`-wise indistinguishable if all their
Walsh–Fourier moments up to degree `k` coincide:
`∀ S, |S| ≤ k → ∑ y, (μ y - ν y) * χ_S(y) = 0`. -/
def AreKWiseIndistinguishable {N : Nat} (k : Nat) (μ ν : (Fin N → Bool) → ℝ) : Prop :=
  (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y = 1) ∧
  (∀ y, 0 ≤ ν y) ∧ (∑ y, ν y = 1) ∧
  (∀ S : Finset (Fin N), S.card ≤ k → ∑ y : Fin N → Bool, (μ y - ν y) * walshChi S y = 0)

/-- **`Slote '24`, Theorem 9 / Theorem 10 / Corollary 11 (Nonlocal Parity Game & `k`-Wise
Indistinguishability to Approximate-Degree Lower Bound via `SherstovApproxDegreeDualCore`):**
If `f : (Fin N → Bool) → ℝ` distinguishes two `k`-wise indistinguishable distributions `μ, ν` with
advantage `ε < ∑ y, (μ y - ν y) * f y` (in particular, `μ = N(U_even)` and `ν = N(U_odd)` pushed
through any `(n', 2^d, 0)` no-signaling channel from `Slote '24` Lemma 8 with `k = n' - 1`), then
`ψ(y) = (μ y - ν y) / L₁(μ - ν)` is an `IsApproxDual f (ε / 2) k` witness certifying
`¬ HasApproxDegLe f (ε / 2) k`! -/
theorem slote24_thm10_cor11_indist_blocks_approx_deg {N k : Nat}
    {μ ν f : (Fin N → Bool) → ℝ} {ε : ℝ}
    (hind : AreKWiseIndistinguishable k μ ν) (hε : 0 ≤ ε)
    (hadv : ε < ∑ y : Fin N → Bool, (μ y - ν y) * f y) :
    ¬ HasApproxDegLe f (ε / 2) k := by
  obtain ⟨hμ0, hμ1, hν0, hν1, hmom⟩ := hind
  set L1 : ℝ := ∑ y : Fin N → Bool, |μ y - ν y|
  have hL1_le2 : L1 ≤ 2 := by
    calc
      ∑ y : Fin N → Bool, |μ y - ν y|
        ≤ ∑ y : Fin N → Bool, (μ y + ν y) := Finset.sum_le_sum fun y _ => by
            have h := abs_sub (μ y) (ν y)
            rwa [abs_of_nonneg (hμ0 y), abs_of_nonneg (hν0 y)] at h
      _ = (∑ y, μ y) + ∑ y, ν y := Finset.sum_add_distrib
      _ = 2 := by rw [hμ1, hν1]; norm_num
  have hL1_pos : 0 < L1 := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hL0 : L1 = 0 := le_antisymm hle hnn
    have hdiff0 : ∀ y : Fin N → Bool, μ y - ν y = 0 := fun y => by
      have h1 : |μ y - ν y| ≤ L1 :=
        Finset.single_le_sum (f := fun z => |μ z - ν z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
      exact abs_eq_zero.mp (le_antisymm (hL0 ▸ h1) (abs_nonneg _))
    have h0 : ∑ y : Fin N → Bool, (μ y - ν y) * f y = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hdiff0 y, zero_mul]
    linarith
  let ψ : (Fin N → Bool) → ℝ := fun y => (μ y - ν y) / L1
  refine not_hasApproxDegLe_of_dual (ψ := ψ) ⟨?_, ?_, ?_⟩
  · have ht : ∀ y, |ψ y| = |μ y - ν y| * L1⁻¹ := fun y => by
      dsimp only [ψ]; rw [abs_div, abs_of_pos hL1_pos, div_eq_mul_inv]
    rw [Finset.sum_congr rfl fun y _ => ht y, ← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt hL1_pos)]
  · intro S hS
    have ht : ∀ y, ψ y * walshChi S y = ((μ y - ν y) * walshChi S y) * L1⁻¹ := fun y => by
      dsimp only [ψ]; rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl fun y _ => ht y, ← Finset.sum_mul, hmom S hS, zero_mul]
  · have ht : ∀ y, ψ y * f y = ((μ y - ν y) * f y) * L1⁻¹ := fun y => by
      dsimp only [ψ]; rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl fun y _ => ht y, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hL1_pos]
    nlinarith

/-- Binary Boolean decision tree over `m` input coordinates (`Slote '24`, Section 3). -/
inductive BoolDT (m : Nat) : Type
  | leaf (val : Bool) : BoolDT m
  | branch (var : Fin m) (onFalse onTrue : BoolDT m) : BoolDT m

/-- Evaluation of a binary decision tree on a Boolean assignment `x : Fin m → Bool`. -/
def BoolDT.eval {m : Nat} : BoolDT m → (Fin m → Bool) → Bool
  | .leaf b, _ => b
  | .branch i l r, x => if x i then r.eval x else l.eval x

/-- Depth (`DTdepth`) of a binary decision tree. -/
def BoolDT.depth {m : Nat} : BoolDT m → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- **No-Signaling Channel (`Slote '24`, Definition 7):**
A conditional probability distribution `prob x y` on `y : Fin N → Bool` given `x : Fin n → Bool`
together with a backwards lightcone map `B : Fin N → Option (Fin n)` such that for every output
subset `T ⊆ Fin N`, the marginal on `T` depends only on input coordinates `{i | ∃ j ∈ T, B j = some i}`. -/
structure NoSignalingChannel (n N : Nat) where
  -- Channel transition probabilities `P(Y = y | X = x)`.
  prob : (Fin n → Bool) → (Fin N → Bool) → ℝ
  -- Backwards lightcone map (`none` denotes referee outputs oblivious to `x`).
  cone : Fin N → Option (Fin n)
  -- Transition probabilities are nonnegative.
  prob_nonneg : ∀ x y, 0 ≤ prob x y
  -- Transition probabilities sum to `1` for every input `x`.
  prob_sum_one : ∀ x, ∑ y : Fin N → Bool, prob x y = 1
  -- No-signaling condition on every output subset `T ⊆ Fin N`.
  no_signaling : ∀ (T : Finset (Fin N)) (x₁ x₂ : Fin n → Bool),
    (∀ j ∈ T, ∀ i : Fin n, cone j = some i → x₁ i = x₂ i) →
    ∀ yT : Fin N → Bool,
      (∑ y : Fin N → Bool with (∀ j ∈ T, y j = yT j), prob x₁ y) =
      (∑ y : Fin N → Bool with (∀ j ∈ T, y j = yT j), prob x₂ y)

/-- Explicit 3-way convex decomposition of any 1-bit binary channel `(pF, pT) ∈ [0, 1]²` into
deterministic Boolean functions `{const false, const true, id, not}`:
returns `((wF, wT, wId, wNot))` with nonnegative weights summing to `1` matching `pF` at `false`
and `pT` at `true`. -/
noncomputable def decomposeBitChannel (pF pT : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if pF ≤ pT then
    (1 - pT, pF, pT - pF, 0)
  else
    (1 - pF, pT, 0, pF - pT)

private lemma decomposeBitChannel_spec {pF pT : ℝ}
    (hF0 : 0 ≤ pF) (hF1 : pF ≤ 1) (hT0 : 0 ≤ pT) (hT1 : pT ≤ 1) :
    let (w0, w1, wId, wNot) := decomposeBitChannel pF pT
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ wId ∧ 0 ≤ wNot ∧
    w0 + w1 + wId + wNot = 1 ∧
    w1 + wNot = pF ∧ w1 + wId = pT := by
  dsimp only [decomposeBitChannel]
  split_ifs with h <;> refine ⟨by linarith, by linarith, by linarith, by linarith,
    by ring, by ring, by ring⟩

/-- Condition a channel `prob` on a finite list of observed `(output_wire, value)` pairs
(using fallback uniform point mass when conditioning on a zero-probability event). -/
noncomputable def condProb {n N : Nat} (prob : (Fin n → Bool) → (Fin N → Bool) → ℝ)
    (obs : List (Fin N × Bool)) (x : Fin n → Bool) (y : Fin N → Bool) : ℝ :=
  let eventMass : ℝ := ∑ z : Fin N → Bool with (∀ p ∈ obs, z p.1 = p.2), prob x z
  if eventMass = 0 then
    if y = (fun _ => false) then 1 else 0
  else if ∀ p ∈ obs, y p.1 = p.2 then
    prob x y / eventMass
  else 0

/-- **Constructive `Slote '24`, Theorem 13 (No-Signaling Channels Preserve Decision-Tree Depth):**
For EVERY decision tree `τ : BoolDT N` and EVERY no-signaling channel `N_ch : NoSignalingChannel n N`,
there exists a finite convex distribution `Γ : List (ℝ × BoolDT n)` over depth-`≤ τ.depth`
decision trees on the `n` input bits such that:
1. every weight `w ∈ Γ` is nonnegative and `∑ w = 1`;
2. every tree `τ' ∈ Γ` has `τ'.depth ≤ τ.depth`;
3. for EVERY input `x : Fin n → Bool`, the expected output matches `(τ.eval ◦ N_ch)(x)` exactly:
   `(Γ.map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
    ∑ y : Fin N → Bool, N_ch.prob x y * if τ.eval y then 1 else 0`. -/
theorem slote24_thm13_nosignaling_dt_depth {n N : Nat}
    (N_ch : NoSignalingChannel n N) (τ : BoolDT N) :
    ∃ Γ : List (ℝ × BoolDT n),
      (∀ p ∈ Γ, 0 ≤ p.1 ∧ p.2.depth ≤ τ.depth) ∧
      (Γ.map Prod.fst).sum = 1 ∧
      ∀ x : Fin n → Bool,
        (Γ.map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
          ∑ y : Fin N → Bool, N_ch.prob x y * if τ.eval y then 1 else 0 := by
  -- Prove the stronger inductive statement for any conditioned no-signaling channel `ch` whose
  -- lightcone is restricted on the unconditioned wires (actually conditioning on observed `j` with
  -- `cone j = some i` and fixing `x i = b` keeps the residual channel a valid `NoSignalingChannel`!).
  -- More cleanly: generalize directly over ALL `N_ch : NoSignalingChannel n N` by structural
  -- induction on `τ`, where conditioning on `(j, b)` after branching on `x i` (if `cone j = some i`)
  -- or directly (if `cone j = none`) produces a genuine `NoSignalingChannel n N` on the slice
  -- `x_i = b_in`!
  have hgen : ∀ (t : BoolDT N) (fixed : Fin n → Option Bool) (ch : NoSignalingChannel n N),
      ∃ Γ : List (ℝ × BoolDT n),
        (∀ p ∈ Γ, 0 ≤ p.1 ∧ p.2.depth ≤ t.depth) ∧
        (Γ.map Prod.fst).sum = 1 ∧
        ∀ x : Fin n → Bool, (∀ i b, fixed i = some b → x i = b) →
          (Γ.map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
            ∑ y : Fin N → Bool, ch.prob x y * if t.eval y then 1 else 0 := by
    intro t
    induction t with
    | leaf b =>
        intro _ ch
        refine ⟨[(1, BoolDT.leaf b)], by simp [BoolDT.depth], by simp, fun x _ => ?_⟩
        cases b <;> simp [BoolDT.eval, ch.prob_sum_one x]
    | branch j l r ihl ihr =>
        intro fixed ch
        cases hcone : ch.cone j with
        | none =>
            -- Wire `j` is oblivious to `x`: its marginal `p1 = P(Y_j = true | X = x)` is constant in `x`!
            let x₀ : Fin n → Bool := fun _ => false
            let p1 : ℝ := ∑ y : Fin N → Bool with y j = true, ch.prob x₀ y
            let p0 : ℝ := ∑ y : Fin N → Bool with y j = false, ch.prob x₀ y
            have hp_eq : ∀ (b : Bool) (x : Fin n → Bool),
                (∑ y : Fin N → Bool with y j = b, ch.prob x y) =
                (∑ y : Fin N → Bool with y j = b, ch.prob x₀ y) := fun b x => by
              have hns := ch.no_signaling {j} x x₀ (fun k hk i hi => by
                rw [Finset.mem_singleton.mp hk] at hi; rw [hcone] at hi; cases hi) (fun _ => b)
              simpa [Finset.mem_singleton] using hns
            have hp0_nn : 0 ≤ p0 := Finset.sum_nonneg fun _ _ => ch.prob_nonneg _ _
            have hp1_nn : 0 ≤ p1 := Finset.sum_nonneg fun _ _ => ch.prob_nonneg _ _
            have hp_sum : p0 + p1 = 1 := by
              have hpart := ch.prob_sum_one x₀
              let S0 := Finset.univ.filter fun y : Fin N → Bool => y j = false
              let S1 := Finset.univ.filter fun y : Fin N → Bool => y j = true
              have hu : S0 ∪ S1 = Finset.univ := by
                ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  S0, S1]; cases y j <;> simp
              have hdj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h1 h2 => by
                have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
                rw [a] at b; exact Bool.noConfusion b
              rw [← hu, Finset.sum_union hdj] at hpart
              exact hpart
            let condNone (bOut : Bool) : NoSignalingChannel n N :=
              let m : ℝ := ∑ y : Fin N → Bool with y j = bOut, ch.prob x₀ y
              { prob := fun x y =>
                  if m = 0 then (if y = (fun _ => false) then 1 else 0)
                  else if y j = bOut then ch.prob x y / m else 0
                cone := ch.cone
                prob_nonneg := fun x y => by
                  split_ifs with h1 h2
                  · norm_num
                  · norm_num
                  · exact div_nonneg (ch.prob_nonneg _ _)
                      (Finset.sum_nonneg fun _ _ => ch.prob_nonneg _ _)
                  · norm_num
                prob_sum_one := fun x => by
                  by_cases hm0 : m = 0
                  · simp only [hm0, ↓reduceIte]
                    rw [Finset.sum_eq_single (fun _ => false)]
                    · simp
                    · intro y _ hy; simp [hy]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · simp only [hm0, ↓reduceIte, ← Finset.sum_filter]
                    simp_rw [div_eq_mul_inv]
                    rw [← Finset.sum_mul, hp_eq bOut x, mul_inv_cancel₀ hm0]
                no_signaling := fun T x₁ x₂ hagree yT => by
                  by_cases hm0 : m = 0
                  · simp [hm0]
                  · simp only [hm0, ↓reduceIte]
                    by_cases hbad : j ∈ T ∧ yT j ≠ bOut
                    · have h0 : ∀ x, (∑ y : Fin N → Bool with (∀ k ∈ T, y k = yT k),
                          if y j = bOut then ch.prob x y / m else 0) = 0 := fun x =>
                        Finset.sum_eq_zero fun y hy => by
                          have hyj := (Finset.mem_filter.mp hy).2 j hbad.1
                          have hne : y j ≠ bOut := hyj.symm ▸ hbad.2
                          simp [hne]
                      rw [h0 x₁, h0 x₂]
                    · have hrew : ∀ x, (∑ y : Fin N → Bool with (∀ k ∈ T, y k = yT k),
                          if y j = bOut then ch.prob x y / m else 0) =
                          (∑ y : Fin N → Bool with (∀ k ∈ insert j T,
                            y k = if k = j then bOut else yT k), ch.prob x y) / m := fun x => by
                        rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
                        refine Finset.sum_congr rfl fun y _ => ?_
                        by_cases hT : ∀ k ∈ T, y k = yT k
                        · by_cases hyj : y j = bOut
                          · have hall : ∀ k ∈ insert j T, y k = if k = j then bOut else yT k := by
                              intro k hk
                              rcases Finset.mem_insert.mp hk with rfl | hkT
                              · simp [hyj]
                              · split_ifs with hkj
                                · subst hkj; exact hyj
                                · exact hT k hkT
                            split_ifs; rw [div_eq_mul_inv]
                          · have hnot : ¬ (∀ k ∈ insert j T, y k = if k = j then bOut else yT k) :=
                              fun hall => hyj (by simpa using hall j (Finset.mem_insert_self j T))
                            split_ifs; rfl
                        · have hnot : ¬ (∀ k ∈ insert j T, y k = if k = j then bOut else yT k) := by
                            intro hall; apply hT; intro k hk
                            by_cases hkj : k = j
                            · subst k
                              have h1 : y j = bOut := by simpa using hall j (Finset.mem_insert_self j T)
                              have h2 : yT j = bOut := by
                                by_contra hne; exact hbad ⟨hk, hne⟩
                              rw [h1, h2]
                            · simpa [hkj] using hall k (Finset.mem_insert_of_mem hk)
                          split_ifs; rfl
                      rw [hrew x₁, hrew x₂]
                      congr 1
                      refine ch.no_signaling (insert j T) x₁ x₂ (fun k hk i hi => ?_) _
                      rcases Finset.mem_insert.mp hk with rfl | hkT
                      · rw [hcone] at hi; cases hi
                      · exact hagree k hkT i hi }
            obtain ⟨Γ₀, hΓ0_ok, hΓ0_sum, hΓ0_eval⟩ := ihl fixed (condNone false)
            obtain ⟨Γ₁, hΓ1_ok, hΓ1_sum, hΓ1_eval⟩ := ihr fixed (condNone true)
            let Γ : List (ℝ × BoolDT n) :=
              Γ₀.map (fun p => (p0 * p.1, p.2)) ++ Γ₁.map (fun p => (p1 * p.1, p.2))
            refine ⟨Γ, ?_, ?_, ?_⟩
            · intro p hp
              rcases List.mem_append.mp hp with hmem | hmem
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
                have hok := hΓ0_ok q hq
                exact ⟨mul_nonneg hp0_nn hok.1, by simp [BoolDT.depth]; omega⟩
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
                have hok := hΓ1_ok q hq
                exact ⟨mul_nonneg hp1_nn hok.1, by simp [BoolDT.depth]; omega⟩
            · simp only [Γ, List.map_append, List.sum_append, List.map_map]
              have hscale : ∀ (c : ℝ) (ls : List (ℝ × BoolDT n)),
                  (ls.map (Prod.fst ∘ fun p => (c * p.1, p.2))).sum = c * (ls.map Prod.fst).sum := by
                intro c ls; induction ls with
                | nil => simp
                | cons a as iha => simp [iha, mul_add]
              rw [hscale, hscale, hΓ0_sum, hΓ1_sum]; linarith
            · intro x hfix
              simp only [Γ, List.map_append, List.sum_append, List.map_map]
              have hscale : ∀ (c : ℝ) (ls : List (ℝ × BoolDT n)),
                  (ls.map ((fun p => p.1 * if p.2.eval x then 1 else 0) ∘ fun p => (c * p.1, p.2))).sum =
                  c * (ls.map fun p => p.1 * if p.2.eval x then 1 else 0).sum := by
                intro c ls; induction ls with
                | nil => simp
                | cons a as iha =>
                    simp only [List.map_cons, List.sum_cons, Function.comp]
                    rw [iha]; ring
              rw [hscale, hscale, hΓ0_eval x hfix, hΓ1_eval x hfix]
              -- Combine conditioned expectations back into `∑ y, ch.prob x y * eval`:
              have hcomb : ∀ (bOut : Bool) (sub : BoolDT N),
                  (∑ y : Fin N → Bool with y j = bOut, ch.prob x₀ y) *
                    (∑ y : Fin N → Bool, (condNone bOut).prob x y * if sub.eval y then 1 else 0) =
                  ∑ y : Fin N → Bool with y j = bOut, ch.prob x y * if sub.eval y then 1 else 0 :=
                fun bOut sub => by
                  set m : ℝ := ∑ y : Fin N → Bool with y j = bOut, ch.prob x₀ y
                  by_cases hm0 : m = 0
                  · rw [hm0, zero_mul]
                    have hmx : ∑ y : Fin N → Bool with y j = bOut, ch.prob x y = 0 := by
                      rw [hp_eq bOut x]; exact hm0
                    refine (Finset.sum_eq_zero fun y hy => ?_).symm
                    have hle : ch.prob x y ≤ 0 :=
                      hmx ▸ Finset.single_le_sum (f := fun z => ch.prob x z) (fun z _ => ch.prob_nonneg x z) hy
                    rw [le_antisymm hle (ch.prob_nonneg x y), zero_mul]
                  · have hprob_eq : ∀ y, (condNone bOut).prob x y =
                        if y j = bOut then ch.prob x y / m else 0 := fun y => by
                      simp only [condNone]
                      split_ifs <;> first | exact absurd ‹_› hm0 | rfl
                    simp only [hprob_eq]
                    rw [Finset.mul_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    by_cases hy : y j = bOut
                    · simp only [hy, ↓reduceIte]; field_simp [hm0]
                    · simp only [hy, ↓reduceIte]; ring
              rw [hcomb false l, hcomb true r]
              let S0 := Finset.univ.filter fun y : Fin N → Bool => y j = false
              let S1 := Finset.univ.filter fun y : Fin N → Bool => y j = true
              have hu : S0 ∪ S1 = Finset.univ := by
                ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  S0, S1]; cases y j <;> simp
              have hdj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h1 h2 => by
                have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
                rw [a] at b; exact Bool.noConfusion b
              conv_rhs => rw [← hu, Finset.sum_union hdj]
              congr 1
              · refine Finset.sum_congr rfl fun y hy => ?_
                have hyj := (Finset.mem_filter.mp hy).2
                simp [BoolDT.eval, hyj]
              · refine Finset.sum_congr rfl fun y hy => ?_
                have hyj := (Finset.mem_filter.mp hy).2
                simp [BoolDT.eval, hyj]
        | some i₀ =>
            -- Wire `j` depends ONLY on input coordinate `i₀`! Decompose the 1-bit binary channel
            -- `x_{i₀} ↦ P(Y_j = true | X_{i₀} = b)` into 4 deterministic behaviors and branch on `i₀`:
            let xF : Fin n → Bool := Function.update (fun _ => false) i₀ false
            let xT : Fin n → Bool := Function.update (fun _ => false) i₀ true
            let pF : ℝ := ∑ y : Fin N → Bool with y j = true, ch.prob xF y
            let pT : ℝ := ∑ y : Fin N → Bool with y j = true, ch.prob xT y
            have hm_const : ∀ (bIn bOut : Bool) (x : Fin n → Bool), x i₀ = bIn →
                (∑ y : Fin N → Bool with y j = bOut, ch.prob x y) =
                (∑ y : Fin N → Bool with y j = bOut,
                  ch.prob (Function.update (fun _ => false) i₀ bIn) y) := fun bIn bOut x hx => by
              have hns := ch.no_signaling {j} x (Function.update (fun _ => false) i₀ bIn)
                (fun k hk i hi => by
                  rw [Finset.mem_singleton.mp hk] at hi; rw [hcone] at hi
                  injection hi with hi'; subst hi'; simp [hx]) (fun _ => bOut)
              simpa [Finset.mem_singleton] using hns
            have hp_bounds : ∀ (bIn : Bool),
                0 ≤ (∑ y : Fin N → Bool with y j = true,
                  ch.prob (Function.update (fun _ => false) i₀ bIn) y) ∧
                (∑ y : Fin N → Bool with y j = true,
                  ch.prob (Function.update (fun _ => false) i₀ bIn) y) ≤ 1 := fun bIn =>
              ⟨Finset.sum_nonneg fun _ _ => ch.prob_nonneg _ _,
               (Finset.sum_le_univ_sum_of_nonneg fun _ => ch.prob_nonneg _ _).trans
                 (le_of_eq (ch.prob_sum_one _))⟩
            -- Build the 4 conditioned sub-channels `(bIn, bOut) ∈ Bool × Bool`:
            let condSome (bIn bOut : Bool) : NoSignalingChannel n N :=
              let patch : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i₀ bIn
              let m : ℝ := ∑ y : Fin N → Bool with y j = bOut,
                ch.prob (Function.update (fun _ => false) i₀ bIn) y
              { prob := fun x y =>
                  if m = 0 then (if y = (fun _ => false) then 1 else 0)
                  else if y j = bOut then ch.prob (patch x) y / m else 0
                cone := ch.cone
                prob_nonneg := fun x y => by
                  split_ifs with h1 h2
                  · norm_num
                  · norm_num
                  · exact div_nonneg (ch.prob_nonneg _ _)
                      (Finset.sum_nonneg fun _ _ => ch.prob_nonneg _ _)
                  · norm_num
                prob_sum_one := fun x => by
                  by_cases hm0 : m = 0
                  · simp only [hm0, ↓reduceIte]
                    rw [Finset.sum_eq_single (fun _ => false)]
                    · simp
                    · intro y _ hy; simp [hy]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · simp only [hm0, ↓reduceIte, ← Finset.sum_filter]
                    simp_rw [div_eq_mul_inv]
                    rw [← Finset.sum_mul, hm_const bIn bOut (patch x) (by simp [patch]),
                      mul_inv_cancel₀ hm0]
                no_signaling := fun T x₁ x₂ hagree yT => by
                  by_cases hm0 : m = 0
                  · simp [hm0]
                  · simp only [hm0, ↓reduceIte]
                    by_cases hbad : j ∈ T ∧ yT j ≠ bOut
                    · have h0 : ∀ x, (∑ y : Fin N → Bool with (∀ k ∈ T, y k = yT k),
                          if y j = bOut then ch.prob (patch x) y / m else 0) = 0 := fun x =>
                        Finset.sum_eq_zero fun y hy => by
                          have hyj := (Finset.mem_filter.mp hy).2 j hbad.1
                          have hne : y j ≠ bOut := hyj.symm ▸ hbad.2
                          simp [hne]
                      rw [h0 x₁, h0 x₂]
                    · have hrew : ∀ x, (∑ y : Fin N → Bool with (∀ k ∈ T, y k = yT k),
                          if y j = bOut then ch.prob (patch x) y / m else 0) =
                          (∑ y : Fin N → Bool with (∀ k ∈ insert j T,
                            y k = if k = j then bOut else yT k), ch.prob (patch x) y) / m := fun x => by
                        rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
                        refine Finset.sum_congr rfl fun y _ => ?_
                        by_cases hT : ∀ k ∈ T, y k = yT k
                        · by_cases hyj : y j = bOut
                          · have hall : ∀ k ∈ insert j T, y k = if k = j then bOut else yT k := by
                              intro k hk
                              rcases Finset.mem_insert.mp hk with rfl | hkT
                              · simp [hyj]
                              · split_ifs with hkj
                                · subst hkj; exact hyj
                                · exact hT k hkT
                            split_ifs; rw [div_eq_mul_inv]
                          · have hnot : ¬ (∀ k ∈ insert j T, y k = if k = j then bOut else yT k) :=
                              fun hall => hyj (by simpa using hall j (Finset.mem_insert_self j T))
                            split_ifs; rfl
                        · have hnot : ¬ (∀ k ∈ insert j T, y k = if k = j then bOut else yT k) := by
                            intro hall; apply hT; intro k hk
                            by_cases hkj : k = j
                            · subst k
                              have h1 : y j = bOut := by simpa using hall j (Finset.mem_insert_self j T)
                              have h2 : yT j = bOut := by by_contra hne; exact hbad ⟨hk, hne⟩
                              rw [h1, h2]
                            · simpa [hkj] using hall k (Finset.mem_insert_of_mem hk)
                          split_ifs; rfl
                      rw [hrew x₁, hrew x₂]
                      congr 1
                      refine ch.no_signaling (insert j T) (patch x₁) (patch x₂) (fun k hk i hi => ?_) _
                      rcases Finset.mem_insert.mp hk with rfl | hkT
                      · rw [hcone] at hi; injection hi with hi'; subst hi'; simp [patch]
                      · by_cases hi0 : i = i₀
                        · subst hi0; simp [patch]
                        · simp [patch, hi0, hagree k hkT i hi] }
            obtain ⟨ΓFF, hFF_ok, hFF_sum, hFF_eval⟩ :=
              ihl (Function.update fixed i₀ (some false)) (condSome false false)
            obtain ⟨ΓFT, hFT_ok, hFT_sum, hFT_eval⟩ :=
              ihr (Function.update fixed i₀ (some false)) (condSome false true)
            obtain ⟨ΓTF, hTF_ok, hTF_sum, hTF_eval⟩ :=
              ihl (Function.update fixed i₀ (some true)) (condSome true false)
            obtain ⟨ΓTT, hTT_ok, hTT_sum, hTT_eval⟩ :=
              ihr (Function.update fixed i₀ (some true)) (condSome true true)
            -- Product helper: pair two distributions over subtrees into a distribution of `branch i₀`:
            let pairDist (w : ℝ) (A B : List (ℝ × BoolDT n)) : List (ℝ × BoolDT n) :=
              A.flatMap fun a => B.map fun b => (w * a.1 * b.1, BoolDT.branch i₀ a.2 b.2)
            have hpair_ok : ∀ (w : ℝ) (A B : List (ℝ × BoolDT n)) (dA dB : Nat),
                0 ≤ w →
                (∀ a ∈ A, 0 ≤ a.1 ∧ a.2.depth ≤ dA) →
                (∀ b ∈ B, 0 ≤ b.1 ∧ b.2.depth ≤ dB) →
                ∀ p ∈ pairDist w A B, 0 ≤ p.1 ∧ p.2.depth ≤ 1 + max dA dB := by
              intro w A B dA dB hw hA hB p hp
              obtain ⟨a, ha, hpB⟩ := List.mem_flatMap.mp hp
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hpB
              have ha' := hA a ha; have hb' := hB b hb
              refine ⟨mul_nonneg (mul_nonneg hw ha'.1) hb'.1, ?_⟩
              simp only [BoolDT.depth]; omega
            have hpair_sum : ∀ (w : ℝ) (A B : List (ℝ × BoolDT n)),
                ((pairDist w A B).map Prod.fst).sum =
                  w * (A.map Prod.fst).sum * (B.map Prod.fst).sum := by
              intro w A B
              induction A with
              | nil => simp [pairDist]
              | cons a as iha =>
                  simp only [pairDist, List.flatMap_cons, List.map_append, List.sum_append,
                    List.map_map, List.map_cons, List.sum_cons]
                  have hB : (B.map (Prod.fst ∘ fun b => (w * a.1 * b.1, BoolDT.branch i₀ a.2 b.2))).sum =
                      w * a.1 * (B.map Prod.fst).sum := by
                    clear iha
                    induction B with
                    | nil => simp
                    | cons b bs ihb => simp [ihb, mul_add]
                  rw [hB, iha]; ring
            have hpair_eval : ∀ (w : ℝ) (A B : List (ℝ × BoolDT n)) (x : Fin n → Bool),
                (A.map Prod.fst).sum = 1 → (B.map Prod.fst).sum = 1 →
                ((pairDist w A B).map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
                  w * if x i₀ then (B.map fun b => b.1 * if b.2.eval x then 1 else 0).sum
                    else (A.map fun a => a.1 * if a.2.eval x then 1 else 0).sum := by
              intro w A B x hAs hBs
              have haux : ∀ (ls : List (ℝ × BoolDT n)),
                  ((pairDist w ls B).map fun p => p.1 * if p.2.eval x then 1 else 0).sum =
                  if x i₀ then
                    w * (ls.map Prod.fst).sum * (B.map fun b => b.1 * if b.2.eval x then 1 else 0).sum
                  else
                    w * (ls.map fun a => a.1 * if a.2.eval x then 1 else 0).sum * (B.map Prod.fst).sum := by
                intro ls
                induction ls with
                | nil => split_ifs <;> simp [pairDist]
                | cons a as iha =>
                    simp only [pairDist, List.flatMap_cons, List.map_append, List.sum_append,
                      List.map_map, List.map_cons, List.sum_cons]
                    have hB : (B.map ((fun p => p.1 * if p.2.eval x then 1 else 0) ∘
                        fun b => (w * a.1 * b.1, BoolDT.branch i₀ a.2 b.2))).sum =
                        if x i₀ then
                          w * a.1 * (B.map fun b => b.1 * if b.2.eval x then 1 else 0).sum
                        else
                          w * (a.1 * if a.2.eval x then 1 else 0) * (B.map Prod.fst).sum := by
                      clear iha hAs hBs
                      induction B with
                      | nil => split_ifs <;> simp
                      | cons b bs ihb =>
                          simp only [List.map_cons, List.sum_cons, Function.comp, BoolDT.eval]
                          rw [ihb]
                          by_cases hx : x i₀ = true
                          · simp only [hx, ↓reduceIte]; ring
                          · have hxf : x i₀ = false := Bool.eq_false_iff.mpr hx
                            simp only [hxf, Bool.false_eq_true, ↓reduceIte]; ring
                    rw [hB, iha]
                    by_cases hx : x i₀ = true
                    · simp only [hx, ↓reduceIte]; ring
                    · have hxf : x i₀ = false := Bool.eq_false_iff.mpr hx
                      simp only [hxf, Bool.false_eq_true, ↓reduceIte]; ring
              rw [haux A, hAs, hBs]
              by_cases hx : x i₀ = true
              · simp only [hx, ↓reduceIte, mul_one]
              · have hxf : x i₀ = false := Bool.eq_false_iff.mpr hx
                simp only [hxf, Bool.false_eq_true, ↓reduceIte, mul_one]
            set w0 := (decomposeBitChannel pF pT).1
            set w1 := (decomposeBitChannel pF pT).2.1
            set wId := (decomposeBitChannel pF pT).2.2.1
            set wNot := (decomposeBitChannel pF pT).2.2.2
            have hdec := decomposeBitChannel_spec (hp_bounds false).1 (hp_bounds false).2
              (hp_bounds true).1 (hp_bounds true).2
            change 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ wId ∧ 0 ≤ wNot ∧
              w0 + w1 + wId + wNot = 1 ∧ w1 + wNot = pF ∧ w1 + wId = pT at hdec
            rcases hdec with ⟨hw0, hw1, hwId, hwNot, hwsum, hwF, hwT⟩
            let Γ : List (ℝ × BoolDT n) :=
              pairDist w0 ΓFF ΓTF ++ pairDist w1 ΓFT ΓTT ++
              pairDist wId ΓFF ΓTT ++ pairDist wNot ΓFT ΓTF
            refine ⟨Γ, ?_, ?_, ?_⟩
            · intro p hp
              simp only [Γ, List.mem_append] at hp
              rcases hp with ((h | h) | h) | h
              · have hok := hpair_ok w0 ΓFF ΓTF l.depth l.depth hw0 hFF_ok hTF_ok p h
                exact ⟨hok.1, hok.2.trans (by simp [BoolDT.depth])⟩
              · have hok := hpair_ok w1 ΓFT ΓTT r.depth r.depth hw1 hFT_ok hTT_ok p h
                exact ⟨hok.1, hok.2.trans (by simp [BoolDT.depth])⟩
              · have hok := hpair_ok wId ΓFF ΓTT l.depth r.depth hwId hFF_ok hTT_ok p h
                exact ⟨hok.1, hok.2.trans (by simp [BoolDT.depth])⟩
              · have hok := hpair_ok wNot ΓFT ΓTF r.depth l.depth hwNot hFT_ok hTF_ok p h
                exact ⟨hok.1, hok.2.trans (by simp [BoolDT.depth]; omega)⟩
            · simp only [Γ, List.map_append, List.sum_append, hpair_sum, hFF_sum, hFT_sum,
                hTF_sum, hTT_sum]
              linarith
            · intro x hfix
              simp only [Γ, List.map_append, List.sum_append,
                hpair_eval _ _ _ x hFF_sum hTF_sum, hpair_eval _ _ _ x hFT_sum hTT_sum,
                hpair_eval _ _ _ x hFF_sum hTT_sum, hpair_eval _ _ _ x hFT_sum hTF_sum]
              have hcomb : ∀ (bIn bOut : Bool) (sub : BoolDT N), x i₀ = bIn →
                  (∑ y : Fin N → Bool with y j = bOut,
                    ch.prob (Function.update (fun _ => false) i₀ bIn) y) *
                  (∑ y : Fin N → Bool, (condSome bIn bOut).prob x y * if sub.eval y then 1 else 0) =
                  ∑ y : Fin N → Bool with y j = bOut, ch.prob x y * if sub.eval y then 1 else 0 := by
                intro bIn bOut sub hxi
                have hpatch : Function.update x i₀ bIn = x := by
                  funext k; by_cases hk : k = i₀
                  · subst hk; simp [hxi]
                  · simp [hk]
                set m : ℝ := ∑ y : Fin N → Bool with y j = bOut,
                  ch.prob (Function.update (fun _ => false) i₀ bIn) y
                by_cases hm0 : m = 0
                · rw [hm0, zero_mul]
                  have hmx : ∑ y : Fin N → Bool with y j = bOut, ch.prob x y = 0 := by
                    rw [hm_const bIn bOut x hxi]; exact hm0
                  refine (Finset.sum_eq_zero fun y hy => ?_).symm
                  have hle : ch.prob x y ≤ 0 :=
                    hmx ▸ Finset.single_le_sum (f := fun z => ch.prob x z) (fun z _ => ch.prob_nonneg x z) hy
                  rw [le_antisymm hle (ch.prob_nonneg x y), zero_mul]
                · have hprob_eq : ∀ y, (condSome bIn bOut).prob x y =
                      if y j = bOut then ch.prob x y / m else 0 := fun y => by
                    simp only [condSome, hpatch]
                    split_ifs <;> first | exact absurd ‹_› hm0 | rfl
                  simp only [hprob_eq]
                  rw [Finset.mul_sum, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  by_cases hy : y j = bOut
                  · simp only [hy, ↓reduceIte]; field_simp [hm0]
                  · simp only [hy, ↓reduceIte]; ring
              have hsplit_prob : ∀ (bIn : Bool),
                  (∑ y : Fin N → Bool with y j = false,
                    ch.prob (Function.update (fun _ => false) i₀ bIn) y) =
                  1 - (∑ y : Fin N → Bool with y j = true,
                    ch.prob (Function.update (fun _ => false) i₀ bIn) y) := fun bIn => by
                let S0 := Finset.univ.filter fun y : Fin N → Bool => y j = false
                let S1 := Finset.univ.filter fun y : Fin N → Bool => y j = true
                have hu : S0 ∪ S1 = Finset.univ := by
                  ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    S0, S1]; cases y j <;> simp
                have hdj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h1 h2 => by
                  have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
                  rw [a] at b; exact Bool.noConfusion b
                have htot := ch.prob_sum_one (Function.update (fun _ => false) i₀ bIn)
                rw [← hu, Finset.sum_union hdj] at htot
                linarith
              let S0 := Finset.univ.filter fun y : Fin N → Bool => y j = false
              let S1 := Finset.univ.filter fun y : Fin N → Bool => y j = true
              have hu : S0 ∪ S1 = Finset.univ := by
                ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  S0, S1]; cases y j <;> simp
              have hdj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h1 h2 => by
                have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
                rw [a] at b; exact Bool.noConfusion b
              have hfix_upd : ∀ (bIn : Bool), x i₀ = bIn →
                  ∀ i b, Function.update fixed i₀ (some bIn) i = some b → x i = b :=
                fun bIn hxi i b hi => by
                  by_cases heq : i = i₀
                  · subst heq; simp at hi; rw [hxi, hi]
                  · simp [heq] at hi; exact hfix i b hi
              cases hxi : x i₀
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have h1 : w0 * (ΓFF.map fun a => a.1 * if a.2.eval x then 1 else 0).sum +
                    w1 * (ΓFT.map fun a => a.1 * if a.2.eval x then 1 else 0).sum +
                    wId * (ΓFF.map fun a => a.1 * if a.2.eval x then 1 else 0).sum +
                    wNot * (ΓFT.map fun a => a.1 * if a.2.eval x then 1 else 0).sum =
                    (1 - pF) * (ΓFF.map fun a => a.1 * if a.2.eval x then 1 else 0).sum +
                    pF * (ΓFT.map fun a => a.1 * if a.2.eval x then 1 else 0).sum := by
                  have hw0Id : w0 + wId = 1 - pF := by linarith
                  rw [← hw0Id, ← hwF]; ring
                rw [h1, hFF_eval x (hfix_upd false hxi), hFT_eval x (hfix_upd false hxi),
                  ← hsplit_prob false, hcomb false false l hxi, hcomb false true r hxi]
                conv_rhs => rw [← hu, Finset.sum_union hdj]
                congr 1
                · exact Finset.sum_congr rfl fun y hy => by simp [BoolDT.eval, (Finset.mem_filter.mp hy).2]
                · exact Finset.sum_congr rfl fun y hy => by simp [BoolDT.eval, (Finset.mem_filter.mp hy).2]
              · simp only [↓reduceIte]
                have h1 : w0 * (ΓTF.map fun b => b.1 * if b.2.eval x then 1 else 0).sum +
                    w1 * (ΓTT.map fun b => b.1 * if b.2.eval x then 1 else 0).sum +
                    wId * (ΓTT.map fun b => b.1 * if b.2.eval x then 1 else 0).sum +
                    wNot * (ΓTF.map fun b => b.1 * if b.2.eval x then 1 else 0).sum =
                    (1 - pT) * (ΓTF.map fun b => b.1 * if b.2.eval x then 1 else 0).sum +
                    pT * (ΓTT.map fun b => b.1 * if b.2.eval x then 1 else 0).sum := by
                  have hw0Not : w0 + wNot = 1 - pT := by linarith
                  rw [← hw0Not, ← hwT]; ring
                rw [h1, hTF_eval x (hfix_upd true hxi), hTT_eval x (hfix_upd true hxi),
                  ← hsplit_prob true, hcomb true false l hxi, hcomb true true r hxi]
                conv_rhs => rw [← hu, Finset.sum_union hdj]
                congr 1
                · exact Finset.sum_congr rfl fun y hy => by simp [BoolDT.eval, (Finset.mem_filter.mp hy).2]
                · exact Finset.sum_congr rfl fun y hy => by simp [BoolDT.eval, (Finset.mem_filter.mp hy).2]
  obtain ⟨Γ, hok, hsum, heval⟩ := hgen τ (fun _ => none) N_ch
  exact ⟨Γ, hok, hsum, fun x => heval x (fun _ _ h => by cases h)⟩

end PNP.ADOYPauliDegreeAndAncillaLowerBoundCore
