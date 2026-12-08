/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SherstovApproxDegreeDualCore

/-!
# `QAC⁰` Circuits, `R^⊗` Normal Form, & Rosenthal (`ITCS '21`) `n`-Nekomata Reductions

This module establishes the foundational `QAC⁰` circuit algebra, normal forms, and `n`-nekomata
clean-parity reductions (paired with `PNP.QAC0RosenthalDepthAndGateBoundsTheorem` for `FFGHZ '06`
and `Rosenthal '21` depth/gate bounds, and `PNP.ADOYPauliDegreeAndAncillaLowerBoundCore` for
`ADOY '25` and `Slote '24`):

1. **Qubit Hilbert Space, `R^⊗` Reflection Gates, & Rosenthal (`ITCS '21`) Normal Form (`Section 1`):**
   - Models `N`-qubit pure state vectors `QState N`, operators `QOp N`, single-qubit layers
     `embedLayer1Q`, generalized controlled-`Z` gates `genCZGate`, and tensor-product reflections
     `genReflGate N S θ = I - 2 |θ_S⟩⟨θ_S| ⊗ I_{Sᶜ}` (`Rosenthal '21`, Section 2).
   - Proves `qac_r_tensor_normal_form` (`Rosenthal '21`, Proposition 2.1,
     `doi:10.4230/LIPIcs.ITCS.2021.32`): every depth-`d` `QAC` circuit computes the identical
     unitary operator as a topology-preserving `R^⊗` normal form `C · L₀` with all single-qubit
     unitaries pushed to the input layer `L₀`.
2. **`n`-Nekomata States & Rosenthal (`ITCS '21`) Clean-Parity Reduction (`Section 2`):**
   - Defines `parityUnitary`, `fanoutUnitary`, `catState`, and `IsNekomataState` (`|ν⟩ =
     (|0^n, ψ₀⟩ + |1^n, ψ₁⟩)/√2`), proves Moore's `H^{⊗(n+1)} U_⊕ H^{⊗(n+1)} = U_F`, and proves
     the exact and approximate `4d + 3`-depth nekomata-to-clean-parity reduction (`Rosenthal '21`,
     Theorem 3.1 / Figure 4).

## Prior-Art & Scope Note

Explicitly deducts `cslib-frontier` (`QAC0Depth2Parity.lean`, Padé–Fenner–Grier–Thierauf 2020 clean
depth-2 exact impossibility only) and extends to arbitrary depth `d ≥ 3`, approximate reductions,
clean/robust ancilla-depth tradeoffs, and hybrid `AC⁰ ◦ QNC⁰` channels.
-/

set_option autoImplicit false

namespace PNP.QAC0CircuitParityAndNekomataCore

open scoped BigOperators
open Matrix

/-! ## Section 1: Qubit Hilbert Spaces, `R^⊗` Gates, & Rosenthal (`ITCS '21`) Normal Form -/

/-- Pure state vector on `N` qubits indexed by computational basis strings `Fin N → Bool`. -/
abbrev QState (N : Nat) := (Fin N → Bool) → ℂ

/-- Linear operator on `N` qubits as a complex square matrix indexed by `Fin N → Bool`. -/
abbrev QOp (N : Nat) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- Quantum Dirac inner product `⟨φ | ψ⟩ = ∑ x, star (φ x) * ψ x`. -/
def qInner {N : Nat} (φ ψ : QState N) : ℂ :=
  ∑ x : Fin N → Bool, star (φ x) * ψ x

/-- Squared Euclidean norm `‖ψ‖² = ∑ x, Complex.normSq (ψ x)`. -/
noncomputable def qNormSq {N : Nat} (ψ : QState N) : ℝ :=
  ∑ x : Fin N → Bool, Complex.normSq (ψ x)

/-- Computational basis vector `|x⟩`. -/
def qKet {N : Nat} (x : Fin N → Bool) : QState N :=
  fun y => if y = x then 1 else 0

/-- Squared norm is always nonnegative. -/
theorem qNormSq_nonneg {N : Nat} (ψ : QState N) : 0 ≤ qNormSq ψ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Real part of `⟨ψ | ψ⟩` equals `qNormSq ψ`, and its imaginary part is `0`. -/
theorem qInner_self {N : Nat} (ψ : QState N) :
    qInner ψ ψ = (qNormSq ψ : ℂ) := by
  simp only [qInner, qNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- Conjugate symmetry of `qInner`: `⟨φ | ψ⟩ = star ⟨ψ | φ⟩`. -/
theorem qInner_conj {N : Nat} (φ ψ : QState N) :
    qInner φ ψ = star (qInner ψ φ) := by
  simp only [qInner, star_sum, star_mul, star_star, mul_comm]

/-- Left-right adjoint identity `⟨φ | A | ψ⟩ = ⟨Aᴴ | φ | ψ⟩`. -/
theorem qInner_mulVec {N : Nat} (A : QOp N) (φ ψ : QState N) :
    qInner φ (A *ᵥ ψ) = qInner (Aᴴ *ᵥ φ) ψ := by
  simp only [qInner, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul, star_star]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Unit-norm preservation for any left-isometric (`Uᴴ * U = 1`) operator. -/
theorem qNormSq_mulVec_of_isometry {N : Nat} {U : QOp N} (hU : Uᴴ * U = 1) (ψ : QState N) :
    qNormSq (U *ᵥ ψ) = qNormSq ψ := by
  have h : qInner (U *ᵥ ψ) (U *ᵥ ψ) = qInner ψ ψ := by
    rw [qInner_mulVec, mulVec_mulVec, hU, one_mulVec]
  rw [qInner_self, qInner_self] at h
  exact Complex.ofReal_injective h

/-- Inner-product invariance for any left-isometric (`Uᴴ * U = 1`) operator. -/
theorem qInner_mulVec_of_isometry {N : Nat} {U : QOp N} (hU : Uᴴ * U = 1) (φ ψ : QState N) :
    qInner (U *ᵥ φ) (U *ᵥ ψ) = qInner φ ψ := by
  rw [qInner_mulVec, mulVec_mulVec, hU, one_mulVec]

/-- Single-qubit `2 × 2` unitary predicate `uᴴ * u = 1 ∧ u * uᴴ = 1`. -/
def IsUnitaryMat {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Matrix ι ι ℂ) : Prop :=
  uᴴ * u = 1 ∧ u * uᴴ = 1

/-- Identity matrix is unitary. -/
theorem isUnitaryMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsUnitaryMat (1 : Matrix ι ι ℂ) :=
  ⟨by simp, by simp⟩

/-- Unitary matrices are closed under multiplication. -/
theorem isUnitaryMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : Matrix ι ι ℂ}
    (ha : IsUnitaryMat a) (hb : IsUnitaryMat b) : IsUnitaryMat (a * b) := by
  constructor
  · calc (a * b)ᴴ * (a * b) = bᴴ * (aᴴ * a) * b := by
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a b]
      _ = bᴴ * 1 * b := by rw [ha.1]
      _ = 1 := by rw [Matrix.mul_one, hb.1]
  · calc (a * b) * (a * b)ᴴ = a * (b * bᴴ) * aᴴ := by
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc b bᴴ aᴴ]
      _ = a * 1 * aᴴ := by rw [hb.2]
      _ = 1 := by rw [Matrix.mul_one, ha.2]

/-- Unitary matrices are closed under conjugate transpose. -/
theorem isUnitaryMat_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Matrix ι ι ℂ}
    (ha : IsUnitaryMat a) : IsUnitaryMat aᴴ :=
  ⟨by rw [conjTranspose_conjTranspose]; exact ha.2,
   by rw [conjTranspose_conjTranspose]; exact ha.1⟩

/-- Standard Hadamard `2 × 2` single-qubit gate `H` over `Bool`. -/
noncomputable def gateH : Matrix Bool Bool ℂ :=
  fun a b => (Real.sqrt 2 : ℂ)⁻¹ * (if a && b then -1 else 1)

/-- Hadamard gate `H` is Hermitian and unitary. -/
theorem gateH_isUnitary : IsUnitaryMat gateH := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hsq]
  have hher : gateHᴴ = gateH := by
    ext a b
    cases a <;> cases b <;> simp [gateH, conjTranspose_apply]
  have hmul : gateH * gateH = 1 := by
    ext a b
    (cases a <;> cases b <;> simp [Matrix.mul_apply, gateH, hinv]); norm_num
  exact ⟨by rw [hher, hmul], by rw [hher, hmul]⟩

/-- Standard single-qubit `NOT` (`X`) gate over `Bool`. -/
def gateX : Matrix Bool Bool ℂ :=
  fun a b => if a != b then 1 else 0

/-- `gateX` is unitary (`X² = I`). -/
theorem gateX_isUnitary : IsUnitaryMat gateX := by
  have hher : gateXᴴ = gateX := by
    ext a b; cases a <;> cases b <;> simp [gateX]
  have hmul : gateX * gateX = 1 := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, gateX]
  exact ⟨by rw [hher, hmul], by rw [hher, hmul]⟩

/-- Tensor product of single-qubit operators `us : Fin N → Matrix Bool Bool ℂ`. -/
def embedLayer1Q (N : Nat) (us : Fin N → Matrix Bool Bool ℂ) : QOp N :=
  fun x y => ∏ i : Fin N, us i (x i) (y i)

/-- Identity single-qubit layer `embedLayer1Q N (fun _ => 1) = 1`. -/
theorem embedLayer1Q_one (N : Nat) :
    embedLayer1Q N (fun _ => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [embedLayer1Q, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hne; push Not at hne; exact h (funext hne)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Matrix product of two single-qubit layers multiplies wirewise. -/
theorem embedLayer1Q_mul (N : Nat) (us vs : Fin N → Matrix Bool Bool ℂ) :
    embedLayer1Q N us * embedLayer1Q N vs = embedLayer1Q N (fun i => us i * vs i) := by
  ext x y
  simp only [embedLayer1Q, Matrix.mul_apply]
  have hprod : (∑ z : Fin N → Bool, (∏ i : Fin N, us i (x i) (z i)) *
      ∏ i : Fin N, vs i (z i) (y i)) =
      ∑ z : Fin N → Bool, ∏ i : Fin N, (us i (x i) (z i) * vs i (z i) (y i)) := by
    refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  exact Fintype.prod_sum (fun i b => us i (x i) b * vs i b (y i)) |>.symm

/-- Conjugate transpose of a single-qubit layer acts wirewise. -/
theorem embedLayer1Q_conjTranspose (N : Nat) (us : Fin N → Matrix Bool Bool ℂ) :
    (embedLayer1Q N us)ᴴ = embedLayer1Q N (fun i => (us i)ᴴ) := by
  ext x y
  simp [embedLayer1Q, star_prod]

/-- A single-qubit layer is unitary if every wire operator is unitary. -/
theorem embedLayer1Q_isUnitary {N : Nat} {us : Fin N → Matrix Bool Bool ℂ}
    (hu : ∀ i, IsUnitaryMat (us i)) : IsUnitaryMat (embedLayer1Q N us) := by
  constructor
  · rw [embedLayer1Q_conjTranspose, embedLayer1Q_mul]
    simpa only [fun i => (hu i).1] using embedLayer1Q_one N
  · rw [embedLayer1Q_conjTranspose, embedLayer1Q_mul]
    simpa only [fun i => (hu i).2] using embedLayer1Q_one N

/-- Mono-product pure state `⨂_{i : Fin N} |φ_i⟩` (`Rosenthal '21`, Section 2). -/
def monoProductState {N : Nat} (φs : Fin N → Bool → ℂ) : QState N :=
  fun x => ∏ i : Fin N, φs i (x i)

/-- Applying a single-qubit layer to a mono-product state yields a mono-product state. -/
theorem embedLayer1Q_mulVec_monoProduct {N : Nat}
    (us : Fin N → Matrix Bool Bool ℂ) (φs : Fin N → Bool → ℂ) :
    embedLayer1Q N us *ᵥ monoProductState φs =
      monoProductState (fun i => us i *ᵥ φs i) := by
  ext x
  simp only [mulVec, dotProduct, embedLayer1Q, monoProductState]
  have hprod : (∑ y : Fin N → Bool, (∏ i : Fin N, us i (x i) (y i)) *
      ∏ i : Fin N, φs i (y i)) =
      ∑ y : Fin N → Bool, ∏ i : Fin N, (us i (x i) (y i) * φs i (y i)) := by
    refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
  rw [hprod]
  exact (Fintype.prod_sum (fun i b => us i (x i) b * φs i b)).symm

/-- Generalized controlled-`Z` gate on wire subset `S`: negates `x` iff `∀ i ∈ S, x i = true`. -/
def genCZGate (N : Nat) (S : Finset (Fin N)) : QOp N :=
  diagonal fun x => if ∀ i ∈ S, x i = true then (-1 : ℂ) else 1

/-- Every `genCZGate` is Hermitian and unitary (`Z_S² = I`). -/
theorem genCZGate_isUnitary (N : Nat) (S : Finset (Fin N)) :
    IsUnitaryMat (genCZGate N S) := by
  have hher : (genCZGate N S)ᴴ = genCZGate N S := by
    ext x y
    by_cases h : x = y
    · subst h; simp only [conjTranspose_apply, genCZGate, diagonal_apply_eq]; split_ifs <;> simp
    · simp [conjTranspose_apply, genCZGate, diagonal_apply_ne, h, Ne.symm h]
  have hmul : genCZGate N S * genCZGate N S = 1 := by
    ext x y
    simp only [genCZGate, diagonal_mul_diagonal, diagonal_apply, one_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> norm_num
    · simp [h]
  exact ⟨by rw [hher, hmul], by rw [hher, hmul]⟩

/-- Local mono-product reflection gate `R_θ = I - 2 |θ_S⟩⟨θ_S| ⊗ I_{Sᶜ}` acting on `S ⊆ Fin N`
(`Rosenthal '21`, Section 2). -/
def genReflGate (N : Nat) (S : Finset (Fin N)) (θ : Fin N → Bool → ℂ) : QOp N :=
  fun x y =>
    if ∀ i, i ∉ S → x i = y i then
      (if x = y then 1 else 0) - 2 * (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))
    else 0

/-- Predicate asserting each qubit component `θ i` of a reflection `R_θ` is a unit vector. -/
def IsUnitLocalState {N : Nat} (S : Finset (Fin N)) (θ : Fin N → Bool → ℂ) : Prop :=
  ∀ i ∈ S, star (θ i false) * θ i false + star (θ i true) * θ i true = 1

/-- Conjugating a mono-product reflection `genReflGate N S θ` by any single-qubit unitary layer
`embedLayer1Q N us` produces `genReflGate N S (fun i => us i *ᵥ θ i)` (`Rosenthal '21`, Eq. (1)). -/
theorem embedLayer1Q_conj_genReflGate {N : Nat} {S : Finset (Fin N)}
    {us : Fin N → Matrix Bool Bool ℂ} (hu : ∀ i, IsUnitaryMat (us i))
    (θ : Fin N → Bool → ℂ) :
    embedLayer1Q N us * genReflGate N S θ * (embedLayer1Q N us)ᴴ =
      genReflGate N S (fun i => us i *ᵥ θ i) := by
  have hU := embedLayer1Q_isUnitary hu
  let P : QOp N := fun a b =>
    if ∀ i, i ∉ S → a i = b i then (∏ i ∈ S, θ i (a i)) * (∏ i ∈ S, star (θ i (b i))) else 0
  have hsplit : genReflGate N S θ = (1 : QOp N) - (2 : ℂ) • P := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [genReflGate, P]
    by_cases h2 : x = y
    · subst h2; simp only [implies_true, ↓reduceIte]; ring
    · simp only [h2, ↓reduceIte]
      split_ifs <;> ring
  rw [hsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.2]
  ext x y
  have hPconj : (embedLayer1Q N us * P * (embedLayer1Q N us)ᴴ) x y =
      if ∀ i, i ∉ S → x i = y i then
        (∏ i ∈ S, (us i *ᵥ θ i) (x i)) * (∏ i ∈ S, star ((us i *ᵥ θ i) (y i)))
      else 0 := by
    have hfactor : ∀ b : Fin N → Bool,
        (embedLayer1Q N us * P) x b =
          (∏ i ∈ S, (us i *ᵥ θ i) (x i)) *
            (∏ i ∈ Sᶜ, us i (x i) (b i)) * (∏ i ∈ S, star (θ i (b i))) := by
      intro b
      rw [Matrix.mul_apply]
      dsimp only [embedLayer1Q, P]
      have hfilt : (∑ a : Fin N → Bool, (∏ i : Fin N, us i (x i) (a i)) *
          if ∀ i, i ∉ S → a i = b i then
            (∏ i ∈ S, θ i (a i)) * (∏ i ∈ S, star (θ i (b i)))
          else 0) =
          (∑ a ∈ Finset.univ.filter (fun a : Fin N → Bool => ∀ i, i ∉ S → a i = b i),
            (∏ i : Fin N, us i (x i) (a i)) *
              ((∏ i ∈ S, θ i (a i)) * (∏ i ∈ S, star (θ i (b i))))) := by
        simp_rw [mul_ite, mul_zero]
        rw [Finset.sum_filter]
      rw [hfilt]
      let fSub : (S → Bool) → (Fin N → Bool) := fun s i =>
        if hi : i ∈ S then s ⟨i, hi⟩ else b i
      have heq_sum : (∑ a ∈ Finset.univ.filter (fun a : Fin N → Bool => ∀ i, i ∉ S → a i = b i),
          (∏ i : Fin N, us i (x i) (a i)) *
            ((∏ i ∈ S, θ i (a i)) * (∏ i ∈ S, star (θ i (b i))))) =
          ∑ s : S → Bool,
            (∏ i : Fin N, us i (x i) (fSub s i)) *
              ((∏ i ∈ S, θ i (fSub s i)) * (∏ i ∈ S, star (θ i (b i)))) := by
        refine Finset.sum_bij (fun a _ i => a i.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hEq
          funext i
          by_cases hi : i ∈ S
          · exact congrFun hEq ⟨i, hi⟩
          · rw [(Finset.mem_filter.mp ha₁).2 i hi, (Finset.mem_filter.mp ha₂).2 i hi]
        · intro s _
          refine ⟨fSub s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
          · simp [fSub, hi]
          · funext ⟨i, hi⟩; simp [fSub, hi]
        · intro a ha
          have hfa : fSub (fun i => a i.1) = a := by
            funext i
            by_cases hi : i ∈ S
            · simp [fSub, hi]
            · simp [fSub, hi, (Finset.mem_filter.mp ha).2 i hi]
          rw [hfa]
      rw [heq_sum]
      have hterm : ∀ s : S → Bool,
          (∏ i : Fin N, us i (x i) (fSub s i)) *
            ((∏ i ∈ S, θ i (fSub s i)) * (∏ i ∈ S, star (θ i (b i)))) =
          ((∏ i ∈ Sᶜ, us i (x i) (b i)) * (∏ i ∈ S, star (θ i (b i)))) *
            ∏ i : S, (us i.1 (x i.1) (s i) * θ i.1 (s i)) := by
        intro s
        have hsplitProd : (∏ i : Fin N, us i (x i) (fSub s i)) =
            (∏ i ∈ S, us i (x i) (fSub s i)) * (∏ i ∈ Sᶜ, us i (x i) (fSub s i)) :=
          (Finset.prod_mul_prod_compl S (fun i => us i (x i) (fSub s i))).symm
        have hS1 : (∏ i ∈ S, us i (x i) (fSub s i)) * (∏ i ∈ S, θ i (fSub s i)) =
            ∏ i : S, (us i.1 (x i.1) (s i) * θ i.1 (s i)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [fSub, i.2]
        have hS2 : (∏ i ∈ Sᶜ, us i (x i) (fSub s i)) = ∏ i ∈ Sᶜ, us i (x i) (b i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [fSub, hni]
        rw [hsplitProd, hS2]
        calc
          ((∏ i ∈ S, us i (x i) (fSub s i)) * ∏ i ∈ Sᶜ, us i (x i) (b i)) *
              ((∏ i ∈ S, θ i (fSub s i)) * ∏ i ∈ S, star (θ i (b i)))
            = ((∏ i ∈ Sᶜ, us i (x i) (b i)) * ∏ i ∈ S, star (θ i (b i))) *
                ((∏ i ∈ S, us i (x i) (fSub s i)) * ∏ i ∈ S, θ i (fSub s i)) := by ring
          _ = _ := by rw [hS1]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsumS : (∑ s : S → Bool, ∏ i : S, (us i.1 (x i.1) (s i) * θ i.1 (s i))) =
          ∏ i ∈ S, (us i *ᵥ θ i) (x i) := by
        rw [← Fintype.prod_sum (fun (i : S) (c : Bool) => us i.1 (x i.1) c * θ i.1 c),
          ← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [mulVec, dotProduct]
      rw [hsumS]
      ring
    simp only [Matrix.mul_apply, hfactor, embedLayer1Q_conjTranspose, embedLayer1Q]
    have hsplitB : ∀ b : Fin N → Bool,
        ((∏ i ∈ S, (us i *ᵥ θ i) (x i)) * (∏ i ∈ Sᶜ, us i (x i) (b i)) *
            (∏ i ∈ S, star (θ i (b i)))) *
          (∏ i : Fin N, (us i)ᴴ (b i) (y i)) =
        (∏ i ∈ S, (us i *ᵥ θ i) (x i)) *
          ((∏ i ∈ Sᶜ, us i (x i) (b i) * (us i)ᴴ (b i) (y i)) *
            (∏ i ∈ S, star (θ i (b i)) * (us i)ᴴ (b i) (y i))) := by
      intro b
      have hb1 : (∏ i : Fin N, (us i)ᴴ (b i) (y i)) =
          (∏ i ∈ S, (us i)ᴴ (b i) (y i)) * (∏ i ∈ Sᶜ, (us i)ᴴ (b i) (y i)) :=
        (Finset.prod_mul_prod_compl S (fun i => (us i)ᴴ (b i) (y i))).symm
      rw [hb1]
      have h1 : (∏ i ∈ Sᶜ, us i (x i) (b i)) * (∏ i ∈ Sᶜ, (us i)ᴴ (b i) (y i)) =
          ∏ i ∈ Sᶜ, us i (x i) (b i) * (us i)ᴴ (b i) (y i) :=
        (Finset.prod_mul_distrib).symm
      have h2 : (∏ i ∈ S, star (θ i (b i))) * (∏ i ∈ S, (us i)ᴴ (b i) (y i)) =
          ∏ i ∈ S, star (θ i (b i)) * (us i)ᴴ (b i) (y i) :=
        (Finset.prod_mul_distrib).symm
      calc
        ((∏ i ∈ S, (us i *ᵥ θ i) (x i)) * (∏ i ∈ Sᶜ, us i (x i) (b i)) *
            (∏ i ∈ S, star (θ i (b i)))) *
            ((∏ i ∈ S, (us i)ᴴ (b i) (y i)) * ∏ i ∈ Sᶜ, (us i)ᴴ (b i) (y i))
          = (∏ i ∈ S, (us i *ᵥ θ i) (x i)) *
              (((∏ i ∈ Sᶜ, us i (x i) (b i)) * ∏ i ∈ Sᶜ, (us i)ᴴ (b i) (y i)) *
                ((∏ i ∈ S, star (θ i (b i))) * ∏ i ∈ S, (us i)ᴴ (b i) (y i))) := by ring
        _ = _ := by rw [h1, h2]
    simp_rw [hsplitB, ← Finset.mul_sum]
    have hsumB : (∑ b : Fin N → Bool,
        (∏ i ∈ Sᶜ, us i (x i) (b i) * (us i)ᴴ (b i) (y i)) *
          (∏ i ∈ S, star (θ i (b i)) * (us i)ᴴ (b i) (y i))) =
        (∏ i ∈ Sᶜ, ∑ c : Bool, us i (x i) c * (us i)ᴴ c (y i)) *
          (∏ i ∈ S, ∑ c : Bool, star (θ i c) * (us i)ᴴ c (y i)) := by
      let join : (↥(Sᶜ) → Bool) × (↥S → Bool) → (Fin N → Bool) := fun ⟨g, f⟩ i =>
        if hi : i ∈ S then f ⟨i, hi⟩ else g ⟨i, Finset.mem_compl.mpr hi⟩
      have heq_b : (∑ b : Fin N → Bool,
          (∏ i ∈ Sᶜ, us i (x i) (b i) * (us i)ᴴ (b i) (y i)) *
            (∏ i ∈ S, star (θ i (b i)) * (us i)ᴴ (b i) (y i))) =
          ∑ p : (↥(Sᶜ) → Bool) × (↥S → Bool),
            (∏ i : ↥(Sᶜ), us i.1 (x i.1) (p.1 i) * (us i.1)ᴴ (p.1 i) (y i.1)) *
              (∏ i : ↥S, star (θ i.1 (p.2 i)) * (us i.1)ᴴ (p.2 i) (y i.1)) := by
        refine (Finset.sum_bij (fun p _ => join p) ?_ ?_ ?_ ?_).symm
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ hEq
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · have hi := congrFun hEq i.1
            simpa [join, Finset.mem_compl.mp i.2] using hi
          · have hi := congrFun hEq i.1
            simpa [join, i.2] using hi
        · intro b _
          refine ⟨(fun i => b i.1, fun i => b i.1), Finset.mem_univ _, ?_⟩
          funext i; by_cases hi : i ∈ S <;> simp [join, hi]
        · intro p _
          rw [← Finset.prod_coe_sort Sᶜ, ← Finset.prod_coe_sort S]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            simp [join, Finset.mem_compl.mp i.2]
          · refine Finset.prod_congr rfl fun i _ => ?_
            simp [join, i.2]
      rw [heq_b, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Fintype.prod_sum (fun (i : ↥(Sᶜ)) (c : Bool) => us i.1 (x i.1) c * (us i.1)ᴴ c (y i.1)),
        ← Fintype.prod_sum (fun (i : ↥S) (c : Bool) => star (θ i.1 c) * (us i.1)ᴴ c (y i.1))]
      congr 1
      · exact Finset.prod_coe_sort Sᶜ (fun i => ∑ c : Bool, us i (x i) c * (us i)ᴴ c (y i))
      · exact Finset.prod_coe_sort S (fun i => ∑ c : Bool, star (θ i c) * (us i)ᴴ c (y i))
    rw [hsumB]
    have hcompl : (∏ i ∈ Sᶜ, ∑ c : Bool, us i (x i) c * (us i)ᴴ c (y i)) =
        if ∀ i, i ∉ S → x i = y i then 1 else 0 := by
      have hterm : ∀ i ∈ Sᶜ, (∑ c : Bool, us i (x i) c * (us i)ᴴ c (y i)) =
          if x i = y i then 1 else 0 := by
        intro i _
        have hm : (∑ c : Bool, us i (x i) c * (us i)ᴴ c (y i)) = (us i * (us i)ᴴ) (x i) (y i) := by
          simp [Matrix.mul_apply]
        rw [hm, (hu i).2, Matrix.one_apply]
      rw [Finset.prod_congr rfl hterm]
      by_cases hxy : ∀ i, i ∉ S → x i = y i
      · rw [ite_eq_left_iff.mpr fun hn => absurd hxy hn]
        exact Finset.prod_eq_one fun i hi =>
          ite_eq_left_iff.mpr fun hn => absurd (hxy i (Finset.mem_compl.mp hi)) hn
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxy]
        push Not at hxy
        obtain ⟨i₀, hi₀, hne⟩ := hxy
        exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi₀) (by simp [hne])
    have hSstar : (∏ i ∈ S, ∑ c : Bool, star (θ i c) * (us i)ᴴ c (y i)) =
        ∏ i ∈ S, star ((us i *ᵥ θ i) (y i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [mulVec, dotProduct, conjTranspose_apply, star_mul, mul_comm]
    rw [hcompl, hSstar]
    split_ifs <;> ring
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hPconj]
  dsimp only [genReflGate]
  by_cases h2 : x = y
  · subst h2; simp only [implies_true, ↓reduceIte]; ring
  · simp only [h2, ↓reduceIte]
    split_ifs <;> ring


/-- Every reflection gate `genReflGate N S θ` is Hermitian (`R_θᴴ = R_θ`). -/
theorem genReflGate_conjTranspose_eq_self (N : Nat) (S : Finset (Fin N))
    (θ : Fin N → Bool → ℂ) :
    (genReflGate N S θ)ᴴ = genReflGate N S θ := by
  ext x y
  simp only [conjTranspose_apply, genReflGate]
  by_cases h1 : ∀ i, i ∉ S → y i = x i
  · have h1' : ∀ i, i ∉ S → x i = y i := fun i hi => (h1 i hi).symm
    rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn,
      ite_eq_left_iff.mpr fun hn => absurd h1' hn]
    by_cases h2 : x = y
    · subst h2; simp [mul_comm, mul_assoc]
    · have h2' : y ≠ x := Ne.symm h2
      simp only [h2, h2', ↓reduceIte, star_sub, star_mul, star_prod, star_star, star_zero]
      have h2star : star (2 : ℂ) = 2 := by simp
      rw [h2star]
      ring
  · have h1' : ¬ (∀ i, i ∉ S → x i = y i) := fun h => h1 fun i hi => (h i hi).symm
    rw [ite_eq_right_iff.mpr fun h => absurd h h1,
      ite_eq_right_iff.mpr fun h => absurd h h1', star_zero]

/-- Conjugating a single-qubit local unit vector by a unitary preserves `IsUnitLocalState`. -/
theorem isUnitLocalState_mulVec {N : Nat} {S : Finset (Fin N)}
    {us : Fin N → Matrix Bool Bool ℂ} (hu : ∀ i, IsUnitaryMat (us i))
    {θ : Fin N → Bool → ℂ} (hθ : IsUnitLocalState S θ) :
    IsUnitLocalState S (fun i => us i *ᵥ θ i) := by
  intro i hi
  have h1 : (∑ b : Bool, star ((us i *ᵥ θ i) b) * (us i *ᵥ θ i) b) =
      ∑ b : Bool, star (θ i b) * θ i b := by
    have hid : (us i)ᴴ * us i = 1 := (hu i).1
    calc
      ∑ b : Bool, star ((us i *ᵥ θ i) b) * (us i *ᵥ θ i) b
        = ∑ b : Bool, (∑ a : Bool, star (θ i a) * star (us i b a)) *
            (∑ c : Bool, us i b c * θ i c) := by
            simp only [mulVec, dotProduct, star_sum, star_mul]
      _ = ∑ b : Bool, ∑ a : Bool, ∑ c : Bool,
            star (θ i a) * (star (us i b a) * us i b c) * θ i c := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a : Bool, ∑ c : Bool, ∑ b : Bool,
            star (θ i a) * (star (us i b a) * us i b c) * θ i c := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Bool, star (θ i a) * (((us i)ᴴ * us i) *ᵥ θ i) a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ x : Bool, star (θ i x) * θ i x := by rw [hid, one_mulVec]
  simp only [Fintype.sum_bool] at h1
  have hθi := hθ i hi
  calc
    star ((us i *ᵥ θ i) false) * (us i *ᵥ θ i) false +
        star ((us i *ᵥ θ i) true) * (us i *ᵥ θ i) true
      = star (θ i false) * θ i false + star (θ i true) * θ i true := by
          simpa [add_comm] using h1
    _ = 1 := hθi

/-- Every mono-product reflection `genReflGate N S θ` on a unit local state squares to `1`. -/
theorem genReflGate_mul_self {N : Nat} {S : Finset (Fin N)} {θ : Fin N → Bool → ℂ}
    (hθ : IsUnitLocalState S θ) :
    genReflGate N S θ * genReflGate N S θ = 1 := by
  let P : QOp N := fun a b =>
    if ∀ i, i ∉ S → a i = b i then (∏ i ∈ S, θ i (a i)) * (∏ i ∈ S, star (θ i (b i))) else 0
  have hsplit : genReflGate N S θ = (1 : QOp N) - (2 : ℂ) • P := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [genReflGate, P]
    by_cases h2 : x = y
    · subst h2; simp only [implies_true, ↓reduceIte]; ring
    · simp only [h2, ↓reduceIte]; split_ifs <;> ring
  have hPP : P * P = P := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp only [P]
    by_cases hxy : ∀ i, i ∉ S → x i = y i
    · rw [ite_eq_left_iff.mpr fun h => absurd hxy h]
      let fSub : (↥S → Bool) → (Fin N → Bool) := fun s i =>
        if hi : i ∈ S then s ⟨i, hi⟩ else x i
      have hfilt : (∑ z : Fin N → Bool,
          (if ∀ i, i ∉ S → x i = z i then
            (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (z i))) else 0) *
          (if ∀ i, i ∉ S → z i = y i then
            (∏ i ∈ S, θ i (z i)) * (∏ i ∈ S, star (θ i (y i))) else 0)) =
          ∑ s : ↥S → Bool,
            ((∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))) *
              ∏ i : ↥S, (star (θ i.1 (s i)) * θ i.1 (s i)) := by
        have hif : (∑ z : Fin N → Bool,
            (if ∀ i, i ∉ S → x i = z i then
              (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (z i))) else 0) *
            (if ∀ i, i ∉ S → z i = y i then
              (∏ i ∈ S, θ i (z i)) * (∏ i ∈ S, star (θ i (y i))) else 0)) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => ∀ i, i ∉ S → x i = z i),
              ((∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))) *
                ∏ i ∈ S, (star (θ i (z i)) * θ i (z i)) := by
          have hzero : ∀ z : Fin N → Bool,
              (if ∀ i, i ∉ S → x i = z i then
                (∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (z i))) else 0) *
              (if ∀ i, i ∉ S → z i = y i then
                (∏ i ∈ S, θ i (z i)) * (∏ i ∈ S, star (θ i (y i))) else 0) =
              if ∀ i, i ∉ S → x i = z i then
                ((∏ i ∈ S, θ i (x i)) * (∏ i ∈ S, star (θ i (y i)))) *
                  ∏ i ∈ S, (star (θ i (z i)) * θ i (z i))
              else 0 := by
            intro z
            by_cases hxz : ∀ i, i ∉ S → x i = z i
            · have hzy : ∀ i, i ∉ S → z i = y i := fun i hi => (hxz i hi).symm.trans (hxy i hi)
              rw [ite_eq_left_iff.mpr fun h => absurd hxz h,
                ite_eq_left_iff.mpr fun h => absurd hzy h,
                ite_eq_left_iff.mpr fun h => absurd hxz h]
              have hzp : (∏ i ∈ S, star (θ i (z i))) * (∏ i ∈ S, θ i (z i)) =
                  ∏ i ∈ S, (star (θ i (z i)) * θ i (z i)) := Finset.prod_mul_distrib.symm
              calc
                ((∏ i ∈ S, θ i (x i)) * ∏ i ∈ S, star (θ i (z i))) *
                    ((∏ i ∈ S, θ i (z i)) * ∏ i ∈ S, star (θ i (y i)))
                  = ((∏ i ∈ S, θ i (x i)) * ∏ i ∈ S, star (θ i (y i))) *
                      ((∏ i ∈ S, star (θ i (z i))) * ∏ i ∈ S, θ i (z i)) := by ring
                _ = _ := by rw [hzp]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hxz,
                ite_eq_right_iff.mpr fun h => absurd h hxz, zero_mul]
          simp_rw [hzero, Finset.sum_filter]
        rw [hif]
        refine Finset.sum_bij (fun z _ i => z i.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro z₁ hz₁ z₂ hz₂ hEq
          funext i
          by_cases hi : i ∈ S
          · exact congrFun hEq ⟨i, hi⟩
          · rw [← (Finset.mem_filter.mp hz₁).2 i hi, ← (Finset.mem_filter.mp hz₂).2 i hi]
        · intro s _
          refine ⟨fSub s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
          · simp [fSub, hi]
          · funext ⟨i, hi⟩; simp [fSub, hi]
        · intro z _
          congr 1
          rw [← Finset.prod_coe_sort S]
      rw [hfilt, ← Finset.mul_sum]
      have hunit : (∑ s : ↥S → Bool, ∏ i : ↥S, (star (θ i.1 (s i)) * θ i.1 (s i))) = 1 := by
        rw [← Fintype.prod_sum (fun (i : ↥S) (b : Bool) => star (θ i.1 b) * θ i.1 b)]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [Fintype.sum_bool, add_comm]
        exact hθ i.1 i.2
      rw [hunit, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ i, i ∉ S → x i = z i
      · have hzy : ¬ (∀ i, i ∉ S → z i = y i) := fun h => hxy fun i hi => (hxz i hi).trans (h i hi)
        rw [ite_eq_right_iff.mpr fun h => absurd h hzy, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxz, zero_mul]
  have hB : ((2 : ℂ) • P) * ((1 : QOp N) - (2 : ℂ) • P) = (2 : ℂ) • P - (4 : ℂ) • P := by
    rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hPP, smul_smul]
    norm_num
  rw [hsplit, Matrix.sub_mul, Matrix.one_mul, hB]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Every mono-product reflection on a unit local state is unitary. -/
theorem genReflGate_isUnitary {N : Nat} {S : Finset (Fin N)} {θ : Fin N → Bool → ℂ}
    (hθ : IsUnitLocalState S θ) : IsUnitaryMat (genReflGate N S θ) :=
  ⟨by rw [genReflGate_conjTranspose_eq_self, genReflGate_mul_self hθ],
   by rw [genReflGate_conjTranspose_eq_self, genReflGate_mul_self hθ]⟩

/-- The computational-basis ket `|true⟩` (i.e. `|1⟩`) is a unit local state on every wire subset. -/
theorem isUnitLocalState_ket1 (N : Nat) (S : Finset (Fin N)) :
    IsUnitLocalState S (fun _ b => if b then (1 : ℂ) else 0) := by
  intro _ _; simp

/-- Exact equality `genCZGate N S = genReflGate N S |1^S⟩`. -/
theorem genCZGate_eq_genReflGate (N : Nat) (S : Finset (Fin N)) :
    genCZGate N S = genReflGate N S (fun _ b => if b then 1 else 0) := by
  have hstar_ind : ∀ b : Bool, star (if b = true then (1 : ℂ) else 0) =
      if b = true then 1 else 0 := fun b => by cases b <;> simp
  ext x y
  simp only [genCZGate, diagonal_apply, genReflGate, hstar_ind]
  by_cases h2 : x = y
  · subst h2
    simp only [implies_true, ↓reduceIte]
    by_cases hall : ∀ i ∈ S, x i = true
    · have hp : (∏ i ∈ S, if x i = true then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hall i hi]
      rw [ite_eq_left_iff.mpr fun h => absurd hall h, hp]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
      push Not at hall
      obtain ⟨i₀, hi₀, hfi⟩ := hall
      have hfalse : x i₀ = false := Bool.eq_false_iff.mpr hfi
      have hp : (∏ i ∈ S, if x i = true then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero hi₀ (by simp [hfalse])
      rw [hp]
      norm_num
  · simp only [h2, ↓reduceIte]
    by_cases h1 : ∀ i, i ∉ S → x i = y i
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
      have hex : ∃ i ∈ S, x i ≠ y i := by
        by_contra hno
        push Not at hno
        apply h2
        funext i
        by_cases hi : i ∈ S
        · exact hno i hi
        · exact h1 i hi
      obtain ⟨i₀, hi₀, hne⟩ := hex
      cases hx : x i₀ <;> cases hy : y i₀
      · exact absurd (hx.trans hy.symm) hne
      · have hp : (∏ i ∈ S, if x i = true then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀ (by simp [hx])
        simp [hp]
      · have hp : (∏ i ∈ S, if y i = true then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀ (by simp [hy])
        simp [hp]
      · exact absurd (hx.trans hy.symm) hne
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]

/-- A multi-qubit `R^⊗` reflection gate bundled with its support and unit-local-state proof. -/
structure QACReflGate (N : Nat) where
  supp : Finset (Fin N)
  state : Fin N → Bool → ℂ
  unit : IsUnitLocalState supp state

/-- Matrix semantics of a `QACReflGate`. -/
def QACReflGate.toOp {N : Nat} (g : QACReflGate N) : QOp N :=
  genReflGate N g.supp g.state

/-- Generalized `CZ` gate packaged as a `QACReflGate`. -/
def mkCZGate (N : Nat) (S : Finset (Fin N)) : QACReflGate N :=
  ⟨S, fun _ b => if b then 1 else 0, isUnitLocalState_ket1 N S⟩

/-- `mkCZGate` evaluates to `genCZGate`. -/
@[simp] theorem mkCZGate_toOp (N : Nat) (S : Finset (Fin N)) :
    (mkCZGate N S).toOp = genCZGate N S :=
  (genCZGate_eq_genReflGate N S).symm

/-- Conjugating a single `QACReflGate` by a unitary single-qubit layer `embedLayer1Q N us`. -/
def QACReflGate.conj1Q {N : Nat} (us : Fin N → Matrix Bool Bool ℂ)
    (hu : ∀ i, IsUnitaryMat (us i)) (g : QACReflGate N) : QACReflGate N :=
  ⟨g.supp, fun i => us i *ᵥ g.state i, isUnitLocalState_mulVec hu g.unit⟩

/-- Matrix semantics of `QACReflGate.conj1Q`. -/
theorem QACReflGate.conj1Q_toOp {N : Nat} (us : Fin N → Matrix Bool Bool ℂ)
    (hu : ∀ i, IsUnitaryMat (us i)) (g : QACReflGate N) :
    (g.conj1Q us hu).toOp = embedLayer1Q N us * g.toOp * (embedLayer1Q N us)ᴴ :=
  (embedLayer1Q_conj_genReflGate hu g.state).symm

/-- Generalized `k`-qubit controlled-`NOT` (`Toffoli`) unitary acting on target `targ` controlled by `ctrls`. -/
def toffoliOp (N : Nat) (ctrls : Finset (Fin N)) (targ : Fin N) : QOp N :=
  Matrix.of fun x y => if ∀ i, i ≠ targ → x i = y i then
    if (if ∀ c ∈ ctrls, y c = true then !y targ else y targ) = x targ then 1 else 0
  else 0

/-- Clean permutation formula for `toffoliOp`: `|x⟩ ↦ |x[targ := x targ ⊕ ∧_{c ∈ ctrls} x c]⟩`. -/
theorem toffoliOp_mulVec_ket {N : Nat} (ctrls : Finset (Fin N)) (targ : Fin N)
    (y : Fin N → Bool) :
    toffoliOp N ctrls targ *ᵥ qKet y =
      qKet (Function.update y targ (xor (y targ) (decide (∀ c ∈ ctrls, y c = true)))) := by
  ext x
  simp only [toffoliOp, Matrix.of_apply, mulVec, dotProduct, qKet]
  have hsum : (∑ z : Fin N → Bool,
      (if ∀ i, i ≠ targ → x i = z i then
        if (if ∀ c ∈ ctrls, z c = true then !z targ else z targ) = x targ then (1 : ℂ) else 0
      else 0) * (if z = y then 1 else 0)) =
      if ∀ i, i ≠ targ → x i = y i then
        if (if ∀ c ∈ ctrls, y c = true then !y targ else y targ) = x targ then 1 else 0
      else 0 := by
    have hterm : ∀ z : Fin N → Bool,
        (if ∀ i, i ≠ targ → x i = z i then
          if (if ∀ c ∈ ctrls, z c = true then !z targ else z targ) = x targ then (1 : ℂ) else 0
        else 0) * (if z = y then 1 else 0) =
        if z = y then
          (if ∀ i, i ≠ targ → x i = y i then
            if (if ∀ c ∈ ctrls, y c = true then !y targ else y targ) = x targ then 1 else 0
          else 0)
        else 0 := by
      intro z
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [hzy]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  by_cases hupd : x = Function.update y targ (xor (y targ) (decide (∀ c ∈ ctrls, y c = true)))
  · subst hupd
    have hneq : ∀ i, i ≠ targ → Function.update y targ
        (xor (y targ) (decide (∀ c ∈ ctrls, y c = true))) i = y i :=
      fun i hi => Function.update_of_ne hi _ _
    rw [ite_eq_left_iff.mpr fun h => absurd hneq h]
    simp only [Function.update_self, ↓reduceIte]
    by_cases hc : ∀ c ∈ ctrls, y c = true
    · have hd : decide (∀ c ∈ ctrls, y c = true) = true := decide_eq_true hc
      rw [ite_eq_left_iff.mpr fun h => absurd hc h, hd]
      cases y targ <;> rfl
    · have hd : decide (∀ c ∈ ctrls, y c = true) = false := decide_eq_false hc
      rw [ite_eq_right_iff.mpr fun h => absurd h hc, hd, Bool.xor_false]
      simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hupd]
    by_cases hneq : ∀ i, i ≠ targ → x i = y i
    · rw [ite_eq_left_iff.mpr fun h => absurd hneq h]
      have hxt : x targ ≠ xor (y targ) (decide (∀ c ∈ ctrls, y c = true)) := by
        intro heq
        apply hupd
        funext i
        by_cases hi : i = targ
        · subst hi; simp [heq]
        · rw [Function.update_of_ne hi, hneq i hi]
      by_cases hc : ∀ c ∈ ctrls, y c = true
      · have hd : decide (∀ c ∈ ctrls, y c = true) = true := decide_eq_true hc
        rw [hd] at hxt
        rw [ite_eq_left_iff.mpr fun h => absurd hc h]
        have hne2 : (!y targ) ≠ x targ := by
          cases hyt : y targ <;> cases hxtb : x targ <;> simp_all
        rw [ite_eq_right_iff.mpr fun h => absurd h hne2]
      · have hd : decide (∀ c ∈ ctrls, y c = true) = false := decide_eq_false hc
        rw [hd, Bool.xor_false] at hxt
        rw [ite_eq_right_iff.mpr fun h => absurd h hc]
        rw [ite_eq_right_iff.mpr fun h => absurd h hxt.symm]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hneq]

/-- Single-layer `QAC` block: pairwise-disjoint multi-qubit `R^⊗` gates preceded by a single-qubit
unitary layer (`Rosenthal '21`, Section 2). -/
structure QACLayer (N : Nat) where
  pre1Q : Fin N → Matrix Bool Bool ℂ
  pre1Q_unitary : ∀ i, IsUnitaryMat (pre1Q i)
  gates : List (QACReflGate N)
  gates_disjoint : gates.Pairwise (fun g₁ g₂ => Disjoint g₁.supp g₂.supp)

/-- Product of all reflection gates in a `QACLayer`. -/
def QACLayer.gatesOp {N : Nat} (L : QACLayer N) : QOp N :=
  L.gates.foldr (fun g acc => g.toOp * acc) 1

/-- Unitary matrix evaluation of a single `QACLayer` (`gatesOp * embedLayer1Q pre1Q`). -/
def QACLayer.evalOp {N : Nat} (L : QACLayer N) : QOp N :=
  L.gatesOp * embedLayer1Q N L.pre1Q

/-- Multi-qubit support list (layer topology) of a `QACLayer`. -/
def QACLayer.topology {N : Nat} (L : QACLayer N) : List (Finset (Fin N)) :=
  L.gates.map QACReflGate.supp

/-- A general `QAC` circuit `L_d M_d ⋯ M_1 L_0`: layers preceded from outside by `post1Q`. -/
structure QACCircuit (N : Nat) where
  post1Q : Fin N → Matrix Bool Bool ℂ
  post1Q_unitary : ∀ i, IsUnitaryMat (post1Q i)
  layers : List (QACLayer N)

/-- Total multi-qubit depth of a `QACCircuit`. -/
def QACCircuit.depth {N : Nat} (C : QACCircuit N) : Nat :=
  C.layers.length

/-- Total multi-qubit gate count (size) of a `QACCircuit`. -/
def QACCircuit.size {N : Nat} (C : QACCircuit N) : Nat :=
  (C.layers.map (fun L => L.gates.length)).sum

/-- Layer-by-layer multi-qubit topology of a `QACCircuit` (`Rosenthal '21`, Section 2). -/
def QACCircuit.topology {N : Nat} (C : QACCircuit N) : List (List (Finset (Fin N))) :=
  C.layers.map QACLayer.topology

/-- Exact unitary evaluation of a `QACCircuit`. -/
def QACCircuit.evalOp {N : Nat} (C : QACCircuit N) : QOp N :=
  embedLayer1Q N C.post1Q * (C.layers.foldr (fun L acc => L.evalOp * acc) 1)

/-- Canonical `R^⊗` normal form: pure multi-qubit reflection layers after ONE right-most single-qubit
input layer `input1Q` (`Rosenthal '21`, Section 2). -/
structure QACNormalForm (N : Nat) where
  reflLayers : List (QACLayer N)
  noInterior1Q : ∀ L ∈ reflLayers, L.pre1Q = fun _ => 1
  input1Q : Fin N → Matrix Bool Bool ℂ
  input1Q_unitary : ∀ i, IsUnitaryMat (input1Q i)

/-- Topology of a `QACNormalForm`. -/
def QACNormalForm.topology {N : Nat} (nf : QACNormalForm N) : List (List (Finset (Fin N))) :=
  nf.reflLayers.map QACLayer.topology

/-- Multi-qubit depth of a `QACNormalForm`. -/
def QACNormalForm.depth {N : Nat} (nf : QACNormalForm N) : Nat :=
  nf.reflLayers.length

/-- Multi-qubit gate count of a `QACNormalForm`. -/
def QACNormalForm.size {N : Nat} (nf : QACNormalForm N) : Nat :=
  (nf.reflLayers.map (fun L => L.gates.length)).sum

/-- Unitary matrix evaluation of a `QACNormalForm` (`C_R * L₀`). -/
def QACNormalForm.evalOp {N : Nat} (nf : QACNormalForm N) : QOp N :=
  (nf.reflLayers.foldr (fun L acc => L.gatesOp * acc) 1) * embedLayer1Q N nf.input1Q

private theorem push_layer_1Q_eq {N : Nat} (us : Fin N → Matrix Bool Bool ℂ)
    (hu : ∀ i, IsUnitaryMat (us i)) (gs : List (QACReflGate N)) :
    embedLayer1Q N us * (gs.foldr (fun g acc => g.toOp * acc) 1) =
      ((gs.map (QACReflGate.conj1Q us hu)).foldr (fun g acc => g.toOp * acc) 1) *
        embedLayer1Q N us := by
  have hU := embedLayer1Q_isUnitary hu
  induction gs with
  | nil => simp
  | cons g rest ih =>
      simp only [List.foldr_cons, List.map_cons]
      calc
        embedLayer1Q N us * (g.toOp * rest.foldr (fun x acc => x.toOp * acc) 1)
          = embedLayer1Q N us * g.toOp * ((embedLayer1Q N us)ᴴ * embedLayer1Q N us) *
              rest.foldr (fun x acc => x.toOp * acc) 1 := by
              rw [hU.1, Matrix.mul_one, Matrix.mul_assoc]
        _ = (embedLayer1Q N us * g.toOp * (embedLayer1Q N us)ᴴ) *
              (embedLayer1Q N us * rest.foldr (fun x acc => x.toOp * acc) 1) := by
              simp only [Matrix.mul_assoc]
        _ = (g.conj1Q us hu).toOp *
              ((rest.map (QACReflGate.conj1Q us hu)).foldr (fun x acc => x.toOp * acc) 1 *
                embedLayer1Q N us) := by
              rw [g.conj1Q_toOp us hu, ih]
        _ = _ := by simp only [Matrix.mul_assoc]

private def pushLayer {N : Nat} (us : Fin N → Matrix Bool Bool ℂ)
    (hu : ∀ i, IsUnitaryMat (us i)) (L : QACLayer N) : QACLayer N where
  pre1Q := fun _ => 1
  pre1Q_unitary := fun _ => isUnitaryMat_one
  gates := L.gates.map (QACReflGate.conj1Q us hu)
  gates_disjoint := by
    rw [List.pairwise_map]
    exact L.gates_disjoint.imp fun h => h

private def normalizeLayers {N : Nat} :
    (post : Fin N → Matrix Bool Bool ℂ) → (∀ i, IsUnitaryMat (post i)) →
      List (QACLayer N) → QACNormalForm N
  | post, hpost, [] => ⟨[], (fun _ h => nomatch h), post, hpost⟩
  | post, hpost, L :: rest =>
      let comb : Fin N → Matrix Bool Bool ℂ := fun i => post i * L.pre1Q i
      have hcomb : ∀ i, IsUnitaryMat (comb i) :=
        fun i => isUnitaryMat_mul (hpost i) (L.pre1Q_unitary i)
      let nfRest := normalizeLayers comb hcomb rest
      ⟨pushLayer post hpost L :: nfRest.reflLayers,
       fun X hX => by
         rcases List.mem_cons.mp hX with rfl | hmem
         · rfl
         · exact nfRest.noInterior1Q X hmem,
       nfRest.input1Q, nfRest.input1Q_unitary⟩

private theorem normalizeLayers_evalOp {N : Nat}
    (post : Fin N → Matrix Bool Bool ℂ) (hpost : ∀ i, IsUnitaryMat (post i)) :
    ∀ layers : List (QACLayer N),
      (normalizeLayers post hpost layers).evalOp =
        embedLayer1Q N post * (layers.foldr (fun L acc => L.evalOp * acc) 1)
  | [] => by simp [normalizeLayers, QACNormalForm.evalOp]
  | L :: rest => by
      simp only [normalizeLayers, QACNormalForm.evalOp, List.foldr_cons]
      have hsub := normalizeLayers_evalOp (fun i => post i * L.pre1Q i)
        (fun i => isUnitaryMat_mul (hpost i) (L.pre1Q_unitary i)) rest
      dsimp only [QACNormalForm.evalOp] at hsub
      calc
        ((pushLayer post hpost L).gatesOp *
            ((normalizeLayers (fun i => post i * L.pre1Q i) _ rest).reflLayers.foldr
              (fun X acc => X.gatesOp * acc) 1)) *
            embedLayer1Q N (normalizeLayers (fun i => post i * L.pre1Q i) _ rest).input1Q
          = (pushLayer post hpost L).gatesOp *
              (((normalizeLayers (fun i => post i * L.pre1Q i) _ rest).reflLayers.foldr
                (fun X acc => X.gatesOp * acc) 1) *
              embedLayer1Q N (normalizeLayers (fun i => post i * L.pre1Q i) _ rest).input1Q) := by
              rw [Matrix.mul_assoc]
        _ = (pushLayer post hpost L).gatesOp *
              (embedLayer1Q N (fun i => post i * L.pre1Q i) *
                rest.foldr (fun X acc => X.evalOp * acc) 1) := by rw [hsub]
        _ = ((pushLayer post hpost L).gatesOp * embedLayer1Q N post) *
              (embedLayer1Q N L.pre1Q * rest.foldr (fun X acc => X.evalOp * acc) 1) := by
              rw [← embedLayer1Q_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (embedLayer1Q N post * L.gatesOp) *
              (embedLayer1Q N L.pre1Q * rest.foldr (fun X acc => X.evalOp * acc) 1) := by
              have hpush : (pushLayer post hpost L).gatesOp * embedLayer1Q N post =
                  embedLayer1Q N post * L.gatesOp := (push_layer_1Q_eq post hpost L.gates).symm
              rw [hpush]
        _ = embedLayer1Q N post * (L.evalOp * rest.foldr (fun X acc => X.evalOp * acc) 1) := by
              rw [show L.evalOp = L.gatesOp * embedLayer1Q N L.pre1Q from rfl]
              simp only [Matrix.mul_assoc]

private theorem normalizeLayers_topology {N : Nat}
    (post : Fin N → Matrix Bool Bool ℂ) (hpost : ∀ i, IsUnitaryMat (post i)) :
    ∀ layers : List (QACLayer N),
      (normalizeLayers post hpost layers).topology = layers.map QACLayer.topology
  | [] => rfl
  | L :: rest => by
      simp only [normalizeLayers, QACNormalForm.topology, List.map_cons, pushLayer,
        QACLayer.topology, List.map_map]
      congr 1
      exact normalizeLayers_topology (fun i => post i * L.pre1Q i)
        (fun i => isUnitaryMat_mul (hpost i) (L.pre1Q_unitary i)) rest

private theorem normalizeLayers_size {N : Nat}
    (post : Fin N → Matrix Bool Bool ℂ) (hpost : ∀ i, IsUnitaryMat (post i)) :
    ∀ layers : List (QACLayer N),
      (normalizeLayers post hpost layers).size = (layers.map (fun L => L.gates.length)).sum
  | [] => rfl
  | L :: rest => by
      simp only [normalizeLayers, QACNormalForm.size, List.map_cons, List.sum_cons, pushLayer,
        List.length_map]
      exact congrArg (L.gates.length + ·) (normalizeLayers_size (fun i => post i * L.pre1Q i)
        (fun i => isUnitaryMat_mul (hpost i) (L.pre1Q_unitary i)) rest)

/-- **Rosenthal (`ITCS '21`, Proposition 2.1, `doi:10.4230/LIPIcs.ITCS.2021.32`) `R^⊗` Normal
Form:** Every depth-`d` `QAC` circuit computes the identical unitary transformation as a circuit in
`R^⊗` normal form `C_R · L₀` preserving exact multi-qubit topology, depth, and gate count. -/
theorem qac_r_tensor_normal_form {N : Nat} (C : QACCircuit N) :
    ∃ nf : QACNormalForm N,
      nf.evalOp = C.evalOp ∧
      nf.topology = C.topology ∧
      nf.depth = C.depth ∧
      nf.size = C.size := by
  refine ⟨normalizeLayers C.post1Q C.post1Q_unitary C.layers,
    normalizeLayers_evalOp C.post1Q C.post1Q_unitary C.layers,
    normalizeLayers_topology C.post1Q C.post1Q_unitary C.layers, ?_,
    normalizeLayers_size C.post1Q C.post1Q_unitary C.layers⟩
  have htop := congrArg List.length (normalizeLayers_topology C.post1Q C.post1Q_unitary C.layers)
  simpa [QACNormalForm.depth, QACNormalForm.topology, QACCircuit.depth, QACCircuit.topology]
    using htop


/-! ## Section 2: `n`-Nekomata States & Rosenthal (`ITCS '21`) `4d + 3` Clean-Parity Reduction -/

open PNP.SherstovApproxDegreeDualCore

/-- Standard quantum state fidelity `|⟨φ | ψ⟩|²`. -/
noncomputable def fidelity {N : Nat} (φ ψ : QState N) : ℝ :=
  Complex.normSq (qInner φ ψ)

/-- Rosenthal's phase-dependent fidelity `1 - ‖|φ⟩ - |ψ⟩‖² / 2` (`Rosenthal '21`, Section 3.1). -/
noncomputable def phaseDepFidelity {N : Nat} (φ ψ : QState N) : ℝ :=
  1 - qNormSq (φ - ψ) / 2

/-- Polarization identity for `qNormSq (φ - ψ)`. -/
theorem qNormSq_sub_eq {N : Nat} (φ ψ : QState N) :
    qNormSq (φ - ψ) = qNormSq φ + qNormSq ψ - 2 * (qInner ψ φ).re := by
  simp only [qNormSq, qInner, Pi.sub_apply, Complex.re_sum]
  have hterm : ∀ x : Fin N → Bool,
      Complex.normSq (φ x - ψ x) =
        Complex.normSq (φ x) + Complex.normSq (ψ x) - 2 * (star (ψ x) * φ x).re := by
    intro x
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Standard fidelity always bounds phase-dependent fidelity (`Rosenthal '21`, Eq. (2)):
`|⟨φ | ψ⟩|² ≥ 1 - ‖|φ⟩ - |ψ⟩‖²`. -/
theorem fidelity_ge_phaseDepFidelity {N : Nat} {φ ψ : QState N}
    (hφ : qNormSq φ = 1) (hψ : qNormSq ψ = 1) :
    1 - qNormSq (φ - ψ) ≤ fidelity φ ψ := by
  have hsub := qNormSq_sub_eq φ ψ
  rw [hφ, hψ] at hsub
  have hre_sq : (qInner ψ φ).re ^ 2 ≤ fidelity φ ψ := by
    have hnorm : Complex.normSq (qInner ψ φ) = Complex.normSq (qInner φ ψ) := by
      rw [qInner_conj ψ φ, Complex.star_def, Complex.normSq_conj]
    dsimp only [fidelity]
    rw [← hnorm, Complex.normSq_apply]
    nlinarith [sq_nonneg (qInner ψ φ).im]
  nlinarith [sq_nonneg ((qInner ψ φ).re - 1)]

/-- Helper: permutation matrix of any involution `σ : α → α`. -/
def permInvolutionOp {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α) :
    Matrix α α ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

/-- Any involution's permutation matrix is Hermitian and unitary. -/
theorem permInvolutionOp_isUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {σ : α → α} (hσ : ∀ y, σ (σ y) = y) :
    IsUnitaryMat (permInvolutionOp σ) := by
  have hher : (permInvolutionOp σ)ᴴ = permInvolutionOp σ := by
    ext x y
    simp only [conjTranspose_apply, permInvolutionOp, Matrix.of_apply]
    have heq : (y = σ x) ↔ (x = σ y) :=
      ⟨fun h => by rw [h, hσ], fun h => by rw [h, hσ]⟩
    by_cases h : x = σ y
    · have hy : y = σ x := heq.mpr h
      rw [ite_eq_left_iff.mpr fun hn => absurd hy hn,
        ite_eq_left_iff.mpr fun hn => absurd h hn]
      simp
    · have hy : y ≠ σ x := fun h' => h (heq.mp h')
      rw [ite_eq_right_iff.mpr fun h' => absurd h' hy,
        ite_eq_right_iff.mpr fun h' => absurd h' h]
      simp
  have hmul : permInvolutionOp σ * permInvolutionOp σ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, permInvolutionOp, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ z : α, (if x = σ z then (1 : ℂ) else 0) * (if z = σ y then 1 else 0) =
        if z = σ y then if x = σ (σ y) then 1 else 0 else 0 := by
      intro z
      by_cases hzy : z = σ y
      · subst hzy; simp
      · simp [hzy]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hσ]
  exact ⟨by rw [hher, hmul], by rw [hher, hmul]⟩

/-- Parity of the tail bits `Fin n` inside a `Fin (n + 1) → Bool` register. -/
def parityBoolTail {n : Nat} (x : Fin (n + 1) → Bool) : Bool :=
  parityBool (fun i : Fin n => x i.succ)

/-- `(n + 1)`-qubit coherent parity unitary `U_⊕ |b, x⟩ = |b ⊕ ⊕_i x_i, x⟩`. -/
def parityUnitary (n : Nat) : QOp (n + 1) :=
  permInvolutionOp fun y => Function.update y 0 (xor (y 0) (parityBoolTail y))

/-- `(n + 1)`-qubit coherent fanout unitary `U_F |b, x⟩ = |b, x₁ ⊕ b, ..., x_n ⊕ b⟩`. -/
def fanoutUnitary (n : Nat) : QOp (n + 1) :=
  permInvolutionOp fun y i => if i = 0 then y 0 else xor (y i) (y 0)

/-- `parityUnitary n` is unitary. -/
theorem parityUnitary_isUnitary (n : Nat) : IsUnitaryMat (parityUnitary n) := by
  refine permInvolutionOp_isUnitary fun y => ?_
  have htail : parityBoolTail (Function.update y 0 (xor (y 0) (parityBoolTail y))) =
      parityBoolTail y := by
    dsimp only [parityBoolTail]
    exact congrArg parityBool (funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _)
  funext i
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self, htail, Function.update_self, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  · simp [Function.update_of_ne hi]

/-- `fanoutUnitary n` is unitary. -/
theorem fanoutUnitary_isUnitary (n : Nat) : IsUnitaryMat (fanoutUnitary n) := by
  refine permInvolutionOp_isUnitary fun y => ?_
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private def signC (a b : Bool) : ℂ := if a && b then -1 else 1

private theorem signC_xor (a b c : Bool) :
    signC a (xor b c) = signC a b * signC a c := by
  cases a <;> cases b <;> cases c <;> norm_num [signC]

private theorem signC_xor_left (a b c : Bool) :
    signC (xor a b) c = signC a c * signC b c := by
  cases a <;> cases b <;> cases c <;> norm_num [signC]

private theorem signC_parityBool {n : Nat} (a : Bool) (v : Fin n → Bool) :
    signC a (parityBool v) = ∏ i : Fin n, signC a (v i) := by
  cases a
  · simp [signC]
  · have hs : sgnFn (parityBool (n := n)) v = walshChi Finset.univ v := sgn_parityBool v
    have hprod : (∏ i : Fin n, signC true (v i)) = ((walshChi Finset.univ v : ℝ) : ℂ) := by
      simp only [walshChi, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases v i <;> simp [signC, sgn]
    have hleft : signC true (parityBool v) = ((sgnFn (parityBool (n := n)) v : ℝ) : ℂ) := by
      cases hpb : parityBool v <;> simp [signC, sgnFn, hpb, sgn]
    rw [hleft, hprod, hs]

private theorem sum_signC_mul (u v : Bool) :
    (∑ b : Bool, signC u b * signC v b) = if u = v then 2 else 0 := by
  cases u <;> cases v <;> norm_num [signC, Fintype.sum_bool]

/-- **Moore (`1999`) / Rosenthal (`ITCS '21`) Hadamard Parity–Fanout Conjugation:**
`H^{⊗(n+1)} · U_⊕ · H^{⊗(n+1)} = U_F`. -/
theorem hadamard_conj_parity_eq_fanout (n : Nat) :
    embedLayer1Q (n + 1) (fun _ => gateH) * parityUnitary n *
        embedLayer1Q (n + 1) (fun _ => gateH) =
      fanoutUnitary n := by
  let pPar : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) :=
    fun y => Function.update y 0 (xor (y 0) (parityBoolTail y))
  have hpPar : ∀ y, pPar (pPar y) = y := fun y => by
    have hsub : (fun i : Fin n => pPar y i.succ) = fun i => y i.succ :=
      funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
    have htail : parityBoolTail (pPar y) = parityBoolTail y := by
      dsimp only [parityBoolTail]; rw [hsub]
    funext i
    by_cases hi : i = 0
    · subst hi
      dsimp only [pPar]
      rw [Function.update_self, htail, Function.update_self, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · simp [pPar, Function.update_of_ne hi]
  let pFan : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) :=
    fun y i => if i = 0 then y 0 else xor (y i) (y 0)
  have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_inv, hsq]
  ext x y
  have hmid : (embedLayer1Q (n + 1) (fun _ => gateH) * parityUnitary n) x =
      fun z => embedLayer1Q (n + 1) (fun _ => gateH) x (pPar z) := by
    ext z
    simp only [Matrix.mul_apply, parityUnitary, permInvolutionOp, Matrix.of_apply]
    have hsum_delta : ∀ f : (Fin (n + 1) → Bool) → ℂ,
        (∑ w : Fin (n + 1) → Bool, f w * (if w = pPar z then 1 else 0)) = f (pPar z) := by
      intro f
      have hterm : ∀ w : Fin (n + 1) → Bool,
          f w * (if w = pPar z then (1 : ℂ) else 0) = if w = pPar z then f (pPar z) else 0 := by
        intro w
        by_cases hw : w = pPar z
        · subst hw; simp only [↓reduceIte, mul_one]
        · simp only [hw, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsum_delta (fun w => embedLayer1Q (n + 1) (fun _ => gateH) x w)
  rw [Matrix.mul_apply, hmid]
  have hfactor : ∀ z : Fin (n + 1) → Bool,
      embedLayer1Q (n + 1) (fun _ => gateH) x (pPar z) *
        embedLayer1Q (n + 1) (fun _ => gateH) z y =
      ((2 : ℂ)⁻¹ * (signC (x 0) (z 0) * signC (y 0) (z 0))) *
        ∏ i : Fin n, ((2 : ℂ)⁻¹ *
          (signC (xor (x i.succ) (x 0)) (z i.succ) * signC (y i.succ) (z i.succ))) := by
    intro z
    simp only [embedLayer1Q, gateH]
    have hgate : ∀ a b : Bool, (Real.sqrt 2 : ℂ)⁻¹ * (if a && b then (-1 : ℂ) else 1) =
        (Real.sqrt 2 : ℂ)⁻¹ * signC a b := fun _ _ => rfl
    simp_rw [hgate, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hconst : ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)) * ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1)) =
        (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ n := by
      rw [← mul_pow, hinv2, pow_succ']
    have hsplit1 : (∏ i : Fin (n + 1), signC (x i) (pPar z i)) =
        (signC (x 0) (z 0) * ∏ i : Fin n, signC (x 0) (z i.succ)) *
          ∏ i : Fin n, signC (x i.succ) (z i.succ) := by
      have h0 : signC (x 0) (pPar z 0) = signC (x 0) (z 0) * ∏ i : Fin n, signC (x 0) (z i.succ) := by
        dsimp only [pPar]
        rw [Function.update_self, signC_xor]
        dsimp only [parityBoolTail]
        rw [signC_parityBool (x 0) (fun i => z i.succ)]
      have htail : (∏ i : Fin n, signC (x i.succ) (pPar z i.succ)) =
          ∏ i : Fin n, signC (x i.succ) (z i.succ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [pPar]; rw [Function.update_of_ne (Fin.succ_ne_zero i)]
      rw [Fin.prod_univ_succ, h0, htail]
    have hsplit2 : (∏ i : Fin (n + 1), signC (z i) (y i)) =
        signC (y 0) (z 0) * ∏ i : Fin n, signC (y i.succ) (z i.succ) := by
      have hcomm : ∀ a b : Bool, signC a b = signC b a := by
        intro a b; cases a <;> cases b <;> rfl
      rw [Fin.prod_univ_succ]
      congr 1
      · exact hcomm _ _
      · exact Finset.prod_congr rfl fun i _ => hcomm _ _
    have hcombProd : (∏ i : Fin n, signC (x 0) (z i.succ)) *
        (∏ i : Fin n, signC (x i.succ) (z i.succ)) =
        ∏ i : Fin n, signC (xor (x i.succ) (x 0)) (z i.succ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [signC_xor_left, mul_comm]
    have hR : (∏ i : Fin n, ((2 : ℂ)⁻¹ *
        (signC (xor (x i.succ) (x 0)) (z i.succ) * signC (y i.succ) (z i.succ)))) =
        (2 : ℂ)⁻¹ ^ n * ((∏ i : Fin n, signC (xor (x i.succ) (x 0)) (z i.succ)) *
          ∏ i : Fin n, signC (y i.succ) (z i.succ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_mul_distrib]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * ∏ i : Fin (n + 1), signC (x i) (pPar z i)) *
          ((Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * ∏ i : Fin (n + 1), signC (z i) (y i))
        = (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) * (Real.sqrt 2 : ℂ)⁻¹ ^ (n + 1) *
            ((∏ i : Fin (n + 1), signC (x i) (pPar z i)) *
              ∏ i : Fin (n + 1), signC (z i) (y i)) := by ring
      _ = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ n) *
            (((signC (x 0) (z 0) * ∏ i : Fin n, signC (x 0) (z i.succ)) *
              ∏ i : Fin n, signC (x i.succ) (z i.succ)) *
              (signC (y 0) (z 0) * ∏ i : Fin n, signC (y i.succ) (z i.succ))) := by
            rw [hconst, hsplit1, hsplit2]
      _ = ((2 : ℂ)⁻¹ * (signC (x 0) (z 0) * signC (y 0) (z 0))) *
            ((2 : ℂ)⁻¹ ^ n *
              ((∏ i : Fin n, signC (xor (x i.succ) (x 0)) (z i.succ)) *
                ∏ i : Fin n, signC (y i.succ) (z i.succ))) := by
            rw [← hcombProd]; ring
      _ = _ := by rw [← hR]
  simp_rw [hfactor]
  let eSplit : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun ⟨b, t⟩ => Fin.cons b t
      invFun := fun z => (z 0, fun i => z i.succ)
      left_inv := fun ⟨b, t⟩ => by
        ext <;> simp
      right_inv := fun z => by
        funext i
        induction i using Fin.induction with
        | zero => simp
        | succ j => simp }
  have hsumSplit : (∑ z : Fin (n + 1) → Bool,
      ((2 : ℂ)⁻¹ * (signC (x 0) (z 0) * signC (y 0) (z 0))) *
        ∏ i : Fin n, ((2 : ℂ)⁻¹ *
          (signC (xor (x i.succ) (x 0)) (z i.succ) * signC (y i.succ) (z i.succ)))) =
      (∑ b : Bool, (2 : ℂ)⁻¹ * (signC (x 0) b * signC (y 0) b)) *
        (∏ i : Fin n, ∑ c : Bool, (2 : ℂ)⁻¹ *
          (signC (xor (x i.succ) (x 0)) c * signC (y i.succ) c)) := by
    let A : Bool → ℂ := fun b => (2 : ℂ)⁻¹ * (signC (x 0) b * signC (y 0) b)
    let B : Fin n → Bool → ℂ := fun i c =>
      (2 : ℂ)⁻¹ * (signC (xor (x i.succ) (x 0)) c * signC (y i.succ) c)
    have heqv := (Fintype.sum_equiv eSplit
      (fun p => A p.1 * ∏ i : Fin n, B i (p.2 i))
      (fun z => A (z 0) * ∏ i : Fin n, B i (z i.succ))
      (fun ⟨b, t⟩ => by simp [eSplit, Fin.cons_zero, Fin.cons_succ])).symm
    calc
      ∑ z : Fin (n + 1) → Bool, A (z 0) * ∏ i : Fin n, B i (z i.succ)
        = ∑ p : Bool × (Fin n → Bool), A p.1 * ∏ i : Fin n, B i (p.2 i) := heqv
      _ = ∑ b : Bool, ∑ t : Fin n → Bool, A b * ∏ i : Fin n, B i (t i) :=
          Fintype.sum_prod_type _
      _ = ∑ b : Bool, A b * (∑ t : Fin n → Bool, ∏ i : Fin n, B i (t i)) := by
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ b : Bool, A b) * (∑ t : Fin n → Bool, ∏ i : Fin n, B i (t i)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ b : Bool, A b) * (∏ i : Fin n, ∑ c : Bool, B i c) := by
          congr 1; exact (Fintype.prod_sum B).symm
  rw [hsumSplit]
  have h0 : (∑ b : Bool, (2 : ℂ)⁻¹ * (signC (x 0) b * signC (y 0) b)) =
      if x 0 = y 0 then 1 else 0 := by
    rw [← Finset.mul_sum, sum_signC_mul]; split_ifs <;> norm_num
  have hi : ∀ i : Fin n, (∑ c : Bool, (2 : ℂ)⁻¹ *
      (signC (xor (x i.succ) (x 0)) c * signC (y i.succ) c)) =
      if xor (x i.succ) (x 0) = y i.succ then 1 else 0 := by
    intro i; rw [← Finset.mul_sum, sum_signC_mul]; split_ifs <;> norm_num
  simp_rw [h0, hi]
  simp only [fanoutUnitary, permInvolutionOp, Matrix.of_apply]
  by_cases hfan : x = pFan y
  · have hx0 : x 0 = y 0 := by simpa [pFan] using congrFun hfan 0
    have hxi : ∀ i : Fin n, xor (x i.succ) (x 0) = y i.succ := by
      intro i
      have hsucc := congrFun hfan i.succ
      dsimp only [pFan] at hsucc
      rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)] at hsucc
      rw [hsucc, hx0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [ite_eq_left_iff.mpr fun h => absurd hfan h, ite_eq_left_iff.mpr fun h => absurd hx0 h]
    rw [Finset.prod_eq_one fun i _ => ite_eq_left_iff.mpr fun h => absurd (hxi i) h, mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hfan]
    by_cases hx0 : x 0 = y 0
    · have hex : ∃ i : Fin n, xor (x i.succ) (x 0) ≠ y i.succ := by
        by_contra hno
        push Not at hno
        apply hfan
        funext j
        induction j using Fin.induction with
        | zero => exact hx0
        | succ i =>
            dsimp only [pFan]
            rw [ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i), ← hno i, hx0,
              Bool.xor_comm (x i.succ) (y 0), Bool.xor_comm (y 0), Bool.xor_assoc,
              Bool.xor_self, Bool.xor_false]
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
        (ite_eq_right_iff.mpr fun h => absurd h hi₀), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx0, zero_mul]

/-- The `n`-qubit cat (GHZ) state `|🐈_n⟩ = (|0^n⟩ + |1^n⟩) / √2`. -/
noncomputable def catState (n : Nat) : QState n :=
  fun x => if x = (fun _ => false) ∨ x = (fun _ => true) then (Real.sqrt 2 : ℂ)⁻¹ else 0

/-- An `n`-nekomata state on `a ≥ n` qubits (`Rosenthal '21`, Section 1.4):
`|ν⟩ = |0^n⟩ ⊗ |ψ₀⟩ + |1^n⟩ ⊗ |ψ₁⟩` where `|ψ₀⟩, |ψ₁⟩` each carry squared norm `1 / 2`. -/
def IsNekomataState {n a : Nat} (hn : n ≤ a) (ν : QState a) : Prop :=
  ∃ ψ₀ ψ₁ : QState a,
    (∀ y, ψ₀ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = false) ∧
    (∀ y, ψ₁ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = true) ∧
    qNormSq ψ₀ = 1 / 2 ∧
    qNormSq ψ₁ = 1 / 2 ∧
    ν = ψ₀ + ψ₁

/-- For any `n ≥ 1`, `catState n` is an `n`-nekomata state on `n` qubits. -/
theorem catState_isNekomata {n : Nat} (hn : 1 ≤ n) :
    IsNekomataState (n := n) (a := n) le_rfl (catState n) := by
  let ψ₀ : QState n := fun x => if x = (fun _ => false) then (Real.sqrt 2 : ℂ)⁻¹ else 0
  let ψ₁ : QState n := fun x => if x = (fun _ => true) then (Real.sqrt 2 : ℂ)⁻¹ else 0
  have hhalf : Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  refine ⟨ψ₀, ψ₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy i
    by_cases h0 : y = fun _ => false
    · rw [h0]
    · simp [ψ₀, h0] at hy
  · intro y hy i
    by_cases h1 : y = fun _ => true
    · rw [h1]
    · simp [ψ₁, h1] at hy
  · have hterm : ∀ x : Fin n → Bool, Complex.normSq (ψ₀ x) =
        if x = fun _ => false then 1 / 2 else 0 := by
      intro x; by_cases hx : x = fun _ => false <;> simp [ψ₀, hx, hhalf]
    simp only [qNormSq, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hterm : ∀ x : Fin n → Bool, Complex.normSq (ψ₁ x) =
        if x = fun _ => true then 1 / 2 else 0 := by
      intro x; by_cases hx : x = fun _ => true <;> simp [ψ₁, hx, hhalf]
    simp only [qNormSq, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · ext x
    simp only [Pi.add_apply, catState, ψ₀, ψ₁]
    by_cases hx0 : x = fun _ => false
    · subst hx0
      rw [ite_eq_left_iff.mpr fun h => False.elim (h (Or.inl rfl)),
        ite_eq_left_iff.mpr fun h => False.elim (h rfl),
        ite_eq_right_iff.mpr fun h => False.elim (hne h), add_zero]
    · by_cases hx1 : x = fun _ => true
      · subst hx1
        rw [ite_eq_left_iff.mpr fun h => False.elim (h (Or.inr rfl)),
          ite_eq_right_iff.mpr fun h => False.elim (hx0 h),
          ite_eq_left_iff.mpr fun h => False.elim (h rfl), zero_add]
      · rw [ite_eq_right_iff.mpr fun h => False.elim (h.elim hx0 hx1),
          ite_eq_right_iff.mpr fun h => False.elim (hx0 h),
          ite_eq_right_iff.mpr fun h => False.elim (hx1 h), add_zero]

/-- Every `n`-nekomata state with `1 ≤ n` has unit squared norm `1`. -/
theorem isNekomataState_qNormSq {n a : Nat} {hn : n ≤ a} (hn1 : 1 ≤ n)
    {ν : QState a} (hν : IsNekomataState hn ν) :
    qNormSq ν = 1 := by
  obtain ⟨ψ₀, ψ₁, h0, h1, hn0, hn1q, rfl⟩ := hν
  have hdisj : ∀ y : Fin a → Bool, ψ₀ y = 0 ∨ ψ₁ y = 0 := by
    intro y
    by_cases hy0 : ψ₀ y = 0
    · exact Or.inl hy0
    · right
      by_contra hy1
      have hf := h0 y hy0 ⟨0, hn1⟩
      have ht := h1 y hy1 ⟨0, hn1⟩
      rw [hf] at ht
      simp at ht
  have hsum : qNormSq (ψ₀ + ψ₁) = qNormSq ψ₀ + qNormSq ψ₁ := by
    simp only [qNormSq, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases hdisj y with hz | hz <;> simp [hz]
  linarith

/-- Input wire index `i ∈ Fin n` inside an `(n + a + 1)`-qubit circuit register. -/
def inWire {n a : Nat} (i : Fin n) : Fin (n + a + 1) :=
  ⟨i.1, by omega⟩

/-- Ancilla wire index `n + j` (`j ∈ Fin a`) inside an `(n + a + 1)`-qubit circuit register. -/
def ancWire {n a : Nat} (j : Fin a) : Fin (n + a + 1) :=
  ⟨n + j.1, by omega⟩

/-- Target output wire index `n + a` inside an `(n + a + 1)`-qubit circuit register. -/
def targWire (n a : Nat) : Fin (n + a + 1) :=
  ⟨n + a, by omega⟩

/-- Embedding of ancilla wire indices `Fin a ↪ Fin (n + a + 1)`. -/
def ancEmbed (n a : Nat) : Fin a ↪ Fin (n + a + 1) where
  toFun := ancWire
  inj' := fun j₁ j₂ h => Fin.ext (by
    have hval := congrArg Fin.val h
    dsimp only [ancWire] at hval
    omega)

/-- Pointwise evaluation of `ancEmbed n a`. -/
theorem ancEmbed_apply (n a : Nat) (j : Fin a) : ancEmbed n a j = ancWire j :=
  rfl

private def liftAncState (n a : Nat) (s : Fin a → Bool → ℂ) : Fin (n + a + 1) → Bool → ℂ := fun k =>
  if h1 : k.1 < n then fun b => if b then 1 else 0
  else if h2 : k.1 < n + a then s ⟨k.1 - n, by omega⟩
  else fun b => if b then 1 else 0

private theorem liftAncState_ancWire (n a : Nat) (s : Fin a → Bool → ℂ) (j : Fin a) :
    liftAncState n a s (ancWire j) = s j := by
  dsimp only [liftAncState, ancWire]
  split_ifs with h1 h2
  · omega
  · congr 1; exact Fin.ext (by simp)
  · omega

private def split3 (n a : Nat) (z : Fin (n + a + 1) → Bool) :
    (Fin n → Bool) × (Fin a → Bool) × Bool :=
  (fun i => z (inWire i), fun j => z (ancWire j), z (targWire n a))

private def join3 (n a : Nat) (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) :
    Fin (n + a + 1) → Bool := fun k =>
  if h1 : k.1 < n then x ⟨k.1, h1⟩
  else if h2 : k.1 < n + a then y ⟨k.1 - n, by omega⟩
  else b

private def split3Equiv (n a : Nat) :
    (Fin (n + a + 1) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) × Bool where
  toFun := split3 n a
  invFun p := join3 n a p.1 p.2.1 p.2.2
  left_inv z := by
    funext k
    dsimp only [join3, split3]
    by_cases h1 : k.1 < n
    · simp [h1, inWire]
    · by_cases h2 : k.1 < n + a
      · have hanc : ancWire ⟨k.1 - n, by omega⟩ = k := Fin.ext (by simp [ancWire]; omega)
        simp [h1, h2, hanc]
      · have htarg : targWire n a = k := Fin.ext (by simp [targWire]; omega)
        simp [h1, h2, htarg]
  right_inv p := by
    rcases p with ⟨x, y, b⟩
    ext k
    · dsimp only [split3, join3, inWire]; split_ifs with h1 <;> first | omega | rfl
    · dsimp only [split3, join3, ancWire]
      split_ifs with h1 h2
      · omega
      · congr 1; apply Fin.ext; simp
      · omega
    · dsimp only [split3, join3, targWire]
      split_ifs with h1 h2 <;> first | omega | rfl

/-- Lift an operator `A : QOp a` to act on the `a`-qubit ancilla register of `QOp (n + a + 1)`. -/
def liftAncOp (n a : Nat) (A : QOp a) : QOp (n + a + 1) :=
  fun z₁ z₂ =>
    if (fun i : Fin n => z₁ (inWire i)) = (fun i : Fin n => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a) then
      A (fun j => z₁ (ancWire j)) (fun j => z₂ (ancWire j))
    else 0

/-- `liftAncOp` preserves the identity operator. -/
theorem liftAncOp_one (n a : Nat) : liftAncOp n a 1 = 1 := by
  ext z₁ z₂
  simp only [liftAncOp, Matrix.one_apply]
  by_cases h : z₁ = z₂
  · subst h; simp
  · have hneq : ¬ (((fun i : Fin n => z₁ (inWire i)) = fun i : Fin n => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a) ∧
        (fun j : Fin a => z₁ (ancWire j)) = fun j : Fin a => z₂ (ancWire j)) := by
      intro ⟨hin, htarg, hanc⟩
      apply h
      have hs : split3 n a z₁ = split3 n a z₂ := Prod.ext hin (Prod.ext hanc htarg)
      exact (split3Equiv n a).injective hs
    by_cases hout : (fun i : Fin n => z₁ (inWire i)) = (fun i : Fin n => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a)
    · have ha : (fun j : Fin a => z₁ (ancWire j)) ≠ fun j : Fin a => z₂ (ancWire j) :=
        fun ha => hneq ⟨hout.1, hout.2, ha⟩
      simp [h, hout, ha]
    · simp [h, hout]

/-- `liftAncOp` preserves matrix multiplication. -/
theorem liftAncOp_mul (n a : Nat) (A B : QOp a) :
    liftAncOp n a (A * B) = liftAncOp n a A * liftAncOp n a B := by
  ext z₁ z₂
  rw [Matrix.mul_apply, liftAncOp]
  have heqv := (Fintype.sum_equiv (split3Equiv n a)
    (fun w => liftAncOp n a A z₁ w * liftAncOp n a B w z₂)
    (fun p => (if (fun i => z₁ (inWire i)) = p.1 ∧ z₁ (targWire n a) = p.2.2 then
      A (fun j => z₁ (ancWire j)) p.2.1 else 0) *
      (if p.1 = (fun i => z₂ (inWire i)) ∧ p.2.2 = z₂ (targWire n a) then
        B p.2.1 (fun j => z₂ (ancWire j)) else 0))
    (fun w => rfl))
  rw [heqv, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsumIn : (∑ x : Fin n → Bool, ∑ y : Fin a → Bool, ∑ b : Bool,
      (if (fun i => z₁ (inWire i)) = x ∧ z₁ (targWire n a) = b then
        A (fun j => z₁ (ancWire j)) y else 0) *
      (if x = (fun i => z₂ (inWire i)) ∧ b = z₂ (targWire n a) then
        B y (fun j => z₂ (ancWire j)) else 0)) =
      ∑ y : Fin a → Bool, ∑ b : Bool,
        (if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
            z₁ (targWire n a) = b then
          A (fun j => z₁ (ancWire j)) y else 0) *
        (if b = z₂ (targWire n a) then B y (fun j => z₂ (ancWire j)) else 0) := by
    have hinner : ∀ x : Fin n → Bool,
        (∑ y : Fin a → Bool, ∑ b : Bool,
          (if (fun i => z₁ (inWire i)) = x ∧ z₁ (targWire n a) = b then
            A (fun j => z₁ (ancWire j)) y else 0) *
          (if x = (fun i => z₂ (inWire i)) ∧ b = z₂ (targWire n a) then
            B y (fun j => z₂ (ancWire j)) else 0)) =
        if x = (fun i => z₂ (inWire i)) then
          ∑ y : Fin a → Bool, ∑ b : Bool,
            (if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
                z₁ (targWire n a) = b then
              A (fun j => z₁ (ancWire j)) y else 0) *
            (if b = z₂ (targWire n a) then B y (fun j => z₂ (ancWire j)) else 0)
        else 0 := by
      intro x
      by_cases hx : x = fun i => z₂ (inWire i)
      · subst hx; simp
      · simp [hx]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsumIn]
  have hsumB : (∑ y : Fin a → Bool, ∑ b : Bool,
      (if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
          z₁ (targWire n a) = b then
        A (fun j => z₁ (ancWire j)) y else 0) *
      (if b = z₂ (targWire n a) then B y (fun j => z₂ (ancWire j)) else 0)) =
      if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
          z₁ (targWire n a) = z₂ (targWire n a) then
        (A * B) (fun j => z₁ (ancWire j)) (fun j => z₂ (ancWire j))
      else 0 := by
    have hrow : ∀ y : Fin a → Bool,
        (∑ b : Bool,
          (if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
              z₁ (targWire n a) = b then
            A (fun j => z₁ (ancWire j)) y else 0) *
          (if b = z₂ (targWire n a) then B y (fun j => z₂ (ancWire j)) else 0)) =
        if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
            z₁ (targWire n a) = z₂ (targWire n a) then
          A (fun j => z₁ (ancWire j)) y * B y (fun j => z₂ (ancWire j))
        else 0 := by
      intro y
      have hb : ∀ b : Bool,
          (if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
              z₁ (targWire n a) = b then
            A (fun j => z₁ (ancWire j)) y else 0) *
          (if b = z₂ (targWire n a) then B y (fun j => z₂ (ancWire j)) else 0) =
          if b = z₂ (targWire n a) then
            if (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
                z₁ (targWire n a) = z₂ (targWire n a) then
              A (fun j => z₁ (ancWire j)) y * B y (fun j => z₂ (ancWire j))
            else 0
          else 0 := by
        intro b
        by_cases hb : b = z₂ (targWire n a)
        · subst hb
          by_cases hc : (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
              z₁ (targWire n a) = z₂ (targWire n a) <;> simp [hc]
        · simp [hb]
      simp_rw [hb]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hrow]
    by_cases hc : (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a)
    · simp [hc, Matrix.mul_apply]
    · simp [hc]
  exact hsumB.symm

/-- Lift a single-qubit layer `us : Fin a → Matrix Bool Bool ℂ` to the ancilla register. -/
def liftAnc1Q (n a : Nat) (us : Fin a → Matrix Bool Bool ℂ) :
    Fin (n + a + 1) → Matrix Bool Bool ℂ := fun k =>
  if h1 : k.1 < n then 1
  else if h2 : k.1 < n + a then us ⟨k.1 - n, by omega⟩
  else 1

/-- Lifting single-qubit unitaries preserves unitarity wirewise. -/
theorem liftAnc1Q_isUnitary {n a : Nat} {us : Fin a → Matrix Bool Bool ℂ}
    (hu : ∀ j, IsUnitaryMat (us j)) (k : Fin (n + a + 1)) :
    IsUnitaryMat (liftAnc1Q n a us k) := by
  dsimp only [liftAnc1Q]
  split_ifs with h1 h2
  · exact isUnitaryMat_one
  · exact hu _
  · exact isUnitaryMat_one

/-- `liftAncOp` of a single-qubit layer equals `embedLayer1Q` of `liftAnc1Q`. -/
theorem liftAncOp_embedLayer1Q (n a : Nat) (us : Fin a → Matrix Bool Bool ℂ) :
    liftAncOp n a (embedLayer1Q a us) = embedLayer1Q (n + a + 1) (liftAnc1Q n a us) := by
  ext z₁ z₂
  dsimp only [liftAncOp, embedLayer1Q]
  let eFin : (Fin n ⊕ Fin a ⊕ Unit) ≃ Fin (n + a + 1) :=
    { toFun := fun s => match s with
        | Sum.inl i => inWire i
        | Sum.inr (Sum.inl j) => ancWire j
        | Sum.inr (Sum.inr _) => targWire n a
      invFun := fun k =>
        if h1 : k.1 < n then Sum.inl ⟨k.1, h1⟩
        else if h2 : k.1 < n + a then Sum.inr (Sum.inl ⟨k.1 - n, by omega⟩)
        else Sum.inr (Sum.inr ())
      left_inv := fun s => by
        rcases s with i | (j | u)
        · simp [inWire, i.2]
        · have h1 : ¬ n + j.1 < n := by omega
          have h2 : n + j.1 < n + a := by omega
          simp [ancWire, h1, h2]
        · have h1 : ¬ n + a < n := by omega
          simp [targWire, h1]
      right_inv := fun k => by
        by_cases h1 : k.1 < n
        · apply Fin.ext; simp [h1, inWire]
        · by_cases h2 : k.1 < n + a
          · apply Fin.ext
            simp only [h1, ↓reduceDIte, h2, ancWire]
            exact Nat.add_sub_cancel' (Nat.not_lt.mp h1)
          · apply Fin.ext
            simp only [h1, ↓reduceDIte, h2, targWire]
            have hka : k.1 = n + a := by omega
            exact hka.symm }
  have hprod : (∏ k : Fin (n + a + 1), liftAnc1Q n a us k (z₁ k) (z₂ k)) =
      (∏ i : Fin n, (if z₁ (inWire i) = z₂ (inWire i) then (1 : ℂ) else 0)) *
        ((∏ j : Fin a, us j (z₁ (ancWire j)) (z₂ (ancWire j))) *
        (if z₁ (targWire n a) = z₂ (targWire n a) then (1 : ℂ) else 0)) := by
    rw [← Fintype.prod_equiv eFin
      (fun s => liftAnc1Q n a us (eFin s) (z₁ (eFin s)) (z₂ (eFin s)))
      (fun k => liftAnc1Q n a us k (z₁ k) (z₂ k)) (fun _ => rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp only [eFin, Equiv.coe_fn_mk]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : (inWire (n := n) (a := a) i).1 < n := i.2
      simp only [liftAnc1Q, hi1, ↓reduceDIte, Matrix.one_apply]
    · congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hj1 : ¬ (ancWire (n := n) (a := a) j).1 < n := by dsimp [ancWire]; omega
        have hj2 : (ancWire (n := n) (a := a) j).1 < n + a := by dsimp [ancWire]; omega
        simp only [liftAnc1Q, hj1, hj2, ↓reduceDIte]
        congr 1
        exact Fin.ext (by simp [ancWire])
      · have ht1 : ¬ (targWire n a).1 < n := by dsimp [targWire]; omega
        have ht2 : ¬ (targWire n a).1 < n + a := by dsimp [targWire]; omega
        simp only [liftAnc1Q, ht1, ht2, ↓reduceDIte, Matrix.one_apply]
  rw [hprod, ← mul_assoc]
  by_cases hout : (fun i : Fin n => z₁ (inWire i)) = (fun i : Fin n => z₂ (inWire i)) ∧
      z₁ (targWire n a) = z₂ (targWire n a)
  · have hin : (∏ i : Fin n, if z₁ (inWire i) = z₂ (inWire i) then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [congrFun hout.1 i]
    simp [hout, hin]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hout]
    by_cases ht : z₁ (targWire n a) = z₂ (targWire n a)
    · have hex : ∃ i : Fin n, z₁ (inWire i) ≠ z₂ (inWire i) := by
        by_contra hno
        push Not at hno
        exact hout ⟨funext hno, ht⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : (∏ i : Fin n, if z₁ (inWire i) = z₂ (inWire i) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [hzero]
    · simp [ht]

/-- Embed a `QACReflGate a` onto the ancilla register of `n + a + 1` qubits. -/
def liftAncGate (n a : Nat) (g : QACReflGate a) : QACReflGate (n + a + 1) where
  supp := g.supp.map (ancEmbed n a)
  state := liftAncState n a g.state
  unit := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    rw [ancEmbed_apply, liftAncState_ancWire]
    exact g.unit j hj

/-- `liftAncGate` implements `liftAncOp` of `g.toOp`. -/
theorem liftAncGate_toOp (n a : Nat) (g : QACReflGate a) :
    (liftAncGate n a g).toOp = liftAncOp n a g.toOp := by
  ext z₁ z₂
  dsimp only [QACReflGate.toOp, liftAncGate, liftAncOp, genReflGate]
  have hiff : (∀ k : Fin (n + a + 1), k ∉ g.supp.map (ancEmbed n a) → z₁ k = z₂ k) ↔
      ((fun i : Fin n => z₁ (inWire i)) = (fun i : Fin n => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a) ∧
        ∀ j : Fin a, j ∉ g.supp → z₁ (ancWire j) = z₂ (ancWire j)) := by
    constructor
    · intro h
      refine ⟨funext fun i => h (inWire i) ?_, h (targWire n a) ?_, fun j hj =>
        h (ancWire j) ?_⟩
      · intro hm; obtain ⟨j, _, he⟩ := Finset.mem_map.mp hm
        rw [ancEmbed_apply] at he
        have hval := congrArg Fin.val he; dsimp only [ancWire, inWire] at hval; omega
      · intro hm; obtain ⟨j, _, he⟩ := Finset.mem_map.mp hm
        rw [ancEmbed_apply] at he
        have hval := congrArg Fin.val he; dsimp only [ancWire, targWire] at hval; omega
      · intro hm; exact hj ((Finset.mem_map' (ancEmbed n a)).mp hm)
    · intro ⟨hin, htarg, hanc⟩ k hk
      by_cases h1 : k.1 < n
      · simpa [inWire] using congrFun hin ⟨k.1, h1⟩
      · by_cases h2 : k.1 < n + a
        · have hj : (⟨k.1 - n, by omega⟩ : Fin a) ∉ g.supp := fun hm => by
            apply hk
            refine Finset.mem_map.mpr ⟨_, hm, ?_⟩
            rw [ancEmbed_apply]
            apply Fin.ext; dsimp only [ancWire]; omega
          have heq := hanc ⟨k.1 - n, by omega⟩ hj
          have hw : ancWire ⟨k.1 - n, by omega⟩ = k := Fin.ext (by simp [ancWire]; omega)
          simpa [hw] using heq
        · have hw : targWire n a = k := Fin.ext (by simp [targWire]; omega)
          simpa [hw] using htarg
  by_cases hc : (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
      z₁ (targWire n a) = z₂ (targWire n a) ∧
      ∀ j : Fin a, j ∉ g.supp → z₁ (ancWire j) = z₂ (ancWire j)
  · have hleft : ∀ k : Fin (n + a + 1), k ∉ g.supp.map (ancEmbed n a) → z₁ k = z₂ k :=
      hiff.mpr hc
    have hp1 : (∏ k ∈ g.supp.map (ancEmbed n a), liftAncState n a g.state k (z₁ k)) =
        ∏ j ∈ g.supp, g.state j (z₁ (ancWire j)) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ => by rw [ancEmbed_apply, liftAncState_ancWire]
    have hp2 : (∏ k ∈ g.supp.map (ancEmbed n a), star (liftAncState n a g.state k (z₂ k))) =
        ∏ j ∈ g.supp, star (g.state j (z₂ (ancWire j))) := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun j _ => by rw [ancEmbed_apply, liftAncState_ancWire]
    have hL : genReflGate (n + a + 1) (g.supp.map (ancEmbed n a)) (liftAncState n a g.state) z₁ z₂ =
        (if z₁ = z₂ then (1 : ℂ) else 0) -
          2 * (∏ j ∈ g.supp, g.state j (z₁ (ancWire j))) *
            (∏ j ∈ g.supp, star (g.state j (z₂ (ancWire j)))) := by
      dsimp only [genReflGate]
      rw [ite_eq_left_iff.mpr fun h => absurd hleft h, hp1, hp2]
    have hR : liftAncOp n a g.toOp z₁ z₂ =
        (if (fun j : Fin a => z₁ (ancWire j)) = fun j : Fin a => z₂ (ancWire j) then (1 : ℂ) else 0) -
          2 * (∏ j ∈ g.supp, g.state j (z₁ (ancWire j))) *
            (∏ j ∈ g.supp, star (g.state j (z₂ (ancWire j)))) := by
      dsimp only [liftAncOp, QACReflGate.toOp, genReflGate]
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hc.1, hc.2.1⟩ h,
        ite_eq_left_iff.mpr fun h => absurd hc.2.2 h]
    have hziff : (z₁ = z₂) ↔ ((fun j : Fin a => z₁ (ancWire j)) = fun j : Fin a => z₂ (ancWire j)) :=
      ⟨fun h => by rw [h], fun h => (split3Equiv n a).injective (Prod.ext hc.1 (Prod.ext h hc.2.1))⟩
    change genReflGate (n + a + 1) (g.supp.map (ancEmbed n a)) (liftAncState n a g.state) z₁ z₂ =
        liftAncOp n a g.toOp z₁ z₂
    rw [hL, hR]
    by_cases hzz : z₁ = z₂
    · have hza := hziff.mp hzz
      rw [ite_eq_left_iff.mpr fun h => absurd hzz h, ite_eq_left_iff.mpr fun h => absurd hza h]
    · have hza : (fun j : Fin a => z₁ (ancWire j)) ≠ fun j : Fin a => z₂ (ancWire j) :=
        fun h => hzz (hziff.mpr h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hzz, ite_eq_right_iff.mpr fun h => absurd h hza]
  · have hleft : ¬ ∀ k : Fin (n + a + 1), k ∉ g.supp.map (ancEmbed n a) → z₁ k = z₂ k :=
      fun h => hc (hiff.mp h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hleft]
    by_cases hout : (fun i => z₁ (inWire i)) = (fun i => z₂ (inWire i)) ∧
        z₁ (targWire n a) = z₂ (targWire n a)
    · have hanc : ¬ ∀ j : Fin a, j ∉ g.supp → z₁ (ancWire j) = z₂ (ancWire j) :=
        fun h => hc ⟨hout.1, hout.2, h⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hout h,
        ite_eq_right_iff.mpr fun h => absurd h hanc]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hout]

/-- Lift an entire `QACLayer a` onto the ancilla register of `QACLayer (n + a + 1)`. -/
def liftAncLayer (n a : Nat) (L : QACLayer a) : QACLayer (n + a + 1) where
  pre1Q := liftAnc1Q n a L.pre1Q
  pre1Q_unitary := liftAnc1Q_isUnitary L.pre1Q_unitary
  gates := L.gates.map (liftAncGate n a)
  gates_disjoint := by
    rw [List.pairwise_map]
    refine L.gates_disjoint.imp fun h => ?_
    simpa [liftAncGate, Finset.disjoint_map] using h

/-- `liftAncLayer` implements `liftAncOp` of `L.evalOp`. -/
theorem liftAncLayer_evalOp (n a : Nat) (L : QACLayer a) :
    (liftAncLayer n a L).evalOp = liftAncOp n a L.evalOp := by
  dsimp only [QACLayer.evalOp, liftAncLayer]
  have hgates : ∀ gs : List (QACReflGate a),
      (gs.map (liftAncGate n a)).foldr (fun g acc => g.toOp * acc) 1 =
        liftAncOp n a (gs.foldr (fun g acc => g.toOp * acc) 1) := by
    intro gs
    induction gs with
    | nil => exact (liftAncOp_one n a).symm
    | cons g rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [ih, liftAncGate_toOp, ← liftAncOp_mul]
  dsimp only [QACLayer.gatesOp]
  rw [hgates L.gates, ← liftAncOp_embedLayer1Q, ← liftAncOp_mul]

/-- Lift a `QACCircuit a` to act on the `a`-qubit ancilla register of `QACCircuit (n + a + 1)`. -/
def liftAncCircuit (n a : Nat) (C : QACCircuit a) : QACCircuit (n + a + 1) where
  post1Q := liftAnc1Q n a C.post1Q
  post1Q_unitary := liftAnc1Q_isUnitary C.post1Q_unitary
  layers := C.layers.map (liftAncLayer n a)

/-- `liftAncCircuit` preserves depth, gate count, and implements `liftAncOp n a C.evalOp`. -/
theorem liftAncCircuit_spec (n a : Nat) (C : QACCircuit a) :
    (liftAncCircuit n a C).depth = C.depth ∧
    (liftAncCircuit n a C).size = C.size ∧
    (liftAncCircuit n a C).evalOp = liftAncOp n a C.evalOp := by
  refine ⟨by simp [liftAncCircuit, QACCircuit.depth], ?_, ?_⟩
  · simp [liftAncCircuit, QACCircuit.size, liftAncLayer, List.map_map, Function.comp_def]
  · dsimp only [QACCircuit.evalOp, liftAncCircuit]
    have hlayers : ∀ ls : List (QACLayer a),
        ((ls.map (liftAncLayer n a)).foldr (fun L acc => L.evalOp * acc) 1) =
          liftAncOp n a (ls.foldr (fun L acc => L.evalOp * acc) 1) := by
      intro ls
      induction ls with
      | nil => exact (liftAncOp_one n a).symm
      | cons L rest ih =>
          simp only [List.map_cons, List.foldr_cons]
          rw [ih, liftAncLayer_evalOp, ← liftAncOp_mul]
    rw [hlayers C.layers, ← liftAncOp_embedLayer1Q, ← liftAncOp_mul]

private def adjCircuitAux {N : Nat}
    (cur1Q : Fin N → Matrix Bool Bool ℂ) (hcur : ∀ i, IsUnitaryMat (cur1Q i))
    (acc : List (QACLayer N)) : List (QACLayer N) → QACCircuit N
  | [] => ⟨cur1Q, hcur, acc⟩
  | L :: rest =>
      let Lrev : QACLayer N :=
        { pre1Q := cur1Q
          pre1Q_unitary := hcur
          gates := L.gates.reverse
          gates_disjoint := List.pairwise_reverse.mpr (L.gates_disjoint.imp fun h => h.symm) }
      adjCircuitAux (fun i => (L.pre1Q i)ᴴ)
        (fun i => isUnitaryMat_conjTranspose (L.pre1Q_unitary i))
        (Lrev :: acc) rest

/-- Exact Hermitian adjoint `C†` of any `QACCircuit N`, with identical depth and multi-qubit gate count. -/
def QACCircuit.adjoint {N : Nat} (C : QACCircuit N) : QACCircuit N :=
  adjCircuitAux (fun i => (C.post1Q i)ᴴ)
    (fun i => isUnitaryMat_conjTranspose (C.post1Q_unitary i)) [] C.layers

private theorem gatesOp_reverse {N : Nat} (gs : List (QACReflGate N)) :
    (gs.reverse.foldr (fun g acc => g.toOp * acc) 1) =
      (gs.foldr (fun g acc => g.toOp * acc) 1)ᴴ := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
      simp only [List.reverse_cons, List.foldr_concat, List.foldr_cons, conjTranspose_mul]
      have hr : ∀ xs : List (QACReflGate N),
          xs.foldr (fun h acc => h.toOp * acc) g.toOp =
            xs.foldr (fun h acc => h.toOp * acc) 1 * g.toOp := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx => simp only [List.foldr_cons, ihx, Matrix.mul_assoc]
      have hher : g.toOpᴴ = g.toOp := genReflGate_conjTranspose_eq_self N g.supp g.state
      rw [Matrix.mul_one, hr, ih, hher]

private theorem adjCircuitAux_spec {N : Nat}
    (cur1Q : Fin N → Matrix Bool Bool ℂ) (hcur : ∀ i, IsUnitaryMat (cur1Q i))
    (acc : List (QACLayer N)) :
    ∀ rest : List (QACLayer N),
      (adjCircuitAux cur1Q hcur acc rest).depth = acc.length + rest.length ∧
      (adjCircuitAux cur1Q hcur acc rest).size =
        (acc.map (fun L => L.gates.length)).sum + (rest.map (fun L => L.gates.length)).sum ∧
      (adjCircuitAux cur1Q hcur acc rest).evalOp =
        ((embedLayer1Q N cur1Q)ᴴ *
          (rest.foldr (fun L accL => L.evalOp * accL) 1))ᴴ *
          (acc.foldr (fun L accL => L.evalOp * accL) 1)
  | [] =>
      ⟨by simp [adjCircuitAux, QACCircuit.depth],
       by simp [adjCircuitAux, QACCircuit.size],
       by simp [adjCircuitAux, QACCircuit.evalOp]⟩
  | L :: rest => by
      simp only [adjCircuitAux, List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons]
      have ih := adjCircuitAux_spec (fun i => (L.pre1Q i)ᴴ)
        (fun i => isUnitaryMat_conjTranspose (L.pre1Q_unitary i))
        ({ pre1Q := cur1Q
           pre1Q_unitary := hcur
           gates := L.gates.reverse
           gates_disjoint := List.pairwise_reverse.mpr (L.gates_disjoint.imp fun h => h.symm) } :: acc)
        rest
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_reverse] at ih
      refine ⟨by omega, by omega, ?_⟩
      rw [ih.2.2]
      simp only [List.foldr_cons, QACLayer.evalOp, QACLayer.gatesOp, gatesOp_reverse,
        embedLayer1Q_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `C.adjoint` has equal depth, equal multi-qubit size, and evaluates to `C.evalOpᴴ`. -/
theorem QACCircuit.adjoint_spec {N : Nat} (C : QACCircuit N) :
    C.adjoint.depth = C.depth ∧
    C.adjoint.size = C.size ∧
    C.adjoint.evalOp = C.evalOpᴴ := by
  have h := adjCircuitAux_spec (fun i => (C.post1Q i)ᴴ)
    (fun i => isUnitaryMat_conjTranspose (C.post1Q_unitary i)) [] C.layers
  refine ⟨by simpa [QACCircuit.adjoint, QACCircuit.depth] using h.1,
    by simpa [QACCircuit.adjoint, QACCircuit.size] using h.2.1, ?_⟩
  rw [QACCircuit.adjoint, h.2.2]
  simp only [List.foldr_nil, Matrix.mul_one, QACCircuit.evalOp, embedLayer1Q_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_mul]


/-! ### Section 2b: Circuit Composition & Rosenthal (`ITCS '21`) `4d + 3` Clean-Parity Reduction -/

private def absorbRight1QLayers {N : Nat}
    (us : Fin N → Matrix Bool Bool ℂ) (hu : ∀ i, IsUnitaryMat (us i)) :
    List (QACLayer N) → List (QACLayer N)
  | [] => []
  | [L] =>
      [{ pre1Q := fun i => L.pre1Q i * us i
         pre1Q_unitary := fun i => isUnitaryMat_mul (L.pre1Q_unitary i) (hu i)
         gates := L.gates
         gates_disjoint := L.gates_disjoint }]
  | L :: L' :: rest => L :: absorbRight1QLayers us hu (L' :: rest)

private theorem absorbRight1QLayers_spec {N : Nat}
    (us : Fin N → Matrix Bool Bool ℂ) (hu : ∀ i, IsUnitaryMat (us i)) :
    ∀ ls : List (QACLayer N), ls ≠ [] →
      (absorbRight1QLayers us hu ls).length = ls.length ∧
      ((absorbRight1QLayers us hu ls).map (fun L => L.gates.length)).sum =
        (ls.map (fun L => L.gates.length)).sum ∧
      (absorbRight1QLayers us hu ls).foldr (fun L acc => L.evalOp * acc) 1 =
        (ls.foldr (fun L acc => L.evalOp * acc) 1) * embedLayer1Q N us
  | [], h => absurd rfl h
  | [L], _ => by
      refine ⟨rfl, rfl, ?_⟩
      simp only [absorbRight1QLayers, List.foldr_cons, List.foldr_nil, Matrix.mul_one,
        QACLayer.evalOp, QACLayer.gatesOp, ← embedLayer1Q_mul, Matrix.mul_assoc]
  | L :: L' :: rest, _ => by
      have ih := absorbRight1QLayers_spec us hu (L' :: rest) (List.cons_ne_nil _ _)
      refine ⟨by simp [absorbRight1QLayers, ih.1], by simp [absorbRight1QLayers, ih.2.1], ?_⟩
      simp only [absorbRight1QLayers, List.foldr_cons, ih.2.2, Matrix.mul_assoc]

private theorem foldr_layer_append {N : Nat} (xs ys : List (QACLayer N)) :
    (xs ++ ys).foldr (fun L acc => L.evalOp * acc) 1 =
      (xs.foldr (fun L acc => L.evalOp * acc) 1) * (ys.foldr (fun L acc => L.evalOp * acc) 1) := by
  induction xs with
  | nil => simp
  | cons L rest ih => simp only [List.cons_append, List.foldr_cons, ih, Matrix.mul_assoc]

/-- Sequential composition `C₁.comp C₂` of two `QACCircuit N` circuits (`C₁` applied after `C₂`),
preserving additive depth and multi-qubit gate count by absorbing `C₂.post1Q` into `C₁`. -/
def QACCircuit.comp {N : Nat} (C₁ C₂ : QACCircuit N) : QACCircuit N :=
  match C₁.layers with
  | [] =>
      { post1Q := fun i => C₁.post1Q i * C₂.post1Q i
        post1Q_unitary := fun i => isUnitaryMat_mul (C₁.post1Q_unitary i) (C₂.post1Q_unitary i)
        layers := C₂.layers }
  | L :: rest =>
      { post1Q := C₁.post1Q
        post1Q_unitary := C₁.post1Q_unitary
        layers := absorbRight1QLayers C₂.post1Q C₂.post1Q_unitary (L :: rest) ++ C₂.layers }

/-- `QACCircuit.comp` adds depths and sizes and multiplies unitary operators (`C₁.evalOp * C₂.evalOp`). -/
theorem QACCircuit.comp_spec {N : Nat} (C₁ C₂ : QACCircuit N) :
    (C₁.comp C₂).depth = C₁.depth + C₂.depth ∧
    (C₁.comp C₂).size = C₁.size + C₂.size ∧
    (C₁.comp C₂).evalOp = C₁.evalOp * C₂.evalOp := by
  cases hL : C₁.layers with
  | nil =>
      refine ⟨by simp [QACCircuit.comp, QACCircuit.depth, hL],
        by simp [QACCircuit.comp, QACCircuit.size, hL], ?_⟩
      simp only [QACCircuit.comp, QACCircuit.evalOp, hL, List.foldr_nil, Matrix.mul_one,
        ← embedLayer1Q_mul, Matrix.mul_assoc]
  | cons L rest =>
      have ha := absorbRight1QLayers_spec C₂.post1Q C₂.post1Q_unitary (L :: rest)
        (List.cons_ne_nil _ _)
      refine ⟨by simp [QACCircuit.comp, QACCircuit.depth, hL, ha.1],
        by simp [QACCircuit.comp, QACCircuit.size, hL, List.map_append, List.sum_append, ha.2.1], ?_⟩
      simp only [QACCircuit.comp, QACCircuit.evalOp, hL, foldr_layer_append, ha.2.2,
        Matrix.mul_assoc]

/-- Every `QACLayer` evaluates to a unitary operator. -/
theorem QACLayer.evalOp_isUnitary {N : Nat} (L : QACLayer N) : IsUnitaryMat L.evalOp := by
  have hgates : ∀ gs : List (QACReflGate N),
      IsUnitaryMat (gs.foldr (fun g acc => g.toOp * acc) 1) := by
    intro gs
    induction gs with
    | nil => exact isUnitaryMat_one
    | cons g rest ih =>
        exact isUnitaryMat_mul (genReflGate_isUnitary g.unit) ih
  exact isUnitaryMat_mul (hgates L.gates) (embedLayer1Q_isUnitary L.pre1Q_unitary)

/-- Every `QACCircuit` evaluates to a unitary operator. -/
theorem QACCircuit.evalOp_isUnitary {N : Nat} (C : QACCircuit N) : IsUnitaryMat C.evalOp := by
  have hlayers : ∀ ls : List (QACLayer N),
      IsUnitaryMat (ls.foldr (fun L acc => L.evalOp * acc) 1) := by
    intro ls
    induction ls with
    | nil => exact isUnitaryMat_one
    | cons L rest ih => exact isUnitaryMat_mul L.evalOp_isUnitary ih
  exact isUnitaryMat_mul (embedLayer1Q_isUnitary C.post1Q_unitary) (hlayers C.layers)

/-- Product-register state `|x⟩ ⊗ |ψ⟩ ⊗ |b⟩` on `n + a + 1` qubits. -/
def tensor3State {n a : Nat} (x : Fin n → Bool) (ψ : QState a) (b : Bool) : QState (n + a + 1) :=
  fun z =>
    if (fun i : Fin n => z (inWire i)) = x ∧ z (targWire n a) = b then
      ψ (fun j => z (ancWire j))
    else 0

/-- `tensor3State` is additive in the ancilla state `ψ`. -/
theorem tensor3State_add {n a : Nat} (x : Fin n → Bool) (φ ψ : QState a) (b : Bool) :
    tensor3State x (φ + ψ) b = tensor3State x φ b + tensor3State x ψ b := by
  ext z; dsimp only [tensor3State, Pi.add_apply]; split_ifs <;> simp

/-- `tensor3State` is subtractive in the ancilla state `ψ`. -/
theorem tensor3State_sub {n a : Nat} (x : Fin n → Bool) (φ ψ : QState a) (b : Bool) :
    tensor3State x (φ - ψ) b = tensor3State x φ b - tensor3State x ψ b := by
  ext z; dsimp only [tensor3State, Pi.sub_apply]; split_ifs <;> simp

/-- `tensor3State` is homogeneous in the ancilla state `ψ`. -/
theorem tensor3State_smul {n a : Nat} (c : ℂ) (x : Fin n → Bool) (ψ : QState a) (b : Bool) :
    tensor3State x (c • ψ) b = c • tensor3State x ψ b := by
  ext z; dsimp only [tensor3State, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Squared norm of `tensor3State x ψ b` equals `qNormSq ψ`. -/
theorem qNormSq_tensor3State {n a : Nat} (x : Fin n → Bool) (ψ : QState a) (b : Bool) :
    qNormSq (tensor3State x ψ b) = qNormSq ψ := by
  dsimp only [qNormSq]
  have heqv := Fintype.sum_equiv (split3Equiv n a)
    (fun z => Complex.normSq (tensor3State x ψ b z))
    (fun p => Complex.normSq (if p.1 = x ∧ p.2.2 = b then ψ p.2.1 else 0))
    (fun _ => rfl)
  rw [heqv, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ x' : Fin n → Bool,
      (∑ y : Fin a → Bool, ∑ b' : Bool,
        Complex.normSq (if x' = x ∧ b' = b then ψ y else 0)) =
      if x' = x then ∑ y : Fin a → Bool, Complex.normSq (ψ y) else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      simp only [↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hb : ∀ b' : Bool, Complex.normSq (if b' = b then ψ y else 0) =
          if b' = b then Complex.normSq (ψ y) else 0 := by
        intro b'; by_cases h : b' = b <;> simp [h]
      simp_rw [hb]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hx]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Action of `liftAncOp n a A` on `tensor3State x ψ b`. -/
theorem liftAncOp_mulVec_tensor3State {n a : Nat} (A : QOp a)
    (x : Fin n → Bool) (ψ : QState a) (b : Bool) :
    liftAncOp n a A *ᵥ tensor3State x ψ b = tensor3State x (A *ᵥ ψ) b := by
  ext z
  simp only [mulVec, dotProduct, liftAncOp, tensor3State]
  have heqv := Fintype.sum_equiv (split3Equiv n a)
    (fun w => (if (fun i => z (inWire i)) = (fun i => w (inWire i)) ∧
          z (targWire n a) = w (targWire n a) then
        A (fun j => z (ancWire j)) (fun j => w (ancWire j)) else 0) *
      (if (fun i => w (inWire i)) = x ∧ w (targWire n a) = b then
        ψ (fun j => w (ancWire j)) else 0))
    (fun p => (if (fun i => z (inWire i)) = p.1 ∧ z (targWire n a) = p.2.2 then
        A (fun j => z (ancWire j)) p.2.1 else 0) *
      (if p.1 = x ∧ p.2.2 = b then ψ p.2.1 else 0))
    (fun _ => rfl)
  rw [heqv, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hx : ∀ x' : Fin n → Bool,
      (∑ y : Fin a → Bool, ∑ b' : Bool,
        (if (fun i => z (inWire i)) = x' ∧ z (targWire n a) = b' then
          A (fun j => z (ancWire j)) y else 0) *
        (if x' = x ∧ b' = b then ψ y else 0)) =
      if x' = x then
        ∑ y : Fin a → Bool, ∑ b' : Bool,
          (if (fun i => z (inWire i)) = x ∧ z (targWire n a) = b' then
            A (fun j => z (ancWire j)) y else 0) *
          (if b' = b then ψ y else 0)
      else 0 := by
    intro x'
    by_cases h : x' = x
    · subst h; simp
    · simp [h]
  simp_rw [hx]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hy : ∀ y : Fin a → Bool,
      (∑ b' : Bool,
        (if (fun i => z (inWire i)) = x ∧ z (targWire n a) = b' then
          A (fun j => z (ancWire j)) y else 0) *
        (if b' = b then ψ y else 0)) =
      if (fun i => z (inWire i)) = x ∧ z (targWire n a) = b then
        A (fun j => z (ancWire j)) y * ψ y
      else 0 := by
    intro y
    have hb : ∀ b' : Bool,
        (if (fun i => z (inWire i)) = x ∧ z (targWire n a) = b' then
          A (fun j => z (ancWire j)) y else 0) *
        (if b' = b then ψ y else 0) =
        if b' = b then
          if (fun i => z (inWire i)) = x ∧ z (targWire n a) = b then
            A (fun j => z (ancWire j)) y * ψ y
          else 0
        else 0 := by
      intro b'
      by_cases hb' : b' = b
      · rw [hb']
        by_cases hc : (fun i => z (inWire i)) = x ∧ z (targWire n a) = b <;> simp [hc]
      · simp [hb']
    simp_rw [hb]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hy]
  by_cases hc : (fun i => z (inWire i)) = x ∧ z (targWire n a) = b
  · simp [hc]
  · simp [hc]

/-- Single-layer pairwise `CZ` circuit pairing input wire `i` with nekomata target wire `n + i`
(`Rosenthal '21`, Figure 4, stages `1 → 2` and `5 → 6`). -/
def czPairCircuit {n a : Nat} (hn : n ≤ a) : QACCircuit (n + a + 1) where
  post1Q := fun _ => 1
  post1Q_unitary := fun _ => isUnitaryMat_one
  layers :=
    [{ pre1Q := fun _ => 1
       pre1Q_unitary := fun _ => isUnitaryMat_one
       gates := (List.finRange n).map fun i =>
         mkCZGate (n + a + 1) {inWire i, ancWire (Fin.castLE hn i)}
       gates_disjoint := by
         rw [List.pairwise_map]
         refine (List.nodup_finRange n).imp fun {i₁ i₂} hne => ?_
         rw [Finset.disjoint_left]
         intro k hk1 hk2
         simp only [mkCZGate, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
         rcases hk1 with rfl | rfl <;> rcases hk2 with h | h
         · exact hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [inWire] at hv; omega))
         · have hv := congrArg Fin.val h; dsimp [inWire, ancWire] at hv; omega
         · have hv := congrArg Fin.val h; dsimp [inWire, ancWire] at hv; omega
         · exact hne (Fin.ext (by have hv := congrArg Fin.val h; dsimp [ancWire] at hv; omega)) }]

/-- Product of any list of generalized `CZ` gates is the diagonal product of their `±1` phases. -/
theorem diag_foldr_cz {N : Nat} (ss : List (Finset (Fin N))) :
    (ss.map (mkCZGate N)).foldr (fun g acc => g.toOp * acc) 1 =
      diagonal fun z => (ss.map fun S => if ∀ k ∈ S, z k = true then (-1 : ℂ) else 1).prod := by
  induction ss with
  | nil =>
      ext x y
      simp [Matrix.one_apply, diagonal_apply]
  | cons S rest ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons, ih, mkCZGate_toOp, genCZGate,
        diagonal_mul_diagonal]

/-- `czPairCircuit` has depth `1`, size `n`, and acts diagonally by `∏ i, (-1)^{x_i ∧ y_i}`. -/
theorem czPairCircuit_spec {n a : Nat} (hn : n ≤ a) :
    (czPairCircuit hn).depth = 1 ∧
    (czPairCircuit hn).size = n ∧
    (czPairCircuit hn).evalOp =
      diagonal fun z => ∏ i : Fin n, signC (z (inWire i)) (z (ancWire (Fin.castLE hn i))) := by
  refine ⟨rfl, by simp [czPairCircuit, QACCircuit.size], ?_⟩
  simp only [czPairCircuit, QACCircuit.evalOp, List.foldr_cons, List.foldr_nil, QACLayer.evalOp,
    QACLayer.gatesOp, embedLayer1Q_one, Matrix.one_mul, Matrix.mul_one]
  have hmap : ((List.finRange n).map fun i =>
        mkCZGate (n + a + 1) {inWire i, ancWire (Fin.castLE hn i)}) =
      ((List.finRange n).map fun i => ({inWire i, ancWire (Fin.castLE hn i)} :
        Finset (Fin (n + a + 1)))).map (mkCZGate (n + a + 1)) := by
    rw [List.map_map]; rfl
  rw [hmap, diag_foldr_cz]
  congr 1
  funext z
  rw [List.map_map, ← Fin.prod_ofFn]
  have hof : List.ofFn (fun i : Fin n => signC (z (inWire i)) (z (ancWire (Fin.castLE hn i)))) =
      (List.finRange n).map ((fun S : Finset (Fin (n + a + 1)) =>
        if ∀ k ∈ S, z k = true then (-1 : ℂ) else 1) ∘
        fun i => {inWire i, ancWire (Fin.castLE hn i)}) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, signC]
    cases z (inWire i) <;> cases z (ancWire (Fin.castLE hn i)) <;> rfl
  rw [← hof]

/-- Action of `czPairCircuit` on a product state whose ancilla is supported on `0^n` or `1^n`. -/
theorem czPairCircuit_mulVec_const {n a : Nat} (hn : n ≤ a) (x : Fin n → Bool)
    (ψ : QState a) (b c : Bool)
    (hsupp : ∀ y, ψ y ≠ 0 → ∀ i : Fin n, y (Fin.castLE hn i) = c) :
    (czPairCircuit hn).evalOp *ᵥ tensor3State x ψ b =
      signC c (parityBool x) • tensor3State x ψ b := by
  rw [(czPairCircuit_spec hn).2.2]
  ext z
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, tensor3State]
  by_cases hc : (fun i : Fin n => z (inWire i)) = x ∧ z (targWire n a) = b
  · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
    by_cases hψ : ψ (fun j => z (ancWire j)) = 0
    · simp [hψ]
    · have hprod : (∏ i : Fin n, signC (z (inWire i)) (z (ancWire (Fin.castLE hn i)))) =
          signC c (parityBool x) := by
        rw [signC_parityBool]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hxi := congrFun hc.1 i
        have hyi := hsupp (fun j => z (ancWire j)) hψ i
        rw [hxi, hyi]
        cases x i <;> cases c <;> rfl
      rw [hprod]
  · simp [hc]

private def orAncGate (n a : Nat) : QACReflGate (n + a + 1) where
  supp := insert (targWire n a) ((Finset.univ : Finset (Fin a)).map (ancEmbed n a))
  state := fun k =>
    if k = targWire n a then (fun b => if b then 1 else 0)
    else (fun b => if b then 0 else 1)
  unit := by
    intro k _
    dsimp only
    split_ifs <;> simp

/-- Single-layer `OR` circuit from the `a` ancilla wires onto the target wire `n + a`
(`Rosenthal '21`, Figure 2 & Figure 4 stage `3 → 4`), with exact depth `1` and size `1`. -/
noncomputable def orAncTargCircuit (n a : Nat) : QACCircuit (n + a + 1) where
  post1Q := fun k => if k = targWire n a then gateX * gateH else 1
  post1Q_unitary := fun k => by
    split_ifs
    · exact isUnitaryMat_mul gateX_isUnitary gateH_isUnitary
    · exact isUnitaryMat_one
  layers :=
    [{ pre1Q := fun k => if k = targWire n a then gateH else 1
       pre1Q_unitary := fun k => by split_ifs; exact gateH_isUnitary; exact isUnitaryMat_one
       gates := [orAncGate n a]
       gates_disjoint := List.pairwise_singleton _ _ }]

/-- `orAncTargCircuit` has depth `1`, size `1`, and flips the target qubit iff `y ≠ 0^a`. -/
theorem orAncTargCircuit_spec (n a : Nat) :
    (orAncTargCircuit n a).depth = 1 ∧
    (orAncTargCircuit n a).size = 1 ∧
    (orAncTargCircuit n a).evalOp =
      permInvolutionOp fun z =>
        Function.update z (targWire n a)
          (xor (z (targWire n a)) (decide (∃ j : Fin a, z (ancWire j) = true))) := by
  refine ⟨rfl, rfl, ?_⟩
  have hXH_H : gateX * gateH * gateH = gateX := by
    rw [Matrix.mul_assoc, (by
      have hh := gateH_isUnitary.2
      have hher : gateHᴴ = gateH := by ext a b; cases a <;> cases b <;> simp [gateH]
      rwa [hher] at hh : gateH * gateH = 1), Matrix.mul_one]
  let gateZ : Matrix Bool Bool ℂ :=
    Matrix.of fun b₁ b₂ => if b₁ = b₂ then (if b₁ then (-1 : ℂ) else 1) else 0
  have hXH_ZH : gateX * gateH * gateZ * gateH = 1 := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext b₁ b₂
    cases b₁ <;> cases b₂ <;>
      simp [Matrix.mul_apply, gateX, gateH, gateZ] <;>
      ring_nf <;> simp [hsq]
  -- Evaluate `orAncTargCircuit.evalOp` directly on each matrix entry `(z₁, z₂)`.
  simp only [orAncTargCircuit, QACCircuit.evalOp, List.foldr_cons, List.foldr_nil, Matrix.mul_one,
    QACLayer.evalOp, QACLayer.gatesOp]
  -- Simplify `embedLayer1Q post1Q`, `orAncGate.toOp`, and `embedLayer1Q pre1Q` on `(z₁, z₂)`.
  have hpost : ∀ z₁ z₂ : Fin (n + a + 1) → Bool,
      embedLayer1Q (n + a + 1) (fun k => if k = targWire n a then gateX * gateH else 1) z₁ z₂ =
        if ∀ k, k ≠ targWire n a → z₁ k = z₂ k then
          (gateX * gateH) (z₁ (targWire n a)) (z₂ (targWire n a))
        else 0 := by
    intro z₁ z₂
    dsimp only [embedLayer1Q]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (targWire n a))]
    simp only [↓reduceIte]
    by_cases hne : ∀ k, k ≠ targWire n a → z₁ k = z₂ k
    · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
      have hp : (∏ k ∈ Finset.univ.erase (targWire n a),
          (if k = targWire n a then gateX * gateH else 1) (z₁ k) (z₂ k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkt : k ≠ targWire n a := (Finset.mem_erase.mp hk).1
          simp [hkt, hne k hkt, Matrix.one_apply]
      rw [hp, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      push Not at hne
      obtain ⟨k₀, hkt, hzk⟩ := hne
      have hp : (∏ k ∈ Finset.univ.erase (targWire n a),
          (if k = targWire n a then gateX * gateH else 1) (z₁ k) (z₂ k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkt, Finset.mem_univ k₀⟩)
          (by simp [hkt, hzk])
      rw [hp, mul_zero]
  have hpre : ∀ z₁ z₂ : Fin (n + a + 1) → Bool,
      embedLayer1Q (n + a + 1) (fun k => if k = targWire n a then gateH else 1) z₁ z₂ =
        if ∀ k, k ≠ targWire n a → z₁ k = z₂ k then
          gateH (z₁ (targWire n a)) (z₂ (targWire n a))
        else 0 := by
    intro z₁ z₂
    dsimp only [embedLayer1Q]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (targWire n a))]
    simp only [↓reduceIte]
    by_cases hne : ∀ k, k ≠ targWire n a → z₁ k = z₂ k
    · rw [ite_eq_left_iff.mpr fun h => absurd hne h]
      have hp : (∏ k ∈ Finset.univ.erase (targWire n a),
          (if k = targWire n a then gateH else 1) (z₁ k) (z₂ k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkt : k ≠ targWire n a := (Finset.mem_erase.mp hk).1
          simp [hkt, hne k hkt, Matrix.one_apply]
      rw [hp, mul_one]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      push Not at hne
      obtain ⟨k₀, hkt, hzk⟩ := hne
      have hp : (∏ k ∈ Finset.univ.erase (targWire n a),
          (if k = targWire n a then gateH else 1) (z₁ k) (z₂ k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkt, Finset.mem_univ k₀⟩)
          (by simp [hkt, hzk])
      rw [hp, mul_zero]
  have hgate : ∀ z₁ z₂ : Fin (n + a + 1) → Bool,
      (orAncGate n a).toOp z₁ z₂ =
        if z₁ = z₂ then
          if (∀ j : Fin a, z₁ (ancWire j) = false) ∧ z₁ (targWire n a) = true then (-1 : ℂ) else 1
        else 0 := by
    intro z₁ z₂
    dsimp only [QACReflGate.toOp, orAncGate, genReflGate]
    have hanc_ne_targ : ∀ j : Fin a, ancWire (n := n) (a := a) j ≠ targWire n a := fun j h => by
      have hv := congrArg Fin.val h
      have hj := j.2
      dsimp [ancWire, targWire] at hv
      omega
    have hnotmem : targWire n a ∉ (Finset.univ : Finset (Fin a)).map (ancEmbed n a) := by
      intro hm; obtain ⟨j, _, he⟩ := Finset.mem_map.mp hm
      rw [ancEmbed_apply] at he
      exact hanc_ne_targ j he
    have hprod_eval : ∀ z : Fin (n + a + 1) → Bool,
        (∏ k ∈ insert (targWire n a) ((Finset.univ : Finset (Fin a)).map (ancEmbed n a)),
          (if k = targWire n a then fun b => if b then (1 : ℂ) else 0
           else fun b => if b then 0 else 1) (z k)) =
        if (∀ j : Fin a, z (ancWire j) = false) ∧ z (targWire n a) = true then 1 else 0 := by
      intro z
      rw [Finset.prod_insert hnotmem, Finset.prod_map]
      simp only [↓reduceIte]
      have hanc : (∏ j : Fin a, (if ancEmbed n a j = targWire n a then
            fun b => if b then (1 : ℂ) else 0 else fun b => if b then 0 else 1) (z (ancEmbed n a j))) =
          if ∀ j : Fin a, z (ancWire j) = false then 1 else 0 := by
        by_cases hall : ∀ j : Fin a, z (ancWire j) = false
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          refine Finset.prod_eq_one fun j _ => ?_
          simp [ancEmbed_apply, hanc_ne_targ j, hall j]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
          push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          have ht : z (ancWire j₀) = true := Bool.eq_true_of_not_eq_false hj₀
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          simp [ancEmbed_apply, hanc_ne_targ j₀, ht]
      rw [hanc]
      by_cases ha : ∀ j : Fin a, z (ancWire j) = false <;>
        by_cases ht : z (targWire n a) = true <;> simp [ha, ht]
    have hstar : ∀ z : Fin (n + a + 1) → Bool,
        (∏ k ∈ insert (targWire n a) ((Finset.univ : Finset (Fin a)).map (ancEmbed n a)),
          star ((if k = targWire n a then fun b => if b then (1 : ℂ) else 0
                 else fun b => if b then 0 else 1) (z k))) =
        if (∀ j : Fin a, z (ancWire j) = false) ∧ z (targWire n a) = true then 1 else 0 := by
      intro z
      rw [← star_prod, hprod_eval z]
      split_ifs <;> simp
    rw [hprod_eval z₁, hstar z₂]
    by_cases heq : z₁ = z₂
    · subst heq
      simp only [implies_true, ↓reduceIte]
      by_cases hc : (∀ j : Fin a, z₁ (ancWire j) = false) ∧ z₁ (targWire n a) = true
      · simp [hc]; norm_num
      · simp [hc]
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      by_cases hout : ∀ i, i ∉ insert (targWire n a) ((Finset.univ : Finset (Fin a)).map (ancEmbed n a)) →
          z₁ i = z₂ i
      · rw [ite_eq_left_iff.mpr fun h => absurd hout h, ite_eq_right_iff.mpr fun h => absurd h heq]
        by_cases hc1 : (∀ j : Fin a, z₁ (ancWire j) = false) ∧ z₁ (targWire n a) = true
        · by_cases hc2 : (∀ j : Fin a, z₂ (ancWire j) = false) ∧ z₂ (targWire n a) = true
          · exfalso
            apply heq
            funext k
            by_cases h1 : k.1 < n
            · refine hout k fun hm => ?_
              rcases Finset.mem_insert.mp hm with rfl | hmap
              · dsimp [targWire] at h1; omega
              · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmap
                rw [ancEmbed_apply] at hj
                have hv := congrArg Fin.val hj; dsimp [ancWire] at hv; omega
            · by_cases h2 : k.1 < n + a
              · have hk : k = ancWire ⟨k.1 - n, by omega⟩ := Fin.ext (by simp [ancWire]; omega)
                rw [hk, hc1.1, hc2.1]
              · have hk : k = targWire n a := Fin.ext (by simp [targWire]; omega)
                rw [hk, hc1.2, hc2.2]
          · simp [hc1, hc2]
        · simp [hc1]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hout,
          ite_eq_right_iff.mpr fun h => absurd h heq]
  ext z₁ z₂
  rw [Matrix.mul_apply]
  simp only [permInvolutionOp, Matrix.of_apply]
  have hmid : ∀ w : Fin (n + a + 1) → Bool,
      ((orAncGate n a).toOp * embedLayer1Q (n + a + 1) (fun k => if k = targWire n a then gateH else 1)) w z₂ =
        (if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
          (if ∀ k, k ≠ targWire n a → w k = z₂ k then gateH (w (targWire n a)) (z₂ (targWire n a)) else 0) := by
    intro w
    rw [Matrix.mul_apply]
    simp_rw [hgate, hpre]
    have hterm : ∀ u : Fin (n + a + 1) → Bool,
        (if w = u then if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1 else 0) *
          (if ∀ k, k ≠ targWire n a → u k = z₂ k then gateH (u (targWire n a)) (z₂ (targWire n a)) else 0) =
        if u = w then
          (if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
            (if ∀ k, k ≠ targWire n a → w k = z₂ k then gateH (w (targWire n a)) (z₂ (targWire n a)) else 0)
        else 0 := by
      intro u
      by_cases hu : u = w
      · subst hu; simp
      · have hne : w ≠ u := Ne.symm hu
        simp [hu, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hpost, hmid]
  by_cases hne : ∀ k, k ≠ targWire n a → z₁ k = z₂ k
  · have hsum_b : (∑ w : Fin (n + a + 1) → Bool,
        (if ∀ k, k ≠ targWire n a → z₁ k = w k then
          (gateX * gateH) (z₁ (targWire n a)) (w (targWire n a)) else 0) *
        ((if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
          (if ∀ k, k ≠ targWire n a → w k = z₂ k then
            gateH (w (targWire n a)) (z₂ (targWire n a)) else 0))) =
        ∑ c : Bool,
          (gateX * gateH) (z₁ (targWire n a)) c *
            ((if (∀ j : Fin a, z₂ (ancWire j) = false) ∧ c = true then (-1 : ℂ) else 1) *
              gateH c (z₂ (targWire n a))) := by
      let fB : Bool → (Fin (n + a + 1) → Bool) := fun c => Function.update z₂ (targWire n a) c
      have hfilt : (∑ w : Fin (n + a + 1) → Bool,
          (if ∀ k, k ≠ targWire n a → z₁ k = w k then
            (gateX * gateH) (z₁ (targWire n a)) (w (targWire n a)) else 0) *
          ((if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
            (if ∀ k, k ≠ targWire n a → w k = z₂ k then
              gateH (w (targWire n a)) (z₂ (targWire n a)) else 0))) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (n + a + 1) → Bool => ∀ k, k ≠ targWire n a → w k = z₂ k),
            (gateX * gateH) (z₁ (targWire n a)) (w (targWire n a)) *
              ((if (∀ j : Fin a, z₂ (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
                gateH (w (targWire n a)) (z₂ (targWire n a))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ∀ k, k ≠ targWire n a → w k = z₂ k
        · have hz1w : ∀ k, k ≠ targWire n a → z₁ k = w k := fun k hk => (hne k hk).trans (hw k hk).symm
          have hanc_eq : (∀ j : Fin a, w (ancWire j) = false) ↔ ∀ j : Fin a, z₂ (ancWire j) = false := by
            constructor <;> intro h j <;>
              have hkt : ancWire (n := n) (a := a) j ≠ targWire n a := fun he => by
                have hv := congrArg Fin.val he; dsimp [ancWire, targWire] at hv; omega
            · rw [← hw _ hkt]; exact h j
            · rw [hw _ hkt]; exact h j
          rw [ite_eq_left_iff.mpr fun h => absurd hz1w h,
            ite_eq_left_iff.mpr fun h => absurd hw h,
            ite_eq_left_iff.mpr fun h => absurd hw h]
          simp only [hanc_eq]
        · simp [hw]
      rw [hfilt]
      refine (Finset.sum_bij (fun c _ => fB c) ?_ ?_ ?_ ?_).symm
      · intro c _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => Function.update_of_ne hk c z₂⟩
      · intro c₁ _ c₂ _ he
        have h := congrFun he (targWire n a)
        simpa [fB] using h
      · intro w hw
        refine ⟨w (targWire n a), Finset.mem_univ _, ?_⟩
        funext k
        by_cases hk : k = targWire n a
        · subst hk; simp [fB]
        · simp [fB, Function.update_of_ne hk, (Finset.mem_filter.mp hw).2 k hk]
      · intro c _
        simp [fB]
    rw [hsum_b]
    by_cases hall : ∀ j : Fin a, z₂ (ancWire j) = false
    · have hno : ¬ ∃ j : Fin a, z₂ (ancWire j) = true := by
        rintro ⟨j, hj⟩; rw [hall j] at hj; simp at hj
      have hd : decide (∃ j : Fin a, z₂ (ancWire j) = true) = false := decide_eq_false hno
      have hcalc : (∑ c : Bool, (gateX * gateH) (z₁ (targWire n a)) c *
          ((if (∀ j : Fin a, z₂ (ancWire j) = false) ∧ c = true then (-1 : ℂ) else 1) *
            gateH c (z₂ (targWire n a)))) =
          (1 : Matrix Bool Bool ℂ) (z₁ (targWire n a)) (z₂ (targWire n a)) := by
        rw [← hXH_ZH]
        simp only [Matrix.mul_apply, hall, Fintype.sum_bool, gateZ, Matrix.of_apply]
        cases z₁ (targWire n a) <;> cases z₂ (targWire n a) <;> simp <;> ring
      rw [hcalc, Matrix.one_apply]
      simp only [hd, Bool.xor_false]
      have hziff : z₁ = Function.update z₂ (targWire n a) (z₂ (targWire n a)) ↔
          z₁ (targWire n a) = z₂ (targWire n a) := by
        rw [Function.update_eq_self]
        exact ⟨fun h => by rw [h], fun ht => funext fun k =>
          if hk : k = targWire n a then by subst hk; exact ht else hne k hk⟩
      by_cases ht : z₁ (targWire n a) = z₂ (targWire n a)
      · rw [ite_eq_left_iff.mpr fun h => absurd ht h,
          ite_eq_left_iff.mpr fun h => absurd (hziff.mpr ht) h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h ht,
          ite_eq_right_iff.mpr fun h => absurd (hziff.mp h) ht]
    · have hex : ∃ j : Fin a, z₂ (ancWire j) = true := by
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        exact ⟨j, Bool.eq_true_of_not_eq_false hj⟩
      have hd : decide (∃ j : Fin a, z₂ (ancWire j) = true) = true := decide_eq_true hex
      have hcalc : (∑ c : Bool, (gateX * gateH) (z₁ (targWire n a)) c *
          ((if (∀ j : Fin a, z₂ (ancWire j) = false) ∧ c = true then (-1 : ℂ) else 1) *
            gateH c (z₂ (targWire n a)))) =
          gateX (z₁ (targWire n a)) (z₂ (targWire n a)) := by
        have hsum_c : (∑ c : Bool, (gateX * gateH) (z₁ (targWire n a)) c *
            ((if (∀ j : Fin a, z₂ (ancWire j) = false) ∧ c = true then (-1 : ℂ) else 1) *
              gateH c (z₂ (targWire n a)))) =
            ∑ c : Bool, (gateX * gateH) (z₁ (targWire n a)) c * gateH c (z₂ (targWire n a)) :=
          Finset.sum_congr rfl fun c _ => by simp only [hall, false_and, ↓reduceIte, one_mul]
        rw [hsum_c, ← Matrix.mul_apply, hXH_H]
      rw [hcalc]
      simp only [hd, Bool.xor_true]
      have hziff : z₁ = Function.update z₂ (targWire n a) (!z₂ (targWire n a)) ↔
          z₁ (targWire n a) = !z₂ (targWire n a) := by
        constructor
        · intro h; simpa using congrFun h (targWire n a)
        · intro ht; funext k
          by_cases hk : k = targWire n a
          · subst hk; simpa using ht
          · simp [Function.update_of_ne hk, hne k hk]
      by_cases ht : z₁ (targWire n a) = !z₂ (targWire n a)
      · rw [ite_eq_left_iff.mpr fun h => absurd (hziff.mpr ht) h]
        cases h1 : z₁ (targWire n a) <;> cases h2 : z₂ (targWire n a) <;> simp_all [gateX]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hziff.mp h) ht]
        cases h1 : z₁ (targWire n a) <;> cases h2 : z₂ (targWire n a) <;> simp_all [gateX]
  · have hsum0 : (∑ w : Fin (n + a + 1) → Bool,
        (if ∀ k, k ≠ targWire n a → z₁ k = w k then
          (gateX * gateH) (z₁ (targWire n a)) (w (targWire n a)) else 0) *
        ((if (∀ j : Fin a, w (ancWire j) = false) ∧ w (targWire n a) = true then (-1 : ℂ) else 1) *
          (if ∀ k, k ≠ targWire n a → w k = z₂ k then
            gateH (w (targWire n a)) (z₂ (targWire n a)) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : ∀ k, k ≠ targWire n a → z₁ k = w k
      · have h2 : ¬ ∀ k, k ≠ targWire n a → w k = z₂ k := fun h => hne fun k hk => (h1 k hk).trans (h k hk)
        simp [h2]
      · simp [h1]
    have hneq : z₁ ≠ Function.update z₂ (targWire n a)
        (xor (z₂ (targWire n a)) (decide (∃ j : Fin a, z₂ (ancWire j) = true))) := by
      intro h; apply hne; intro k hk
      have heq := congrFun h k
      simpa [Function.update_of_ne hk] using heq
    rw [hsum0, ite_eq_right_iff.mpr fun h => absurd h hneq]

/-- Action of `orAncTargCircuit` on `|x, 0^a, b⟩`: leaves the target qubit unchanged. -/
theorem orAncTargCircuit_mulVec_zero {n a : Nat} (x : Fin n → Bool) (b : Bool) :
    (orAncTargCircuit n a).evalOp *ᵥ tensor3State x (qKet (fun _ => false)) b =
      tensor3State x (qKet (fun _ => false)) b := by
  rw [(orAncTargCircuit_spec n a).2.2]
  ext z
  simp only [mulVec, dotProduct, permInvolutionOp, Matrix.of_apply, tensor3State, qKet]
  have hsum : ∀ σ : (Fin (n + a + 1) → Bool) → (Fin (n + a + 1) → Bool),
      (∀ w, σ (σ w) = w) → ∀ f : (Fin (n + a + 1) → Bool) → ℂ,
        (∑ w, (if z = σ w then (1 : ℂ) else 0) * f w) = f (σ z) := by
    intro σ hσ f
    have ht : ∀ w, (if z = σ w then (1 : ℂ) else 0) * f w = if w = σ z then f (σ z) else 0 := by
      intro w
      by_cases hw : w = σ z
      · subst hw; simp [hσ]
      · have hne : z ≠ σ w := fun h => hw (by rw [h, hσ])
        simp [hw, hne]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let σ : (Fin (n + a + 1) → Bool) → (Fin (n + a + 1) → Bool) := fun w =>
    Function.update w (targWire n a)
      (xor (w (targWire n a)) (decide (∃ j : Fin a, w (ancWire j) = true)))
  have hσ_anc : ∀ w j, σ w (ancWire j) = w (ancWire j) := fun w j =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h; dsimp [ancWire, targWire] at hv; omega) _ _
  have hσ_in : ∀ w i, σ w (inWire i) = w (inWire i) := fun w i =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h; dsimp [inWire, targWire] at hv; omega) _ _
  have hσ_inv : ∀ w, σ (σ w) = w := fun w => by
    funext k
    by_cases hk : k = targWire n a
    · subst hk
      change Function.update (σ w) (targWire n a)
        (xor (σ w (targWire n a)) (decide (∃ j : Fin a, σ w (ancWire j) = true))) (targWire n a) =
        w (targWire n a)
      rw [Function.update_self]
      simp only [hσ_anc]
      dsimp only [σ]
      rw [Function.update_self, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp [σ, Function.update_of_ne hk]
  rw [hsum σ hσ_inv]
  simp only [hσ_in, hσ_anc]
  by_cases ha : (fun j : Fin a => z (ancWire j)) = fun _ => false
  · have hno : ¬ ∃ j : Fin a, z (ancWire j) = true := by
      rintro ⟨j, hj⟩; have := congrFun ha j; rw [this] at hj; simp at hj
    have htarg : σ z (targWire n a) = z (targWire n a) := by
      simp [σ, decide_eq_false hno]
    rw [htarg]
  · simp [ha]

/-- Action of `orAncTargCircuit` on `|x, ψ, b⟩` when `ψ 0^a = 0`: flips the target qubit `b ↦ !b`. -/
theorem orAncTargCircuit_mulVec_orthZero {n a : Nat} (x : Fin n → Bool)
    (ψ : QState a) (b : Bool) (hzero : ψ (fun _ => false) = 0) :
    (orAncTargCircuit n a).evalOp *ᵥ tensor3State x ψ b = tensor3State x ψ (!b) := by
  rw [(orAncTargCircuit_spec n a).2.2]
  ext z
  simp only [mulVec, dotProduct, permInvolutionOp, Matrix.of_apply, tensor3State]
  let σ : (Fin (n + a + 1) → Bool) → (Fin (n + a + 1) → Bool) := fun w =>
    Function.update w (targWire n a)
      (xor (w (targWire n a)) (decide (∃ j : Fin a, w (ancWire j) = true)))
  have hσ_anc : ∀ w j, σ w (ancWire j) = w (ancWire j) := fun w j =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h; dsimp [ancWire, targWire] at hv; omega) _ _
  have hσ_in : ∀ w i, σ w (inWire i) = w (inWire i) := fun w i =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h; dsimp [inWire, targWire] at hv; omega) _ _
  have hσ_inv : ∀ w, σ (σ w) = w := fun w => by
    funext k
    by_cases hk : k = targWire n a
    · subst hk
      change Function.update (σ w) (targWire n a)
        (xor (σ w (targWire n a)) (decide (∃ j : Fin a, σ w (ancWire j) = true))) (targWire n a) =
        w (targWire n a)
      rw [Function.update_self]
      simp only [hσ_anc]
      dsimp only [σ]
      rw [Function.update_self, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp [σ, Function.update_of_ne hk]
  have hsum : (∑ w, (if z = σ w then (1 : ℂ) else 0) *
      (if (fun i => w (inWire i)) = x ∧ w (targWire n a) = b then ψ (fun j => w (ancWire j)) else 0)) =
      if (fun i => σ z (inWire i)) = x ∧ σ z (targWire n a) = b then
        ψ (fun j => σ z (ancWire j)) else 0 := by
    have ht : ∀ w, (if z = σ w then (1 : ℂ) else 0) *
        (if (fun i => w (inWire i)) = x ∧ w (targWire n a) = b then ψ (fun j => w (ancWire j)) else 0) =
        if w = σ z then
          (if (fun i => σ z (inWire i)) = x ∧ σ z (targWire n a) = b then
            ψ (fun j => σ z (ancWire j)) else 0)
        else 0 := by
      intro w
      by_cases hw : w = σ z
      · subst hw; simp [hσ_inv]
      · have hne : z ≠ σ w := fun h => hw (by rw [h, hσ_inv])
        simp [hw, hne]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  simp only [hσ_in, hσ_anc]
  by_cases ha : (fun j : Fin a => z (ancWire j)) = fun _ => false
  · rw [ha, hzero]; simp
  · have hex : ∃ j : Fin a, z (ancWire j) = true := by
      by_contra hno; push Not at hno
      exact ha (funext fun j => Bool.eq_false_iff.mpr (hno j))
    have htarg : σ z (targWire n a) = !z (targWire n a) := by
      simp [σ, decide_eq_true hex]
    rw [htarg]
    have hbi : ((!z (targWire n a)) = b) ↔ (z (targWire n a) = !b) := by
      cases z (targWire n a) <;> cases b <;> simp
    by_cases hc : (fun i => z (inWire i)) = x ∧ z (targWire n a) = !b
    · simp [hc]
    · have hnot : ¬ ((fun i => z (inWire i)) = x ∧ (!z (targWire n a)) = b) :=
        fun h => hc ⟨h.1, hbi.mp h.2⟩
      rw [ite_eq_right_iff.mpr fun h => absurd h hnot, ite_eq_right_iff.mpr fun h => absurd h hc]

/-- **Rosenthal (`ITCS '21`, Figure 4) `4d + 3`-Depth Clean-Parity Circuit** built from any
`n`-nekomata-synthesizing `QACCircuit a` (`n ≤ a`):
`C† · CZ · C · OR · C† · CZ · C`. -/
noncomputable def nekomataParityCircuit {n a : Nat} (hn : n ≤ a) (C : QACCircuit a) :
    QACCircuit (n + a + 1) :=
  let LC := liftAncCircuit n a C
  let LCd := liftAncCircuit n a C.adjoint
  let LCZ := czPairCircuit hn
  let LOR := orAncTargCircuit n a
  LCd.comp (LCZ.comp (LC.comp (LOR.comp (LCd.comp (LCZ.comp LC)))))

/-- Exact depth `4 * C.depth + 3`, size `4 * C.size + 2 * n + 1`, and 7-stage operator factorization
of `nekomataParityCircuit`. -/
theorem nekomataParityCircuit_spec {n a : Nat} (hn : n ≤ a) (C : QACCircuit a) :
    (nekomataParityCircuit hn C).depth = 4 * C.depth + 3 ∧
    (nekomataParityCircuit hn C).size = 4 * C.size + 2 * n + 1 ∧
    (nekomataParityCircuit hn C).evalOp =
      liftAncOp n a C.evalOpᴴ * (czPairCircuit hn).evalOp * liftAncOp n a C.evalOp *
      (orAncTargCircuit n a).evalOp *
      liftAncOp n a C.evalOpᴴ * (czPairCircuit hn).evalOp * liftAncOp n a C.evalOp := by
  dsimp only [nekomataParityCircuit]
  have h1 := QACCircuit.comp_spec (liftAncCircuit n a C.adjoint)
    ((czPairCircuit hn).comp ((liftAncCircuit n a C).comp
      ((orAncTargCircuit n a).comp ((liftAncCircuit n a C.adjoint).comp
        ((czPairCircuit hn).comp (liftAncCircuit n a C))))))
  have h2 := QACCircuit.comp_spec (czPairCircuit hn)
    ((liftAncCircuit n a C).comp ((orAncTargCircuit n a).comp
      ((liftAncCircuit n a C.adjoint).comp ((czPairCircuit hn).comp (liftAncCircuit n a C)))))
  have h3 := QACCircuit.comp_spec (liftAncCircuit n a C)
    ((orAncTargCircuit n a).comp ((liftAncCircuit n a C.adjoint).comp
      ((czPairCircuit hn).comp (liftAncCircuit n a C))))
  have h4 := QACCircuit.comp_spec (orAncTargCircuit n a)
    ((liftAncCircuit n a C.adjoint).comp ((czPairCircuit hn).comp (liftAncCircuit n a C)))
  have h5 := QACCircuit.comp_spec (liftAncCircuit n a C.adjoint)
    ((czPairCircuit hn).comp (liftAncCircuit n a C))
  have h6 := QACCircuit.comp_spec (czPairCircuit hn) (liftAncCircuit n a C)
  have hLC := liftAncCircuit_spec n a C
  have hLCd := liftAncCircuit_spec n a C.adjoint
  have hAdj := C.adjoint_spec
  have hCZ := czPairCircuit_spec hn
  have hOR := orAncTargCircuit_spec n a
  refine ⟨by omega, by omega, ?_⟩
  rw [h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2, hLC.2.2, hLCd.2.2, hAdj.2.2]
  simp only [Matrix.mul_assoc]

/-- Complex Cauchy–Schwarz inequality for `qInner` and `qNormSq`:
`|⟨φ | ψ⟩|² ≤ ‖φ‖² · ‖ψ‖²`. -/
theorem normSq_qInner_le {N : Nat} (φ ψ : QState N) :
    Complex.normSq (qInner φ ψ) ≤ qNormSq φ * qNormSq ψ := by
  by_cases hφ : qNormSq φ = 0
  · have hzero : ∀ x, φ x = 0 := fun x => by
      have hle : Complex.normSq (φ x) ≤ qNormSq φ :=
        Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (φ y)) (Finset.mem_univ x)
      have h0 : Complex.normSq (φ x) = 0 := le_antisymm (hφ ▸ hle) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp h0
    have hi : qInner φ ψ = 0 := Finset.sum_eq_zero fun x _ => by simp [hzero x]
    rw [hi, hφ]; simp
  · have hφpos : 0 < qNormSq φ := lt_of_le_of_ne (qNormSq_nonneg φ) (Ne.symm hφ)
    let c : ℂ := qInner φ ψ / (qNormSq φ : ℂ)
    have hnn : 0 ≤ qNormSq (ψ - c • φ) := qNormSq_nonneg _
    have hexp : qNormSq (ψ - c • φ) = qNormSq ψ - Complex.normSq (qInner φ ψ) / qNormSq φ := by
      rw [qNormSq_sub_eq]
      have hsc : qNormSq (c • φ) = Complex.normSq c * qNormSq φ := by
        simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
      have hinc : qInner (c • φ) ψ = star c * qInner φ ψ := by
        simp only [qInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have hc_norm : Complex.normSq c = Complex.normSq (qInner φ ψ) / (qNormSq φ) ^ 2 := by
        dsimp only [c]
        rw [Complex.normSq_div, Complex.normSq_ofReal, sq]
      have hsc_re : (star c * qInner φ ψ).re = Complex.normSq (qInner φ ψ) / qNormSq φ := by
        have hmul : star c * qInner φ ψ =
            ((Complex.normSq (qInner φ ψ) / qNormSq φ : ℝ) : ℂ) := by
          dsimp only [c]
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            mul_comm, Complex.mul_conj, Complex.ofReal_div]
        rw [hmul, Complex.ofReal_re]
      rw [hsc, hinc, hc_norm, hsc_re]
      field_simp [hφ]
      ring
    rw [hexp] at hnn
    have hdiv : Complex.normSq (qInner φ ψ) / qNormSq φ ≤ qNormSq ψ := by linarith
    exact (div_le_iff₀ hφpos).mp hdiv |> fun h => by linarith

/-- Quadratic triangle inequality for `2` state vectors:
`‖u + v‖² ≤ 2 * (‖u‖² + ‖v‖²)`. -/
theorem qNormSq_add_le_two {N : Nat} (u v : QState N) :
    qNormSq (u + v) ≤ 2 * (qNormSq u + qNormSq v) := by
  simp only [qNormSq, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg ((u x).re - (v x).re), sq_nonneg ((u x).im - (v x).im)]

/-- Quadratic triangle inequality for `4` state vectors:
`‖a + b + c + d‖² ≤ 4 * (‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`. -/
theorem qNormSq_add4_le_four {N : Nat} (a b c d : QState N) :
    qNormSq (a + b + c + d) ≤ 4 * (qNormSq a + qNormSq b + qNormSq c + qNormSq d) := by
  have h1 := qNormSq_add_le_two (a + b) (c + d)
  have h2 := qNormSq_add_le_two a b
  have h3 := qNormSq_add_le_two c d
  have heq : a + b + c + d = (a + b) + (c + d) := by ext x; simp [add_assoc]
  rw [heq]
  linarith

/-- Basis-state error bound for `nekomataParityCircuit`: for every classical input `(x, b)`,
`‖D |x, 0^a, b⟩ - |x, 0^a, b ⊕ parity x⟩‖² ≤ 16 * ‖C |0^a⟩ - |ν⟩‖²`. -/
theorem nekomataParityCircuit_basis_err {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (C : QACCircuit a) {ν : QState a} (hν : IsNekomataState hn ν)
    (x : Fin n → Bool) (b : Bool) :
    qNormSq ((nekomataParityCircuit hn C).evalOp *ᵥ tensor3State x (qKet (fun _ => false)) b -
        tensor3State x (qKet (fun _ => false)) (xor b (parityBool x))) ≤
      16 * qNormSq (C.evalOp *ᵥ qKet (fun _ => false) - ν) := by
  obtain ⟨ψ₀, ψ₁, h0, h1, hn0, hn1q, rfl⟩ := hν
  let ket0 : QState a := qKet (fun _ => false)
  let U : QOp a := C.evalOp
  let D : QOp (n + a + 1) := (nekomataParityCircuit hn C).evalOp
  let LA : QOp (n + a + 1) := liftAncOp n a U
  let LAd : QOp (n + a + 1) := liftAncOp n a Uᴴ
  let LCZ : QOp (n + a + 1) := (czPairCircuit hn).evalOp
  let LOR : QOp (n + a + 1) := (orAncTargCircuit n a).evalOp
  have hU : IsUnitaryMat U := C.evalOp_isUnitary
  have hLA : IsUnitaryMat LA := by
    dsimp only [LA, U]
    rw [← (liftAncCircuit_spec n a C).2.2]; exact (liftAncCircuit n a C).evalOp_isUnitary
  have hLAd : IsUnitaryMat LAd := by
    dsimp only [LAd, U]
    rw [← C.adjoint_spec.2.2, ← (liftAncCircuit_spec n a C.adjoint).2.2]
    exact (liftAncCircuit n a C.adjoint).evalOp_isUnitary
  have hLCZ : IsUnitaryMat LCZ := (czPairCircuit hn).evalOp_isUnitary
  have hLOR : IsUnitaryMat LOR := (orAncTargCircuit n a).evalOp_isUnitary
  have hD : D = LAd * LCZ * LA * LOR * LAd * LCZ * LA := (nekomataParityCircuit_spec hn C).2.2
  have hUinv : qNormSq (Uᴴ *ᵥ (ψ₀ + ψ₁) - ket0) = qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
    have hmul : U *ᵥ (Uᴴ *ᵥ (ψ₀ + ψ₁) - ket0) = -(U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]
      ext y; simp
    have hneg : ∀ φ : QState a, qNormSq (-φ) = qNormSq φ := fun φ => by
      simp [qNormSq]
    rw [← qNormSq_mulVec_of_isometry hU.1, hmul, hneg]
  have hCZ_add : ∀ c' : Bool,
      LCZ *ᵥ tensor3State x (ψ₀ + ψ₁) c' =
        tensor3State x (ψ₀ + signC true (parityBool x) • ψ₁) c' := fun c' => by
    rw [tensor3State_add, Matrix.mulVec_add, czPairCircuit_mulVec_const hn x ψ₀ c' false h0,
      czPairCircuit_mulVec_const hn x ψ₁ c' true h1]
    have hs0 : signC false (parityBool x) = 1 := rfl
    rw [hs0, one_smul, tensor3State_add, tensor3State_smul]
  have hCZ_sub : ∀ c' : Bool,
      LCZ *ᵥ tensor3State x (ψ₀ - ψ₁) c' =
        tensor3State x (ψ₀ - signC true (parityBool x) • ψ₁) c' := fun c' => by
    rw [tensor3State_sub, Matrix.mulVec_sub, czPairCircuit_mulVec_const hn x ψ₀ c' false h0,
      czPairCircuit_mulVec_const hn x ψ₁ c' true h1]
    have hs0 : signC false (parityBool x) = 1 := rfl
    rw [hs0, one_smul, tensor3State_sub, tensor3State_smul]
  have htel : ∀ (M₇ M₆ M₅ M₄ M₃ M₂ M₁ : QOp (n + a + 1)) (s₀ s₁ s₃ s₅ s₇ : QState (n + a + 1)),
      IsUnitaryMat M₇ → IsUnitaryMat M₆ → IsUnitaryMat M₅ → IsUnitaryMat M₄ →
      IsUnitaryMat M₃ → IsUnitaryMat M₂ →
      M₂ *ᵥ s₁ = M₂ *ᵥ s₁ →
      (M₇ * M₆ * M₅ * M₄ * M₃ * M₂ * M₁) *ᵥ s₀ - s₇ =
        (M₇ * M₆ * M₅ * M₄ * M₃ * M₂) *ᵥ (M₁ *ᵥ s₀ - s₁) +
        (M₇ * M₆ * M₅ * M₄) *ᵥ (M₃ *ᵥ (M₂ *ᵥ s₁) - s₃) +
        (M₇ * M₆) *ᵥ (M₅ *ᵥ (M₄ *ᵥ s₃) - s₅) +
        (M₇ *ᵥ (M₆ *ᵥ s₅) - s₇) := by
    intro M₇ M₆ M₅ M₄ M₃ M₂ M₁ s₀ s₁ s₃ s₅ s₇ _ _ _ _ _ _ _
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ext z; simp only [Pi.add_apply, Pi.sub_apply]; ring
  cases hp : parityBool x
  · -- Case `parityBool x = false`: output target is `b`.
    simp only [Bool.xor_false]
    have hsgn : signC true (parityBool x) = 1 := by simp [hp, signC]
    let s₀ := tensor3State x ket0 b
    let s₁ := tensor3State x (ψ₀ + ψ₁) b
    have hsplit := htel LAd LCZ LA LOR LAd LCZ LA s₀ s₁ s₀ s₁ s₀ hLAd hLCZ hLA hLOR hLAd hLCZ rfl
    change qNormSq (D *ᵥ s₀ - s₀) ≤ 16 * qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁))
    rw [hD, hsplit]
    have h4 := qNormSq_add4_le_four
      ((LAd * LCZ * LA * LOR * LAd * LCZ) *ᵥ (LA *ᵥ s₀ - s₁))
      ((LAd * LCZ * LA * LOR) *ᵥ (LAd *ᵥ (LCZ *ᵥ s₁) - s₀))
      ((LAd * LCZ) *ᵥ (LA *ᵥ (LOR *ᵥ s₀) - s₁))
      (LAd *ᵥ (LCZ *ᵥ s₁) - s₀)
    have hU6 : IsUnitaryMat (LAd * LCZ * LA * LOR * LAd * LCZ) :=
      isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul
        (isUnitaryMat_mul hLAd hLCZ) hLA) hLOR) hLAd) hLCZ
    have hU4 : IsUnitaryMat (LAd * LCZ * LA * LOR) :=
      isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul hLAd hLCZ) hLA) hLOR
    have hU2 : IsUnitaryMat (LAd * LCZ) := isUnitaryMat_mul hLAd hLCZ
    rw [qNormSq_mulVec_of_isometry hU6.1, qNormSq_mulVec_of_isometry hU4.1,
      qNormSq_mulVec_of_isometry hU2.1] at h4
    have hcz1 : LCZ *ᵥ s₁ = s₁ := by
      dsimp only [s₁]; rw [hCZ_add b, hsgn, one_smul]
    have hor1 : LOR *ᵥ s₀ = s₀ := orAncTargCircuit_mulVec_zero x b
    have he1 : qNormSq (LA *ᵥ s₀ - s₁) = qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      dsimp only [LA, s₀, s₁]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State]
    have he2 : qNormSq (LAd *ᵥ (LCZ *ᵥ s₁) - s₀) = qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      rw [hcz1]
      dsimp only [LAd, s₁, s₀]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State, hUinv]
    exact h4.trans (by rw [hor1, he1, he2]; linarith)
  · -- Case `parityBool x = true`: output target is `!b`.
    simp only [Bool.xor_true]
    have hsgn : signC true (parityBool x) = -1 := by simp [hp, signC]
    let νPerp : QState a := ψ₀ - ψ₁
    let w : QState a := Uᴴ *ᵥ νPerp
    let wPerp : QState a := fun y => if y = (fun _ => false) then 0 else w y
    have hdisj : ∀ y : Fin a → Bool, ψ₀ y = 0 ∨ ψ₁ y = 0 := fun y => by
      by_cases hy0 : ψ₀ y = 0
      · exact Or.inl hy0
      · right; by_contra hy1
        have hf := h0 y hy0 ⟨0, hn1⟩
        have ht := h1 y hy1 ⟨0, hn1⟩
        rw [hf] at ht; simp at ht
    have hνPerp_norm : qNormSq νPerp = 1 := by
      have hsum : qNormSq (ψ₀ - ψ₁) = qNormSq ψ₀ + qNormSq ψ₁ := by
        simp only [qNormSq, Pi.sub_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases hdisj y with hz | hz <;> simp [hz]
      dsimp only [νPerp]; linarith
    have hν_orth : qInner (ψ₀ + ψ₁) νPerp = 0 := by
      have hterm : ∀ y : Fin a → Bool,
          star ((ψ₀ + ψ₁) y) * νPerp y =
            star (ψ₀ y) * ψ₀ y - star (ψ₁ y) * ψ₁ y := fun y => by
        dsimp only [νPerp, Pi.add_apply, Pi.sub_apply]
        rcases hdisj y with hz | hz <;> simp [hz]
      simp only [qInner, hterm, Finset.sum_sub_distrib]
      have hs0 : (∑ y : Fin a → Bool, star (ψ₀ y) * ψ₀ y) = (qNormSq ψ₀ : ℂ) := qInner_self ψ₀
      have hs1 : (∑ y : Fin a → Bool, star (ψ₁ y) * ψ₁ y) = (qNormSq ψ₁ : ℂ) := qInner_self ψ₁
      rw [hs0, hs1, hn0, hn1q, sub_self]
    have hw_err : qNormSq (w - wPerp) ≤ qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      have hdiff : ∀ y : Fin a → Bool,
          Complex.normSq ((w - wPerp) y) =
            if y = (fun _ => false) then Complex.normSq (w (fun _ => false)) else 0 := fun y => by
        dsimp only [wPerp, Pi.sub_apply]
        by_cases hy : y = fun _ => false <;> simp [hy]
      have hnorm_w : qNormSq (w - wPerp) = Complex.normSq (w (fun _ => false)) := by
        dsimp only [qNormSq]
        simp_rw [hdiff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hw0 : w (fun _ => false) = qInner (U *ᵥ ket0 - (ψ₀ + ψ₁)) νPerp := by
        have hk : qInner ket0 (Uᴴ *ᵥ νPerp) = w (fun _ => false) := by
          dsimp only [qInner, ket0, qKet, w]
          have ht : ∀ y : Fin a → Bool,
              star (if y = fun _ => false then (1 : ℂ) else 0) * (Uᴴ *ᵥ νPerp) y =
                if y = fun _ => false then (Uᴴ *ᵥ νPerp) (fun _ => false) else 0 := fun y => by
            by_cases hy : y = fun _ => false
            · subst hy; simp
            · simp [hy]
          simp_rw [ht]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsub : qInner (U *ᵥ ket0 - (ψ₀ + ψ₁)) νPerp =
            qInner (U *ᵥ ket0) νPerp - qInner (ψ₀ + ψ₁) νPerp := by
          simp only [qInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
        have hadj : qInner (U *ᵥ ket0) νPerp = qInner ket0 (Uᴴ *ᵥ νPerp) := by
          rw [qInner_mulVec Uᴴ ket0 νPerp, conjTranspose_conjTranspose]
        rw [hsub, hν_orth, sub_zero, hadj, hk]
      rw [hnorm_w, hw0]
      have hcs := normSq_qInner_le (U *ᵥ ket0 - (ψ₀ + ψ₁)) νPerp
      rw [hνPerp_norm, mul_one] at hcs
      exact hcs
    have hUw_err : qNormSq (U *ᵥ wPerp - νPerp) ≤ qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      have heq : U *ᵥ wPerp - νPerp = U *ᵥ (wPerp - w) := by
        rw [Matrix.mulVec_sub]
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hU.2, Matrix.one_mulVec]
      have hneg : qNormSq (wPerp - w) = qNormSq (w - wPerp) := by
        simp only [qNormSq, Pi.sub_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Complex.normSq_neg]
        congr 1; ring
      rw [heq, qNormSq_mulVec_of_isometry hU.1, hneg]
      exact hw_err
    let s₀ := tensor3State x ket0 b
    let s₁ := tensor3State x (ψ₀ + ψ₁) b
    let s₃ := tensor3State x wPerp b
    let s₅ := tensor3State x νPerp (!b)
    let s₇ := tensor3State x ket0 (!b)
    have hsplit := htel LAd LCZ LA LOR LAd LCZ LA s₀ s₁ s₃ s₅ s₇ hLAd hLCZ hLA hLOR hLAd hLCZ rfl
    change qNormSq (D *ᵥ s₀ - s₇) ≤ 16 * qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁))
    rw [hD, hsplit]
    have h4 := qNormSq_add4_le_four
      ((LAd * LCZ * LA * LOR * LAd * LCZ) *ᵥ (LA *ᵥ s₀ - s₁))
      ((LAd * LCZ * LA * LOR) *ᵥ (LAd *ᵥ (LCZ *ᵥ s₁) - s₃))
      ((LAd * LCZ) *ᵥ (LA *ᵥ (LOR *ᵥ s₃) - s₅))
      (LAd *ᵥ (LCZ *ᵥ s₅) - s₇)
    have hU6 : IsUnitaryMat (LAd * LCZ * LA * LOR * LAd * LCZ) :=
      isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul
        (isUnitaryMat_mul hLAd hLCZ) hLA) hLOR) hLAd) hLCZ
    have hU4 : IsUnitaryMat (LAd * LCZ * LA * LOR) :=
      isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_mul hLAd hLCZ) hLA) hLOR
    have hU2 : IsUnitaryMat (LAd * LCZ) := isUnitaryMat_mul hLAd hLCZ
    rw [qNormSq_mulVec_of_isometry hU6.1, qNormSq_mulVec_of_isometry hU4.1,
      qNormSq_mulVec_of_isometry hU2.1] at h4
    have hcz1 : LCZ *ᵥ s₁ = tensor3State x νPerp b := by
      dsimp only [s₁, νPerp]
      rw [hCZ_add b, hsgn]
      congr 1; ext y; simp [sub_eq_add_neg]
    have hor3 : LOR *ᵥ s₃ = tensor3State x wPerp (!b) :=
      orAncTargCircuit_mulVec_orthZero x wPerp b (by simp [wPerp])
    have hcz5 : LCZ *ᵥ s₅ = tensor3State x (ψ₀ + ψ₁) (!b) := by
      dsimp only [s₅, νPerp]
      rw [hCZ_sub (!b), hsgn]
      congr 1; ext y; simp [sub_eq_add_neg]
    have he1 : qNormSq (LA *ᵥ s₀ - s₁) = qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      dsimp only [LA, s₀, s₁]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State]
    have he2 : qNormSq (LAd *ᵥ (LCZ *ᵥ s₁) - s₃) ≤ qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      rw [hcz1]
      dsimp only [LAd, s₃]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State]
      exact hw_err
    have he3 : qNormSq (LA *ᵥ (LOR *ᵥ s₃) - s₅) ≤ qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      rw [hor3]
      dsimp only [LA, s₅]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State]
      exact hUw_err
    have he4 : qNormSq (LAd *ᵥ (LCZ *ᵥ s₅) - s₇) = qNormSq (U *ᵥ ket0 - (ψ₀ + ψ₁)) := by
      rw [hcz5]
      dsimp only [LAd, s₇]
      rw [liftAncOp_mulVec_tensor3State, ← tensor3State_sub, qNormSq_tensor3State, hUinv]
    linarith

/-- Embed an `(n + 1)`-qubit input state `Φ : (Fin n → Bool) × Bool → ℂ` with fresh `|0^a⟩` ancillae. -/
def embedInputWithZeroAnc (n a : Nat) (Φ : (Fin n → Bool) × Bool → ℂ) : QState (n + a + 1) :=
  ∑ x : Fin n → Bool, ∑ b : Bool, Φ (x, b) • tensor3State x (qKet (fun _ => false)) b

/-- Ideal clean-parity output state `(U_⊕ |Φ⟩) ⊗ |0^a⟩` on `n + a + 1` qubits. -/
def idealCleanParityOut (n a : Nat) (Φ : (Fin n → Bool) × Bool → ℂ) : QState (n + a + 1) :=
  ∑ x : Fin n → Bool, ∑ b : Bool,
    Φ (x, b) • tensor3State x (qKet (fun _ => false)) (xor b (parityBool x))

/-- **Rosenthal (`ITCS '21`, Theorem 3.1, `doi:10.4230/LIPIcs.ITCS.2021.32`) Nekomata-to-Clean-Parity
Reduction (Approximate & Exact):** Any `QAC` circuit `C` of depth `d`, size `s`, and `a ≥ n ≥ 1`
qubits preparing an `n`-nekomata `|ν⟩` with `Re⟨ν | C | 0^a⟩ ≥ 1 - ε` yields a `QAC` circuit `D` of
exact depth `4 d + 3`, size `4 s + 2 n + 1`, and `a` ancillae computing `(n + 1)`-qubit clean parity
on every unit superposition `|Φ⟩` with squared error `≤ 64 ε`, phase-dependent fidelity `≥ 1 - 32 ε`,
and fidelity `≥ 1 - 64 ε` (and exact equality at `ε = 0`). -/
theorem rosenthal21_thm31_nekomata_to_clean_parity {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (C : QACCircuit a) {ν : QState a} (hν : IsNekomataState hn ν)
    {ε : ℝ} (hε : 1 - ε ≤ (qInner ν (C.evalOp *ᵥ qKet (fun _ => false))).re) :
    let D := nekomataParityCircuit hn C
    D.depth = 4 * C.depth + 3 ∧
    D.size = 4 * C.size + 2 * n + 1 ∧
    ∀ Φ : (Fin n → Bool) × Bool → ℂ,
      (∑ p : (Fin n → Bool) × Bool, Complex.normSq (Φ p)) = 1 →
      qNormSq (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ - idealCleanParityOut n a Φ) ≤ 64 * ε ∧
      1 - 32 * ε ≤ phaseDepFidelity (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ)
        (idealCleanParityOut n a Φ) ∧
      1 - 64 * ε ≤ fidelity (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ)
        (idealCleanParityOut n a Φ) := by
  dsimp only
  have hspec := nekomataParityCircuit_spec hn C
  refine ⟨hspec.1, hspec.2.1, fun Φ hΦ => ?_⟩
  let ket0 : QState a := qKet (fun _ => false)
  let D := nekomataParityCircuit hn C
  have hket0_norm : qNormSq ket0 = 1 := by
    have ht : ∀ y : Fin a → Bool, Complex.normSq (ket0 y) =
        if y = fun _ => false then 1 else 0 := fun y => by
      by_cases hy : y = fun _ => false <;> simp [ket0, qKet, hy]
    simp only [qNormSq, ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hδ : qNormSq (C.evalOp *ᵥ ket0 - ν) ≤ 2 * ε := by
    rw [qNormSq_sub_eq, qNormSq_mulVec_of_isometry C.evalOp_isUnitary.1, hket0_norm,
      isNekomataState_qNormSq hn1 hν]
    linarith
  let err : (Fin n → Bool) → Bool → QState (n + a + 1) := fun x b =>
    D.evalOp *ᵥ tensor3State x ket0 b - tensor3State x ket0 (xor b (parityBool x))
  -- Each `err x b` is supported strictly on input register `x`.
  have herr_supp : ∀ (x : Fin n → Bool) (b : Bool) (z : Fin (n + a + 1) → Bool),
      (fun i : Fin n => z (inWire i)) ≠ x → err x b z = 0 := by
    intro x b z hzx
    have hD_pres : ∀ (M : QOp (n + a + 1)),
        (∀ z₁ z₂, M z₁ z₂ ≠ 0 → (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i)) →
        ∀ φ : QState (n + a + 1),
          (∀ w, (fun i : Fin n => w (inWire i)) ≠ x → φ w = 0) →
          ∀ w, (fun i : Fin n => w (inWire i)) ≠ x → (M *ᵥ φ) w = 0 := by
      intro M hM φ hφ w hwx
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hwu : (fun i : Fin n => w (inWire i)) = fun i => u (inWire i)
      · rw [hφ u (hwu ▸ hwx), mul_zero]
      · have hM0 : M w u = 0 := by by_contra hne; exact hwu (hM w u hne)
        rw [hM0, zero_mul]
    have hmul_pres : ∀ (M₁ M₂ : QOp (n + a + 1)),
        (∀ z₁ z₂, M₁ z₁ z₂ ≠ 0 → (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i)) →
        (∀ z₁ z₂, M₂ z₁ z₂ ≠ 0 → (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i)) →
        ∀ z₁ z₂, (M₁ * M₂) z₁ z₂ ≠ 0 → (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i) := by
      intro M₁ M₂ h₁ h₂ z₁ z₂ hne
      by_contra hneq
      apply hne
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : (fun i : Fin n => z₁ (inWire i)) = fun i => u (inWire i)
      · have h₂0 : M₂ u z₂ = 0 := by by_contra hm; exact hneq (hu.trans (h₂ u z₂ hm))
        rw [h₂0, mul_zero]
      · have h₁0 : M₁ z₁ u = 0 := by by_contra hm; exact hu (h₁ z₁ u hm)
        rw [h₁0, zero_mul]
    have hLA_p : ∀ (A : QOp a) z₁ z₂, liftAncOp n a A z₁ z₂ ≠ 0 →
        (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i) := by
      intro A z₁ z₂ hne; dsimp only [liftAncOp] at hne; split_ifs at hne with hc
      · exact hc.1
      · exact absurd rfl hne
    have hCZ_p : ∀ z₁ z₂, (czPairCircuit hn).evalOp z₁ z₂ ≠ 0 →
        (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i) := by
      intro z₁ z₂ hne; rw [(czPairCircuit_spec hn).2.2] at hne
      by_cases hz : z₁ = z₂
      · rw [hz]
      · simp [diagonal_apply_ne _ hz] at hne
    have hOR_p : ∀ z₁ z₂, (orAncTargCircuit n a).evalOp z₁ z₂ ≠ 0 →
        (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i) := by
      intro z₁ z₂ hne
      rw [(orAncTargCircuit_spec n a).2.2] at hne
      simp only [permInvolutionOp, Matrix.of_apply] at hne
      split_ifs at hne with heq
      · subst heq
        funext i
        exact Function.update_of_ne (fun h => by
          have hv := congrArg Fin.val h; dsimp [inWire, targWire] at hv; omega) _ _
      · exact absurd rfl hne
    have hD_p : ∀ z₁ z₂, D.evalOp z₁ z₂ ≠ 0 →
        (fun i : Fin n => z₁ (inWire i)) = fun i => z₂ (inWire i) := by
      dsimp only [D]; rw [hspec.2.2]
      exact hmul_pres _ _ (hmul_pres _ _ (hmul_pres _ _ (hmul_pres _ _
        (hmul_pres _ _ (hmul_pres _ _ (hLA_p _) hCZ_p) (hLA_p _)) hOR_p) (hLA_p _)) hCZ_p) (hLA_p _)
    have ht0 : ∀ w, (fun i : Fin n => w (inWire i)) ≠ x → tensor3State x ket0 b w = 0 := by
      intro w hwx; simp [tensor3State, hwx]
    have ht1 : tensor3State x ket0 (xor b (parityBool x)) z = 0 := by simp [tensor3State, hzx]
    dsimp only [err, Pi.sub_apply]
    rw [hD_pres D.evalOp hD_p _ ht0 z hzx, ht1, sub_zero]
  have hlin : D.evalOp *ᵥ embedInputWithZeroAnc n a Φ - idealCleanParityOut n a Φ =
      ∑ x : Fin n → Bool, (Φ (x, false) • err x false + Φ (x, true) • err x true) := by
    have hmv : ∀ (xs : Finset (Fin n → Bool)) (f : (Fin n → Bool) → QState (n + a + 1)),
        D.evalOp *ᵥ (∑ x ∈ xs, f x) = ∑ x ∈ xs, (D.evalOp *ᵥ f x) := by
      intro xs f; ext z
      simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hmv2 : ∀ (u v : QState (n + a + 1)), D.evalOp *ᵥ (u + v) = D.evalOp *ᵥ u + D.evalOp *ᵥ v :=
      Matrix.mulVec_add _
    dsimp only [embedInputWithZeroAnc, idealCleanParityOut]
    rw [hmv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_bool, hmv2, Matrix.mulVec_smul, err, smul_sub]
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  have herr_norm : qNormSq (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ - idealCleanParityOut n a Φ) ≤
      64 * ε := by
    rw [hlin]
    have hblock : qNormSq (∑ x : Fin n → Bool, (Φ (x, false) • err x false + Φ (x, true) • err x true)) =
        ∑ x : Fin n → Bool, qNormSq (Φ (x, false) • err x false + Φ (x, true) • err x true) := by
      simp only [qNormSq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hval : (∑ x : Fin n → Bool, (Φ (x, false) • err x false + Φ (x, true) • err x true)) z =
          (Φ (fun i => z (inWire i), false) • err (fun i => z (inWire i)) false +
           Φ (fun i => z (inWire i), true) • err (fun i => z (inWire i)) true) z := by
        rw [Finset.sum_apply]
        have ht : ∀ x : Fin n → Bool,
            (Φ (x, false) • err x false + Φ (x, true) • err x true) z =
            if x = fun i => z (inWire i) then
              (Φ (fun i => z (inWire i), false) • err (fun i => z (inWire i)) false +
               Φ (fun i => z (inWire i), true) • err (fun i => z (inWire i)) true) z
            else 0 := fun x => by
          by_cases hx : x = fun i => z (inWire i)
          · subst hx; simp
          · have hne : (fun i : Fin n => z (inWire i)) ≠ x := Ne.symm hx
            simp [hx, herr_supp x false z hne, herr_supp x true z hne]
        rw [Finset.sum_congr rfl fun x _ => ht x]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hterm : ∀ x : Fin n → Bool,
          Complex.normSq ((Φ (x, false) • err x false + Φ (x, true) • err x true) z) =
          if x = fun i => z (inWire i) then
            Complex.normSq ((Φ (fun i => z (inWire i), false) • err (fun i => z (inWire i)) false +
              Φ (fun i => z (inWire i), true) • err (fun i => z (inWire i)) true) z)
          else 0 := fun x => by
        by_cases hx : x = fun i => z (inWire i)
        · subst hx; simp
        · have hne : (fun i : Fin n => z (inWire i)) ≠ x := Ne.symm hx
          simp [hx, herr_supp x false z hne, herr_supp x true z hne]
      rw [hval, Finset.sum_congr rfl fun x _ => hterm x]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hblock]
    have hbound : ∀ x : Fin n → Bool,
        qNormSq (Φ (x, false) • err x false + Φ (x, true) • err x true) ≤
          (Complex.normSq (Φ (x, false)) + Complex.normSq (Φ (x, true))) * (64 * ε) := fun x => by
      have h2 := qNormSq_add_le_two (Φ (x, false) • err x false) (Φ (x, true) • err x true)
      have hs : ∀ (c : ℂ) (v : QState (n + a + 1)), qNormSq (c • v) = Complex.normSq c * qNormSq v :=
        fun c v => by simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
      rw [hs, hs] at h2
      have hb0 : qNormSq (err x false) ≤ 32 * ε := by
        have := nekomataParityCircuit_basis_err hn hn1 C hν x false; linarith
      have hb1 : qNormSq (err x true) ≤ 32 * ε := by
        have := nekomataParityCircuit_basis_err hn hn1 C hν x true; linarith
      nlinarith [Complex.normSq_nonneg (Φ (x, false)), Complex.normSq_nonneg (Φ (x, true))]
    calc
      ∑ x : Fin n → Bool, qNormSq (Φ (x, false) • err x false + Φ (x, true) • err x true)
        ≤ ∑ x : Fin n → Bool,
            (Complex.normSq (Φ (x, false)) + Complex.normSq (Φ (x, true))) * (64 * ε) :=
          Finset.sum_le_sum fun x _ => hbound x
      _ = (∑ x : Fin n → Bool, (Complex.normSq (Φ (x, false)) + Complex.normSq (Φ (x, true)))) *
            (64 * ε) := (Finset.sum_mul _ _ _).symm
      _ = (∑ p : (Fin n → Bool) × Bool, Complex.normSq (Φ p)) * (64 * ε) := by
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, add_comm]
      _ = 64 * ε := by rw [hΦ, one_mul]
  have hunit_emb : ∀ (f : (Fin n → Bool) → Bool → Bool), (∀ x, Function.Bijective (f x)) →
      qNormSq (∑ x : Fin n → Bool, ∑ b : Bool, Φ (x, b) • tensor3State x ket0 (f x b)) = 1 := by
    intro f hf
    have heval : ∀ z : Fin (n + a + 1) → Bool,
        Complex.normSq ((∑ x : Fin n → Bool, ∑ b : Bool, Φ (x, b) • tensor3State x ket0 (f x b)) z) =
        if (fun j => z (ancWire j)) = fun _ => false then
          ∑ b : Bool, if f (fun i => z (inWire i)) b = z (targWire n a) then
            Complex.normSq (Φ (fun i => z (inWire i), b)) else 0
        else 0 := by
      intro z
      rw [Finset.sum_apply]
      have hx : ∀ x : Fin n → Bool,
          (∑ b : Bool, Φ (x, b) • tensor3State x ket0 (f x b)) z =
          if x = fun i => z (inWire i) then
            (∑ b : Bool, Φ (fun i => z (inWire i), b) •
              tensor3State (fun i => z (inWire i)) ket0 (f (fun i => z (inWire i)) b)) z
          else 0 := fun x => by
        by_cases h : x = fun i => z (inWire i)
        · subst h; simp
        · rw [Finset.sum_apply]
          have hne : (fun i : Fin n => z (inWire i)) ≠ x := Ne.symm h
          simp [h, tensor3State, hne]
      rw [Finset.sum_congr rfl fun x _ => hx x]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, tensor3State, true_and]
      by_cases ha : (fun j : Fin a => z (ancWire j)) = fun _ => false
      · simp only [ha, ↓reduceIte, ket0, qKet]
        obtain ⟨b₀, hb₀⟩ := (hf (fun i => z (inWire i))).2 (z (targWire n a))
        have huniq : ∀ b : Bool, f (fun i => z (inWire i)) b = z (targWire n a) ↔ b = b₀ :=
          fun b => ⟨fun h => (hf _).1 (h.trans hb₀.symm), fun h => h ▸ hb₀⟩
        have hs1 : (∑ b : Bool, Φ (fun i => z (inWire i), b) *
            if z (targWire n a) = f (fun i => z (inWire i)) b then (1 : ℂ) else 0) =
            Φ (fun i => z (inWire i), b₀) := by
          have ht : ∀ b : Bool, Φ (fun i => z (inWire i), b) *
              (if z (targWire n a) = f (fun i => z (inWire i)) b then (1 : ℂ) else 0) =
              if b = b₀ then Φ (fun i => z (inWire i), b₀) else 0 := fun b => by
            by_cases hb : b = b₀
            · subst hb; simp [hb₀]
            · have hne : z (targWire n a) ≠ f (fun i => z (inWire i)) b :=
                fun h => hb ((huniq b).mp h.symm)
              simp [hb, hne]
          simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs2 : (∑ b : Bool, if f (fun i => z (inWire i)) b = z (targWire n a) then
            Complex.normSq (Φ (fun i => z (inWire i), b)) else 0) =
            Complex.normSq (Φ (fun i => z (inWire i), b₀)) := by
          have ht : ∀ b : Bool, (if f (fun i => z (inWire i)) b = z (targWire n a) then
              Complex.normSq (Φ (fun i => z (inWire i), b)) else 0) =
              if b = b₀ then Complex.normSq (Φ (fun i => z (inWire i), b₀)) else 0 := fun b => by
            by_cases hb : b = b₀
            · subst hb; simp [hb₀]
            · have hne : f (fun i => z (inWire i)) b ≠ z (targWire n a) :=
                fun h => hb ((huniq b).mp h)
              simp [hb, hne]
          simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hs1, hs2]
      · simp [ha, ket0, qKet]
    dsimp only [qNormSq]
    simp_rw [heval]
    have heqv := Fintype.sum_equiv (split3Equiv n a)
      (fun z => if (fun j => z (ancWire j)) = fun _ => false then
          ∑ b : Bool, if f (fun i => z (inWire i)) b = z (targWire n a) then
            Complex.normSq (Φ (fun i => z (inWire i), b)) else 0
        else 0)
      (fun p => if p.2.1 = fun _ => false then
          ∑ b : Bool, if f p.1 b = p.2.2 then Complex.normSq (Φ (p.1, b)) else 0
        else 0)
      (fun _ => rfl)
    rw [heqv, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Bool,
        (∑ y : Fin a → Bool, ∑ c : Bool,
          if y = fun _ => false then ∑ b : Bool, if f x b = c then Complex.normSq (Φ (x, b)) else 0
          else 0) =
        ∑ b : Bool, Complex.normSq (Φ (x, b)) := fun x => by
      have hy : ∀ y : Fin a → Bool,
          (∑ c : Bool, if y = fun _ => false then
              ∑ b : Bool, if f x b = c then Complex.normSq (Φ (x, b)) else 0 else 0) =
          if y = fun _ => false then
            ∑ c : Bool, ∑ b : Bool, if f x b = c then Complex.normSq (Φ (x, b)) else 0
          else 0 := fun y => by by_cases h : y = fun _ => false <;> simp [h]
      simp_rw [hy]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    simpa [Fintype.sum_prod_type] using hΦ
  have hnorm_in : qNormSq (embedInputWithZeroAnc n a Φ) = 1 :=
    hunit_emb (fun _ b => b) (fun _ => Function.bijective_id)
  have hnorm_out : qNormSq (idealCleanParityOut n a Φ) = 1 :=
    hunit_emb (fun x b => xor b (parityBool x)) (fun x => ⟨fun b₁ b₂ h => by
      cases b₁ <;> cases b₂ <;> cases parityBool x <;> simp_all,
      fun c => ⟨xor c (parityBool x), by cases c <;> cases parityBool x <;> rfl⟩⟩)
  have hnorm_D : qNormSq (D.evalOp *ᵥ embedInputWithZeroAnc n a Φ) = 1 := by
    rw [qNormSq_mulVec_of_isometry D.evalOp_isUnitary.1, hnorm_in]
  refine ⟨herr_norm, ?_, ?_⟩
  · dsimp only [phaseDepFidelity]; linarith
  · have hfid := fidelity_ge_phaseDepFidelity hnorm_D hnorm_out
    linarith

/-- Exact `ε = 0` specialization of `rosenthal21_thm31_nekomata_to_clean_parity`: an exact
`n`-nekomata circuit of depth `d` yields an exact `(n + 1)`-qubit clean-parity circuit of depth
`4 d + 3`. -/
theorem rosenthal21_thm31_exact {n a : Nat} (hn : n ≤ a) (hn1 : 1 ≤ n)
    (C : QACCircuit a) {ν : QState a} (hν : IsNekomataState hn ν)
    (hexact : C.evalOp *ᵥ qKet (fun _ => false) = ν) :
    let D := nekomataParityCircuit hn C
    D.depth = 4 * C.depth + 3 ∧
    D.size = 4 * C.size + 2 * n + 1 ∧
    ∀ Φ : (Fin n → Bool) × Bool → ℂ,
      (∑ p : (Fin n → Bool) × Bool, Complex.normSq (Φ p)) = 1 →
      D.evalOp *ᵥ embedInputWithZeroAnc n a Φ = idealCleanParityOut n a Φ := by
  have hre : 1 - (0 : ℝ) ≤ (qInner ν (C.evalOp *ᵥ qKet (fun _ => false))).re := by
    rw [hexact, qInner_self, Complex.ofReal_re, isNekomataState_qNormSq hn1 hν]; linarith
  have h := rosenthal21_thm31_nekomata_to_clean_parity hn hn1 C hν hre
  refine ⟨h.1, h.2.1, fun Φ hΦ => ?_⟩
  have h0 : qNormSq ((nekomataParityCircuit hn C).evalOp *ᵥ embedInputWithZeroAnc n a Φ -
      idealCleanParityOut n a Φ) = 0 :=
    le_antisymm (by simpa using (h.2.2 Φ hΦ).1) (qNormSq_nonneg _)
  ext z
  have hle : Complex.normSq (((nekomataParityCircuit hn C).evalOp *ᵥ embedInputWithZeroAnc n a Φ -
      idealCleanParityOut n a Φ) z) ≤ 0 :=
    h0 ▸ Finset.single_le_sum (fun w _ => Complex.normSq_nonneg _) (Finset.mem_univ z)
  have hcz := Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  exact sub_eq_zero.mp hcz

end PNP.QAC0CircuitParityAndNekomataCore
