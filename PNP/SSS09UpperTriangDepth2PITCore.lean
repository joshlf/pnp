/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS07Depth3CircuitCRTCore
import PNP.KS07DeterministicDepth3PITTheorem
import PNP.CKSVLayeredABPDepthReduction
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

/-!
# Depth-2 Circuits over `U_2(F)` & Planar Width-2 ABPs (`SSS '09`, Section 2)

This module formalizes Section 1.1 and Section 2 (`Lemma 2.1`, `Theorem 1.4`, `Corollary 1.5`;
conference numbering `Lemma 10`, `Theorem 3`, `Corollary 4`) of Chandan Saha, Ramprasad Saptharishi,
and Nitin Saxena, *"The Power of Depth 2 Circuits over Algebras"*, *FSTTCS 2009* (LIPIcs Vol. 4,
pp. 371–382, `doi:10.4230/LIPIcs.FSTTCS.2009.2333`; full report `arXiv:0904.2058v1`,
`doi:10.48550/arXiv.0904.2058`, *ECCC* `TR09-036`), anchored directly on
`PNP.KS07Depth3CircuitCRTCore`, `PNP.KS07DeterministicDepth3PITTheorem`, and
`PNP.CKSVLayeredABPDepthReduction`.

## Main Results & `[SSS09-E1, E6]` Upgrades

1. **Depth-2 Matrix Circuit Models (`Section 1`):**
   - Basis-form `∏ᵢ (A_{i,0} + ∑ⱼ A_{i,j} xⱼ)` (`BasisLinearMat2`) and entrywise affine-form
     (`LinearMat2`, `UpperTriangLinearMat2`) depth-2 circuits over `M_2(F)` and `U_2(F)`, their
     exact equivalence, `dim_F U_2(F) = 3` (`finrank_upperTriangSubmodule`), noncommutativity
     (`upperTriang_noncomm`), and the closed-form `(0, 1)` expansion (`u2_evalU2_entries`).
2. **`[SSS09-E1]` & `[SSS09-E6]` Falsification Witnesses & Zero-Summand Filtering (`Section 2`):**
   - Explicit depth-1 (`s = 2`) and depth-2 (`s = 3`) collapse counterexamples
     (`sss09_e1a_depth1_zero_factor_collapse`, `sss09_e1a_depth2_three_gate_collapse`), `s = 3`
     ceiling counterexample `4 ^ ⌈log₂ 3⌉ = 16 > 9 = 3²` (`sss09_e1b_clog_four_pow_sharpness`),
     universal bound `4 ^ ⌈log₂ s⌉ < 4 s²` (`four_pow_clog_lt_four_sq`), and computable zero-gate
     filtering (`linFormIsZeroBool`, `mulGateIsZeroBool`, `activeGateList`).
3. **Repaired `Lemma 2.1` Doubling-Tree & Linear-Size `s(2d + n - 1)` Compilers (`Section 3`):**
   - Guarded doubling-tree compiler (`compileDepth3Doubling`, `lemma2_1_doubling_compiler_spec`)
     handling `s = 0`, `d = 0`, and `d ≥ 1` (`[SSS09-E6]`) with exact `4 ^ ⌈log₂ s⌉` ceiling bound.
   - Sharper linear-size symmetric-diagonal compiler (`compileDepth3SymDiag`,
     `compileDepth3SymDiag_spec`) achieving `≤ s (2d - 1)` in `U_2(F)` and `≤ s (2d + n - 1)` in
     elementary planar form via `[[L'_i, P_i], [0, 1]] · [[1, 0], [0, L'_i]] = [[L'_i, L'_i P_i], [0, L'_i]]`.
4. **`Theorem 1.4` & `Corollary 1.5` PIT Equivalences & `KS07` Bridge (`Section 4`):**
   - Bidirectional polynomial-time PIT equivalence between `Depth3Circuit` and `Depth2U2Circuit`
     (`theorem1_4_depth3_to_u2_pit`, `theorem1_4_u2_to_depth3_pit`), homogeneous planar width-2
     `LayeredPolyABP F (n + 1) 1` reductions (`corollary1_5_depth3_to_planar_width2_abp_pit`,
     `mat2_to_width2_abp_pit`), `KS07` deterministic PIT bridge (`u2_pit_via_ks07`), and concrete
     multi-field witnesses over `ℚ` and `ZMod p`.
-/

set_option autoImplicit false

namespace PNP.SSS09UpperTriangDepth2PITCore

open scoped BigOperators
open MvPolynomial
open PNP.KS07Depth3
open PNP.CKSVLayeredABPDepthReduction

/-! ## Section 1: Depth-2 Algebraic Circuits over `M_2(F)` and `U_2(F)` -/

/-- Explicit `2 × 2` matrix constructor `[[a, b], [c, d]]` with value-indexed entries. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i.val = 0 then (if j.val = 0 then a else b) else (if j.val = 0 then c else d)

/-- Top-left `(0, 0)` entry of `mat2 a b c d`. -/
@[simp] theorem mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := rfl
/-- Top-right `(0, 1)` entry of `mat2 a b c d`. -/
@[simp] theorem mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := rfl
/-- Bottom-left `(1, 0)` entry of `mat2 a b c d`. -/
@[simp] theorem mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := rfl
/-- Bottom-right `(1, 1)` entry of `mat2 a b c d`. -/
@[simp] theorem mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := rfl

/-- Identity `2 × 2` matrix expressed as `mat2 1 0 0 1`. -/
theorem mat2_one {R : Type*} [Zero R] [One R] : (1 : Matrix (Fin 2) (Fin 2) R) = mat2 1 0 0 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
/-- Zero `2 × 2` matrix expressed as `mat2 0 0 0 0`. -/
theorem mat2_zero {R : Type*} [Zero R] : (0 : Matrix (Fin 2) (Fin 2) R) = mat2 0 0 0 0 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
/-- Closed-form `2 × 2` matrix multiplication rule on `mat2`. -/
theorem mat2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
/-- `mat2 a b c d = 0` iff all four entries vanish. -/
theorem mat2_eq_zero_iff {R : Type*} [Zero R] (a b c d : R) :
    mat2 a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨fun h => ⟨by simpa using congrArg (fun M => M 0 0) h, by simpa using congrArg (fun M => M 0 1) h,
    by simpa using congrArg (fun M => M 1 0) h, by simpa using congrArg (fun M => M 1 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; exact mat2_zero.symm

/-- Basis-form linear `2 × 2` matrix factor `A₀ + ∑ⱼ Aⱼ xⱼ` (`Problem 1.3`, `Eq. (1)`). -/
structure BasisLinearMat2 (F : Type) (n : Nat) where
  constMat : Matrix (Fin 2) (Fin 2) F
  varMats : Fin n → Matrix (Fin 2) (Fin 2) F
deriving DecidableEq
/-- Entrywise affine linear `2 × 2` matrix over `F[x₁, …, xₙ]`. -/
@[ext] structure LinearMat2 (F : Type) (n : Nat) where
  entry : Fin 2 → Fin 2 → LinForm F n
/-- Decidable equality on `LinearMat2 F n` via entrywise comparison. -/
instance instDecidableEqLinearMat2 {F : Type} [DecidableEq F] {n : Nat} : DecidableEq (LinearMat2 F n) :=
  fun A B =>
    if h : ∀ i j, A.entry i j = B.entry i j then isTrue (LinearMat2.ext (funext fun i => funext fun j => h i j))
    else isFalse (fun heq => h fun i j => by rw [heq])
/-- Convert a basis-form factor `A₀ + ∑ⱼ Aⱼ xⱼ` into an entrywise `LinearMat2 F n`. -/
def BasisLinearMat2.toLinearMat2 {F : Type} {n : Nat} (B : BasisLinearMat2 F n) : LinearMat2 F n :=
  ⟨fun i j => ⟨fun k => B.varMats k i j, B.constMat i j⟩⟩
/-- Convert an entrywise `LinearMat2 F n` into basis form `A₀ + ∑ⱼ Aⱼ xⱼ`. -/
def LinearMat2.toBasisLinearMat2 {F : Type} {n : Nat} (M : LinearMat2 F n) : BasisLinearMat2 F n :=
  ⟨Matrix.of fun i j => (M.entry i j).const, fun k => Matrix.of fun i j => (M.entry i j).coeffs k⟩
/-- Round-trip identity between `BasisLinearMat2` and `LinearMat2` in both directions. -/
theorem basisLinearMat2_equiv {F : Type} {n : Nat} (B : BasisLinearMat2 F n) (M : LinearMat2 F n) :
    B.toLinearMat2.toBasisLinearMat2 = B ∧ M.toBasisLinearMat2.toLinearMat2 = M :=
  ⟨by cases B; rfl, LinearMat2.ext (funext fun _ => funext fun _ => rfl)⟩
/-- Polynomial `2 × 2` matrix `M(X)` denoted by a `LinearMat2 F n`. -/
noncomputable def LinearMat2.toPolyMat {F : Type} [CommSemiring F] {n : Nat}
    (M : LinearMat2 F n) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F) := Matrix.of fun i j => (M.entry i j).toPoly
/-- Direct evaluation `M(x)` of a `LinearMat2 F n` at `x : Fin n → F`. -/
def LinearMat2.evalAt {F : Type} [CommSemiring F] {n : Nat}
    (M : LinearMat2 F n) (x : Fin n → F) : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => (M.entry i j).evalAt x
/-- Basis-form polynomial matrix `A₀ + ∑ₖ xₖ Aₖ` agrees entrywise with `toLinearMat2.toPolyMat`. -/
theorem BasisLinearMat2.toPolyMat_eq {F : Type} [CommSemiring F] {n : Nat}
    (B : BasisLinearMat2 F n) (i j : Fin 2) :
    B.toLinearMat2.toPolyMat i j = C (B.constMat i j) + ∑ k : Fin n, C (B.varMats k i j) * X k := by
  simp [BasisLinearMat2.toLinearMat2, LinearMat2.toPolyMat, LinForm.toPoly, add_comm]
/-- Entrywise polynomial evaluation of `LinearMat2.toPolyMat` agrees with `LinearMat2.evalAt`. -/
theorem LinearMat2.eval_toPolyMat {F : Type} [CommSemiring F] {n : Nat}
    (M : LinearMat2 F n) (x : Fin n → F) (i j : Fin 2) :
    MvPolynomial.eval x (M.toPolyMat i j) = M.evalAt x i j := LinForm.eval_toPoly (M.entry i j) x

/-- Zero affine linear form `0` in `n` variables. -/
def zeroLinForm (F : Type) [Zero F] (n : Nat) : LinForm F n := ⟨fun _ => 0, 0⟩
/-- Constant affine linear form `c` in `n` variables. -/
def constLinForm {F : Type} [Zero F] (n : Nat) (c : F) : LinForm F n := ⟨fun _ => 0, c⟩
/-- Monomial linear form `a · xⱼ` in `n` variables. -/
def monoLinForm {F : Type} [Zero F] {n : Nat} (j : Fin n) (a : F) : LinForm F n :=
  ⟨fun k => if k = j then a else 0, 0⟩
/-- Scalar multiplication `c • ℓ` on an affine linear form `LinForm F n`. -/
def scaleLinForm {F : Type} [Mul F] {n : Nat} (c : F) (ℓ : LinForm F n) : LinForm F n :=
  ⟨fun j => c * ℓ.coeffs j, c * ℓ.const⟩

/-- `zeroLinForm` denotes `0 : MvPolynomial (Fin n) F`. -/
@[simp] theorem toPoly_zeroLinForm {F : Type} [CommSemiring F] {n : Nat} :
    (zeroLinForm F n).toPoly = 0 := by simp [zeroLinForm, LinForm.toPoly]
/-- `constLinForm n c` denotes `C c : MvPolynomial (Fin n) F`. -/
@[simp] theorem toPoly_constLinForm {F : Type} [CommSemiring F] {n : Nat} (c : F) :
    (constLinForm n c).toPoly = C c := by simp [constLinForm, LinForm.toPoly]
/-- `monoLinForm j a` denotes `C a * X j : MvPolynomial (Fin n) F`. -/
@[simp] theorem toPoly_monoLinForm {F : Type} [CommSemiring F] {n : Nat} (j : Fin n) (a : F) :
    (monoLinForm j a).toPoly = C a * X j := by
  simp [monoLinForm, LinForm.toPoly, apply_ite (C : F →+* MvPolynomial (Fin n) F), ite_mul]
/-- `scaleLinForm c ℓ` denotes `C c * ℓ.toPoly`. -/
@[simp] theorem toPoly_scaleLinForm {F : Type} [CommSemiring F] {n : Nat} (c : F) (ℓ : LinForm F n) :
    (scaleLinForm c ℓ).toPoly = C c * ℓ.toPoly := by
  simp [scaleLinForm, LinForm.toPoly, mul_add, Finset.mul_sum, mul_assoc]

/-- The `F`-subspace `U_2(F) ≤ M_2(F)` of scalar upper-triangular `2 × 2` matrices (`M 1 0 = 0`). -/
def upperTriangSubmodule (F : Type) [Field F] : Submodule F (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | M 1 0 = 0}
  add_mem' {A B} hA hB := by change A 1 0 = 0 at hA; change B 1 0 = 0 at hB; simp [hA, hB]
  zero_mem' := rfl
  smul_mem' c {A} hA := by change A 1 0 = 0 at hA; simp [hA]

/-- Explicit `F`-linear equivalence `U_2(F) ≃ₗ[F] (Fin 3 → F)` witnessing basis `{E₀₀, E₀₁, E₁₁}`. -/
def upperTriangEquivFin3 {F : Type} [Field F] : upperTriangSubmodule F ≃ₗ[F] (Fin 3 → F) where
  toFun U := ![U.1 0 0, U.1 0 1, U.1 1 1]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  invFun v := ⟨mat2 (v 0) (v 1) 0 (v 2), rfl⟩
  left_inv U := by
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact U.2.symm
  right_inv v := by funext i; fin_cases i <;> rfl

/-- `dim_F U_2(F) = 3` (`Section 1.1`: smallest noncommutative unital algebra dimension). -/
theorem finrank_upperTriangSubmodule (F : Type) [Field F] :
    Module.finrank F (upperTriangSubmodule F) = 3 := by
  rw [LinearEquiv.finrank_eq (upperTriangEquivFin3 (F := F)), Module.finrank_fin_fun]

/-- `U_2(F)` is closed under `1` and matrix multiplication, and is noncommutative (`E₀₀ E₀₁ ≠ E₀₁ E₀₀`). -/
theorem upperTriang_noncomm {F : Type} [Field F] :
    (1 : Matrix (Fin 2) (Fin 2) F) ∈ upperTriangSubmodule F ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) F, A ∈ upperTriangSubmodule F →
      B ∈ upperTriangSubmodule F → A * B ∈ upperTriangSubmodule F) ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) F,
      A ∈ upperTriangSubmodule F ∧ B ∈ upperTriangSubmodule F ∧ A * B ≠ B * A := by
  refine ⟨by show (1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0; simp, fun A B hA hB => ?_,
    (mat2 1 0 0 0 : Matrix (Fin 2) (Fin 2) F), (mat2 0 1 0 0 : Matrix (Fin 2) (Fin 2) F), rfl, rfl, fun h => ?_⟩
  · change A 1 0 = 0 at hA; change B 1 0 = 0 at hB; show (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  · have h01 := congrArg (fun M => M 0 1) h; simp [mat2_mul] at h01

/-- Upper-triangular affine linear `2 × 2` matrix `[[l₁, l₂], [0, l₃]]` over `U_2(F)`. -/
structure UpperTriangLinearMat2 (F : Type) (n : Nat) where
  l1 : LinForm F n
  l2 : LinForm F n
  l3 : LinForm F n
deriving DecidableEq

namespace UpperTriangLinearMat2

/-- View an `UpperTriangLinearMat2 F n` as a general `LinearMat2 F n` with `(1, 0)` entry `0`. -/
def toLinearMat2 {F : Type} [Zero F] {n : Nat} (M : UpperTriangLinearMat2 F n) : LinearMat2 F n where
  entry i j :=
    if i.val = 0 then (if j.val = 0 then M.l1 else M.l2) else (if j.val = 0 then zeroLinForm F n else M.l3)

/-- Polynomial `2 × 2` matrix `[[l₁(X), l₂(X)], [0, l₃(X)]]` of an `UpperTriangLinearMat2 F n`. -/
noncomputable def toPolyMat {F : Type} [CommSemiring F] {n : Nat}
    (M : UpperTriangLinearMat2 F n) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F) :=
  mat2 M.l1.toPoly M.l2.toPoly 0 M.l3.toPoly

/-- Direct point evaluation `[[l₁(x), l₂(x)], [0, l₃(x)]]`. -/
def evalAt {F : Type} [CommSemiring F] {n : Nat} (M : UpperTriangLinearMat2 F n) (x : Fin n → F) :
    Matrix (Fin 2) (Fin 2) F :=
  mat2 (M.l1.evalAt x) (M.l2.evalAt x) 0 (M.l3.evalAt x)

/-- `M.toLinearMat2.toPolyMat` agrees identically with `M.toPolyMat`. -/
theorem toLinearMat2_toPolyMat {F : Type} [CommSemiring F] {n : Nat} (M : UpperTriangLinearMat2 F n) :
    M.toLinearMat2.toPolyMat = M.toPolyMat := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [toLinearMat2, LinearMat2.toPolyMat, toPolyMat, mat2]

end UpperTriangLinearMat2

/-- A depth-2 (`ΠΣ`) circuit over `M_2(F)`: a finite product sequence of `2 × 2` linear matrices. -/
abbrev Depth2Mat2Circuit (F : Type) (n : Nat) := List (LinearMat2 F n)
/-- A depth-2 (`ΠΣ`) circuit over `U_2(F)`: a finite product sequence of `U_2(F)` linear matrices. -/
abbrev Depth2U2Circuit (F : Type) (n : Nat) := List (UpperTriangLinearMat2 F n)

/-- Symbolic `2 × 2` polynomial matrix computed by a `Depth2Mat2Circuit F n`. -/
noncomputable def evalM2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2Mat2Circuit F n) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F) := (D.map LinearMat2.toPolyMat).prod
/-- Direct point evaluation `2 × 2` matrix of a `Depth2Mat2Circuit F n`. -/
def evalAtM2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2Mat2Circuit F n) (x : Fin n → F) :
    Matrix (Fin 2) (Fin 2) F := (D.map fun M => M.evalAt x).prod
/-- Symbolic `2 × 2` polynomial matrix computed by a `Depth2U2Circuit F n`. -/
noncomputable def evalU2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2U2Circuit F n) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F) := (D.map UpperTriangLinearMat2.toPolyMat).prod
/-- Direct point evaluation `2 × 2` matrix of a `Depth2U2Circuit F n`. -/
def evalAtU2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2U2Circuit F n) (x : Fin n → F) :
    Matrix (Fin 2) (Fin 2) F := (D.map fun M => M.evalAt x).prod
/-- Embed a `Depth2U2Circuit F n` into `Depth2Mat2Circuit F n`. -/
def u2ToMat2 {F : Type} [Zero F] {n : Nat} (D : Depth2U2Circuit F n) : Depth2Mat2Circuit F n :=
  D.map UpperTriangLinearMat2.toLinearMat2
/-- Embedding `Depth2U2Circuit → Depth2Mat2Circuit` preserves symbolic matrix evaluation. -/
theorem evalM2_u2ToMat2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalM2 (u2ToMat2 D) = evalU2 D := by
  simp [u2ToMat2, evalM2, evalU2, List.map_map, Function.comp_def, UpperTriangLinearMat2.toLinearMat2_toPolyMat]
/-- Concatenation of `Depth2U2Circuit`s multiplies their symbolic polynomial matrices. -/
theorem evalU2_append {F : Type} [CommSemiring F] {n : Nat} (D₁ D₂ : Depth2U2Circuit F n) :
    evalU2 (D₁ ++ D₂) = evalU2 D₁ * evalU2 D₂ := by simp [evalU2, List.map_append, List.prod_append]
/-- Concatenation of `Depth2Mat2Circuit`s multiplies their symbolic polynomial matrices. -/
theorem evalM2_append {F : Type} [CommSemiring F] {n : Nat} (D₁ D₂ : Depth2Mat2Circuit F n) :
    evalM2 (D₁ ++ D₂) = evalM2 D₁ * evalM2 D₂ := by simp [evalM2, List.map_append, List.prod_append]

/-- Entrywise polynomial evaluation of `evalM2` agrees with `evalAtM2`. -/
theorem eval_evalM2 {F : Type} [CommSemiring F] {n : Nat}
    (D : Depth2Mat2Circuit F n) (x : Fin n → F) (i j : Fin 2) :
    MvPolynomial.eval x (evalM2 D i j) = evalAtM2 D x i j := by
  induction D generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> simp [evalM2, evalAtM2]
  | cons M tl ih =>
      simp only [evalM2, evalAtM2, List.map_cons, List.prod_cons]
      change MvPolynomial.eval x ((M.toPolyMat * evalM2 tl) i j) = (M.evalAt x * evalAtM2 tl x) i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, LinearMat2.eval_toPolyMat, ih]

/-- Entrywise polynomial evaluation of `evalU2` agrees with `evalAtU2`. -/
theorem eval_evalU2 {F : Type} [CommSemiring F] {n : Nat}
    (D : Depth2U2Circuit F n) (x : Fin n → F) (i j : Fin 2) :
    MvPolynomial.eval x (evalU2 D i j) = evalAtU2 D x i j := by
  rw [← evalM2_u2ToMat2, eval_evalM2]
  induction D generalizing i j with
  | nil => rfl
  | cons M tl ih =>
      simp only [u2ToMat2, evalAtM2, evalAtU2, List.map_cons, List.prod_cons]
      change ((M.toLinearMat2.evalAt x) * evalAtM2 (u2ToMat2 tl) x) i j = (M.evalAt x * evalAtU2 tl x) i j
      have hM : M.toLinearMat2.evalAt x = M.evalAt x := by
        apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
          simp [UpperTriangLinearMat2.toLinearMat2, LinearMat2.evalAt, UpperTriangLinearMat2.evalAt, mat2,
            zeroLinForm, LinForm.evalAt]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM, ih]

/-- Explicit list of `d'` product gates `∏_{a < r} l_{a,1} · l_{r,2} · ∏_{b > r} l_{b,3}` forming the
top-right `(0, 1)` entry of a `Depth2U2Circuit F n` (`Proof of Theorem 1.4`, reverse direction). -/
def u2TopRightGates {F : Type} [One F] {n : Nat} : Depth2U2Circuit F n → List (MulGate F n)
  | [] => []
  | M :: tl =>
      MulGate.mk 1 (M.l2 :: tl.map UpperTriangLinearMat2.l3) ::
        (u2TopRightGates tl).map fun g => MulGate.mk g.coeff (M.l1 :: g.forms)

/-- Exact closed-form formula for all four entries of any `Depth2U2Circuit F n` product. -/
theorem u2_evalU2_entries {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalU2 D = mat2 (D.map fun M => M.l1.toPoly).prod ((u2TopRightGates D).map MulGate.toPoly).sum
      0 (D.map fun M => M.l3.toPoly).prod ∧
    (u2TopRightGates D).length = D.length ∧ ∀ g ∈ u2TopRightGates D, g.forms.length = D.length := by
  induction D with
  | nil => exact ⟨by simp [evalU2, u2TopRightGates, mat2_one], rfl, by simp [u2TopRightGates]⟩
  | cons M tl ih =>
      rcases ih with ⟨hmat, hlen, hdeg⟩
      refine ⟨?_, by simp [u2TopRightGates, hlen], fun g hg => ?_⟩
      · have hcons : evalU2 (M :: tl) = M.toPolyMat * evalU2 tl := rfl
        rw [hcons, hmat, UpperTriangLinearMat2.toPolyMat, mat2_mul]
        have hmap : (((u2TopRightGates tl).map fun g => MulGate.mk g.coeff (M.l1 :: g.forms)).map
            MulGate.toPoly).sum = M.l1.toPoly * ((u2TopRightGates tl).map MulGate.toPoly).sum := by
          rw [List.map_map]
          induction (u2TopRightGates tl) with
          | nil => simp
          | cons g gs ihg =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply, MulGate.toPoly, List.prod_cons]
              rw [ihg, mul_add]; congr 1; ring
        have hl3 : ((tl.map UpperTriangLinearMat2.l3).map LinForm.toPoly).prod =
            (tl.map fun N => N.l3.toPoly).prod := by simp [List.map_map, Function.comp_def]
        have h01 : M.l1.toPoly * ((u2TopRightGates tl).map MulGate.toPoly).sum +
            M.l2.toPoly * (tl.map fun N => N.l3.toPoly).prod =
            M.l2.toPoly * (tl.map fun N => N.l3.toPoly).prod +
            M.l1.toPoly * ((u2TopRightGates tl).map MulGate.toPoly).sum := add_comm _ _
        simp only [u2TopRightGates, List.map_cons, List.prod_cons, List.sum_cons, hmap, MulGate.toPoly,
          map_one, one_mul, hl3, mul_zero, add_zero, zero_mul, zero_add, h01]
      · rcases List.mem_cons.mp hg with rfl | htl
        · simp
        · rcases List.mem_map.mp htl with ⟨g', hg', rfl⟩; simp [hdeg g' hg']

/-! ## Section 2: `[SSS09-E1]` & `[SSS09-E6]` Collapse Witnesses, Ceiling Bounds, & Zero Filters -/

/-- Left-diagonal `U_2(F)` matrix `[[ℓ, 0], [0, 1]]`. -/
def diagLeftU2 {F : Type} [Zero F] [One F] {n : Nat} (ℓ : LinForm F n) : UpperTriangLinearMat2 F n :=
  ⟨ℓ, zeroLinForm F n, constLinForm n 1⟩
/-- Right-diagonal `U_2(F)` matrix `[[1, 0], [0, ℓ]]`. -/
def diagRightU2 {F : Type} [Zero F] [One F] {n : Nat} (ℓ : LinForm F n) : UpperTriangLinearMat2 F n :=
  ⟨constLinForm n 1, zeroLinForm F n, ℓ⟩
/-- Both-diagonal `U_2(F)` matrix `[[ℓ₁, 0], [0, ℓ₃]]`. -/
def diagBothU2 {F : Type} [Zero F] {n : Nat} (ℓ₁ ℓ₃ : LinForm F n) : UpperTriangLinearMat2 F n :=
  ⟨ℓ₁, zeroLinForm F n, ℓ₃⟩
/-- Upper-right shear `U_2(F)` matrix `[[1, ℓ], [0, 1]]`. -/
def shearU2 {F : Type} [Zero F] [One F] {n : Nat} (ℓ : LinForm F n) : UpperTriangLinearMat2 F n :=
  ⟨constLinForm n 1, ℓ, constLinForm n 1⟩

/-- Symbolic evaluation of `diagLeftU2 ℓ` is `mat2 ℓ 0 0 1`. -/
@[simp] theorem toPolyMat_diagLeftU2 {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    (diagLeftU2 ℓ).toPolyMat = mat2 ℓ.toPoly 0 0 1 := by simp [diagLeftU2, UpperTriangLinearMat2.toPolyMat]
/-- Symbolic evaluation of `diagRightU2 ℓ` is `mat2 1 0 0 ℓ`. -/
@[simp] theorem toPolyMat_diagRightU2 {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    (diagRightU2 ℓ).toPolyMat = mat2 1 0 0 ℓ.toPoly := by simp [diagRightU2, UpperTriangLinearMat2.toPolyMat]
/-- Symbolic evaluation of `diagBothU2 ℓ₁ ℓ₃` is `mat2 ℓ₁ 0 0 ℓ₃`. -/
@[simp] theorem toPolyMat_diagBothU2 {F : Type} [CommSemiring F] {n : Nat} (ℓ₁ ℓ₃ : LinForm F n) :
    (diagBothU2 ℓ₁ ℓ₃).toPolyMat = mat2 ℓ₁.toPoly 0 0 ℓ₃.toPoly := by
  simp [diagBothU2, UpperTriangLinearMat2.toPolyMat]
/-- Symbolic evaluation of `shearU2 ℓ` is `mat2 1 ℓ 0 1`. -/
@[simp] theorem toPolyMat_shearU2 {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    (shearU2 ℓ).toPolyMat = mat2 1 ℓ.toPoly 0 1 := by simp [shearU2, UpperTriangLinearMat2.toPolyMat]

/-- Product of `diagLeftU2` over `ls` evaluates to `mat2 (∏ ls) 0 0 1`. -/
theorem evalU2_map_diagLeftU2 {F : Type} [CommSemiring F] {n : Nat} (ls : List (LinForm F n)) :
    evalU2 (ls.map (diagLeftU2 (F := F) (n := n))) = mat2 (ls.map LinForm.toPoly).prod 0 0 1 := by
  induction ls with
  | nil => simp [evalU2, mat2_one]
  | cons ℓ tl ih =>
      have hc : evalU2 ((ℓ :: tl).map diagLeftU2) = (diagLeftU2 ℓ).toPolyMat * evalU2 (tl.map diagLeftU2) := rfl
      rw [hc, ih, toPolyMat_diagLeftU2, mat2_mul]; simp

/-- Product of `diagRightU2` over `ls` evaluates to `mat2 1 0 0 (∏ ls)`. -/
theorem evalU2_map_diagRightU2 {F : Type} [CommSemiring F] {n : Nat} (ls : List (LinForm F n)) :
    evalU2 (ls.map (diagRightU2 (F := F) (n := n))) = mat2 1 0 0 (ls.map LinForm.toPoly).prod := by
  induction ls with
  | nil => simp [evalU2, mat2_one]
  | cons ℓ tl ih =>
      have hc : evalU2 ((ℓ :: tl).map diagRightU2) = (diagRightU2 ℓ).toPolyMat * evalU2 (tl.map diagRightU2) := rfl
      rw [hc, ih, toPolyMat_diagRightU2, mat2_mul]; simp

/-- Raw unguarded `Eq. (2)` single-summand sequence without zero-summand filtering (`[SSS09-E1a]`). -/
def rawEq2GateU2 {F : Type} [Zero F] [One F] {n : Nat} : List (LinForm F n) → Depth2U2Circuit F n
  | [] => [shearU2 (constLinForm n 1)]
  | [ℓ] => [shearU2 ℓ]
  | ℓ :: ℓ' :: tl => diagLeftU2 ℓ :: rawEq2GateU2 (ℓ' :: tl)
/-- Raw unguarded `Eq. (3)` doubling combiner with `A = L₂ M₃` and `B = L₁ M₂` (`[SSS09-E1a]`). -/
def rawEq3CombineU2 {F : Type} [Zero F] [One F] {n : Nat}
    (DL : Depth2U2Circuit F n) (L1 L2 : List (LinForm F n))
    (DR : Depth2U2Circuit F n) (M2 M3 : List (LinForm F n)) : Depth2U2Circuit F n :=
  DL ++ ((L2 ++ M3).map diagLeftU2) ++ ((L1 ++ M2).map diagRightU2) ++ DR
/-- **`[SSS09-E1a]` Depth-1 Soundness Collapse Witness:**
On `f = (0 · x₀) + (x₀ · x₁) = x₀ x₁ ≠ 0`, unguarded `Eq. (2)–(3)` outputs `(0, 1)` entry `0`. -/
theorem sss09_e1a_depth1_zero_factor_collapse {F : Type} [CommRing F] [Nontrivial F] :
    let x0 : LinForm F 2 := monoLinForm 0 1; let x1 : LinForm F 2 := monoLinForm 1 1
    let z0 : LinForm F 2 := zeroLinForm F 2
    let f : MvPolynomial (Fin 2) F := z0.toPoly * x0.toPoly + x0.toPoly * x1.toPoly
    let D := rawEq3CombineU2 (rawEq2GateU2 [z0, x0]) [z0] [] (rawEq2GateU2 [x0, x1]) [] []
    f ≠ 0 ∧ evalU2 D 0 1 = 0 := by
  dsimp only; refine ⟨fun h => ?_, by simp [rawEq3CombineU2, rawEq2GateU2, evalU2, mat2_one, mat2_mul]⟩
  have hc := congrArg (MvPolynomial.eval fun _ : Fin 2 => (1 : F)) h; simp at hc
/-- **`[SSS09-E1a]` Depth-2 (`3`-Summand) Soundness Collapse Witness:**
On `f = x₀ x₁ + (0 · x₀) + x₀² ≠ 0`, a 2-level unguarded `Eq. (2)–(3)` doubling tree collapses to `0`. -/
theorem sss09_e1a_depth2_three_gate_collapse {F : Type} [CommRing F] [Nontrivial F] :
    let x0 : LinForm F 2 := monoLinForm 0 1; let x1 : LinForm F 2 := monoLinForm 1 1
    let z0 : LinForm F 2 := zeroLinForm F 2
    let f : MvPolynomial (Fin 2) F := x0.toPoly * x1.toPoly + z0.toPoly * x0.toPoly + x0.toPoly * x0.toPoly
    let D12 := rawEq3CombineU2 (rawEq2GateU2 [x0, x1]) [x0] [] (rawEq2GateU2 [z0, x0]) [] []
    let D123 := rawEq3CombineU2 D12 [x0, z0] [] (rawEq2GateU2 [x0, x0]) [] []
    f ≠ 0 ∧ evalU2 D123 0 1 = 0 := by
  dsimp only; refine ⟨fun h => ?_, by simp [rawEq3CombineU2, rawEq2GateU2, evalU2, mat2_one, mat2_mul]⟩
  have hc := congrArg (MvPolynomial.eval ![1, (0 : F)]) h; simp at hc
/-- **`[SSS09-E1b]` Ceiling Bound Sharpness Witness:**
At `s = 3`, `4 ^ ⌈log₂ 3⌉ = 16 > 9 = s²`, while for `s = 2 ^ k`, `4 ^ ⌈log₂ (2 ^ k)⌉ = (2 ^ k) ^ 2`. -/
theorem sss09_e1b_clog_four_pow_sharpness :
    4 ^ Nat.clog 2 3 = 16 ∧ 3 ^ 2 < 4 ^ Nat.clog 2 3 ∧ ∀ k : Nat, 4 ^ Nat.clog 2 (2 ^ k) = (2 ^ k) ^ 2 := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  rw [Nat.clog_pow _ _ (by omega)]
  calc 4 ^ k = (2 ^ 2) ^ k := by norm_num
    _ = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

/-- Universal quadratic bound `4 ^ ⌈log₂ s⌉ < 4 * s ^ 2` for every `s ≥ 1` (`[SSS09-E1b]`). -/
theorem four_pow_clog_lt_four_sq {s : Nat} (hs : 1 ≤ s) : 4 ^ Nat.clog 2 s < 4 * s ^ 2 := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · decide
  · have hcpos : 0 < Nat.clog 2 s := Nat.clog_pos (by omega) hs2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcpos)
    have h2m : 2 ^ m < s := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    rw [hm]
    calc 4 ^ (m + 1) = 4 * (2 ^ m) ^ 2 := by
          rw [pow_succ, mul_comm]; congr 1
          calc 4 ^ m = (2 ^ 2) ^ m := by norm_num
            _ = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ < 4 * s ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2m (by omega)) (by omega)

/-- Computable Boolean check deciding whether `ℓ : LinForm F n` is identically zero. -/
def linFormIsZeroBool {F : Type} [Zero F] [DecidableEq F] {n : Nat} (ℓ : LinForm F n) : Bool :=
  decide (ℓ.const = 0 ∧ ∀ i : Fin n, ℓ.coeffs i = 0)

/-- `linFormIsZeroBool ℓ = true ↔ ℓ.toPoly = 0` over every commutative semiring. -/
theorem linFormIsZeroBool_eq_true_iff {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (ℓ : LinForm F n) : linFormIsZeroBool ℓ = true ↔ ℓ.toPoly = 0 := by
  simp only [linFormIsZeroBool, decide_eq_true_eq]
  refine ⟨fun ⟨hc, hv⟩ => by simp [LinForm.toPoly, hc, hv], fun h => ⟨?_, fun i => ?_⟩⟩
  · have h0 := congrArg (MvPolynomial.eval (0 : Fin n → F)) h
    rw [LinForm.eval_toPoly] at h0; simpa [LinForm.evalAt] using h0
  · rw [← LinForm.coeff_single_toPoly ℓ i, h]; simp

/-- Computable Boolean check deciding whether a `MulGate F n` computes the zero polynomial. -/
def mulGateIsZeroBool {F : Type} [Zero F] [DecidableEq F] {n : Nat} (g : MulGate F n) : Bool :=
  (g.coeff == 0) || g.forms.any linFormIsZeroBool

/-- Over a field `[Field F]`, `mulGateIsZeroBool g = true ↔ g.toPoly = 0`. -/
theorem mulGateIsZeroBool_eq_true_iff {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (g : MulGate F n) : mulGateIsZeroBool g = true ↔ g.toPoly = 0 := by
  have hprod : ∀ ls : List (LinForm F n),
      (ls.any linFormIsZeroBool = true) ↔ (ls.map LinForm.toPoly).prod = 0 := by
    intro ls; induction ls with
    | nil => simp
    | cons ℓ tl ih =>
        simp only [List.any_cons, Bool.or_eq_true, linFormIsZeroBool_eq_true_iff, ih,
          List.map_cons, List.prod_cons, mul_eq_zero]
  simp only [mulGateIsZeroBool, Bool.or_eq_true, beq_iff_eq, hprod, MulGate.toPoly, mul_eq_zero, C_eq_zero]

/-- Filtered list of strictly nonzero multiplication gates of `C : Depth3Circuit F n s`. -/
def activeGateList {F : Type} [Zero F] [DecidableEq F] {n s : Nat}
    (C : Depth3Circuit F n s) : List (MulGate F n) :=
  ((List.finRange s).map C).filter fun g => !mulGateIsZeroBool g

/-- Summing `MulGate.toPoly` over `activeGateList C` equals `C.evalPoly`, and every retained gate
has `g.coeff ≠ 0` and strictly nonzero linear forms. -/
theorem activeGateList_spec {F : Type} [Field F] [DecidableEq F] {n s : Nat} (C : Depth3Circuit F n s) :
    ((activeGateList C).map MulGate.toPoly).sum = C.evalPoly ∧ (activeGateList C).length ≤ s ∧
    ∀ g ∈ activeGateList C, g.coeff ≠ 0 ∧ ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0 := by
  have hfilt : ∀ gs : List (MulGate F n),
      ((gs.filter fun g => !mulGateIsZeroBool g).map MulGate.toPoly).sum = (gs.map MulGate.toPoly).sum := by
    intro gs; induction gs with
    | nil => rfl
    | cons g tl ih =>
        cases h : mulGateIsZeroBool g
        · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, ih]
        · have hz : g.toPoly = 0 := (mulGateIsZeroBool_eq_true_iff g).mp h
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
            List.map_cons, List.sum_cons, hz, zero_add]
  refine ⟨by unfold activeGateList Depth3Circuit.evalPoly; rw [hfilt, List.map_map, Fin.sum_univ_def]; rfl,
    (List.length_filter_le _ _).trans (by simp), fun g hg => ?_⟩
  simp only [activeGateList, List.mem_filter, Bool.not_eq_true'] at hg
  have hnz : g.toPoly ≠ 0 := fun hz => by
    rw [(mulGateIsZeroBool_eq_true_iff g).mpr hz] at hg; exact Bool.false_ne_true hg.2.symm
  refine ⟨fun hc => hnz (by simp [MulGate.toPoly, hc]), fun ℓ hℓ h0 => hnz ?_⟩
  simp only [MulGate.toPoly]; rw [List.prod_eq_zero (List.mem_map.mpr ⟨ℓ, hℓ, h0⟩), mul_zero]

/-! ## Section 3: Repaired `Lemma 2.1` Doubling-Tree & Linear `s(2d + n - 1)` Compilers -/

-- Product of nonzero linear forms in `MvPolynomial (Fin n) F` over a field is nonzero.
private theorem prod_linForm_ne_zero {F : Type} [Field F] {n : Nat}
    {ls : List (LinForm F n)} (h : ∀ ℓ ∈ ls, ℓ.toPoly ≠ 0) : (ls.map LinForm.toPoly).prod ≠ 0 := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Predicate marking an elementary planar `U_2(F)` factor (`Corollary 1.5`). -/
def IsElementaryPlanarU2 {F : Type} [Zero F] [One F] {n : Nat} (M : UpperTriangLinearMat2 F n) : Prop :=
  M.l2 = zeroLinForm F n ∨
    (M.l1 = constLinForm n 1 ∧ M.l3 = constLinForm n 1 ∧
      (M.l2 = constLinForm n M.l2.const ∨ ∃ j : Fin n, M.l2 = monoLinForm j (M.l2.coeffs j)))

/-- Expand a single shear `[[1, ℓ], [0, 1]]` into `n + 1` elementary shears (`Lemma 2.1`, p. 6). -/
def shearExpandPlanarU2 {F : Type} [Zero F] [One F] {n : Nat} (ℓ : LinForm F n) : Depth2U2Circuit F n :=
  shearU2 (constLinForm n ℓ.const) :: (List.finRange n).map fun j => shearU2 (monoLinForm j (ℓ.coeffs j))

/-- `shearExpandPlanarU2 ℓ` has exact length `n + 1`, consists solely of elementary planar matrices,
and multiplies symbolically to `mat2 1 ℓ.toPoly 0 1`. -/
theorem shearExpandPlanarU2_spec {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    (shearExpandPlanarU2 ℓ).length = n + 1 ∧
    (∀ M ∈ shearExpandPlanarU2 ℓ, IsElementaryPlanarU2 M) ∧
    evalU2 (shearExpandPlanarU2 ℓ) = mat2 1 ℓ.toPoly 0 1 := by
  have hshears : ∀ ls : List (LinForm F n),
      evalU2 (ls.map (shearU2 (F := F) (n := n))) = mat2 1 (ls.map LinForm.toPoly).sum 0 1 := by
    intro ls; induction ls with
    | nil => simp [evalU2, mat2_one]
    | cons a tl ih =>
        have hc : evalU2 ((a :: tl).map shearU2) = (shearU2 a).toPolyMat * evalU2 (tl.map shearU2) := rfl
        rw [hc, ih, toPolyMat_shearU2, mat2_mul]; simp [add_comm]
  refine ⟨by simp [shearExpandPlanarU2], fun M hM => ?_, ?_⟩
  · simp only [shearExpandPlanarU2, List.mem_cons, List.mem_map] at hM
    rcases hM with rfl | ⟨j, _, rfl⟩
    · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, rfl, Or.inr ⟨j, by simp [shearU2, monoLinForm]⟩⟩
  · have hEq : shearExpandPlanarU2 ℓ =
        (constLinForm n ℓ.const :: (List.finRange n).map fun j => monoLinForm j (ℓ.coeffs j)).map shearU2 := by
      simp [shearExpandPlanarU2, List.map_map, Function.comp_def]
    have hsum : (constLinForm n ℓ.const ::
        (List.finRange n).map fun j => monoLinForm j (ℓ.coeffs j)).map LinForm.toPoly =
        C ℓ.const :: (List.finRange n).map fun j => C (ℓ.coeffs j) * X j := by
      simp [List.map_map, Function.comp_def]
    rw [hEq, hshears, hsum, List.sum_cons, ← Fin.sum_univ_def, add_comm]; rfl

/-- Normalize an active `MulGate F n` of degree `≤ d` (`d ≥ 1`) into `(prefixForms, lastForm)` of
exact length `(d - 1, 1)` by absorbing `g.coeff` into the final form and padding with `1`s. -/
def normalizeActiveGateForms {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (d : Nat) (g : MulGate F n) : List (LinForm F n) × LinForm F n :=
  let padded := List.replicate (d - g.forms.length) (constLinForm n 1) ++ g.forms
  match padded.reverse with
  | [] => ([], constLinForm n g.coeff)
  | last :: revInit => (revInit.reverse, scaleLinForm g.coeff last)

/-- For `d ≥ 1` and `g.forms.length ≤ d`, `normalizeActiveGateForms d g` produces `pref` of exact
length `d - 1` and `last` with `(pref.map toPoly).prod * last.toPoly = g.toPoly`. -/
theorem normalizeActiveGateForms_spec {F : Type} [Field F] {n d : Nat}
    (hd : 1 ≤ d) (g : MulGate F n) (hdeg : g.forms.length ≤ d)
    (hc : g.coeff ≠ 0) (hforms : ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) :
    (normalizeActiveGateForms d g).1.length = d - 1 ∧
    ((normalizeActiveGateForms d g).1.map LinForm.toPoly).prod * (normalizeActiveGateForms d g).2.toPoly = g.toPoly ∧
    (∀ ℓ ∈ (normalizeActiveGateForms d g).1, ℓ.toPoly ≠ 0) ∧ (normalizeActiveGateForms d g).2.toPoly ≠ 0 := by
  set padded := List.replicate (d - g.forms.length) (constLinForm n (1 : F)) ++ g.forms with hpad_def
  have hplen : padded.length = d := by simp [padded]; omega
  have hpprod : (padded.map LinForm.toPoly).prod = (g.forms.map LinForm.toPoly).prod := by
    simp [padded, List.map_append, List.prod_append]
  have hpnz : ∀ ℓ ∈ padded, ℓ.toPoly ≠ 0 := by
    intro ℓ hℓ; simp only [padded, List.mem_append, List.mem_replicate] at hℓ
    rcases hℓ with ⟨_, rfl⟩ | hmem; · simp
    · exact hforms ℓ hmem
  unfold normalizeActiveGateForms; dsimp only; rw [← hpad_def]
  cases hrev : padded.reverse with
  | nil =>
      have h0 := congrArg List.length hrev
      rw [List.length_reverse, hplen] at h0; simp at h0; omega
  | cons last revInit =>
      have hpad_eq : padded = revInit.reverse ++ [last] := by simpa using congrArg List.reverse hrev
      dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
      · have hlen := congrArg List.length hpad_eq
        rw [hplen, List.length_append, List.length_singleton] at hlen; omega
      · have hsplit : (padded.map LinForm.toPoly).prod =
            (revInit.reverse.map LinForm.toPoly).prod * last.toPoly := by
          rw [hpad_eq, List.map_append, List.prod_append]; simp
        rw [toPoly_scaleLinForm]
        calc (revInit.reverse.map LinForm.toPoly).prod * (C g.coeff * last.toPoly)
            = C g.coeff * ((revInit.reverse.map LinForm.toPoly).prod * last.toPoly) := by ring
          _ = C g.coeff * (g.forms.map LinForm.toPoly).prod := by rw [← hsplit, hpprod]
          _ = g.toPoly := rfl
      · intro ℓ hℓ; exact hpnz ℓ (hpad_eq ▸ List.mem_append_left _ hℓ)
      · rw [toPoly_scaleLinForm]; exact mul_ne_zero (C_ne_zero.mpr hc) (hpnz last (hpad_eq ▸ by simp))

/-- Pad two lists of linear forms to `max` length with `1`s and `zipWith diagBothU2`. -/
def zipDiagBothU2 {F : Type} [Zero F] [One F] {n : Nat} (as bs : List (LinForm F n)) : Depth2U2Circuit F n :=
  let m := max as.length bs.length
  List.zipWith diagBothU2 (as ++ List.replicate (m - as.length) (constLinForm n 1))
    (bs ++ List.replicate (m - bs.length) (constLinForm n 1))

/-- `zipDiagBothU2 as bs` has length `max as.length bs.length`, consists of elementary planar
diagonal matrices, and evaluates to `mat2 (∏ as) 0 0 (∏ bs)`. -/
theorem zipDiagBothU2_spec {F : Type} [CommSemiring F] {n : Nat} (as bs : List (LinForm F n)) :
    (zipDiagBothU2 as bs).length = max as.length bs.length ∧
    (∀ M ∈ zipDiagBothU2 as bs, IsElementaryPlanarU2 M) ∧
    evalU2 (zipDiagBothU2 as bs) = mat2 (as.map LinForm.toPoly).prod 0 0 (bs.map LinForm.toPoly).prod := by
  have hzip : ∀ (xs ys : List (LinForm F n)), xs.length = ys.length →
      (∀ M ∈ List.zipWith diagBothU2 xs ys, IsElementaryPlanarU2 M) ∧
      evalU2 (List.zipWith diagBothU2 xs ys) =
        mat2 (xs.map LinForm.toPoly).prod 0 0 (ys.map LinForm.toPoly).prod := by
    intro xs; induction xs with
    | nil =>
        intro ys hlen; have hy : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hy
        exact ⟨by simp, by simp [evalU2, mat2_one]⟩
    | cons x xtl ih =>
        intro ys hlen; cases ys with
        | nil => simp at hlen
        | cons y ytl =>
            rcases ih ytl (Nat.succ.inj hlen) with ⟨hp, hev⟩
            refine ⟨fun M hM => (List.mem_cons.mp hM).elim (fun h => h ▸ Or.inl rfl) (hp M), ?_⟩
            have hc : evalU2 (diagBothU2 x y :: List.zipWith diagBothU2 xtl ytl) =
              (diagBothU2 x y).toPolyMat * evalU2 (List.zipWith diagBothU2 xtl ytl) := rfl
            rw [List.zipWith_cons_cons, hc, hev, toPolyMat_diagBothU2, mat2_mul]; simp
  set m := max as.length bs.length
  set as' := as ++ List.replicate (m - as.length) (constLinForm n (1 : F))
  set bs' := bs ++ List.replicate (m - bs.length) (constLinForm n (1 : F))
  have hlena : as'.length = m := by simp [as']; omega
  have hlenb : bs'.length = m := by simp [bs']; omega
  rcases hzip as' bs' (hlena.trans hlenb.symm) with ⟨hp, hev⟩
  have hpa : (as'.map LinForm.toPoly).prod = (as.map LinForm.toPoly).prod := by
    simp [as', List.map_append, List.prod_append]
  have hpb : (bs'.map LinForm.toPoly).prod = (bs.map LinForm.toPoly).prod := by
    simp [bs', List.map_append, List.prod_append]
  refine ⟨?_, hp, ?_⟩
  · change (List.zipWith diagBothU2 as' bs').length = m; rw [List.length_zipWith, hlena, hlenb, Nat.min_self]
  · change evalU2 (List.zipWith diagBothU2 as' bs') = _; rw [hev, hpa, hpb]

/-- Shared `Eq. (2)` single-gate prefix builder (`[SSS09-E6]` `d = 0` and `d ≥ 1`). -/
def eq2SingleGateU2 {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (planar : Bool) (d : Nat) (g : MulGate F n) : Depth2U2Circuit F n × List (LinForm F n) :=
  if d = 0 then
    (if planar then shearExpandPlanarU2 (constLinForm n g.coeff) else [shearU2 (constLinForm n g.coeff)], [])
  else
    let nl := normalizeActiveGateForms d g
    (nl.1.map diagLeftU2 ++ (if planar then shearExpandPlanarU2 nl.2 else [shearU2 nl.2]), nl.1)

/-- Base length per gate in `eq2SingleGateU2` (`d` or `d + n` for `d ≥ 1`; `1` or `n + 1` for `d = 0`). -/
def doublingBaseLen (planar : Bool) (n d : Nat) : Nat :=
  if d = 0 then (if planar then n + 1 else 1) else (if planar then d + n else d)

/-- Correctness and exact length of `eq2SingleGateU2` for both `d = 0` and `d ≥ 1`. -/
theorem eq2SingleGateU2_spec {F : Type} [Field F] {n d : Nat}
    (planar : Bool) (g : MulGate F n) (hdeg : g.forms.length ≤ d)
    (hc : g.coeff ≠ 0) (hforms : ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) :
    evalU2 (eq2SingleGateU2 planar d g).1 =
      mat2 ((eq2SingleGateU2 planar d g).2.map LinForm.toPoly).prod g.toPoly 0 1 ∧
    (eq2SingleGateU2 planar d g).1.length = doublingBaseLen planar n d ∧
    (eq2SingleGateU2 planar d g).2.length = d - 1 ∧
    (∀ ℓ ∈ (eq2SingleGateU2 planar d g).2, ℓ.toPoly ≠ 0) ∧
    (planar = true → ∀ M ∈ (eq2SingleGateU2 planar d g).1, IsElementaryPlanarU2 M) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hfnil : g.forms = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hgpoly : g.toPoly = C g.coeff := by simp [MulGate.toPoly, hfnil]
    cases planar
    · exact ⟨by simp [eq2SingleGateU2, hgpoly, evalU2, mat2_one, mat2_mul],
        by simp [eq2SingleGateU2, doublingBaseLen], by simp [eq2SingleGateU2],
        by simp [eq2SingleGateU2], by simp⟩
    · rcases shearExpandPlanarU2_spec (constLinForm n g.coeff) with ⟨hlen, hpl, hev⟩
      exact ⟨by simpa [eq2SingleGateU2, hgpoly] using hev, by simp [eq2SingleGateU2, doublingBaseLen, hlen],
        by simp [eq2SingleGateU2], by simp [eq2SingleGateU2], fun _ => by simpa [eq2SingleGateU2] using hpl⟩
  · rcases normalizeActiveGateForms_spec (Nat.pos_of_ne_zero hd0) g hdeg hc hforms with ⟨hp_len, hp_prod, hp_nz, _⟩
    cases planar
    · simp only [eq2SingleGateU2, doublingBaseLen, hd0, ↓reduceIte, Bool.false_eq_true]
      refine ⟨?_, by rw [List.length_append, List.length_map, List.length_singleton, hp_len]; omega,
        hp_len, hp_nz, by simp⟩
      rw [evalU2_append, evalU2_map_diagLeftU2]
      have hs : evalU2 [shearU2 (normalizeActiveGateForms d g).2] =
          mat2 1 (normalizeActiveGateForms d g).2.toPoly 0 1 := by simp [evalU2, mat2_one, mat2_mul]
      rw [hs, mat2_mul]; simp [hp_prod]
    · rcases shearExpandPlanarU2_spec (normalizeActiveGateForms d g).2 with ⟨hslen, hspl, hsev⟩
      simp only [eq2SingleGateU2, doublingBaseLen, hd0, ↓reduceIte]
      refine ⟨by rw [evalU2_append, evalU2_map_diagLeftU2, hsev, mat2_mul]; simp [hp_prod],
        by rw [List.length_append, List.length_map, hp_len, hslen]; omega, hp_len, hp_nz, fun _ M hM => ?_⟩
      rcases List.mem_append.mp hM with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; exact Or.inl rfl
      · exact hspl M h2

/-- Bundle carrying a `Depth2U2Circuit F n` together with explicit lists `(l1s, l2s, l3s)` of
nonzero linear forms witnessing `evalU2 D = mat2 (∏ l1s) ((∏ l2s) · g) 0 (∏ l3s)`. -/
structure DoublingNode (F : Type) (n : Nat) where
  circ : Depth2U2Circuit F n
  l1s : List (LinForm F n)
  l2s : List (LinForm F n)
  l3s : List (LinForm F n)

/-- Base `DoublingNode` for a single active gate `g`, built directly from `eq2SingleGateU2`. -/
def baseDoublingNode {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (planar : Bool) (d : Nat) (g : MulGate F n) : DoublingNode F n :=
  let p := eq2SingleGateU2 planar d g; ⟨p.1, p.2, [], []⟩

/-- `Eq. (3)` doubling step combining two `DoublingNode`s via `zipDiagBothU2 (L₂ ++ M₃) (L₁ ++ M₂)`. -/
def combineDoublingNode {F : Type} [Zero F] [One F] {n : Nat}
    (NL NR : DoublingNode F n) : DoublingNode F n where
  circ := NL.circ ++ zipDiagBothU2 (NL.l2s ++ NR.l3s) (NL.l1s ++ NR.l2s) ++ NR.circ
  l1s := NL.l1s ++ NL.l2s ++ NR.l1s ++ NR.l3s
  l2s := NL.l1s ++ NL.l2s ++ NR.l2s ++ NR.l3s
  l3s := NL.l1s ++ NL.l3s ++ NR.l2s ++ NR.l3s

/-- Balanced binary doubling tree over `gs : List (MulGate F n)` with fuel `fuel ≥ ⌈log₂ |gs|⌉`. -/
def buildDoublingTree {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (planar : Bool) (d : Nat) : Nat → List (MulGate F n) → DoublingNode F n
  | _, [] => ⟨[⟨zeroLinForm F n, zeroLinForm F n, zeroLinForm F n⟩], [], [], []⟩
  | _, [g] => baseDoublingNode planar d g
  | 0, g :: _ => baseDoublingNode planar d g
  | fuel + 1, g₁ :: g₂ :: tl =>
      let full := g₁ :: g₂ :: tl; let half := (full.length + 1) / 2
      combineDoublingNode (buildDoublingTree planar d fuel (full.take half))
        (buildDoublingTree planar d fuel (full.drop half))

/-- `Eq. (3)` algebraic & length invariant of `combineDoublingNode`. -/
theorem combineDoublingNode_spec {F : Type} [CommRing F] {n B : Nat}
    (NL NR : DoublingNode F n) (gL gR : MvPolynomial (Fin n) F) (planar : Bool)
    (hL : evalU2 NL.circ = mat2 (NL.l1s.map LinForm.toPoly).prod
      ((NL.l2s.map LinForm.toPoly).prod * gL) 0 (NL.l3s.map LinForm.toPoly).prod)
    (hR : evalU2 NR.circ = mat2 (NR.l1s.map LinForm.toPoly).prod
      ((NR.l2s.map LinForm.toPoly).prod * gR) 0 (NR.l3s.map LinForm.toPoly).prod)
    (hLb : NL.circ.length ≤ B ∧ NL.l1s.length ≤ B ∧ NL.l2s.length ≤ B ∧ NL.l3s.length ≤ B)
    (hRb : NR.circ.length ≤ B ∧ NR.l1s.length ≤ B ∧ NR.l2s.length ≤ B ∧ NR.l3s.length ≤ B)
    (hLnz : (∀ ℓ ∈ NL.l1s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ NL.l2s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ NL.l3s, ℓ.toPoly ≠ 0))
    (hRnz : (∀ ℓ ∈ NR.l1s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ NR.l2s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ NR.l3s, ℓ.toPoly ≠ 0))
    (hLp : planar = true → ∀ M ∈ NL.circ, IsElementaryPlanarU2 M)
    (hRp : planar = true → ∀ M ∈ NR.circ, IsElementaryPlanarU2 M) :
    evalU2 (combineDoublingNode NL NR).circ =
      mat2 ((combineDoublingNode NL NR).l1s.map LinForm.toPoly).prod
        (((combineDoublingNode NL NR).l2s.map LinForm.toPoly).prod * (gL + gR))
        0 ((combineDoublingNode NL NR).l3s.map LinForm.toPoly).prod ∧
    (combineDoublingNode NL NR).circ.length ≤ 4 * B ∧
    (combineDoublingNode NL NR).l1s.length ≤ 4 * B ∧ (combineDoublingNode NL NR).l2s.length ≤ 4 * B ∧
    (combineDoublingNode NL NR).l3s.length ≤ 4 * B ∧
    (∀ ℓ ∈ (combineDoublingNode NL NR).l1s, ℓ.toPoly ≠ 0) ∧
    (∀ ℓ ∈ (combineDoublingNode NL NR).l2s, ℓ.toPoly ≠ 0) ∧
    (∀ ℓ ∈ (combineDoublingNode NL NR).l3s, ℓ.toPoly ≠ 0) ∧
    (planar = true → ∀ M ∈ (combineDoublingNode NL NR).circ, IsElementaryPlanarU2 M) := by
  rcases zipDiagBothU2_spec (NL.l2s ++ NR.l3s) (NL.l1s ++ NR.l2s) with ⟨hzl, hzp, hzev⟩
  dsimp only [combineDoublingNode]
  refine ⟨?_, by simp only [List.length_append, hzl]; omega, by simp; omega, by simp; omega, by simp; omega,
    fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, fun hp M hM => ?_⟩
  · rw [evalU2_append, evalU2_append, hL, hzev, hR, mat2_mul, mat2_mul]
    simp only [List.map_append, List.prod_append, mul_zero, add_zero, zero_mul, zero_add]
    congr 1 <;> ring
  · simp only [List.mem_append] at hℓ
    rcases hℓ with ((h | h) | h) | h <;> [exact hLnz.1 ℓ h; exact hLnz.2.1 ℓ h; exact hRnz.1 ℓ h; exact hRnz.2.2 ℓ h]
  · simp only [List.mem_append] at hℓ
    rcases hℓ with ((h | h) | h) | h <;> [exact hLnz.1 ℓ h; exact hLnz.2.1 ℓ h; exact hRnz.2.1 ℓ h; exact hRnz.2.2 ℓ h]
  · simp only [List.mem_append] at hℓ
    rcases hℓ with ((h | h) | h) | h <;> [exact hLnz.1 ℓ h; exact hLnz.2.2 ℓ h; exact hRnz.2.1 ℓ h; exact hRnz.2.2 ℓ h]
  · simp only [List.mem_append] at hM
    rcases hM with (h1 | h2) | h3 <;> [exact hLp hp M h1; exact hzp M h2; exact hRp hp M h3]

/-- Tree-induction invariant of `buildDoublingTree` over `1 ≤ gs.length ≤ 2 ^ fuel`. -/
theorem buildDoublingTree_spec {F : Type} [Field F] {n d : Nat} (planar : Bool) (fuel : Nat) :
    ∀ (gs : List (MulGate F n)), 1 ≤ gs.length → gs.length ≤ 2 ^ fuel →
      (∀ g ∈ gs, g.forms.length ≤ d ∧ g.coeff ≠ 0 ∧ ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) →
      let N := buildDoublingTree planar d fuel gs; let B := doublingBaseLen planar n d * 4 ^ fuel
      evalU2 N.circ = mat2 (N.l1s.map LinForm.toPoly).prod
        ((N.l2s.map LinForm.toPoly).prod * (gs.map MulGate.toPoly).sum) 0 (N.l3s.map LinForm.toPoly).prod ∧
      N.circ.length ≤ B ∧ N.l1s.length ≤ B ∧ N.l2s.length ≤ B ∧ N.l3s.length ≤ B ∧
      (∀ ℓ ∈ N.l1s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ N.l2s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ N.l3s, ℓ.toPoly ≠ 0) ∧
      (planar = true → ∀ M ∈ N.circ, IsElementaryPlanarU2 M) := by
  have hbase : ∀ g : MulGate F n, g.forms.length ≤ d → g.coeff ≠ 0 → (∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) →
      let N := baseDoublingNode planar d g; let B := doublingBaseLen planar n d
      evalU2 N.circ = mat2 (N.l1s.map LinForm.toPoly).prod ((N.l2s.map LinForm.toPoly).prod * g.toPoly)
        0 (N.l3s.map LinForm.toPoly).prod ∧
      N.circ.length ≤ B ∧ N.l1s.length ≤ B ∧ N.l2s.length ≤ B ∧ N.l3s.length ≤ B ∧
      (∀ ℓ ∈ N.l1s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ N.l2s, ℓ.toPoly ≠ 0) ∧ (∀ ℓ ∈ N.l3s, ℓ.toPoly ≠ 0) ∧
      (planar = true → ∀ M ∈ N.circ, IsElementaryPlanarU2 M) := by
    intro g hdg hcg hfg
    rcases eq2SingleGateU2_spec planar g hdg hcg hfg with ⟨hev, hcl, hpl, hnz, hplan⟩
    have hle : d - 1 ≤ doublingBaseLen planar n d := by unfold doublingBaseLen; split_ifs <;> omega
    exact ⟨by simpa [baseDoublingNode] using hev, by simpa [baseDoublingNode] using hcl.le,
      by simpa [baseDoublingNode, hpl] using hle, by simp [baseDoublingNode], by simp [baseDoublingNode],
      hnz, by simp [baseDoublingNode], by simp [baseDoublingNode], hplan⟩
  induction fuel with
  | zero =>
      intro gs h1 hle hgs; cases gs with
      | nil => simp at h1
      | cons g tl =>
          cases tl with
          | nil => rcases hgs g (by simp) with ⟨hd, hc, hf⟩; simpa [buildDoublingTree] using hbase g hd hc hf
          | cons _ _ => simp at hle
  | succ fuel ih =>
      intro gs h1 hle hgs; cases gs with
      | nil => simp at h1
      | cons g₁ tl =>
          cases tl with
          | nil =>
              rcases hgs g₁ (by simp) with ⟨hd, hc, hf⟩
              rcases hbase g₁ hd hc hf with ⟨hev, hcL, h1L, h2L, h3L, hnz1, hnz2, hnz3, hpl⟩
              have hgrow : ∀ x : Nat, x ≤ x * 4 ^ (fuel + 1) := fun x =>
                Nat.le_mul_of_pos_right x (pow_pos (by omega) _)
              dsimp only [buildDoublingTree]
              exact ⟨by simpa using hev, hcL.trans (hgrow _), h1L.trans (hgrow _),
                h2L.trans (hgrow _), h3L.trans (hgrow _), hnz1, hnz2, hnz3, hpl⟩
          | cons g₂ tl₂ =>
              set full := g₁ :: g₂ :: tl₂; set half := (full.length + 1) / 2
              have h2f : full.length ≤ 2 * 2 ^ fuel := by simpa [pow_succ, mul_comm] using hle
              have hL1 : 1 ≤ (full.take half).length := by simp [half, full]; omega
              have hR1 : 1 ≤ (full.drop half).length := by simp [half, full]; omega
              have hL2 : (full.take half).length ≤ 2 ^ fuel := by simp [half]; omega
              have hR2 : (full.drop half).length ≤ 2 ^ fuel := by simp [half]; omega
              rcases ih (full.take half) hL1 hL2 (fun g hg => hgs g (List.mem_of_mem_take hg)) with
                ⟨hevL, hcL, h1L, h2L, h3L, hnz1L, hnz2L, hnz3L, hplL⟩
              rcases ih (full.drop half) hR1 hR2 (fun g hg => hgs g (List.mem_of_mem_drop hg)) with
                ⟨hevR, hcR, h1R, h2R, h3R, hnz1R, hnz2R, hnz3R, hplR⟩
              have hcomb := combineDoublingNode_spec
                (buildDoublingTree planar d fuel (full.take half))
                (buildDoublingTree planar d fuel (full.drop half))
                ((full.take half).map MulGate.toPoly).sum ((full.drop half).map MulGate.toPoly).sum
                planar hevL hevR ⟨hcL, h1L, h2L, h3L⟩ ⟨hcR, h1R, h2R, h3R⟩
                ⟨hnz1L, hnz2L, hnz3L⟩ ⟨hnz1R, hnz2R, hnz3R⟩ hplL hplR
              have hsum : ((full.take half).map MulGate.toPoly).sum +
                  ((full.drop half).map MulGate.toPoly).sum = (full.map MulGate.toPoly).sum := by
                rw [← List.sum_append, ← List.map_append, List.take_append_drop]
              have h4 : 4 * (doublingBaseLen planar n d * 4 ^ fuel) =
                  doublingBaseLen planar n d * 4 ^ (fuel + 1) := by rw [pow_succ]; ring
              dsimp only [buildDoublingTree]; rw [hsum, h4] at hcomb; exact hcomb

/-- Repaired `Lemma 2.1` (`[SSS09-E1, E6]`) balanced doubling-tree compiler from `Depth3Circuit` to
`Depth2U2Circuit` (`planar = false`: `U_2(F)` matrices; `planar = true`: elementary planar matrices). -/
def compileDepth3Doubling {F : Type} [Zero F] [One F] [Mul F] [DecidableEq F] {n s : Nat}
    (planar : Bool) (d : Nat) (C : Depth3Circuit F n s) : DoublingNode F n :=
  let active := activeGateList C
  match active with
  | [] => ⟨[diagBothU2 (constLinForm n 1) (constLinForm n 1)], [], [], []⟩
  | _ => buildDoublingTree planar d (Nat.clog 2 active.length) active

/-- **`Lemma 2.1` (Repaired Doubling-Tree Soundness & Exact `4 ^ ⌈log₂ s⌉` Ceiling Bound, `[SSS09-E1, E6]`):**
`compileDepth3Doubling planar d C` outputs `(0, 1)` entry `L · C.evalPoly` (`L ≠ 0`) with length
`≤ max 1 (baseLen · 4 ^ ⌈log₂ s⌉)`. -/
theorem lemma2_1_doubling_compiler_spec {F : Type} [Field F] [DecidableEq F] {n s d : Nat}
    (planar : Bool) (C : Depth3Circuit F n s) (hdeg : C.DegreeLE d) :
    evalU2 (compileDepth3Doubling planar d C).circ 0 1 =
      ((compileDepth3Doubling planar d C).l2s.map LinForm.toPoly).prod * C.evalPoly ∧
    ((compileDepth3Doubling planar d C).l2s.map LinForm.toPoly).prod ≠ 0 ∧
    (∀ ℓ ∈ (compileDepth3Doubling planar d C).l2s, ℓ.toPoly ≠ 0) ∧
    (compileDepth3Doubling planar d C).circ.length ≤ max 1 (doublingBaseLen planar n d * 4 ^ Nat.clog 2 s) ∧
    (planar = true → ∀ M ∈ (compileDepth3Doubling planar d C).circ, IsElementaryPlanarU2 M) := by
  rcases activeGateList_spec C with ⟨hsum, halen, hanz⟩
  have hadeg : ∀ g ∈ activeGateList C, g.forms.length ≤ d ∧ g.coeff ≠ 0 ∧ ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0 := by
    intro g hg; rcases List.mem_map.mp (List.mem_filter.mp hg).1 with ⟨i, _, rfl⟩; exact ⟨hdeg i, hanz _ hg⟩
  unfold compileDepth3Doubling; dsimp only
  cases hact : activeGateList C with
  | nil =>
      rw [hact] at hsum; simp only [List.map_nil, List.sum_nil] at hsum
      refine ⟨by simp [← hsum, evalU2, mat2_one, mat2_mul], by simp, by simp, by simp, ?_⟩
      intro _ M hM; rw [List.mem_singleton.mp hM]; exact Or.inl rfl
  | cons g tl =>
      set active := g :: tl
      have h1 : 1 ≤ active.length := by simp [active]
      have hle2 : active.length ≤ 2 ^ Nat.clog 2 active.length := Nat.le_pow_clog (by omega) _
      rw [hact] at hadeg hsum halen
      rcases buildDoublingTree_spec planar (Nat.clog 2 active.length) active h1 hle2 hadeg with
        ⟨hev, hcL, _, _, _, _, hnz2, _, hpl⟩
      have hpow : 4 ^ Nat.clog 2 active.length ≤ 4 ^ Nat.clog 2 s :=
        Nat.pow_le_pow_right (by omega) (Nat.clog_mono_right 2 halen)
      exact ⟨by rw [hev, hsum]; rfl, prod_linForm_ne_zero hnz2, hnz2,
        (hcL.trans (Nat.mul_le_mul_left _ hpow)).trans (le_max_right _ _), hpl⟩

/-- Gate length in `symDiagGateU2` (`2d - 1` or `2d + n - 1` for `d ≥ 1`; `1` or `n + 1` for `d = 0`). -/
def symDiagGateLen (planar : Bool) (n d : Nat) : Nat :=
  if d = 0 then (if planar then n + 1 else 1) else (if planar then 2 * d + n - 1 else 2 * d - 1)

/-- Single active gate compiled via the **symmetric-diagonal** factorization (`[SSS09-E1, E6]`):
`[[L'_i, P_i], [0, 1]] · [[1, 0], [0, L'_i]] = [[L'_i, L'_i P_i], [0, L'_i]]`. -/
def symDiagGateU2 {F : Type} [Zero F] [One F] [Mul F] {n : Nat}
    (planar : Bool) (d : Nat) (g : MulGate F n) : Depth2U2Circuit F n × List (LinForm F n) :=
  let p := eq2SingleGateU2 planar d g; (p.1 ++ p.2.map diagRightU2, p.2)

/-- Exact correctness and length of `symDiagGateU2` derived directly from `eq2SingleGateU2_spec`. -/
theorem symDiagGateU2_spec {F : Type} [Field F] {n d : Nat}
    (planar : Bool) (g : MulGate F n) (hdeg : g.forms.length ≤ d)
    (hc : g.coeff ≠ 0) (hforms : ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) :
    evalU2 (symDiagGateU2 planar d g).1 =
      mat2 ((symDiagGateU2 planar d g).2.map LinForm.toPoly).prod
        (((symDiagGateU2 planar d g).2.map LinForm.toPoly).prod * g.toPoly)
        0 ((symDiagGateU2 planar d g).2.map LinForm.toPoly).prod ∧
    (symDiagGateU2 planar d g).1.length = symDiagGateLen planar n d ∧
    (∀ ℓ ∈ (symDiagGateU2 planar d g).2, ℓ.toPoly ≠ 0) ∧
    (planar = true → ∀ M ∈ (symDiagGateU2 planar d g).1, IsElementaryPlanarU2 M) := by
  rcases eq2SingleGateU2_spec planar g hdeg hc hforms with ⟨hev, hcl, hpl, hnz, hplan⟩
  unfold symDiagGateU2; dsimp only; refine ⟨?_, ?_, hnz, fun hp M hM => ?_⟩
  · rw [evalU2_append, hev, evalU2_map_diagRightU2, mat2_mul]
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add]
    have hc01 : g.toPoly * ((eq2SingleGateU2 planar d g).2.map LinForm.toPoly).prod =
      ((eq2SingleGateU2 planar d g).2.map LinForm.toPoly).prod * g.toPoly := mul_comm _ _
    rw [hc01]
  · simp only [List.length_append, List.length_map, hcl, hpl, doublingBaseLen, symDiagGateLen]
    by_cases hd0 : d = 0 <;> cases planar <;> simp [hd0] <;> omega
  · rcases List.mem_append.mp hM with h1 | h2
    · exact hplan hp M h1
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Or.inl rfl

/-- Sharper **linear-size symmetric-diagonal compiler** (`[SSS09-E1, E6]`): concatenates
`symDiagGateU2 planar d g` across all active gates of `C` with **zero** inter-gate diagonal padding. -/
def compileDepth3SymDiag {F : Type} [Zero F] [One F] [Mul F] [DecidableEq F] {n s : Nat}
    (planar : Bool) (d : Nat) (C : Depth3Circuit F n s) : Depth2U2Circuit F n × List (LinForm F n) :=
  let blocks := (activeGateList C).map (symDiagGateU2 planar d)
  ((blocks.map Prod.fst).flatten, (blocks.map Prod.snd).flatten)

/-- **Sharper Linear-Size Symmetric-Diagonal Compiler Theorem (`[SSS09-E1, E6]`):**
Concatenating symmetric-diagonal gate blocks compiles any degree-`≤ d` `Depth3Circuit F n s`
into a `Depth2U2Circuit F n` computing `mat2 L (L · C.evalPoly) 0 L` (`L ≠ 0`) of total
length `≤ s * (2 * d - 1)` in `U_2(F)` and **`≤ s * (2 * d + n - 1)`** in elementary planar form. -/
theorem compileDepth3SymDiag_spec {F : Type} [Field F] [DecidableEq F] {n s d : Nat}
    (planar : Bool) (C : Depth3Circuit F n s) (hdeg : C.DegreeLE d) :
    evalU2 (compileDepth3SymDiag planar d C).1 =
      mat2 ((compileDepth3SymDiag planar d C).2.map LinForm.toPoly).prod
        (((compileDepth3SymDiag planar d C).2.map LinForm.toPoly).prod * C.evalPoly)
        0 ((compileDepth3SymDiag planar d C).2.map LinForm.toPoly).prod ∧
    ((compileDepth3SymDiag planar d C).2.map LinForm.toPoly).prod ≠ 0 ∧
    (∀ ℓ ∈ (compileDepth3SymDiag planar d C).2, ℓ.toPoly ≠ 0) ∧
    (compileDepth3SymDiag planar d C).1.length ≤ s * symDiagGateLen planar n d ∧
    (planar = true → ∀ M ∈ (compileDepth3SymDiag planar d C).1, IsElementaryPlanarU2 M) := by
  rcases activeGateList_spec C with ⟨hsum, halen, hanz⟩
  have hadeg : ∀ g ∈ activeGateList C, g.forms.length ≤ d ∧ g.coeff ≠ 0 ∧ ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0 := by
    intro g hg; rcases List.mem_map.mp (List.mem_filter.mp hg).1 with ⟨i, _, rfl⟩; exact ⟨hdeg i, hanz _ hg⟩
  have hlist : ∀ gs : List (MulGate F n),
      (∀ g ∈ gs, g.forms.length ≤ d ∧ g.coeff ≠ 0 ∧ ∀ ℓ ∈ g.forms, ℓ.toPoly ≠ 0) →
      let D := ((gs.map (symDiagGateU2 planar d)).map Prod.fst).flatten
      let ls := ((gs.map (symDiagGateU2 planar d)).map Prod.snd).flatten
      evalU2 D = mat2 (ls.map LinForm.toPoly).prod
        ((ls.map LinForm.toPoly).prod * (gs.map MulGate.toPoly).sum) 0 (ls.map LinForm.toPoly).prod ∧
      D.length = gs.length * symDiagGateLen planar n d ∧
      (∀ ℓ ∈ ls, ℓ.toPoly ≠ 0) ∧ (planar = true → ∀ M ∈ D, IsElementaryPlanarU2 M) := by
    intro gs; induction gs with
    | nil => intro _; exact ⟨by simp [evalU2, mat2_one], by simp, by simp, by simp⟩
    | cons g tl ih =>
        intro hgs; rcases hgs g (by simp) with ⟨hdg, hcg, hfg⟩
        rcases symDiagGateU2_spec planar g hdg hcg hfg with ⟨hev_g, hlen_g, hnz_g, hpl_g⟩
        rcases ih (fun g' hg' => hgs g' (by simp [hg'])) with ⟨hev_t, hlen_t, hnz_t, hpl_t⟩
        simp only [List.map_cons, List.flatten_cons, evalU2_append, hev_g, hev_t, mat2_mul,
          List.map_append, List.prod_append, List.sum_cons, mul_zero, add_zero, zero_mul, zero_add]
        exact ⟨by congr 1; ring, by simp only [List.length_append, hlen_g, hlen_t, List.length_cons]; ring,
          fun ℓ hℓ => (List.mem_append.mp hℓ).elim (hnz_g ℓ) (hnz_t ℓ),
          fun hp M hM => (List.mem_append.mp hM).elim (hpl_g hp M) (hpl_t hp M)⟩
  rcases hlist (activeGateList C) hadeg with ⟨hev, hlen, hnz, hpl⟩
  unfold compileDepth3SymDiag; dsimp only; rw [hsum] at hev
  exact ⟨hev, prod_linForm_ne_zero hnz, hnz, hlen ▸ Nat.mul_le_mul_right _ halen, hpl⟩

/-! ## Section 4: `Theorem 1.4` (`ΣΠΣ ↔ U_2` PIT), `Corollary 1.5` (Planar Width-2 ABP), & `KS07` -/

/-- Project a `Depth2U2Circuit F n` by multiplying with `[[1, 0], [0, 0]]` on the left and
`[[0, 0], [0, 1]]` on the right to isolate its `(0, 1)` entry (`Proof of Theorem 1.4`). -/
def projectTopRightU2 {F : Type} [Zero F] [One F] {n : Nat} (D : Depth2U2Circuit F n) : Depth2U2Circuit F n :=
  [diagBothU2 (constLinForm n 1) (zeroLinForm F n)] ++ D ++ [diagBothU2 (zeroLinForm F n) (constLinForm n 1)]

/-- `projectTopRightU2 D` evaluates symbolically to `mat2 0 (evalU2 D 0 1) 0 0`. -/
theorem evalU2_projectTopRightU2 {F : Type} [CommSemiring F] {n : Nat} (D : Depth2U2Circuit F n) :
    evalU2 (projectTopRightU2 D) = mat2 0 (evalU2 D 0 1) 0 0 := by
  simp only [projectTopRightU2, evalU2_append]
  have hL : evalU2 [diagBothU2 (constLinForm n (1 : F)) (zeroLinForm F n)] = mat2 1 0 0 0 := by
    simp [evalU2, mat2_one, mat2_mul]
  have hR : evalU2 [diagBothU2 (zeroLinForm F n) (constLinForm n (1 : F))] = mat2 0 0 0 1 := by
    simp [evalU2, mat2_one, mat2_mul]
  rw [hL, hR]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Forward `Theorem 1.4` compiler: maps `C : Depth3Circuit F n s` (degree `≤ d`) to a
`Depth2U2Circuit F n` of linear size `≤ s * (2 * d - 1) + 2` whose matrix vanishes iff `C.evalPoly = 0`. -/
def depth3ToZeroTestU2 {F : Type} [Zero F] [One F] [Mul F] [DecidableEq F] {n s : Nat}
    (d : Nat) (C : Depth3Circuit F n s) : Depth2U2Circuit F n :=
  projectTopRightU2 (compileDepth3SymDiag false d C).1

/-- **`Theorem 1.4` Forward Direction (`theorem1_4_depth3_to_u2_pit`):**
Over every field `[Field F] [DecidableEq F]`, `evalU2 (depth3ToZeroTestU2 d C) = 0 ↔ C.evalPoly = 0`
with linear `U_2(F)` circuit length `≤ s * (if d = 0 then 1 else 2 * d - 1) + 2`. -/
theorem theorem1_4_depth3_to_u2_pit {F : Type} [Field F] [DecidableEq F] {n s d : Nat}
    (C : Depth3Circuit F n s) (hdeg : C.DegreeLE d) :
    (evalU2 (depth3ToZeroTestU2 d C) = 0 ↔ C.evalPoly = 0) ∧
    (depth3ToZeroTestU2 d C).length ≤ s * (if d = 0 then 1 else 2 * d - 1) + 2 := by
  rcases compileDepth3SymDiag_spec false C hdeg with ⟨hev, hLnz, _, hlen, _⟩
  refine ⟨?_, ?_⟩
  · unfold depth3ToZeroTestU2; rw [evalU2_projectTopRightU2, hev, mat2_01, mat2_eq_zero_iff]
    simp only [true_and, and_true, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hLnz, fun h => Or.inr h⟩
  · unfold depth3ToZeroTestU2 projectTopRightU2; simp only [List.length_append, List.length_singleton]
    simp only [symDiagGateLen, Bool.false_eq_true, ↓reduceIte] at hlen; omega

/-- Lift a `LinForm F n` into `n + 2` variables leaving fresh tag variables `n, n + 1` at `0`. -/
def liftLinFormTag2 {F : Type} [Zero F] {n : Nat} (ℓ : LinForm F n) : LinForm F (n + 2) where
  coeffs k := if h : k.val < n then ℓ.coeffs ⟨k.val, h⟩ else 0
  const := ℓ.const

/-- Embed `MvPolynomial (Fin n) F` into `MvPolynomial (Fin (n + 2)) F` along `i ↦ ⟨i, i < n⟩`. -/
noncomputable def liftPolyTag2 {F : Type} [CommSemiring F] {n : Nat} :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin (n + 2)) F :=
  MvPolynomial.rename fun i : Fin n => ⟨i.val, by omega⟩

/-- `liftLinFormTag2 ℓ` denotes `liftPolyTag2 ℓ.toPoly`. -/
theorem toPoly_liftLinFormTag2 {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    (liftLinFormTag2 ℓ).toPoly = liftPolyTag2 ℓ.toPoly := by
  unfold liftLinFormTag2 liftPolyTag2 LinForm.toPoly
  simp only [map_add, map_sum, map_mul, rename_C, rename_X]; congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ¬((Fin.last (n + 1)).val < n) := by simp
  have h2 : ¬((Fin.castSucc (Fin.last n)).val < n) := by simp
  simp only [h1, h2, ↓reduceDIte, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (Fin.castSucc (Fin.castSucc i)).val < n := i.isLt; simp only [hi, ↓reduceDIte]; rfl

/-- Reverse `Theorem 1.4` compiler (`u2ToSingleDepth3`): packs all four entries of `D : Depth2U2Circuit F n`
into a single `Depth3Circuit F (n + 2) (D.length + 2)` via tag variables `X_n, X_{n+1}`. -/
def u2ToSingleDepth3 {F : Type} [Zero F] [One F] {n : Nat}
    (D : Depth2U2Circuit F n) : Depth3Circuit F (n + 2) (D.length + 2) :=
  let tag0 : LinForm F (n + 2) := monoLinForm ⟨n, by omega⟩ 1
  let tag1 : LinForm F (n + 2) := monoLinForm ⟨n + 1, by omega⟩ 1
  let g00 : MulGate F (n + 2) := MulGate.mk 1 ((D.map UpperTriangLinearMat2.l1).map liftLinFormTag2)
  let g11 : MulGate F (n + 2) := MulGate.mk 1 (tag1 :: (D.map UpperTriangLinearMat2.l3).map liftLinFormTag2)
  let gs01 : List (MulGate F (n + 2)) :=
    (u2TopRightGates D).map fun g => MulGate.mk g.coeff (tag0 :: g.forms.map liftLinFormTag2)
  Fin.cons g00 (Fin.cons g11 fun k : Fin D.length => gs01.getD k.val (MulGate.mk 0 []))

/-- **`Theorem 1.4` Reverse Direction (`theorem1_4_u2_to_depth3_pit`):**
For every `D : Depth2U2Circuit F n`, `u2ToSingleDepth3 D` has degree `≤ D.length + 1` and
`(u2ToSingleDepth3 D).evalPoly = 0 ↔ evalU2 D = 0` over every commutative ring `F`. -/
theorem theorem1_4_u2_to_depth3_pit {F : Type} [CommRing F] {n : Nat} (D : Depth2U2Circuit F n) :
    (u2ToSingleDepth3 D).DegreeLE (D.length + 1) ∧ ((u2ToSingleDepth3 D).evalPoly = 0 ↔ evalU2 D = 0) := by
  rcases u2_evalU2_entries D with ⟨hmat, hlen01, hdeg01⟩
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.cases (by simp [u2ToSingleDepth3]) (fun j => Fin.cases (by simp [u2ToSingleDepth3]) (fun k => ?_) j) i
    simp only [u2ToSingleDepth3, Fin.cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp [hlen01, k.isLt]), List.getElem_map]
    simp [hdeg01 _ (List.getElem_mem _)]
  · set p00 := (D.map fun M => M.l1.toPoly).prod
    set p01 := ((u2TopRightGates D).map MulGate.toPoly).sum
    set p11 := (D.map fun M => M.l3.toPoly).prod
    have hlprod : ∀ ls : List (LinForm F n),
        ((ls.map (liftLinFormTag2 (F := F))).map LinForm.toPoly).prod =
          liftPolyTag2 (ls.map LinForm.toPoly).prod := by
      intro ls; induction ls with
      | nil => simp
      | cons ℓ tl ih =>
          rw [List.map_cons, List.map_cons, List.prod_cons, toPoly_liftLinFormTag2, ih,
            List.map_cons, List.prod_cons, map_mul]
    have hsum_list : ∀ gs : List (MulGate F n),
        ((gs.map fun g => MulGate.mk g.coeff
          (monoLinForm ⟨n, by omega⟩ 1 :: g.forms.map liftLinFormTag2)).map MulGate.toPoly).sum =
        X (⟨n, by omega⟩ : Fin (n + 2)) * liftPolyTag2 (gs.map MulGate.toPoly).sum := by
      intro gs; induction gs with
      | nil => simp
      | cons g tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, mul_add, ih]
          congr 1
          have hC : liftPolyTag2 (n := n) (C g.coeff) = C g.coeff := by simp [liftPolyTag2]
          unfold MulGate.toPoly; dsimp only
          rw [List.map_cons, List.prod_cons, toPoly_monoLinForm, map_one, one_mul, hlprod, map_mul, hC]; ring
    have hl_sum_fin : ∀ (xs : List (MulGate F (n + 2))),
        (xs.map MulGate.toPoly).sum = ∑ b : Fin xs.length, (xs.get b).toPoly := by
      intro xs; induction xs with
      | nil => simp
      | cons a tl ih =>
          rw [List.map_cons, List.sum_cons, ih]
          exact (Fin.sum_univ_succ fun b : Fin (tl.length + 1) => ((a :: tl).get b).toPoly).symm
    have heval_eq : (u2ToSingleDepth3 D).evalPoly =
        liftPolyTag2 p00 + (X (⟨n + 1, by omega⟩ : Fin (n + 2)) * liftPolyTag2 p11 +
          X (⟨n, by omega⟩ : Fin (n + 2)) * liftPolyTag2 p01) := by
      unfold Depth3Circuit.evalPoly u2ToSingleDepth3
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1
      · unfold MulGate.toPoly; dsimp only; rw [map_one, one_mul, hlprod, List.map_map]; rfl
      congr 1
      · unfold MulGate.toPoly; dsimp only
        rw [map_one, one_mul, List.map_cons, List.prod_cons, toPoly_monoLinForm, map_one, one_mul,
          hlprod, List.map_map]; rfl
      · set mapped := (u2TopRightGates D).map fun g =>
          MulGate.mk g.coeff (monoLinForm ⟨n, by omega⟩ 1 :: g.forms.map liftLinFormTag2)
        have hmlen : mapped.length = D.length := by simp [mapped, hlen01]
        rw [← hsum_list (u2TopRightGates D), hl_sum_fin mapped]
        refine Finset.sum_bij (fun (k : Fin D.length) _ => (⟨k.val, by omega⟩ : Fin mapped.length))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun k _ => ?_
        rw [List.getD_eq_getElem _ _ (by omega)]; rfl
    rw [heval_eq, hmat, mat2_eq_zero_iff]
    let subTag (a b : F) : MvPolynomial (Fin (n + 2)) F →ₐ[F] MvPolynomial (Fin n) F :=
      MvPolynomial.aeval fun k : Fin (n + 2) =>
        if h : k.val < n then X ⟨k.val, h⟩ else if k.val = n then C a else C b
    have hsub_lift : ∀ (a b : F) (q : MvPolynomial (Fin n) F), subTag a b (liftPolyTag2 q) = q := fun a b q => by
      have hcomp : (subTag a b).comp liftPolyTag2 = AlgHom.id F _ := by
        apply MvPolynomial.algHom_ext; intro i; simp [subTag, liftPolyTag2, i.isLt]
      exact congrArg (fun φ => φ q) hcomp
    have htag0 : ∀ a b : F, subTag a b (X (⟨n, by omega⟩ : Fin (n + 2))) = C a := fun _ _ => by simp [subTag]
    have htag1 : ∀ a b : F, subTag a b (X (⟨n + 1, by omega⟩ : Fin (n + 2))) = C b := fun _ _ => by simp [subTag]
    refine ⟨fun hz => ?_, fun ⟨h00, h01, _, h11⟩ => by simp [h00, h01, h11]⟩
    have h00 : p00 = 0 := by
      have h := congrArg (subTag 0 0) hz
      rw [map_add, map_add, map_mul, map_mul, hsub_lift, hsub_lift, hsub_lift, htag0, htag1] at h; simpa using h
    have h01 : p01 = 0 := by
      have h := congrArg (subTag 1 0) hz
      rw [map_add, map_add, map_mul, map_mul, hsub_lift, hsub_lift, hsub_lift, htag0, htag1, h00] at h
      simpa using h
    have h11 : p11 = 0 := by
      have h := congrArg (subTag 0 1) hz
      rw [map_add, map_add, map_mul, map_mul, hsub_lift, hsub_lift, hsub_lift, htag0, htag1, h00] at h
      simpa using h
    exact ⟨h00, h01, rfl, h11⟩

/-- Self-contained total-degree-`d` homogeneity predicate on `MvPolynomial (Fin m) F`. -/
def IsHomogDeg {F : Type} [CommSemiring F] {m : Nat} (d : Nat) (P : MvPolynomial (Fin m) F) : Prop :=
  ∀ e ∈ P.support, (e.sum fun _ c => c) = d

/-- `0` is homogeneous of every degree `d`, and `1` is homogeneous of degree `0`. -/
theorem isHomogDeg_zero_and_one {F : Type} [CommSemiring F] {m : Nat} (d : Nat) :
    IsHomogDeg d (0 : MvPolynomial (Fin m) F) ∧ IsHomogDeg 0 (1 : MvPolynomial (Fin m) F) := by
  refine ⟨fun e he => by simp at he, fun e he => ?_⟩
  rw [mem_support_iff, show (1 : MvPolynomial (Fin m) F) = C 1 from rfl, coeff_C] at he
  split_ifs at he with he0; · subst he0; simp
  · exfalso; exact he rfl

/-- Homogeneity closure under addition and multiplication. -/
theorem IsHomogDeg.add_and_mul {F : Type} [CommRing F] {m : Nat} :
    (∀ {d : Nat} {P Q : MvPolynomial (Fin m) F}, IsHomogDeg d P → IsHomogDeg d Q → IsHomogDeg d (P + Q)) ∧
    (∀ {d₁ d₂ : Nat} {P Q : MvPolynomial (Fin m) F},
      IsHomogDeg d₁ P → IsHomogDeg d₂ Q → IsHomogDeg (d₁ + d₂) (P * Q)) := by
  classical
  refine ⟨fun hP hQ e he => (Finset.mem_union.mp (support_add he)).elim (hP e) (hQ e),
    fun {d₁ d₂ P Q} hP hQ e he => ?_⟩
  rw [mem_support_iff, coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, hmem, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [← Finset.mem_antidiagonal.mp hmem, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    hP e₁ (mem_support_iff.mpr (left_ne_zero_of_mul hnz)), hQ e₂ (mem_support_iff.mpr (right_ne_zero_of_mul hnz))]

/-- Homogenize an affine `LinForm F n` into `MvPolynomial (Fin (n + 1)) F` via `z = X (Fin.last n)`. -/
noncomputable def homogenizeLinForm {F : Type} [CommSemiring F] {n : Nat}
    (ℓ : LinForm F n) : MvPolynomial (Fin (n + 1)) F :=
  (∑ j : Fin n, C (ℓ.coeffs j) * X j.castSucc) + C ℓ.const * X (Fin.last n)

/-- Dehomogenization homomorphism setting `z = X (Fin.last n) ↦ 1`. -/
noncomputable def dehomogenizeHom {F : Type} [CommSemiring F] {n : Nat} :
    MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun k : Fin (n + 1) => if h : k.val < n then X ⟨k.val, h⟩ else 1

/-- `homogenizeLinForm ℓ` has `IsHomogDeg 1`, `totalDegree ≤ 1`, and dehomogenizes to `ℓ.toPoly`. -/
theorem homogenizeLinForm_spec {F : Type} [CommRing F] {n : Nat} (ℓ : LinForm F n) :
    dehomogenizeHom (homogenizeLinForm ℓ) = ℓ.toPoly ∧
    (homogenizeLinForm ℓ).totalDegree ≤ 1 ∧ IsHomogDeg 1 (homogenizeLinForm ℓ) := by
  classical
  have hterm : ∀ (c : F) (k : Fin (n + 1)), IsHomogDeg 1 (C c * X k) := fun c k e he => by
    rw [mem_support_iff, coeff_C_mul, X, coeff_monomial] at he
    split_ifs at he with hke; · subst hke; simp
    · exfalso; exact he (mul_zero c)
  refine ⟨?_, ?_, ?_⟩
  · unfold homogenizeLinForm dehomogenizeHom LinForm.toPoly
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; have h : i.castSucc.val < n := i.isLt; simp only [h, ↓reduceDIte]; rfl
    · simp
  · unfold homogenizeLinForm
    have hX : ∀ k : Fin (n + 1), (X k : MvPolynomial (Fin (n + 1)) F).totalDegree ≤ 1 := fun k => by
      rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => ?_)
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hX _)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hX _)
  · unfold homogenizeLinForm; refine IsHomogDeg.add_and_mul.1 ?_ (hterm _ _)
    have hfin : ∀ s : Finset (Fin n), IsHomogDeg 1 (∑ j ∈ s, C (ℓ.coeffs j) * X j.castSucc) := fun s =>
      Finset.induction_on s (isHomogDeg_zero_and_one 1).1 fun j s hj ih => by
        rw [Finset.sum_insert hj]; exact IsHomogDeg.add_and_mul.1 (hterm _ _) ih
    exact hfin Finset.univ

/-- On any homogeneous polynomial `P ∈ MvPolynomial (Fin (n + 1)) F` of degree `d`,
`dehomogenizeHom P = 0 ↔ P = 0`. -/
theorem dehomogenizeHom_eq_zero_iff_of_isHomogDeg {F : Type} [CommRing F] {n d : Nat}
    {P : MvPolynomial (Fin (n + 1)) F} (hP : IsHomogDeg d P) : dehomogenizeHom P = 0 ↔ P = 0 := by
  classical
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩
  ext e; rw [show (0 : MvPolynomial (Fin (n + 1)) F).coeff e = 0 by simp]
  by_cases he : (e.sum fun _ c => c) = d
  · let proj (m : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun j : Fin n => m j.castSucc) (fun _ _ => Finset.mem_univ _)
    have hmon : ∀ (m : Fin (n + 1) →₀ ℕ) (c : F), dehomogenizeHom (monomial m c) = monomial (proj m) c := by
      intro m c; unfold dehomogenizeHom; rw [aeval_monomial, algebraMap_eq]
      have hprod : (m.prod fun k e_k =>
          (if h : k.val < n then (X ⟨k.val, h⟩ : MvPolynomial (Fin n) F) else 1) ^ e_k) =
          ∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ m j.castSucc := by
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_castSucc]
        have hlast : ¬((Fin.last n).val < n) := by simp
        simp only [hlast, ↓reduceDIte, one_pow, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.castSucc.val < n := j.isLt; simp only [hj, ↓reduceDIte]; rfl
      have hrhs : monomial (proj m) c = C c * ∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ m j.castSucc := by
        rw [monomial_eq, Finsupp.prod_of_support_subset (proj m)
          (Finset.subset_univ (proj m).support) _ (fun _ _ => pow_zero _)]
        congr 1
      rw [hprod, hrhs]
    have hinj : ∀ m ∈ P.support, proj m = proj e → m = e := by
      intro m hm hpe; ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · have hsm : (∑ j : Fin n, m j.castSucc) + m (Fin.last n) = d := by
          rw [← Fin.sum_univ_castSucc]; simpa [Finsupp.sum_fintype] using hP m hm
        have hse : (∑ j : Fin n, e j.castSucc) + e (Fin.last n) = d := by
          rw [← Fin.sum_univ_castSucc]; simpa [Finsupp.sum_fintype] using he
        have hs : (∑ j : Fin n, m j.castSucc) = ∑ j : Fin n, e j.castSucc :=
          Finset.sum_congr rfl fun j _ => by simpa [proj] using congrArg (fun f : Fin n →₀ ℕ => f j) hpe
        omega
      · simpa [proj] using congrArg (fun f : Fin n →₀ ℕ => f j) hpe
    have hcoeff : (dehomogenizeHom P).coeff (proj e) = P.coeff e := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ m ∈ P.support,
          (dehomogenizeHom (monomial m (P.coeff m))).coeff (proj e) = if m = e then P.coeff m else 0 := by
        intro m hm; rw [hmon, coeff_monomial]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (hinj m hm h1)
        · subst h2; exfalso; exact h1 rfl
        · rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hes : e ∈ P.support
      · simp [hes]
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hes]
        intro m hm; split_ifs with hme; · exfalso; exact hes (hme ▸ hm)
        · rfl
    rw [← hcoeff, h0]; simp
  · by_contra hne; exact he (hP e (mem_support_iff.mpr hne))

/-- Width-2 planarity & homogeneity predicate on a `LayeredPolyABP F m 1` (`Corollary 1.5`). -/
def IsPlanarHomogWidth2ABP {F : Type} [CommRing F] {m : Nat} (A : LayeredPolyABP F m 1) : Prop :=
  A.WellFormed ∧ (∀ ℓ ≤ A.depth, A.width ℓ ≤ 2) ∧ (∀ ℓ < A.depth, ∀ e ∈ A.edges ℓ, IsHomogDeg 1 e.weight) ∧
  (∀ ℓ < A.depth,
    ¬((∃ e ∈ A.edges ℓ, e.srcIdx = 0 ∧ e.dstIdx = 1) ∧ (∃ e ∈ A.edges ℓ, e.srcIdx = 1 ∧ e.dstIdx = 0)))

/-- Convert a `Depth2Mat2Circuit F n` into a width-2 homogeneous `LayeredPolyABP F (n + 1) 1`. -/
noncomputable def mat2ToHomogWidth2ABP {F : Type} [CommRing F] {n : Nat}
    (D : Depth2Mat2Circuit F n) (r₀ c₀ : Fin 2) : LayeredPolyABP F (n + 1) 1 where
  depth := D.length; width _ := 2; srcIdx := r₀.val; snkIdx := c₀.val
  edges ℓ := if h : ℓ < D.length then
    let M := D.get ⟨ℓ, h⟩
    [⟨0, 0, homogenizeLinForm (M.entry 0 0)⟩, ⟨0, 1, homogenizeLinForm (M.entry 0 1)⟩,
     ⟨1, 0, homogenizeLinForm (M.entry 1 0)⟩, ⟨1, 1, homogenizeLinForm (M.entry 1 1)⟩] else []
/-- Convert a `Depth2U2Circuit F n` into a **planar** width-2 homogeneous `LayeredPolyABP F (n + 1) 1`. -/
noncomputable def u2ToPlanarHomogWidth2ABP {F : Type} [CommRing F] {n : Nat}
    (D : Depth2U2Circuit F n) (r₀ c₀ : Fin 2) : LayeredPolyABP F (n + 1) 1 where
  depth := D.length; width _ := 2; srcIdx := r₀.val; snkIdx := c₀.val
  edges ℓ := if h : ℓ < D.length then
    let M := D.get ⟨ℓ, h⟩
    [⟨0, 0, homogenizeLinForm M.l1⟩, ⟨0, 1, homogenizeLinForm M.l2⟩, ⟨1, 1, homogenizeLinForm M.l3⟩] else []

-- Controlled one-step `layerVal` recurrence for `mat2ToHomogWidth2ABP`.
private theorem mat2_abp_layerVal_succ {F : Type} [CommRing F] {n : Nat}
    (D : Depth2Mat2Circuit F n) (r₀ c₀ : Fin 2) {k : Nat} (hk : k < D.length) (v : Fin 2) :
    (mat2ToHomogWidth2ABP D r₀ c₀).layerVal (k + 1) v.val =
      (mat2ToHomogWidth2ABP D r₀ c₀).layerVal k 0 * homogenizeLinForm ((D.get ⟨k, hk⟩).entry 0 v) +
      (mat2ToHomogWidth2ABP D r₀ c₀).layerVal k 1 * homogenizeLinForm ((D.get ⟨k, hk⟩).entry 1 v) := by
  have he : (mat2ToHomogWidth2ABP D r₀ c₀).edges k =
      [⟨0, 0, homogenizeLinForm ((D.get ⟨k, hk⟩).entry 0 0)⟩,
       ⟨0, 1, homogenizeLinForm ((D.get ⟨k, hk⟩).entry 0 1)⟩,
       ⟨1, 0, homogenizeLinForm ((D.get ⟨k, hk⟩).entry 1 0)⟩,
       ⟨1, 1, homogenizeLinForm ((D.get ⟨k, hk⟩).entry 1 1)⟩] := by unfold mat2ToHomogWidth2ABP; simp [hk]
  change (((mat2ToHomogWidth2ABP D r₀ c₀).edges k).map fun e =>
    if e.dstIdx = v.val then (mat2ToHomogWidth2ABP D r₀ c₀).layerVal k e.srcIdx * e.weight else 0).sum = _
  rw [he]; fin_cases v <;> simp

-- Controlled one-step `layerVal` recurrence for `u2ToPlanarHomogWidth2ABP`.
private theorem u2_abp_layerVal_succ {F : Type} [CommRing F] {n : Nat}
    (D : Depth2U2Circuit F n) (r₀ c₀ : Fin 2) {k : Nat} (hk : k < D.length) :
    (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal (k + 1) 0 =
      (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k 0 * homogenizeLinForm (D.get ⟨k, hk⟩).l1 ∧
    (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal (k + 1) 1 =
      (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k 0 * homogenizeLinForm (D.get ⟨k, hk⟩).l2 +
      (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k 1 * homogenizeLinForm (D.get ⟨k, hk⟩).l3 := by
  have he : (u2ToPlanarHomogWidth2ABP D r₀ c₀).edges k =
      [⟨0, 0, homogenizeLinForm (D.get ⟨k, hk⟩).l1⟩, ⟨0, 1, homogenizeLinForm (D.get ⟨k, hk⟩).l2⟩,
       ⟨1, 1, homogenizeLinForm (D.get ⟨k, hk⟩).l3⟩] := by unfold u2ToPlanarHomogWidth2ABP; simp [hk]
  refine ⟨?_, ?_⟩
  · change (((u2ToPlanarHomogWidth2ABP D r₀ c₀).edges k).map fun e =>
      if e.dstIdx = 0 then (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k e.srcIdx * e.weight else 0).sum = _
    rw [he]; simp
  · change (((u2ToPlanarHomogWidth2ABP D r₀ c₀).edges k).map fun e =>
      if e.dstIdx = 1 then (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k e.srcIdx * e.weight else 0).sum = _
    rw [he]; simp

/-- `u2ToPlanarHomogWidth2ABP D` computes the exact same `layerVal` at vertices `0` and `1` as
`mat2ToHomogWidth2ABP (u2ToMat2 D)`. -/
theorem u2ToPlanarHomogWidth2ABP_layerVal_eq {F : Type} [CommRing F] {n : Nat}
    (D : Depth2U2Circuit F n) (r₀ c₀ : Fin 2) :
    ∀ (ℓ : Nat), ℓ ≤ D.length → ∀ (v : Fin 2),
      (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal ℓ v.val =
        (mat2ToHomogWidth2ABP (u2ToMat2 D) r₀ c₀).layerVal ℓ v.val := by
  intro ℓ; induction ℓ with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro hk v
      have hk_lt : k < D.length := Nat.lt_of_succ_le hk
      have hk_m2 : k < (u2ToMat2 D).length := by simpa [u2ToMat2] using hk_lt
      have ih0 : (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k 0 =
          (mat2ToHomogWidth2ABP (u2ToMat2 D) r₀ c₀).layerVal k 0 := ih (Nat.le_of_lt hk_lt) 0
      have ih1 : (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal k 1 =
          (mat2ToHomogWidth2ABP (u2ToMat2 D) r₀ c₀).layerVal k 1 := ih (Nat.le_of_lt hk_lt) 1
      rw [mat2_abp_layerVal_succ (u2ToMat2 D) r₀ c₀ hk_m2 v]
      rcases u2_abp_layerVal_succ D r₀ c₀ hk_lt with ⟨hu0, hu1⟩
      have hent : (u2ToMat2 D).get ⟨k, hk_m2⟩ = (D.get ⟨k, hk_lt⟩).toLinearMat2 := by simp [u2ToMat2]
      have hz : homogenizeLinForm (zeroLinForm F n) = 0 := by simp [homogenizeLinForm, zeroLinForm]
      rw [hent]; fin_cases v
      · change (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal (k + 1) 0 = _
        rw [hu0, ih0]; simp [UpperTriangLinearMat2.toLinearMat2, hz]
      · change (u2ToPlanarHomogWidth2ABP D r₀ c₀).layerVal (k + 1) 1 = _
        rw [hu1, ih0, ih1]; simp [UpperTriangLinearMat2.toLinearMat2]

/-- General `M_2(F) →` width-2 homogeneous `LayeredPolyABP F (n + 1) 1` PIT reduction (`Section 2.2`). -/
theorem mat2_to_width2_abp_pit {F : Type} [CommRing F] {n : Nat}
    (D : Depth2Mat2Circuit F n) (r₀ c₀ : Fin 2) :
    (mat2ToHomogWidth2ABP D r₀ c₀).WellFormed ∧
    (∀ ℓ ≤ D.length, (mat2ToHomogWidth2ABP D r₀ c₀).width ℓ ≤ 2) ∧
    ((mat2ToHomogWidth2ABP D r₀ c₀).toMvPoly = 0 ↔ evalM2 D r₀ c₀ = 0) := by
  have hlayer : ∀ (ℓ : Nat), ℓ ≤ D.length → ∀ (v : Fin 2),
      IsHomogDeg ℓ ((mat2ToHomogWidth2ABP D r₀ c₀).layerVal ℓ v.val) ∧
      dehomogenizeHom ((mat2ToHomogWidth2ABP D r₀ c₀).layerVal ℓ v.val) = evalM2 (D.take ℓ) r₀ v := by
    intro ℓ; induction ℓ with
    | zero =>
        intro _ v; change IsHomogDeg 0 (if v.val = r₀.val then 1 else 0) ∧
          dehomogenizeHom (if v.val = r₀.val then 1 else 0) = evalM2 [] r₀ v
        fin_cases r₀ <;> fin_cases v <;> simp [evalM2, (isHomogDeg_zero_and_one 0).1, (isHomogDeg_zero_and_one 0).2]
    | succ k ih =>
        intro hk v; have hk_lt : k < D.length := Nat.lt_of_succ_le hk
        rcases ih (Nat.le_of_lt hk_lt) 0 with ⟨hHom0, hDeh0⟩
        rcases ih (Nat.le_of_lt hk_lt) 1 with ⟨hHom1, hDeh1⟩
        have hDeh0' : dehomogenizeHom ((mat2ToHomogWidth2ABP D r₀ c₀).layerVal k 0) = evalM2 (D.take k) r₀ 0 := hDeh0
        have hDeh1' : dehomogenizeHom ((mat2ToHomogWidth2ABP D r₀ c₀).layerVal k 1) = evalM2 (D.take k) r₀ 1 := hDeh1
        have htake : D.take (k + 1) = D.take k ++ [D.get ⟨k, hk_lt⟩] := List.take_succ_eq_append_getElem hk_lt
        rw [mat2_abp_layerVal_succ D r₀ c₀ hk_lt v]
        refine ⟨IsHomogDeg.add_and_mul.1 (IsHomogDeg.add_and_mul.2 hHom0 (homogenizeLinForm_spec _).2.2)
          (IsHomogDeg.add_and_mul.2 hHom1 (homogenizeLinForm_spec _).2.2), ?_⟩
        rw [map_add, map_mul, map_mul, hDeh0', hDeh1', (homogenizeLinForm_spec _).1, (homogenizeLinForm_spec _).1,
          htake, evalM2_append]
        simp [evalM2, LinearMat2.toPolyMat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨r₀.isLt, c₀.isLt, fun ℓ hℓ e he => ?_⟩, fun _ _ => le_rfl, ?_⟩
  · have hℓ' : ℓ < D.length := hℓ
    have heq : (mat2ToHomogWidth2ABP D r₀ c₀).edges ℓ =
        [⟨0, 0, homogenizeLinForm ((D.get ⟨ℓ, hℓ'⟩).entry 0 0)⟩,
         ⟨0, 1, homogenizeLinForm ((D.get ⟨ℓ, hℓ'⟩).entry 0 1)⟩,
         ⟨1, 0, homogenizeLinForm ((D.get ⟨ℓ, hℓ'⟩).entry 1 0)⟩,
         ⟨1, 1, homogenizeLinForm ((D.get ⟨ℓ, hℓ'⟩).entry 1 1)⟩] := by unfold mat2ToHomogWidth2ABP; simp [hℓ']
    rw [heq] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [mat2ToHomogWidth2ABP], by simp [mat2ToHomogWidth2ABP], (homogenizeLinForm_spec _).2.1⟩
  · rcases hlayer D.length le_rfl c₀ with ⟨hHom, hDeh⟩
    change (mat2ToHomogWidth2ABP D r₀ c₀).layerVal D.length c₀.val = 0 ↔ evalM2 D r₀ c₀ = 0
    rw [← dehomogenizeHom_eq_zero_iff_of_isHomogDeg hHom, hDeh, List.take_length]

/-- **`Corollary 1.5` (`FSTTCS Corollary 4`, `corollary1_5_depth3_to_planar_width2_abp_pit`):**
Every degree-`≤ d` `Depth3Circuit F n s` compiles via `compileDepth3SymDiag true d C` into a
well-formed, homogeneous, planar width-2 `LayeredPolyABP F (n + 1) 1` of depth at most
`s * (if d = 0 then n + 1 else 2 * d + n - 1)` whose output polynomial vanishes iff `C.evalPoly = 0`. -/
theorem corollary1_5_depth3_to_planar_width2_abp_pit {F : Type} [Field F] [DecidableEq F]
    {n s d : Nat} (C : Depth3Circuit F n s) (hdeg : C.DegreeLE d) :
    IsPlanarHomogWidth2ABP (u2ToPlanarHomogWidth2ABP (compileDepth3SymDiag true d C).1 0 1) ∧
    (u2ToPlanarHomogWidth2ABP (compileDepth3SymDiag true d C).1 0 1).depth ≤
      s * (if d = 0 then n + 1 else 2 * d + n - 1) ∧
    ((u2ToPlanarHomogWidth2ABP (compileDepth3SymDiag true d C).1 0 1).toMvPoly = 0 ↔ C.evalPoly = 0) := by
  rcases compileDepth3SymDiag_spec true C hdeg with ⟨hev, hLnz, _, hlen, _⟩
  set D := (compileDepth3SymDiag true d C).1
  have hedges : ∀ {ℓ : Nat} (hℓ : ℓ < D.length), (u2ToPlanarHomogWidth2ABP D 0 1).edges ℓ =
      [⟨0, 0, homogenizeLinForm (D.get ⟨ℓ, hℓ⟩).l1⟩, ⟨0, 1, homogenizeLinForm (D.get ⟨ℓ, hℓ⟩).l2⟩,
       ⟨1, 1, homogenizeLinForm (D.get ⟨ℓ, hℓ⟩).l3⟩] := fun hℓ => by unfold u2ToPlanarHomogWidth2ABP; simp [hℓ]
  refine ⟨⟨⟨by simp [u2ToPlanarHomogWidth2ABP], by simp [u2ToPlanarHomogWidth2ABP], fun ℓ hℓ e he => ?_⟩,
    fun _ _ => le_rfl, fun ℓ hℓ e he => ?_, fun ℓ hℓ ⟨_, ⟨e, he, hs1, hd0⟩⟩ => ?_⟩,
    by simpa [u2ToPlanarHomogWidth2ABP, symDiagGateLen] using hlen, ?_⟩
  · rw [hedges hℓ] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact ⟨by simp [u2ToPlanarHomogWidth2ABP], by simp [u2ToPlanarHomogWidth2ABP], (homogenizeLinForm_spec _).2.1⟩
  · rw [hedges hℓ] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact (homogenizeLinForm_spec _).2.2
  · rw [hedges hℓ] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp at hs1 hd0
  · have hEq : (u2ToPlanarHomogWidth2ABP D 0 1).toMvPoly = (mat2ToHomogWidth2ABP (u2ToMat2 D) 0 1).toMvPoly := by
      unfold LayeredPolyABP.toMvPoly
      have hl : (u2ToMat2 D).length = D.length := by simp [u2ToMat2]
      change (u2ToPlanarHomogWidth2ABP D 0 1).layerVal D.length 1 =
        (mat2ToHomogWidth2ABP (u2ToMat2 D) 0 1).layerVal (u2ToMat2 D).length 1
      rw [hl]; exact u2ToPlanarHomogWidth2ABP_layerVal_eq D 0 1 D.length le_rfl 1
    rw [hEq, (mat2_to_width2_abp_pit (u2ToMat2 D) 0 1).2.2, evalM2_u2ToMat2, hev, mat2_01, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hLnz, fun h => Or.inr h⟩

/-- **`KS07` Deterministic Depth-2 `U_2(F)` PIT Bridge (`u2_pit_via_ks07`):**
Combining `u2ToSingleDepth3` (`Theorem 1.4`) with `Depth3Circuit.ks07_pit_sound_and_complete`, any
`D : Depth2U2Circuit F n` over `[Field F]` is decided identically by `(u2ToSingleDepth3 D).ks07IsZero`. -/
theorem u2_pit_via_ks07 {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (D : Depth2U2Circuit F n) (S : Finset F)
    (cert : RankCert F (n + 2) (D.length + 2)) (hS : D.length + 1 < S.card) :
    (u2ToSingleDepth3 D).ks07IsZero S cert = true ↔ evalU2 D = 0 := by
  rcases theorem1_4_u2_to_depth3_pit D with ⟨hdeg, hiff⟩
  rw [Depth3Circuit.ks07_pit_sound_and_complete (u2ToSingleDepth3 D) S cert (D.length + 1) hdeg hS, hiff]

/-- Concrete prime-field & arbitrary-field Core 1 compilation & errata witnesses verifying
`dim_F U_2(F) = 3`, `[SSS09-E1a]` collapse falsification, and `Theorem 1.4` / `Corollary 1.5`
equivalences across arbitrary fields `F` and prime fields `ZMod p`. -/
theorem sss09_core1_multi_field_witnesses (F : Type) [Field F] [DecidableEq F]
    (p : Nat) [Fact (Nat.Prime p)] :
    (Module.finrank F (upperTriangSubmodule F) = 3 ∧
      Module.finrank (ZMod p) (upperTriangSubmodule (ZMod p)) = 3) ∧
    (∀ C : Depth3Circuit F 2 3, C.DegreeLE 2 →
      (evalU2 (depth3ToZeroTestU2 2 C) = 0 ↔ C.evalPoly = 0) ∧ (depth3ToZeroTestU2 2 C).length ≤ 11) ∧
    (∀ C : Depth3Circuit (ZMod p) 2 3, C.DegreeLE 2 →
      ((u2ToPlanarHomogWidth2ABP (compileDepth3SymDiag true 2 C).1 0 1).toMvPoly = 0 ↔ C.evalPoly = 0) ∧
      (u2ToPlanarHomogWidth2ABP (compileDepth3SymDiag true 2 C).1 0 1).depth ≤ 15) := by
  refine ⟨⟨finrank_upperTriangSubmodule F, finrank_upperTriangSubmodule (ZMod p)⟩, fun C hC => ?_, fun C hC => ?_⟩
  · rcases theorem1_4_depth3_to_u2_pit C hC with ⟨hiff, hlen⟩; exact ⟨hiff, by simpa using hlen⟩
  · rcases corollary1_5_depth3_to_planar_width2_abp_pit C hC with ⟨_, hlen, hiff⟩
    exact ⟨hiff, by simpa using hlen⟩

end PNP.SSS09UpperTriangDepth2PITCore
