/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.ER14CayleyPermABPCore

/-!
# Hardness Reductions, Crossover Refutation, Hadamard-with-ABP, and Circuit Coefficients

This module formalizes Sections 5.1, 5.3, 6, and Appendix C of Christian Engels and
B. V. Raghavendra Rao, *New Algorithms and Hard Instances for Non-Commutative Computation*
(journal version: *On hard instances of non-commutative permanent*,
*Discrete Applied Mathematics* 279:52–65, 2020, `doi:10.1016/j.dam.2019.09.003`,
arXiv:1409.0742v3), cleanly excluding and concretely refuting the falsified planar crossover
construction (`Theorem 5.2`) and repairing the published typographical/combinatorial defects in
`Theorem C.2`, `Corollary 5.1`, `Theorem 6.1`, and `Theorem 6.2`:

1. **Gentry's Product Programs and `S_3 ⊆ GL_2(R)` (Appendix C, `Lemmas C.1–C.2`, `Theorem C.1`):**
   - Constructs the explicit injective homomorphism `gentryS3Hom : Equiv.Perm (Fin 3) →* GL_2(R)`
     over every nontrivial associative ring `R` (`Lemma C.1`), the recursive clause product program
     of exact length `2^d + 2^(d-1) - 2` (`Lemma C.2`), and the CNF product program absorbing the
     rank-1 idempotent `t` into adjacent instructions without increasing variable read counts
     (`Theorem C.1`).

2. **Barber-Pole Reductions, Repaired `Theorem C.2` / `Corollary C.1`, and `Theorem 5.1`:**
   - Formalizes single-block barber-pole matrices (`Definition C.2`) and permuted block barber-pole
     matrices for arbitrary padded product programs, repairing the printed `a_{i,0}` entry typo in
     `Theorem C.2` to `a_{i,1}` and proving a concrete refutation of the literal printed `a_{i,0}`
     matrix on the 1-variable formula `φ = (x_0)` (`0 ≠ 1`).
   - Proves `Theorem 5.1`: a completely constructive, parsimonious reduction from `#2-SAT_3`
     (every clause has `≤ 2` literals and every variable occurs `≤ 3` times) to `cayleyPermMat`
     and `cayleyDetMat` over `Matrix (Fin 2) (Fin 2) R` on directed graphs with strongly connected
     component size bounded by `6` (`HasCompSizeBound 6`).

3. **Concrete Three-Way Refutation of Falsified `Theorem 5.2` (Planar Crossover Gadget):**
   - Refutes the printed planar crossover gadget on a concrete 4-vertex digraph over
     `Matrix (Fin 2) (Fin 2) ℤ`, exhibiting: (i) missing edges `(v, a)` and `(v', b)` in the
     printed weight assignment, (ii) non-commutative Cayley order corruption (`C-perm(G') ≠
     C-perm(G)`) even after moving weights onto `(a, v)` and `(b, v')`, and (iii) cycle-cover
     parity flip (`C-det(G') = 1 ≠ -1 = C-det(G)`) even over commutative `ℤ`.

4. **Symmetric Non-Commutative Polynomials, `Theorem 5.3`, and `Corollaries 5.1–5.2`
   (Section 5.3):**
   - Uses `NCCircuit`, `ncHadamard` (`Definition 5.1`), and the inline Hadamard-with-ABP circuit
     theorem `er14_hadamard_abp_circuit` (from `PNP.ER14CayleyPermABPCore`, yielding an explicit
     circuit of size `≤ C.size * B.totalSize ^ 2 * (2 * B.totalSize + 4) + 3 * B.totalSize ^ 2 + 3`).
   - Proves `Theorem 5.3` (`nc-Sym_{n,n}` to `ncPerm` and commutative permanent), `Corollary 5.1`
     (`snc-Sym_{n,n}` with fixed indexing `x_{σ(i)}` to `ncDet`), and `Corollary 5.2` (rank-1
     variable matrix `A[i,j] = x_j` with `rank ≤ 1` under every specialization).

5. **Non-Commutative Circuit Coefficient Problems (`Theorems 6.1, 6.2, 6.3`):**
   - Proves `Theorem 6.1` (`mcoeff` via contiguous-slice bottom-up DP in `O(d^3 · C.size)` ops).
   - Proves `Theorem 6.2` (`pcf(Y)` via repaired contiguous-slice DP circuit in
     `O(d^3 · C.size + d · n^2)` gates) and gives a concrete refutation of the printed double sum
     at `d = 2, D = 0` (`3 ≠ 1`).
   - Proves `Theorem 6.3` (`pcoeff(C, w)` explicit circuit in `O(d^2 · C.size)` gates).
-/

namespace PNP.ER14HardnessAndCoeffCircuit

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.ER14CayleyPermABPCore

/-! ## Section 1: Gentry's Product Programs and `S_3 ⊆ GL_2(R)` (Appendix C) -/

/-- A single product-program instruction reading Boolean input coordinate `var : Fin m` and
selecting `val0` on `false` or `val1` on `true` (`Definition C.1`). -/
structure ProductInstr (R : Type*) (m : Nat) where
  var : Fin m
  val0 : R
  val1 : R

/-- Evaluate a single instruction on Boolean input `x : Fin m → Bool`. -/
def ProductInstr.eval {R : Type*} {m : Nat} (inst : ProductInstr R m) (x : Fin m → Bool) : R :=
  if x inst.var then inst.val1 else inst.val0

/-- A product program over monoid `R` on `m` Boolean inputs (`Definition C.1`). -/
structure ProductProgram (R : Type*) (m : Nat) where
  init : R
  instrs : List (ProductInstr R m)

/-- Number of instructions in a product program. -/
def ProductProgram.length {R : Type*} {m : Nat} (P : ProductProgram R m) : Nat := P.instrs.length

/-- Evaluate a list of product-program instructions in left-to-right order. -/
def evalInstrList {R : Type*} [Monoid R] {m : Nat}
    (L : List (ProductInstr R m)) (x : Fin m → Bool) : R :=
  (L.map fun inst => inst.eval x).prod

/-- Evaluate a product program on `x : Fin m → Bool`. -/
def ProductProgram.eval {R : Type*} [Monoid R] {m : Nat}
    (P : ProductProgram R m) (x : Fin m → Bool) : R :=
  P.init * evalInstrList P.instrs x

/-- `evalInstrList` distributes over list concatenation. -/
@[simp] theorem evalInstrList_append {R : Type*} [Monoid R] {m : Nat}
    (L₁ L₂ : List (ProductInstr R m)) (x : Fin m → Bool) :
    evalInstrList (L₁ ++ L₂) x = evalInstrList L₁ x * evalInstrList L₂ x := by
  simp [evalInstrList]

/-- `evalInstrList` on a singleton list. -/
@[simp] theorem evalInstrList_singleton {R : Type*} [Monoid R] {m : Nat}
    (inst : ProductInstr R m) (x : Fin m → Bool) :
    evalInstrList [inst] x = inst.eval x := by
  simp [evalInstrList]

/-- `evalInstrList` on the empty list. -/
@[simp] theorem evalInstrList_nil {R : Type*} [Monoid R] {m : Nat} (x : Fin m → Bool) :
    evalInstrList ([] : List (ProductInstr R m)) x = 1 := by
  simp [evalInstrList]

/-- Reverse and invert a list of group-valued product-program instructions. -/
def invertRevInstrs {G : Type*} [Group G] {m : Nat}
    (L : List (ProductInstr G m)) : List (ProductInstr G m) :=
  L.reverse.map fun inst => ⟨inst.var, inst.val0⁻¹, inst.val1⁻¹⟩

/-- Length of `invertRevInstrs L` equals `L.length`. -/
@[simp] theorem invertRevInstrs_length {G : Type*} [Group G] {m : Nat}
    (L : List (ProductInstr G m)) : (invertRevInstrs L).length = L.length := by
  simp [invertRevInstrs]

/-- Evaluating `invertRevInstrs L` yields `(evalInstrList L x)⁻¹`. -/
theorem evalInstrList_invertRevInstrs {G : Type*} [Group G] {m : Nat}
    (L : List (ProductInstr G m)) (x : Fin m → Bool) :
    evalInstrList (invertRevInstrs L) x = (evalInstrList L x)⁻¹ := by
  induction L with
  | nil => simp [invertRevInstrs, evalInstrList]
  | cons inst rest ih =>
      simp only [invertRevInstrs, List.reverse_cons, List.map_append, List.map_singleton,
        evalInstrList_append, evalInstrList_singleton]
      have hrest : evalInstrList (invertRevInstrs rest) x = (evalInstrList rest x)⁻¹ := ih
      simp only [invertRevInstrs] at hrest; rw [hrest]
      have hcons : evalInstrList (inst :: rest) x = inst.eval x * evalInstrList rest x := by simp [evalInstrList]
      rw [hcons, _root_.mul_inv_rev]; congr 1; cases hx : x inst.var <;> simp [ProductInstr.eval, hx]

/-- Map the instruction values of a product program along a monoid homomorphism `f`. -/
def mapInstrList {A B : Type*} {m : Nat} (f : A → B)
    (L : List (ProductInstr A m)) : List (ProductInstr B m) :=
  L.map fun inst => ⟨inst.var, f inst.val0, f inst.val1⟩

/-- Length of `mapInstrList f L` equals `L.length`. -/
@[simp] theorem mapInstrList_length {A B : Type*} {m : Nat} (f : A → B)
    (L : List (ProductInstr A m)) : (mapInstrList f L).length = L.length := by
  simp [mapInstrList]

/-- Mapping instruction values along a monoid homomorphism commutes with `evalInstrList`. -/
theorem evalInstrList_mapHom {A B : Type*} [Monoid A] [Monoid B] {m : Nat}
    (f : A →* B) (L : List (ProductInstr A m)) (x : Fin m → Bool) :
    evalInstrList (mapInstrList f L) x = f (evalInstrList L x) := by
  induction L with
  | nil => simp [mapInstrList, evalInstrList]
  | cons inst rest ih =>
      simp only [mapInstrList, List.map_cons, evalInstrList, List.prod_cons, map_mul] at ih ⊢; rw [ih]; congr 1
      cases hx : x inst.var <;> simp [ProductInstr.eval, hx]

/-- Gentry's order-3 matrix `r = !![0, -1; 1, -1]` in `M_2(R)` (`Lemma C.1`). -/
def matR (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, -1]

/-- Inverse of `matR R`: `r⁻¹ = r² = !![-1, 1; -1, 0]`. -/
def matRInv (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![-1, 1; -1, 0]

/-- Gentry's order-2 swap matrix `s = !![0, 1; 1, 0]` in `M_2(R)` (`Lemma C.1`). -/
def matS (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

/-- Gentry's rank-1 idempotent projector `t = !![1, 0; 0, 0]` in `M_2(R)` (`Theorem C.1`). -/
def matT (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0]

/-- `matR R * matRInv R = 1`. -/
theorem matR_mul_matRInv (R : Type*) [Ring R] : matR R * matRInv R = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matR, matRInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matRInv R * matR R = 1`. -/
theorem matRInv_mul_matR (R : Type*) [Ring R] : matRInv R * matR R = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matR, matRInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matR R * matR R = matRInv R`. -/
theorem matR_sq (R : Type*) [Ring R] : matR R * matR R = matRInv R := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matR, matRInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matS R * matS R = 1`. -/
theorem matS_sq (R : Type*) [Ring R] : matS R * matS R = 1 := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matS R * matR R = matRInv R * matS R`. -/
theorem matS_mul_matR (R : Type*) [Ring R] : matS R * matR R = matRInv R * matS R := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matR, matRInv, matS, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matT R * matT R = matT R`. -/
theorem matT_sq (R : Type*) [Ring R] : matT R * matT R = matT R := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matT R * matR R * matT R = 0`. -/
theorem matT_mul_matR_mul_matT (R : Type*) [Ring R] : matT R * matR R * matT R = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matT, matR, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(0, 0)` entry of `matT R` is `1`. -/
@[simp] theorem matT_apply_00 (R : Type*) [Ring R] : matT R 0 0 = 1 := by simp [matT]

/-- The 3-cycle generator `ρ = (0 1 2)` in `S_3 = Equiv.Perm (Fin 3)`. -/
def s3Cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The transposition generator `s = (0 1)` in `S_3 = Equiv.Perm (Fin 3)`. -/
def s3Swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Explicit 6-element tag indexing `S_3 = Equiv.Perm (Fin 3)` for fast algebraic verification. -/
private inductive S3Tag where
  | e | r | r2 | s | rs | r2s
  deriving DecidableEq

/-- Map `σ : Equiv.Perm (Fin 3)` to its 6-element tag. -/
private def s3Tag (σ : Equiv.Perm (Fin 3)) : S3Tag :=
  match σ 0, σ 1 with
  | 0, 1 => .e
  | 1, 2 => .r
  | 2, 0 => .r2
  | 1, 0 => .s
  | 2, 1 => .rs
  | 0, 2 => .r2s
  | _, _ => .e

/-- Multiplication table on `S3Tag` matching `Equiv.Perm (Fin 3)`. -/
private def s3TagMul : S3Tag → S3Tag → S3Tag
  | .e, y => y
  | x, .e => x
  | .r, .r => .r2 | .r, .r2 => .e | .r, .s => .rs | .r, .rs => .r2s | .r, .r2s => .s
  | .r2, .r => .e | .r2, .r2 => .r | .r2, .s => .r2s | .r2, .rs => .s | .r2, .r2s => .rs
  | .s, .r => .r2s | .s, .r2 => .rs | .s, .s => .e | .s, .rs => .r2 | .s, .r2s => .r
  | .rs, .r => .s | .rs, .r2 => .r2s | .rs, .s => .r | .rs, .rs => .e | .rs, .r2s => .r2
  | .r2s, .r => .rs | .r2s, .r2 => .s | .r2s, .s => .r2 | .r2s, .rs => .r | .r2s, .r2s => .e

/-- Explicit `2 × 2` matrix for each `S3Tag` element over any associative ring `R`. -/
private def s3TagMat (R : Type*) [Ring R] : S3Tag → Matrix (Fin 2) (Fin 2) R
  | .e => 1
  | .r => matR R
  | .r2 => matRInv R
  | .s => matS R
  | .rs => !![-1, 0; -1, 1]
  | .r2s => !![1, -1; 0, -1]

/-- `s3Tag` is multiplicative on `Equiv.Perm (Fin 3)`. -/
private theorem s3Tag_mul : ∀ σ τ : Equiv.Perm (Fin 3), s3Tag (σ * τ) = s3TagMul (s3Tag σ) (s3Tag τ) := by decide

/-- `s3Tag` is injective on `Equiv.Perm (Fin 3)`. -/
private theorem s3Tag_inj : ∀ σ τ : Equiv.Perm (Fin 3), s3Tag σ = s3Tag τ → σ = τ := by decide

/-- `s3TagMat R` respects `s3TagMul` over every associative ring `R`. -/
private theorem s3TagMat_mul (R : Type*) [Ring R] (a b : S3Tag) :
    s3TagMat R (s3TagMul a b) = s3TagMat R a * s3TagMat R b := by
  have hrs : matR R * matS R = s3TagMat R .rs := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [matR, matS, s3TagMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hr2s : matRInv R * matS R = s3TagMat R .r2s := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [matRInv, matS, s3TagMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hr2 : matRInv R * matRInv R = matR R := by rw [← matR_sq, mul_assoc, matR_sq, matR_mul_matRInv, mul_one]
  have hsr2 : matS R * matRInv R = matR R * matS R := by
    rw [← matR_sq, ← mul_assoc, matS_mul_matR, mul_assoc, matS_mul_matR, ← mul_assoc, hr2]
  cases a <;> cases b
  all_goals
    simp only [s3TagMul]
    try simp only [← hrs]
    try simp only [← hr2s]
    simp only [s3TagMat, one_mul, mul_one]
  all_goals first
    | rfl
    | exact (matR_sq R).symm
    | exact (matR_mul_matRInv R).symm
    | exact (matRInv_mul_matR R).symm
    | exact (matS_sq R).symm
    | exact (matS_mul_matR R).symm
    | exact hsr2.symm
    | exact hr2.symm
    | (rw [← mul_assoc, matR_sq])
    | (rw [← mul_assoc, matR_mul_matRInv, one_mul])
    | (rw [← mul_assoc, matRInv_mul_matR, one_mul])
    | (rw [← mul_assoc, hr2])
    | (rw [← mul_assoc, matS_mul_matR, mul_assoc, matS_sq, mul_one])
    | (rw [← mul_assoc, hsr2, mul_assoc, matS_sq, mul_one])
    | (rw [mul_assoc, matS_mul_matR, ← mul_assoc, matR_mul_matRInv, one_mul])
    | (rw [mul_assoc, hsr2, ← mul_assoc, matR_sq])
    | (rw [mul_assoc, matS_sq, mul_one])
    | (rw [mul_assoc, ← mul_assoc (matS R), matS_mul_matR, mul_assoc, matS_sq, mul_one, matR_mul_matRInv])
    | (rw [mul_assoc, ← mul_assoc (matS R), hsr2, mul_assoc, matS_sq, mul_one, matR_sq])
    | (rw [mul_assoc, matS_mul_matR, ← mul_assoc, hr2])
    | (rw [mul_assoc, hsr2, ← mul_assoc, matRInv_mul_matR, one_mul])
    | (rw [mul_assoc, ← mul_assoc (matS R), matS_mul_matR, mul_assoc, matS_sq, mul_one, hr2])
    | (rw [mul_assoc, ← mul_assoc (matS R), hsr2, mul_assoc, matS_sq, mul_one, matRInv_mul_matR])

/-- `s3TagMat R` is injective over every nontrivial associative ring `R` (any characteristic). -/
private theorem s3TagMat_inj (R : Type*) [Ring R] [Nontrivial R] (a b : S3Tag)
    (h : s3TagMat R a = s3TagMat R b) : a = b := by
  have e00 := congrFun (congrFun h 0) 0; have e01 := congrFun (congrFun h 0) 1; have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  cases a <;> cases b <;> simp [s3TagMat, matR, matRInv, matS] at e00 e01 e10 e11
  all_goals rfl

/-- Explicit matrix representation `S_3 → M_2(R)` sending `s3Cycle ↦ matR R` and
`s3Swap ↦ matS R`. -/
def gentryS3Mat (R : Type*) [Ring R] (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) R := s3TagMat R (s3Tag σ)

/-- `gentryS3Mat R 1 = 1`. -/
@[simp] theorem gentryS3Mat_one (R : Type*) [Ring R] : gentryS3Mat R 1 = 1 := rfl

/-- `gentryS3Mat R s3Cycle = matR R`. -/
@[simp] theorem gentryS3Mat_s3Cycle (R : Type*) [Ring R] : gentryS3Mat R s3Cycle = matR R := by
  have ht : s3Tag s3Cycle = .r := by decide
  simp [gentryS3Mat, ht, s3TagMat]

/-- `gentryS3Mat R s3Swap = matS R`. -/
@[simp] theorem gentryS3Mat_s3Swap (R : Type*) [Ring R] : gentryS3Mat R s3Swap = matS R := by
  have ht : s3Tag s3Swap = .s := by decide
  simp [gentryS3Mat, ht, s3TagMat]

/-- `gentryS3Mat R` is multiplicative on `Equiv.Perm (Fin 3)` over every associative ring `R`. -/
theorem gentryS3Mat_mul (R : Type*) [Ring R] (σ τ : Equiv.Perm (Fin 3)) :
    gentryS3Mat R (σ * τ) = gentryS3Mat R σ * gentryS3Mat R τ := by
  simp only [gentryS3Mat, s3Tag_mul, s3TagMat_mul]

/-- Monoid homomorphism `S_3 →* M_2(R)` realizing Gentry's representation. -/
def gentryS3MonoidHom (R : Type*) [Ring R] :
    Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) R where
  toFun := gentryS3Mat R
  map_one' := gentryS3Mat_one R
  map_mul' := gentryS3Mat_mul R

/-- Group homomorphism `S_3 →* (M_2(R))ˣ` into the unit group `GL_2(R)` (`Lemma C.1`). -/
def gentryS3Hom (R : Type*) [Ring R] :
    Equiv.Perm (Fin 3) →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun σ :=
    { val := gentryS3Mat R σ
      inv := gentryS3Mat R σ⁻¹
      val_inv := by rw [← gentryS3Mat_mul, mul_inv_cancel, gentryS3Mat_one]
      inv_val := by rw [← gentryS3Mat_mul, inv_mul_cancel, gentryS3Mat_one] }
  map_one' := Units.ext (gentryS3Mat_one R)
  map_mul' σ τ := Units.ext (gentryS3Mat_mul R σ τ)

/-- **Lemma C.1 (`er14_lemmaC1_gentry_s3_subgroup`):**
Over every nontrivial associative ring `R` (of any characteristic, including characteristic `2`),
`gentryS3Hom R : Equiv.Perm (Fin 3) →* (Matrix (Fin 2) (Fin 2) R)ˣ` is an injective group
homomorphism sending `(0 1 2)` to `matR R` and `(0 1)` to `matS R`. -/
theorem er14_lemmaC1_gentry_s3_subgroup (R : Type*) [Ring R] [Nontrivial R] :
    Function.Injective (gentryS3Hom R) ∧
    (gentryS3Hom R s3Cycle : Matrix (Fin 2) (Fin 2) R) = matR R ∧
    (gentryS3Hom R s3Swap : Matrix (Fin 2) (Fin 2) R) = matS R := by
  refine ⟨fun σ τ h => s3Tag_inj σ τ (s3TagMat_inj R _ _ (congrArg Units.val h)),
    gentryS3Mat_s3Cycle R, gentryS3Mat_s3Swap R⟩

/-- A Boolean literal over `m` variables (`pos = true` for `x_v`, `pos = false` for `¬x_v`). -/
structure BoolLit (m : Nat) where
  var : Fin m
  pos : Bool
  deriving DecidableEq

/-- Evaluate a Boolean literal on assignment `x : Fin m → Bool`. -/
def BoolLit.eval {m : Nat} (l : BoolLit m) (x : Fin m → Bool) : Bool := if l.pos then x l.var else !(x l.var)

/-- A disjunctive clause represented as a list of literals. -/
abbrev BoolClause (m : Nat) := List (BoolLit m)

/-- Evaluate a clause as the disjunction of its literals. -/
def BoolClause.sat {m : Nat} (c : BoolClause m) (x : Fin m → Bool) : Bool := c.any fun l => l.eval x

/-- A CNF formula represented as a list of clauses. -/
abbrev BoolCNF (m : Nat) := List (BoolClause m)

/-- Evaluate a CNF formula as the conjunction of its clauses. -/
def BoolCNF.sat {m : Nat} (φ : BoolCNF m) (x : Fin m → Bool) : Bool := φ.all fun c => c.sat x

/-- Exact satisfying-assignment count `#SAT(φ)`. -/
def satCount (m : Nat) (φ : BoolCNF m) : Nat := (Finset.univ.filter fun x : Fin m → Bool => φ.sat x = true).card

/-- Number of literal occurrences of variable `v` in a clause. -/
def clauseVarOcc {m : Nat} (c : BoolClause m) (v : Fin m) : Nat := c.countP fun l => decide (l.var = v)

/-- Number of literal occurrences of variable `v` across a CNF formula. -/
def cnfVarOcc {m : Nat} (φ : BoolCNF m) (v : Fin m) : Nat := (φ.map fun c => clauseVarOcc c v).sum

/-- Number of instructions in `L` reading variable `v`. -/
def instrVarCount {R : Type*} {m : Nat} (L : List (ProductInstr R m)) (v : Fin m) : Nat :=
  L.countP fun inst => decide (inst.var = v)

/-- `instrVarCount` is additive under concatenation. -/
@[simp] theorem instrVarCount_append {R : Type*} {m : Nat}
    (L₁ L₂ : List (ProductInstr R m)) (v : Fin m) :
    instrVarCount (L₁ ++ L₂) v = instrVarCount L₁ v + instrVarCount L₂ v := by
  simp [instrVarCount]

/-- `instrVarCount` is invariant under `invertRevInstrs`. -/
@[simp] theorem instrVarCount_invertRevInstrs {G : Type*} [Group G] {m : Nat}
    (L : List (ProductInstr G m)) (v : Fin m) :
    instrVarCount (invertRevInstrs L) v = instrVarCount L v := by
  simp [instrVarCount, invertRevInstrs, List.countP_map, List.countP_reverse, Function.comp_def]

/-- `instrVarCount` is invariant under `mapInstrList`. -/
@[simp] theorem instrVarCount_mapInstrList {A B : Type*} {m : Nat} (f : A → B)
    (L : List (ProductInstr A m)) (v : Fin m) :
    instrVarCount (mapInstrList f L) v = instrVarCount L v := by
  simp [instrVarCount, mapInstrList, List.countP_map, Function.comp_def]

/-- A `#2-SAT_3` instance: every clause has length `1` or `2`, and every variable occurs at most
`3` times across all clauses. -/
def Is2CNF3 {m : Nat} (φ : BoolCNF m) : Prop :=
  (∀ c ∈ φ, c.length = 1 ∨ c.length = 2) ∧ (∀ v : Fin m, cnfVarOcc φ v ≤ 3)

/-- Single instruction emitting `whenTrue` if literal `l` is satisfied and `whenFalse` otherwise. -/
def litInstr {R : Type*} {m : Nat} (l : BoolLit m) (whenTrue whenFalse : R) : ProductInstr R m :=
  if l.pos then ⟨l.var, whenFalse, whenTrue⟩ else ⟨l.var, whenTrue, whenFalse⟩

/-- Evaluation of `litInstr`. -/
theorem litInstr_eval {R : Type*} {m : Nat} (l : BoolLit m) (whenTrue whenFalse : R)
    (x : Fin m → Bool) :
    (litInstr l whenTrue whenFalse).eval x = if l.eval x then whenTrue else whenFalse := by
  cases hp : l.pos <;> cases hx : x l.var <;>
    simp [litInstr, BoolLit.eval, ProductInstr.eval, hp, hx]

/-- Variable read by `litInstr l`. -/
@[simp] theorem litInstr_var {R : Type*} {m : Nat} (l : BoolLit m) (whenTrue whenFalse : R) :
    (litInstr l whenTrue whenFalse).var = l.var := by
  cases hp : l.pos <;> simp [litInstr, hp]

/-- Recursive `S_3` product-program instruction list computing a clause disjunction (`Lemma C.2`). -/
def clauseS3Instrs {m : Nat} : BoolClause m → List (ProductInstr (Equiv.Perm (Fin 3)) m)
  | [] => []
  | [l] => [litInstr l 1 s3Cycle]
  | l :: l₂ :: rest =>
      let sub := clauseS3Instrs (l₂ :: rest)
      [litInstr l 1 s3Swap] ++ sub ++ [litInstr l 1 s3Swap] ++ invertRevInstrs sub

/-- Exact length formula for `clauseS3Instrs`: `2^d + 2^(d - 1) - 2` for every nonempty clause of
length `d ≥ 1` (`Lemma C.2`). -/
theorem clauseS3Instrs_length {m : Nat} :
    ∀ c : BoolClause m, c ≠ [] → (clauseS3Instrs c).length = 2 ^ c.length + 2 ^ (c.length - 1) - 2
  | [], h => absurd rfl h
  | [_], _ => by simp [clauseS3Instrs]
  | _ :: l₂ :: rest, _ => by
      have ih := clauseS3Instrs_length (l₂ :: rest) (List.cons_ne_nil _ _)
      simp only [clauseS3Instrs, List.length_append, invertRevInstrs_length, ih, List.length_cons, List.length_nil]
      have hpos : 2 ≤ 2 ^ (rest.length + 1) + 2 ^ rest.length := by
        have h1 : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_two_pow
        omega
      have hsub1 : rest.length + 1 - 1 = rest.length := by omega
      have hsub2 : rest.length + 1 + 1 - 1 = rest.length + 1 := by omega
      rw [hsub1, hsub2, pow_succ, pow_succ]; omega

/-- Exact evaluation of `clauseS3Instrs`: outputs `1 ∈ S_3` if `c.sat x = true`, and `s3Cycle`
otherwise (`Lemma C.2`). -/
theorem evalInstrList_clauseS3Instrs {m : Nat} :
    ∀ (c : BoolClause m) (_hc : c ≠ []) (x : Fin m → Bool),
      evalInstrList (clauseS3Instrs c) x = if c.sat x then 1 else s3Cycle
  | [], hc, _ => absurd rfl hc
  | [l], _, x => by
      simp only [clauseS3Instrs, evalInstrList_singleton, litInstr_eval, BoolClause.sat,
        List.any_cons, List.any_nil, Bool.or_false]
  | l :: l₂ :: rest, _, x => by
      have ih := evalInstrList_clauseS3Instrs (l₂ :: rest) (List.cons_ne_nil _ _) x
      simp only [clauseS3Instrs, evalInstrList_append, evalInstrList_singleton,
        evalInstrList_invertRevInstrs, litInstr_eval, ih, BoolClause.sat, List.any_cons]
      by_cases hl : l.eval x = true <;> by_cases hrest : (l₂.eval x || rest.any fun l => l.eval x) = true
      · simp only [hl, hrest, ↓reduceIte, Bool.true_or, one_mul, inv_one]
      · simp only [hl, hrest, ↓reduceIte, Bool.true_or, one_mul, mul_one, mul_inv_cancel]
      · simp only [hl, hrest, ↓reduceIte, Bool.false_or, inv_one, mul_one]; decide
      · have hlf : l.eval x = false := Bool.eq_false_iff.mpr hl
        have hrf : (l₂.eval x || rest.any fun l => l.eval x) = false := Bool.eq_false_iff.mpr hrest
        simp only [hlf, hrf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]; decide

/-- For every clause of length `1` or `2`, `clauseS3Instrs c` reads every variable `v` at most
`2 * clauseVarOcc c v` times. -/
theorem clauseS3Instrs_varCount_le_two_mul {m : Nat} (c : BoolClause m)
    (hlen : c.length = 1 ∨ c.length = 2) (v : Fin m) :
    instrVarCount (clauseS3Instrs c) v ≤ 2 * clauseVarOcc c v := by
  rcases c with _ | ⟨l₁, rest⟩
  · simp at hlen
  · rcases rest with _ | ⟨l₂, rest2⟩
    · simp only [clauseS3Instrs, instrVarCount, clauseVarOcc, List.countP_cons, List.countP_nil,
        litInstr_var]
      split_ifs <;> omega
    · rcases rest2 with _ | ⟨_, _⟩
      · rw [clauseS3Instrs, instrVarCount_append, instrVarCount_append, instrVarCount_append,
          instrVarCount_invertRevInstrs]
        simp only [clauseS3Instrs, instrVarCount, clauseVarOcc, List.countP_cons, List.countP_nil, litInstr_var]
        split_ifs <;> omega
      · simp at hlen

/-- **Lemma C.2 (`er14_lemmaC2_clause_product_program`):**
Over every associative ring `R`, every nonempty clause `c` of length `d` admits a product program
over `M_2(R)` of exact length `2^d + 2^(d - 1) - 2` outputting `1` if `c` is satisfied and
`matR R` otherwise. -/
theorem er14_lemmaC2_clause_product_program (R : Type*) [Ring R] {m : Nat}
    (c : BoolClause m) (hc : c ≠ []) :
    ∃ P : ProductProgram (Matrix (Fin 2) (Fin 2) R) m,
      P.length = 2 ^ c.length + 2 ^ (c.length - 1) - 2 ∧
      ∀ x : Fin m → Bool, P.eval x = if c.sat x then 1 else matR R := by
  refine ⟨⟨1, mapInstrList (gentryS3MonoidHom R) (clauseS3Instrs c)⟩, ?_, fun x => ?_⟩
  · simp [ProductProgram.length, clauseS3Instrs_length c hc]
  · simp only [ProductProgram.eval, one_mul, evalInstrList_mapHom,
      evalInstrList_clauseS3Instrs c hc x]
    split_ifs
    · exact gentryS3Mat_one R
    · exact gentryS3Mat_s3Cycle R

/-- Left-multiply the first instruction of a list by a constant `M` (preserves length & vars). -/
def leftMulFirst {A : Type*} [Mul A] {m : Nat} (M : A) :
    List (ProductInstr A m) → List (ProductInstr A m)
  | [] => []
  | inst :: rest => ⟨inst.var, M * inst.val0, M * inst.val1⟩ :: rest

/-- Right-multiply the last instruction of a list by a constant `M` (preserves length & vars). -/
def rightMulLast {A : Type*} [Mul A] {m : Nat} (M : A) :
    List (ProductInstr A m) → List (ProductInstr A m)
  | [] => []
  | [inst] => [⟨inst.var, inst.val0 * M, inst.val1 * M⟩]
  | inst :: next :: rest => inst :: rightMulLast M (next :: rest)

/-- `leftMulFirst` preserves length. -/
@[simp] theorem leftMulFirst_length {A : Type*} [Mul A] {m : Nat} (M : A)
    (L : List (ProductInstr A m)) : (leftMulFirst M L).length = L.length := by
  cases L <;> simp [leftMulFirst]

/-- `rightMulLast` preserves length. -/
@[simp] theorem rightMulLast_length {A : Type*} [Mul A] {m : Nat} (M : A) :
    ∀ L : List (ProductInstr A m), (rightMulLast M L).length = L.length
  | [] => rfl
  | [_] => rfl
  | _ :: next :: rest => by simp only [rightMulLast, List.length_cons, rightMulLast_length M (next :: rest)]

/-- `leftMulFirst` preserves variable counts. -/
@[simp] theorem instrVarCount_leftMulFirst {A : Type*} [Mul A] {m : Nat} (M : A)
    (L : List (ProductInstr A m)) (v : Fin m) :
    instrVarCount (leftMulFirst M L) v = instrVarCount L v := by
  cases L <;> simp [leftMulFirst, instrVarCount, List.countP_cons]

/-- `rightMulLast` preserves variable counts. -/
@[simp] theorem instrVarCount_rightMulLast {A : Type*} [Mul A] {m : Nat} (M : A) :
    ∀ (L : List (ProductInstr A m)) (v : Fin m), instrVarCount (rightMulLast M L) v = instrVarCount L v
  | [], _ => rfl
  | [_], _ => rfl
  | inst :: next :: rest, v => by
      have ih := instrVarCount_rightMulLast M (next :: rest) v
      simp only [rightMulLast, instrVarCount, List.countP_cons] at ih ⊢; rw [ih]

/-- Evaluating `leftMulFirst M L` on a nonempty list left-multiplies the product by `M`. -/
theorem evalInstrList_leftMulFirst {A : Type*} [Monoid A] {m : Nat} (M : A) :
    ∀ (L : List (ProductInstr A m)) (_hL : L ≠ []) (x : Fin m → Bool),
      evalInstrList (leftMulFirst M L) x = M * evalInstrList L x
  | [], hL, _ => absurd rfl hL
  | inst :: rest, _, x => by
      simp only [leftMulFirst, evalInstrList, List.map_cons, List.prod_cons]; rw [← mul_assoc]; congr 1
      cases hx : x inst.var <;> simp [ProductInstr.eval, hx]

/-- Evaluating `rightMulLast M L` on a nonempty list right-multiplies the product by `M`. -/
theorem evalInstrList_rightMulLast {A : Type*} [Monoid A] {m : Nat} (M : A) :
    ∀ (L : List (ProductInstr A m)) (_hL : L ≠ []) (x : Fin m → Bool),
      evalInstrList (rightMulLast M L) x = evalInstrList L x * M
  | [], hL, _ => absurd rfl hL
  | [inst], _, x => by
      simp only [rightMulLast, evalInstrList, List.map_singleton, List.prod_singleton]
      cases hx : x inst.var <;> simp [ProductInstr.eval, hx]
  | inst :: next :: rest, _, x => by
      have ih := evalInstrList_rightMulLast M (next :: rest) (List.cons_ne_nil _ _) x
      simp only [rightMulLast, evalInstrList, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]; simp only [mul_assoc]

/-- Clause matrix instructions left-multiplied by `matT R` (absorbing `t` with zero overhead). -/
def clauseTMatInstrs (R : Type*) [Ring R] {m : Nat} (c : BoolClause m) :
    List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m) :=
  leftMulFirst (matT R) (mapInstrList (gentryS3MonoidHom R) (clauseS3Instrs c))

/-- CNF product-program instructions absorbing all `matT R` projectors into adjacent clause
instructions (`Theorem C.1`). -/
def cnfMatInstrs (R : Type*) [Ring R] {m : Nat} (φ : BoolCNF m) :
    List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m) :=
  rightMulLast (matT R) (φ.flatMap (clauseTMatInstrs R))

/-- Exact length of `cnfMatInstrs R φ`. -/
theorem cnfMatInstrs_length (R : Type*) [Ring R] {m : Nat} (φ : BoolCNF m)
    (hne : ∀ c ∈ φ, c ≠ []) :
    (cnfMatInstrs R φ).length = (φ.map fun c => 2 ^ c.length + 2 ^ (c.length - 1) - 2).sum := by
  simp only [cnfMatInstrs, rightMulLast_length, List.length_flatMap]; congr 1; apply List.map_congr_left
  intro c hc; simp [clauseTMatInstrs, clauseS3Instrs_length c (hne c hc)]

/-- Helper: multiplying `matT R` on the right of `φ.flatMap (clauseTMatInstrs R)` yields `matT R`
iff `φ.sat x = true`, and `0` otherwise. -/
private theorem evalInstrList_flatMap_clauseTMat_mul_T (R : Type*) [Ring R] {m : Nat} :
    ∀ (φ : BoolCNF m) (_hne : ∀ c ∈ φ, c ≠ []) (x : Fin m → Bool),
      evalInstrList (φ.flatMap (clauseTMatInstrs R)) x * matT R = if φ.sat x then matT R else 0
  | [], _, _ => by simp [BoolCNF.sat]
  | c :: rest, hne, x => by
      have hc : c ≠ [] := hne c List.mem_cons_self
      have hrest : ∀ c' ∈ rest, c' ≠ [] := fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
      have ih := evalInstrList_flatMap_clauseTMat_mul_T R rest hrest x
      have hc_ne : mapInstrList (gentryS3MonoidHom R) (clauseS3Instrs c) ≠ [] := by
        intro hemp; have hlen := congrArg List.length hemp
        rw [mapInstrList_length, clauseS3Instrs_length c hc] at hlen
        have hpos : 1 ≤ c.length := List.length_pos_of_ne_nil hc
        have h1 : 2 ≤ 2 ^ c.length := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ c.length := Nat.pow_le_pow_right (by omega) hpos
        have h2 : 1 ≤ 2 ^ (c.length - 1) := Nat.one_le_two_pow; simp at hlen; omega
      have hc_eval :
          evalInstrList (clauseTMatInstrs R c) x = matT R * (if c.sat x then 1 else matR R) := by
        rw [clauseTMatInstrs, evalInstrList_leftMulFirst _ _ hc_ne, evalInstrList_mapHom,
          evalInstrList_clauseS3Instrs c hc x]
        split_ifs
        · rw [map_one]
        · exact congrArg (matT R * ·) (gentryS3Mat_s3Cycle R)
      simp only [List.flatMap_cons, evalInstrList_append, mul_assoc, ih, hc_eval, BoolCNF.sat, List.all_cons]
      by_cases hcs : c.sat x = true <;> by_cases hrs : (rest.all fun c => c.sat x) = true
      · simp [hcs, hrs, matT_sq]
      · have hrf : (rest.all fun c => c.sat x) = false := Bool.eq_false_iff.mpr hrs; simp [hcs, hrf]
      · have hcf : c.sat x = false := Bool.eq_false_iff.mpr hcs; simp [hcf, hrs, ← mul_assoc, matT_mul_matR_mul_matT]
      · have hcf : c.sat x = false := Bool.eq_false_iff.mpr hcs
        have hrf : (rest.all fun c => c.sat x) = false := Bool.eq_false_iff.mpr hrs; simp [hcf, hrf]

/-- **Theorem C.1 (`er14_thmC1_cnf_product_program`):**
Over every associative ring `R`, every nonempty CNF formula `φ` of nonempty clauses admits a
product program over `M_2(R)` of exact length `∑_{c ∈ φ} (2^{|c|} + 2^{|c| - 1} - 2)` outputting
`matT R` on satisfying assignments and `0` on unsatisfying assignments, with every variable read
at most `2 * cnfVarOcc φ v` times when all clauses have length `≤ 2`. -/
theorem er14_thmC1_cnf_product_program (R : Type*) [Ring R] {m : Nat}
    (φ : BoolCNF m) (hφ : φ ≠ []) (hne : ∀ c ∈ φ, c ≠ []) :
    let P : ProductProgram (Matrix (Fin 2) (Fin 2) R) m := ⟨1, cnfMatInstrs R φ⟩
    P.length = (φ.map fun c => 2 ^ c.length + 2 ^ (c.length - 1) - 2).sum ∧
    (∀ x : Fin m → Bool, P.eval x = if φ.sat x then matT R else 0) ∧
    (∀ v : Fin m, (∀ c ∈ φ, c.length = 1 ∨ c.length = 2) → instrVarCount P.instrs v ≤ 2 * cnfVarOcc φ v) := by
  intro P
  have hflat_ne : φ.flatMap (clauseTMatInstrs R) ≠ [] := by
    rcases φ with _ | ⟨c, rest⟩
    · exact absurd rfl hφ
    · intro hemp
      have hc := hne c List.mem_cons_self; have hlen := congrArg List.length hemp
      simp only [List.flatMap_cons, List.length_append, clauseTMatInstrs, leftMulFirst_length,
        mapInstrList_length, clauseS3Instrs_length c hc, List.length_nil] at hlen
      have hpos : 1 ≤ c.length := List.length_pos_of_ne_nil hc
      have h1 : 2 ≤ 2 ^ c.length := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ c.length := Nat.pow_le_pow_right (by omega) hpos
      have h2 : 1 ≤ 2 ^ (c.length - 1) := Nat.one_le_two_pow; omega
  refine ⟨cnfMatInstrs_length R φ hne, fun x => ?_, fun v h2 => ?_⟩
  · simp only [P, ProductProgram.eval, one_mul, cnfMatInstrs]
    rw [evalInstrList_rightMulLast (matT R) _ hflat_ne x]; exact evalInstrList_flatMap_clauseTMat_mul_T R φ hne x
  · simp only [P, cnfMatInstrs, instrVarCount_rightMulLast]
    clear hφ hne hflat_ne
    induction φ with
    | nil => simp [instrVarCount, cnfVarOcc]
    | cons c rest ih =>
        simp only [List.flatMap_cons, instrVarCount_append, cnfVarOcc, List.map_cons, List.sum_cons]
        have h1 : instrVarCount (clauseTMatInstrs R c) v ≤ 2 * clauseVarOcc c v := by
          simp only [clauseTMatInstrs, instrVarCount_leftMulFirst, instrVarCount_mapInstrList]
          exact clauseS3Instrs_varCount_le_two_mul c (h2 c List.mem_cons_self) v
        have h2' := ih fun c' hc' => h2 c' (List.mem_cons_of_mem c hc'); simp only [cnfVarOcc] at h2'; omega

/-! ## Section 2: Barber-Pole Matrices, Repaired `Theorem C.2` & `Cor C.1`, and `Theorem 5.1` -/

/-- Cyclic shift permutation `i ↦ (i + 1) mod n` on `Fin n`. -/
def finCycleShift (n : Nat) : Equiv.Perm (Fin n) :=
  if hn : n = 0 then 1
  else
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
      invFun := fun i => ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only; have hi := i.isLt
        by_cases hlast : i.val + 1 = n
        · simp only [hlast, Nat.mod_self, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have hlt : i.val + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hsum : i.val + 1 + (n - 1) = n + i.val := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        apply Fin.ext; dsimp only; have hi := i.isLt
        by_cases h0 : i.val = 0
        · simp only [h0, zero_add]
          rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          have hsum : n - 1 + 1 = n := by omega
          rw [hsum, Nat.mod_self]
        · have hsum : i.val + (n - 1) = n + (i.val - 1) := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
          have hsum2 : i.val - 1 + 1 = i.val := by omega
          rw [hsum2, Nat.mod_eq_of_lt hi] }

/-- Action of `finCycleShift n` for `n ≥ 1`. -/
theorem finCycleShift_apply {n : Nat} (hn : 0 < n) (i : Fin n) :
    (finCycleShift n i).val = (i.val + 1) % n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn; simp [finCycleShift, hne]

/-- For `n ≥ 2`, `finCycleShift n` has no fixed points. -/
theorem finCycleShift_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    finCycleShift n i ≠ i := by
  intro heq; have hv := congrArg Fin.val heq
  rw [finCycleShift_apply (by omega)] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Helper: sign of `finCycleShift (k + 1)` equals `(-1 : ℤˣ) ^ k`. -/
theorem sign_finCycleShift : ∀ k : Nat, Equiv.Perm.sign (finCycleShift (k + 1)) = (-1 : ℤˣ) ^ k
  | 0 => by
      have heq : finCycleShift 1 = 1 := by ext i; fin_cases i; simp [finCycleShift]
      rw [heq]; simp
  | k + 1 => by
      have hdecomp : finCycleShift (k + 2) =
          Equiv.swap (0 : Fin (k + 2)) ⟨k + 1, by omega⟩ *
            Equiv.Perm.viaFintypeEmbedding (finCycleShift (k + 1)) Fin.castSuccEmb := by
        ext i; have hi := i.isLt; rw [Equiv.Perm.mul_apply]
        by_cases hlast : i.val = k + 1
        · have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hlast
          rw [hi_eq]
          have hnot : (⟨k + 1, by omega⟩ : Fin (k + 2)) ∉ Set.range Fin.castSuccEmb := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp only [Fin.castSuccEmb_apply, Fin.val_castSucc] at this
            omega
          rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot, Equiv.swap_apply_right,
            finCycleShift_apply (by omega)]
          simp
        · have hjlt : i.val < k + 1 := by omega
          let j : Fin (k + 1) := ⟨i.val, hjlt⟩
          have hi_eq : i = Fin.castSuccEmb j := Fin.ext rfl; rw [hi_eq, Equiv.Perm.viaFintypeEmbedding_apply_image]
          by_cases hprev : i.val = k
          · have hshift : finCycleShift (k + 1) j = 0 := by
              apply Fin.ext
              rw [finCycleShift_apply (by omega)]
              simp [j, hprev]
            rw [hshift]; have h0eq : Fin.castSuccEmb (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := Fin.ext rfl
            rw [h0eq, Equiv.swap_apply_left, finCycleShift_apply (by omega)]
            simp [j, hprev, Nat.mod_eq_of_lt (by omega : k + 1 < k + 2)]
          · have hshift : (finCycleShift (k + 1) j).val = i.val + 1 := by
              rw [finCycleShift_apply (by omega)]
              have hjv : j.val = i.val := rfl
              rw [hjv]; exact Nat.mod_eq_of_lt (by omega : i.val + 1 < k + 1)
            have hne0 : Fin.castSuccEmb (finCycleShift (k + 1) j) ≠ (0 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h
              simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, hshift, Fin.val_zero] at this; omega
            have hneLast : Fin.castSuccEmb (finCycleShift (k + 1) j) ≠ ⟨k + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, hshift] at this
              omega
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hneLast, finCycleShift_apply (by omega)]
            simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, j, hshift]
            exact Nat.mod_eq_of_lt (by omega : i.val + 1 < k + 2)
      rw [hdecomp, map_mul, Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; simp at this),
        Equiv.Perm.viaFintypeEmbedding_sign, sign_finCycleShift k, pow_succ']

/-- Single-block barber-pole matrix (`Definition C.2`): diagonal entries `α i`, cyclic superdiagonal
entries `β i` at `(i, finCycleShift n i)`, and `0` elsewhere. -/
def barberPoleMatrix {R : Type*} [Zero R] {n : Nat} (α β : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if j = i then α i
    else if j = finCycleShift n i then β i
    else 0

/-- Support digraph of `barberPoleMatrix`: self-loops plus the single cycle `i → finCycleShift n i`. -/
def barberPoleGraph (n : Nat) : DiGraph n where
  adj i j := decide (j = i ∨ j = finCycleShift n i)

/-- `barberPoleMatrix α β` is supported on `barberPoleGraph n`. -/
theorem barberPoleMatrix_supportedOn {R : Type*} [Zero R] {n : Nat} (α β : Fin n → R) :
    MatrixSupportedOn (barberPoleGraph n) (barberPoleMatrix α β) := by
  intro i j hfalse; simp only [barberPoleGraph, decide_eq_false_iff_not, not_or] at hfalse
  simp [barberPoleMatrix, hfalse.1, hfalse.2]

/-- A permutation `σ` is a cycle cover of `barberPoleGraph n` (`n ≥ 2`) iff `σ = 1 ∨ σ = finCycleShift n`. -/
theorem barberPoleGraph_isCycleCover_iff {n : Nat} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (barberPoleGraph n).IsCycleCover σ ↔ σ = 1 ∨ σ = finCycleShift n := by
  constructor
  · intro hcov
    have hstep : ∀ i : Fin n, σ i = i ∨ σ i = finCycleShift n i := fun i => by simpa [barberPoleGraph] using hcov i
    have hprop_fix : ∀ i : Fin n, σ i = i → σ (finCycleShift n i) = finCycleShift n i := by
      intro i hfix; rcases hstep (finCycleShift n i) with hf | hs
      · exact hf
      · exfalso
        -- Wait: if `σ i = i`, what maps to `finCycleShift n i`?
        -- Only `i` or `finCycleShift n i` can map to `finCycleShift n i`!
        obtain ⟨u, hu⟩ := σ.surjective (finCycleShift n i); rcases hstep u with huf | hus
        · rw [huf] at hu
          have h1 : σ (finCycleShift n i) = finCycleShift n i := by rw [← hu, huf]
          exact finCycleShift_ne_self hn (finCycleShift n i) (hs.symm.trans h1)
        · rw [hus] at hu
          have hui : u = i := (finCycleShift n).injective hu; have h2 : σ i = finCycleShift n i := hui ▸ hus
          exact finCycleShift_ne_self hn i (h2.symm.trans hfix)
    by_cases h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩
    · left
      ext i
      suffices ∀ k (hk : k < n), σ ⟨k, hk⟩ = ⟨k, hk⟩ by
        exact congrArg Fin.val (this i.val i.isLt)
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hnext := hprop_fix ⟨k, by omega⟩ hprev
          have hsh : finCycleShift n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            apply Fin.ext
            rw [finCycleShift_apply (by omega)]
            exact Nat.mod_eq_of_lt hk
          rwa [hsh] at hnext
    · right
      have h0s : σ ⟨0, by omega⟩ = finCycleShift n ⟨0, by omega⟩ := (hstep _).resolve_left h0
      have hprop_sh : ∀ i : Fin n,
          σ i = finCycleShift n i → σ (finCycleShift n i) = finCycleShift n (finCycleShift n i) := by
        intro i hsi; rcases hstep (finCycleShift n i) with hf | hs
        · exfalso; exact finCycleShift_ne_self hn i (σ.injective (hsi.trans hf.symm)).symm
        · exact hs
      ext i
      suffices ∀ k (hk : k < n), σ ⟨k, hk⟩ = finCycleShift n ⟨k, hk⟩ by
        exact congrArg Fin.val (this i.val i.isLt)
      intro k
      induction k with
      | zero => intro _; exact h0s
      | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hnext := hprop_sh ⟨k, by omega⟩ hprev
          have hsh : finCycleShift n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            apply Fin.ext
            rw [finCycleShift_apply (by omega)]
            exact Nat.mod_eq_of_lt hk
          rwa [hsh] at hnext
  · rintro (rfl | rfl) i <;> simp [barberPoleGraph]

/-- **Single-Block Barber-Pole Exact Identities (`Definition C.2`):**
For every `n ≥ 2` and every associative ring `R`, `cayleyPermMat (barberPoleMatrix α β) =
orderedProd α + orderedProd β` and `cayleyDetMat (barberPoleMatrix α β) =
orderedProd α + (-1)^(n - 1) * orderedProd β`. -/
theorem barberPoleMatrix_cayleyPerm_and_det {R : Type*} [Ring R] {n : Nat} (hn : 2 ≤ n)
    (α β : Fin n → R) :
    cayleyPermMat (barberPoleMatrix α β) = orderedProd α + orderedProd β ∧
    cayleyDetMat (barberPoleMatrix α β) = orderedProd α + (((-1 : ℤ) ^ (n - 1) : ℤ) : R) * orderedProd β := by
  have hne : (1 : Equiv.Perm (Fin n)) ≠ finCycleShift n := fun h =>
    finCycleShift_ne_self hn ⟨0, by omega⟩ (congrFun (congrArg Equiv.toFun h) ⟨0, by omega⟩).symm
  have hP1 : orderedProd (fun i => barberPoleMatrix α β i i) =
      orderedProd α := by
    congr 1; funext i; simp [barberPoleMatrix]
  have hPs : orderedProd (fun i => barberPoleMatrix α β i (finCycleShift n i)) =
      orderedProd β := by
    congr 1; funext i; simp [barberPoleMatrix, finCycleShift_ne_self hn i]
  have hsign : ((Equiv.Perm.sign (finCycleShift n) : ℤ) : R) = (((-1 : ℤ) ^ (n - 1) : ℤ) : R) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [sign_finCycleShift k]; simp
  constructor
  · rw [cayleyPermMat_eq_sum_cycleCovers (barberPoleMatrix_supportedOn α β)]
    have hsub : ({(1 : Equiv.Perm (Fin n)), finCycleShift n} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]; simp [barberPoleGraph_isCycleCover_iff hn, hP1, hPs]
    · intro σ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hnc : ¬ (barberPoleGraph n).IsCycleCover σ := by
        rw [barberPoleGraph_isCycleCover_iff hn]; push Not; exact hnot
      simp [hnc]
  · rw [cayleyDetMat_eq_sum_cycleCovers (barberPoleMatrix_supportedOn α β)]
    have hsub : ({(1 : Equiv.Perm (Fin n)), finCycleShift n} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]; simp [barberPoleGraph_isCycleCover_iff hn, hP1, hPs, hsign]
    · intro σ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hnc : ¬ (barberPoleGraph n).IsCycleCover σ := by
        rw [barberPoleGraph_isCycleCover_iff hn]; push Not; exact hnot
      simp [hnc]

/-! ### Permuted Block Barber-Pole Reduction (`Theorem C.2`, `Corollary C.1`, `Theorem 5.1`) -/

/-- Instruction index set `I_v = { i : Fin N | (prog i).var = v }` for variable `v`. -/
def varInstrSet {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m) (v : Fin m) :
    Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => (prog i).var = v

/-- Membership in `varInstrSet prog v`. -/
@[simp] theorem mem_varInstrSet {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (v : Fin m) (i : Fin N) : i ∈ varInstrSet prog v ↔ (prog i).var = v := by
  simp [varInstrSet]

/-- Every instruction index `i : Fin N` belongs to `varInstrSet prog (prog i).var`. -/
theorem mem_varInstrSet_self {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (i : Fin N) : i ∈ varInstrSet prog (prog i).var := by
  simp

/-- Cyclic shift permutation acting on a single `Finset` `S ⊆ Fin N` in sorted order and fixing
all elements outside `S`. -/
def cycleOnFinset {N : Nat} (S : Finset (Fin N)) : Equiv.Perm (Fin N) :=
  Equiv.Perm.viaFintypeEmbedding (finCycleShift S.card) (S.orderEmbOfFin rfl).toEmbedding

/-- `cycleOnFinset S` maps every `x ∈ S` into `S`. -/
theorem cycleOnFinset_mem {N : Nat} (S : Finset (Fin N)) {x : Fin N} (hx : x ∈ S) :
    cycleOnFinset S x ∈ S := by
  obtain ⟨k, hk⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  rw [← hk, cycleOnFinset]
  change Equiv.Perm.viaFintypeEmbedding (finCycleShift S.card) (S.orderEmbOfFin rfl).toEmbedding
    ((S.orderEmbOfFin rfl).toEmbedding k) ∈ S
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]; exact Finset.orderEmbOfFin_mem S rfl _

/-- `cycleOnFinset S` fixes every `x ∉ S`. -/
theorem cycleOnFinset_of_notMem {N : Nat} (S : Finset (Fin N)) {x : Fin N} (hx : x ∉ S) :
    cycleOnFinset S x = x := by
  have hnot : x ∉ Set.range (S.orderEmbOfFin rfl).toEmbedding := by
    rintro ⟨k, rfl⟩; exact hx (Finset.orderEmbOfFin_mem S rfl k)
  exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot

/-- On the `k`-th sorted element of `S`, `cycleOnFinset S` yields the `(finCycleShift S.card k)`-th
sorted element of `S`. -/
theorem cycleOnFinset_orderEmb {N : Nat} (S : Finset (Fin N)) (k : Fin S.card) :
    cycleOnFinset S (S.orderEmbOfFin rfl k) = S.orderEmbOfFin rfl (finCycleShift S.card k) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image (finCycleShift S.card)
    (S.orderEmbOfFin rfl).toEmbedding k

/-- For `S.card ≥ 2` and `x ∈ S`, `cycleOnFinset S x ≠ x`. -/
theorem cycleOnFinset_ne_self {N : Nat} {S : Finset (Fin N)} (hS : 2 ≤ S.card)
    {x : Fin N} (hx : x ∈ S) : cycleOnFinset S x ≠ x := by
  obtain ⟨k, hk⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  rw [← hk, cycleOnFinset_orderEmb]; intro heq; exact finCycleShift_ne_self hS k ((S.orderEmbOfFin rfl).injective heq)

/-- Exact sign of `cycleOnFinset S` when `1 ≤ S.card`: `(-1 : ℤˣ) ^ (S.card - 1)`. -/
theorem sign_cycleOnFinset {N : Nat} (S : Finset (Fin N)) (hS : 1 ≤ S.card) :
    Equiv.Perm.sign (cycleOnFinset S) = (-1 : ℤˣ) ^ (S.card - 1) := by
  rw [cycleOnFinset, Equiv.Perm.viaFintypeEmbedding_sign]
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
  have hgen : ∀ (c : Nat) (hc : c = k + 1),
      Equiv.Perm.sign (finCycleShift c) = (-1 : ℤˣ) ^ (c - 1) := by
    intro c hc; subst hc; simpa using sign_finCycleShift k
  exact hgen S.card hk

/-- Disjointness of `cycleOnFinset S₁` and `cycleOnFinset S₂` when `Disjoint S₁ S₂`. -/
theorem disjoint_cycleOnFinset {N : Nat} {S₁ S₂ : Finset (Fin N)} (hd : Disjoint S₁ S₂) :
    Equiv.Perm.Disjoint (cycleOnFinset S₁) (cycleOnFinset S₂) := by
  intro x
  by_cases hx1 : x ∈ S₁
  · right; exact cycleOnFinset_of_notMem S₂ (Finset.disjoint_left.mp hd hx1)
  · left; exact cycleOnFinset_of_notMem S₁ hx1

/-- The shifted permutation `π₁` of `Theorem C.2`: applies `cycleOnFinset (varInstrSet prog v)`
independently on each variable's instruction set `I_v`. -/
def blockShiftPerm {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m) :
    Equiv.Perm (Fin N) :=
  (List.finRange m).foldr (fun v acc => cycleOnFinset (varInstrSet prog v) * acc) 1

/-- The assignment-indexed permutation `assignPerm prog x`: activates the cycle on `I_v` iff
`x v = true`, and takes self-loops on `I_v` iff `x v = false`. -/
def assignPerm {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (x : Fin m → Bool) : Equiv.Perm (Fin N) :=
  (List.finRange m).foldr
    (fun v acc => (if x v then cycleOnFinset (varInstrSet prog v) else 1) * acc) 1

/-- Helper: action of a fold of disjoint `cycleOnFinset` over any list `L : List (Fin m)`. -/
private theorem foldr_assignPerm_apply {R : Type*} {m N : Nat}
    (prog : Fin N → ProductInstr R m) (x : Fin m → Bool) :
    ∀ (L : List (Fin m)) (_hnd : L.Nodup) (i : Fin N),
      (L.foldr (fun v acc => (if x v then cycleOnFinset (varInstrSet prog v) else 1) * acc) 1) i =
        if (prog i).var ∈ L ∧ x (prog i).var = true then
          cycleOnFinset (varInstrSet prog (prog i).var) i
        else i
  | [], _, i => by simp
  | v :: rest, hnd, i => by
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2; have hv_not : v ∉ rest := (List.nodup_cons.mp hnd).1
      have ih := foldr_assignPerm_apply prog x rest hnd_rest i; simp only [List.foldr_cons, Equiv.Perm.mul_apply, ih]
      by_cases hvi : (prog i).var = v
      · simp only [hvi, hv_not, false_and, ↓reduceIte, List.mem_cons, true_or, true_and]
        by_cases hxv : x v = true
        · simp [hxv]
        · simp [hxv]
      · have hnot_v : i ∉ varInstrSet prog v := by simp [hvi]
        have hmem_iff : (prog i).var ∈ v :: rest ↔ (prog i).var ∈ rest := by simp [hvi]
        simp only [hmem_iff]
        by_cases hxv : x v = true <;> by_cases hr : (prog i).var ∈ rest ∧ x (prog i).var = true
        · simp only [hxv, hr, ↓reduceIte]
          have hstep_mem : cycleOnFinset (varInstrSet prog (prog i).var) i ∈
              varInstrSet prog (prog i).var :=
            cycleOnFinset_mem _ (mem_varInstrSet_self prog i)
          have hstep_not : cycleOnFinset (varInstrSet prog (prog i).var) i ∉ varInstrSet prog v := by
            intro hmem; rw [mem_varInstrSet] at hstep_mem hmem; exact hvi (hstep_mem.symm.trans hmem)
          exact cycleOnFinset_of_notMem _ hstep_not
        · simp only [hxv, hr, ↓reduceIte]; exact cycleOnFinset_of_notMem _ hnot_v
        · have hxvf : x v = false := Bool.eq_false_iff.mpr hxv
          simp only [hxvf, Bool.false_eq_true, hr, ↓reduceIte, Equiv.Perm.one_apply]
        · have hxvf : x v = false := Bool.eq_false_iff.mpr hxv
          simp only [hxvf, Bool.false_eq_true, hr, ↓reduceIte, Equiv.Perm.one_apply]

/-- Exact pointwise action of `assignPerm prog x`. -/
theorem assignPerm_apply {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (x : Fin m → Bool) (i : Fin N) :
    assignPerm prog x i = if x (prog i).var then cycleOnFinset (varInstrSet prog (prog i).var) i else i := by
  have h := foldr_assignPerm_apply prog x (List.finRange m) (List.nodup_finRange m) i
  simpa [assignPerm, List.mem_finRange] using h

/-- Exact pointwise action of `blockShiftPerm prog`. -/
theorem blockShiftPerm_apply {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (i : Fin N) :
    blockShiftPerm prog i = cycleOnFinset (varInstrSet prog (prog i).var) i := by
  have h := assignPerm_apply prog (fun _ => true) i
  have heq : blockShiftPerm prog = assignPerm prog (fun _ => true) := by simp [blockShiftPerm, assignPerm]
  rw [heq, h]; simp

/-- `blockShiftPerm prog` preserves `(prog ·).var`. -/
theorem prog_var_blockShiftPerm {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (i : Fin N) : (prog (blockShiftPerm prog i)).var = (prog i).var := by
  rw [blockShiftPerm_apply]; exact (mem_varInstrSet prog _ _).mp (cycleOnFinset_mem _ (mem_varInstrSet_self prog i))

/-- Exact sign of `assignPerm prog x` when every variable has `|I_v| ≥ 1`. -/
theorem sign_assignPerm {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (hge : ∀ v : Fin m, 1 ≤ (varInstrSet prog v).card) (x : Fin m → Bool) :
    Equiv.Perm.sign (assignPerm prog x) =
      ∏ v : Fin m, if x v then (-1 : ℤˣ) ^ ((varInstrSet prog v).card - 1) else 1 := by
  have haux : ∀ L : List (Fin m),
      Equiv.Perm.sign
        (L.foldr (fun v acc => (if x v then cycleOnFinset (varInstrSet prog v) else 1) * acc) 1) =
      (L.map fun v => if x v then (-1 : ℤˣ) ^ ((varInstrSet prog v).card - 1) else 1).prod := by
    intro L
    induction L with
    | nil => simp
    | cons v rest ih =>
        simp only [List.foldr_cons, map_mul, ih, List.map_cons, List.prod_cons]; congr 1; split_ifs
        · exact sign_cycleOnFinset _ (hge v)
        · simp
  rw [assignPerm, haux]
  have hprod : ∀ (L : List (Fin m)) (hnd : L.Nodup) (f : Fin m → ℤˣ),
      (L.map f).prod = ∏ v ∈ L.toFinset, f v := fun L hnd f => (List.prod_toFinset f hnd).symm
  rw [hprod (List.finRange m) (List.nodup_finRange m)]
  have htoF : (List.finRange m).toFinset = Finset.univ := by ext v; simp
  rw [htoF]

/-- Support digraph of the permuted block barber-pole matrix: self-loops plus `i → blockShiftPerm prog i`. -/
def blockBarberPoleGraph {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m) : DiGraph N where
  adj i j := decide (j = i ∨ j = blockShiftPerm prog i)

/-- Every strongly connected component of `blockBarberPoleGraph prog` is `varInstrSet prog (prog i).var`. -/
theorem blockBarberPoleGraph_scc {R : Type*} {m N : Nat} (prog : Fin N → ProductInstr R m)
    (i : Fin N) : (blockBarberPoleGraph prog).scc i = varInstrSet prog (prog i).var := by
  have hreach_sub : ∀ u v : Fin N,
      (blockBarberPoleGraph prog).Reachable u v → (prog v).var = (prog u).var := by
    intro u v hr
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
        simp only [blockBarberPoleGraph, decide_eq_true_eq] at hbc; rcases hbc with rfl | rfl
        · exact ih
        · rw [prog_var_blockShiftPerm, ih]
  have hcycle_reach : ∀ (v : Fin m) (a b : Fin (varInstrSet prog v).card),
      (blockBarberPoleGraph prog).Reachable
        ((varInstrSet prog v).orderEmbOfFin rfl a)
        ((varInstrSet prog v).orderEmbOfFin rfl b) := by
    intro v a b
    let S := varInstrSet prog v
    have hpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have hstep : ∀ k : Fin S.card,
        (blockBarberPoleGraph prog).adj (S.orderEmbOfFin rfl k)
          (S.orderEmbOfFin rfl (finCycleShift S.card k)) = true := by
      intro k
      have hvar : (prog (S.orderEmbOfFin rfl k)).var = v :=
        (mem_varInstrSet prog v _).mp (Finset.orderEmbOfFin_mem S rfl k)
      simp only [blockBarberPoleGraph, decide_eq_true_eq]; right
      rw [blockShiftPerm_apply, hvar]; exact (cycleOnFinset_orderEmb S k).symm
    have hiter : ∀ (d : Nat) (k : Fin S.card),
        (blockBarberPoleGraph prog).Reachable (S.orderEmbOfFin rfl k)
          (S.orderEmbOfFin rfl ⟨(k.val + d) % S.card, Nat.mod_lt _ hpos⟩) := by
      intro d
      induction d with
      | zero =>
          intro k
          have heq : (⟨(k.val + 0) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) = k := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt k.isLt]
          rw [heq]; exact Relation.ReflTransGen.refl
      | succ d ih =>
          intro k; refine Relation.ReflTransGen.tail (ih k) ?_
          have hsh :
              finCycleShift S.card ⟨(k.val + d) % S.card, Nat.mod_lt _ hpos⟩ =
                ⟨(k.val + (d + 1)) % S.card, Nat.mod_lt _ hpos⟩ := by
            apply Fin.ext; rw [finCycleShift_apply hpos]; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [← hsh]; exact hstep _
    let d := (b.val + S.card - a.val) % S.card
    have hmod : (a.val + d) % S.card = b.val := by
      have ha : a.val < S.card := a.isLt; have hb : b.val < S.card := b.isLt
      have h1 : (a.val + (b.val + S.card - a.val)) % S.card = b.val := by
        have hsum : a.val + (b.val + S.card - a.val) = b.val + S.card := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      simpa [d, Nat.add_mod_mod] using h1
    have hfin : (⟨(a.val + d) % S.card, Nat.mod_lt _ hpos⟩ : Fin S.card) = b := Fin.ext hmod
    simpa [hfin] using hiter d a
  ext j; rw [DiGraph.mem_scc, mem_varInstrSet]; constructor
  · intro hsc; exact hreach_sub i j hsc.1
  · intro hvar
    let v := (prog i).var
    have hiS : i ∈ varInstrSet prog v := mem_varInstrSet_self prog i
    have hjS : j ∈ varInstrSet prog v := (mem_varInstrSet prog v j).mpr hvar
    obtain ⟨a, ha⟩ : i ∈ Set.range ((varInstrSet prog v).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hiS
    obtain ⟨b, hb⟩ : j ∈ Set.range ((varInstrSet prog v).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hjS
    rw [← ha, ← hb]; exact ⟨hcycle_reach v a b, hcycle_reach v b a⟩

/-- If every variable occurs at most `C` times in `prog`, then `blockBarberPoleGraph prog` satisfies
`HasCompSizeBound C`. -/
theorem blockBarberPoleGraph_compSizeBound {R : Type*} {m N C : Nat}
    (prog : Fin N → ProductInstr R m) (hC : ∀ v : Fin m, (varInstrSet prog v).card ≤ C) :
    (blockBarberPoleGraph prog).HasCompSizeBound C := by
  intro i; rw [blockBarberPoleGraph_scc]; exact hC (prog i).var

/-- Exact cycle-cover characterization of `blockBarberPoleGraph prog` when every `|I_v| ≥ 2`:
`σ` is a cycle cover iff `σ = assignPerm prog x` for a unique `x : Fin m → Bool`. -/
theorem blockBarberPoleGraph_isCycleCover_iff {R : Type*} {m N : Nat}
    (prog : Fin N → ProductInstr R m) (hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card)
    (σ : Equiv.Perm (Fin N)) :
    (blockBarberPoleGraph prog).IsCycleCover σ ↔ ∃ x : Fin m → Bool, σ = assignPerm prog x := by
  constructor
  · intro hcov
    have hstep : ∀ i : Fin N, σ i = i ∨ σ i = blockShiftPerm prog i := fun i => by
      simpa [blockBarberPoleGraph] using hcov i
    have hsh_ne : ∀ i : Fin N, blockShiftPerm prog i ≠ i := fun i => by
      rw [blockShiftPerm_apply]; exact cycleOnFinset_ne_self (hge2 (prog i).var) (mem_varInstrSet_self prog i)
    have hprop_fix : ∀ i : Fin N, σ i = i → σ (blockShiftPerm prog i) = blockShiftPerm prog i := by
      intro i hfix; rcases hstep (blockShiftPerm prog i) with hf | hs
      · exact hf
      · exfalso
        obtain ⟨u, hu⟩ := σ.surjective (blockShiftPerm prog i); rcases hstep u with huf | hus
        · rw [huf] at hu
          have h1 : σ (blockShiftPerm prog i) = blockShiftPerm prog i := by rw [← hu, huf]
          exact hsh_ne (blockShiftPerm prog i) (hs.symm.trans h1)
        · rw [hus] at hu
          have hui : u = i := (blockShiftPerm prog).injective hu; have h2 : σ i = blockShiftPerm prog i := hui ▸ hus
          exact hsh_ne i (h2.symm.trans hfix)
    have hprop_sh : ∀ i : Fin N,
        σ i = blockShiftPerm prog i → σ (blockShiftPerm prog i) = blockShiftPerm prog (blockShiftPerm prog i) := by
      intro i hsi; rcases hstep (blockShiftPerm prog i) with hf | hs
      · exfalso; exact hsh_ne i (σ.injective (hsi.trans hf.symm)).symm
      · exact hs
    let firstOf (v : Fin m) : Fin N := (varInstrSet prog v).orderEmbOfFin rfl ⟨0, by have := hge2 v; omega⟩
    let x : Fin m → Bool := fun v => decide (σ (firstOf v) ≠ firstOf v)
    refine ⟨x, ?_⟩; ext i
    let v := (prog i).var
    let S := varInstrSet prog v
    have hS2 : 2 ≤ S.card := hge2 v; have hiS : i ∈ S := mem_varInstrSet_self prog i
    obtain ⟨k, hk⟩ : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hiS
    have hsh_emb : ∀ t : Fin S.card,
        blockShiftPerm prog (S.orderEmbOfFin rfl t) = S.orderEmbOfFin rfl (finCycleShift S.card t) := by
      intro t
      have hvar : (prog (S.orderEmbOfFin rfl t)).var = v :=
        (mem_varInstrSet prog v _).mp (Finset.orderEmbOfFin_mem S rfl t)
      rw [blockShiftPerm_apply, hvar]; exact cycleOnFinset_orderEmb S t
    rw [assignPerm_apply]
    by_cases h0 : σ (firstOf v) = firstOf v
    · have hxv : x v = false := by simp [x, h0]
      have hall_fix : ∀ r (hr : r < S.card),
          σ (S.orderEmbOfFin rfl ⟨r, hr⟩) = S.orderEmbOfFin rfl ⟨r, hr⟩ := by
        intro r
        induction r with
        | zero => intro _; exact h0
        | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            have hnext := hprop_fix _ hprev
            have hsh : blockShiftPerm prog (S.orderEmbOfFin rfl ⟨r, by omega⟩) =
                S.orderEmbOfFin rfl ⟨r + 1, hr⟩ := by
              rw [hsh_emb]; congr 1; apply Fin.ext
              rw [finCycleShift_apply (by omega)]
              exact Nat.mod_eq_of_lt hr
            rwa [hsh] at hnext
      have hi_fix : σ i = i := by rw [← hk]; exact hall_fix k.val k.isLt
      simp only [show (prog i).var = v from rfl, hxv, Bool.false_eq_true, ↓reduceIte, hi_fix]
    · have hxv : x v = true := by simp [x, h0]
      have h0s : σ (firstOf v) = blockShiftPerm prog (firstOf v) := (hstep _).resolve_left h0
      have hall_sh : ∀ r (hr : r < S.card),
          σ (S.orderEmbOfFin rfl ⟨r, hr⟩) = blockShiftPerm prog (S.orderEmbOfFin rfl ⟨r, hr⟩) := by
        intro r
        induction r with
        | zero => intro _; exact h0s
        | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            have hnext := hprop_sh _ hprev
            have hsh : blockShiftPerm prog (S.orderEmbOfFin rfl ⟨r, by omega⟩) =
                S.orderEmbOfFin rfl ⟨r + 1, hr⟩ := by
              rw [hsh_emb]; congr 1; apply Fin.ext
              rw [finCycleShift_apply (by omega)]
              exact Nat.mod_eq_of_lt hr
            rwa [hsh] at hnext
      have hi_sh : σ i = blockShiftPerm prog i := by rw [← hk]; exact hall_sh k.val k.isLt
      rw [hi_sh, blockShiftPerm_apply]; simp [show (prog i).var = v from rfl, hxv]
  · rintro ⟨x, rfl⟩ i
    simp only [blockBarberPoleGraph, assignPerm_apply, blockShiftPerm_apply, decide_eq_true_eq]; split_ifs <;> simp

/-- `assignPerm prog` is injective on `Fin m → Bool` whenever every `|I_v| ≥ 2`. -/
theorem assignPerm_injective {R : Type*} {m N : Nat}
    (prog : Fin N → ProductInstr R m) (hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card) :
    Function.Injective (assignPerm prog) := by
  intro x y heq
  funext v
  let i : Fin N := (varInstrSet prog v).orderEmbOfFin rfl ⟨0, by have := hge2 v; omega⟩
  have hvar : (prog i).var = v := (mem_varInstrSet prog v i).mp (Finset.orderEmbOfFin_mem _ rfl _)
  have hi : assignPerm prog x i = assignPerm prog y i := congrFun (congrArg DFunLike.coe heq) i
  simp only [assignPerm_apply, hvar] at hi
  have hne : cycleOnFinset (varInstrSet prog v) i ≠ i :=
    cycleOnFinset_ne_self (hge2 v) (Finset.orderEmbOfFin_mem _ rfl _)
  cases hx : x v <;> cases hy : y v
  · rfl
  · simp [hx, hy] at hi; exact absurd hi.symm hne
  · simp [hx, hy] at hi; exact absurd hi hne
  · rfl

/-- Permuted block barber-pole matrix for `C-perm` (`Corollary C.1`). -/
def blockBarberPolePermMat {R : Type*} [Zero R] {m N : Nat}
    (prog : Fin N → ProductInstr R m) : Matrix (Fin N) (Fin N) R :=
  fun i j =>
    if j = i then (prog i).val0
    else if j = blockShiftPerm prog i then (prog i).val1
    else 0

/-- **Repaired Permuted Block Barber-Pole Matrix for `C-det` (`Theorem C.2`):**
At the first instruction `i = firstIdx v` of each variable block `I_v` and its shifted neighbor
`j = blockShiftPerm prog i`, multiplies **`(prog i).val1`** (`a_{i,1}`, repairing the printed
`a_{i,0}` typo!) by `(-1) ^ (|I_v| - 1)`. -/
def blockBarberPoleDetMat {R : Type*} [Ring R] {m N : Nat}
    (prog : Fin N → ProductInstr R m) (hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card) :
    Matrix (Fin N) (Fin N) R :=
  fun i j =>
    let v := (prog i).var
    let firstV : Fin N := (varInstrSet prog v).orderEmbOfFin rfl ⟨0, by have := hge2 v; omega⟩
    if j = i then (prog i).val0
    else if j = blockShiftPerm prog i then
      if i = firstV then (((-1 : ℤ) ^ ((varInstrSet prog v).card - 1) : ℤ) : R) * (prog i).val1
      else (prog i).val1
    else 0

/-- Helper: integer-cast sign scalars pull out of an arbitrary non-commutative `orderedProd`. -/
private theorem orderedProd_intCast_mul {R : Type*} [Ring R] :
    ∀ {n : Nat} (c : Fin n → ℤ) (f : Fin n → R),
      orderedProd (fun i => ((c i : ℤ) : R) * f i) = (((∏ i : Fin n, c i : ℤ) : R)) * orderedProd f
  | 0, _, _ => by simp [orderedProd]
  | n + 1, c, f => by
      have hrec : ∀ {k : Nat} (g : Fin (k + 1) → R),
          orderedProd g = g 0 * orderedProd (fun i : Fin k => g i.succ) := by
        intro k g; simp [orderedProd, List.finRange_succ, List.map_map, Function.comp_def]
      rw [hrec, hrec, orderedProd_intCast_mul (fun i => c i.succ) (fun i => f i.succ),
        Fin.prod_univ_succ, Int.cast_mul]
      have hcomm : f 0 * (((∏ x : Fin n, c x.succ : ℤ) : R)) =
          (((∏ x : Fin n, c x.succ : ℤ) : R)) * f 0 :=
        (Int.cast_comm (∏ x : Fin n, c x.succ) (f 0)).symm
      calc
        ((c 0 : ℤ) : R) * f 0 * ((((∏ x : Fin n, c x.succ : ℤ) : R)) *
            orderedProd fun i => f i.succ)
          = ((c 0 : ℤ) : R) * (f 0 * (((∏ x : Fin n, c x.succ : ℤ) : R))) *
              orderedProd (fun i => f i.succ) := by simp only [mul_assoc]
        _ = ((c 0 : ℤ) : R) * ((((∏ x : Fin n, c x.succ : ℤ) : R)) * f 0) *
              orderedProd (fun i => f i.succ) := by rw [hcomm]
        _ = ((c 0 : ℤ) : R) * (((∏ x : Fin n, c x.succ : ℤ) : R)) *
              (f 0 * orderedProd fun i => f i.succ) := by simp only [mul_assoc]

/-- **Repaired Theorem C.2 & Corollary C.1 (`er14_thmC2_and_corC1_block_barber_pole`):**
Over every associative ring `R` and every padded product program `prog : Fin N → ProductInstr R m`
with `|I_v| ≥ 2` for all `v : Fin m`, both `blockBarberPolePermMat prog` and the repaired
`blockBarberPoleDetMat prog hge2` are supported on `blockBarberPoleGraph prog` and satisfy:
`cayleyPermMat = cayleyDetMat = ∑ x : Fin m → Bool, orderedProd (fun i => (prog i).eval x)`. -/
theorem er14_thmC2_and_corC1_block_barber_pole {R : Type*} [Ring R] {m N : Nat}
    (prog : Fin N → ProductInstr R m) (hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card) :
    MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPolePermMat prog) ∧
    MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPoleDetMat prog hge2) ∧
    cayleyPermMat (blockBarberPolePermMat prog) = ∑ x : Fin m → Bool, orderedProd (fun i => (prog i).eval x) ∧
    cayleyDetMat (blockBarberPoleDetMat prog hge2) = ∑ x : Fin m → Bool, orderedProd (fun i => (prog i).eval x) := by
  have hsuppP : MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPolePermMat prog) := by
    intro i j hfalse; simp only [blockBarberPoleGraph, decide_eq_false_iff_not, not_or] at hfalse
    simp [blockBarberPolePermMat, hfalse.1, hfalse.2]
  have hsuppD : MatrixSupportedOn (blockBarberPoleGraph prog) (blockBarberPoleDetMat prog hge2) := by
    intro i j hfalse; simp only [blockBarberPoleGraph, decide_eq_false_iff_not, not_or] at hfalse
    simp [blockBarberPoleDetMat, hfalse.1, hfalse.2]
  have hsh_ne : ∀ i : Fin N, blockShiftPerm prog i ≠ i := fun i => by
    rw [blockShiftPerm_apply]; exact cycleOnFinset_ne_self (hge2 (prog i).var) (mem_varInstrSet_self prog i)
  have hsum_img : ∀ (f : Equiv.Perm (Fin N) → R),
      (∑ σ : Equiv.Perm (Fin N), if (blockBarberPoleGraph prog).IsCycleCover σ then f σ else 0) =
        ∑ x : Fin m → Bool, f (assignPerm prog x) := by
    intro f; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (assignPerm prog)))]
    · rw [Finset.sum_image (fun _ _ _ _ h => assignPerm_injective prog hge2 h)]
      apply Finset.sum_congr rfl; intro x _
      have hcov : (blockBarberPoleGraph prog).IsCycleCover (assignPerm prog x) :=
        (blockBarberPoleGraph_isCycleCover_iff prog hge2 _).mpr ⟨x, rfl⟩
      simp [hcov]
    · intro σ _ hnot
      by_cases hcov : (blockBarberPoleGraph prog).IsCycleCover σ
      · exfalso
        obtain ⟨x, rfl⟩ := (blockBarberPoleGraph_isCycleCover_iff prog hge2 σ).mp hcov
        exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      · simp [hcov]
  refine ⟨hsuppP, hsuppD, ?_, ?_⟩
  · rw [cayleyPermMat_eq_sum_cycleCovers hsuppP, hsum_img]
    apply Finset.sum_congr rfl; intro x _; congr 1; funext i; rw [assignPerm_apply]; cases hx : x (prog i).var
    · simp [blockBarberPolePermMat, ProductInstr.eval, hx]
    · simp only [blockBarberPolePermMat, ProductInstr.eval, hx, ↓reduceIte]
      have hne : cycleOnFinset (varInstrSet prog (prog i).var) i ≠ i :=
        cycleOnFinset_ne_self (hge2 (prog i).var) (mem_varInstrSet_self prog i)
      rw [← blockShiftPerm_apply]; have hne' : blockShiftPerm prog i ≠ i := hsh_ne i; simp [hne']
  · rw [cayleyDetMat_eq_sum_cycleCovers hsuppD, hsum_img]
    apply Finset.sum_congr rfl; intro x _
    let firstOf (v : Fin m) : Fin N := (varInstrSet prog v).orderEmbOfFin rfl ⟨0, by have := hge2 v; omega⟩
    let c : Fin N → ℤ := fun i =>
      if x (prog i).var = true ∧ i = firstOf (prog i).var then
        (-1 : ℤ) ^ ((varInstrSet prog (prog i).var).card - 1)
      else 1
    have hentry : ∀ i : Fin N,
        blockBarberPoleDetMat prog hge2 i (assignPerm prog x i) = ((c i : ℤ) : R) * (prog i).eval x := by
      intro i; rw [assignPerm_apply]; cases hx : x (prog i).var
      · simp [blockBarberPoleDetMat, ProductInstr.eval, c, hx]
      · rw [← blockShiftPerm_apply]
        have hne' : blockShiftPerm prog i ≠ i := hsh_ne i
        simp only [blockBarberPoleDetMat, ProductInstr.eval, c, hx, ↓reduceIte, hne', true_and]; split_ifs
        · rfl
        · simp
    simp_rw [hentry]; rw [orderedProd_intCast_mul c (fun i => (prog i).eval x), ← mul_assoc]
    have hprod_c :
        (∏ i : Fin N, c i) = ∏ v : Fin m, if x v then (-1 : ℤ) ^ ((varInstrSet prog v).card - 1) else 1 := by
      have hinj : Function.Injective firstOf := by
        intro v₁ v₂ h
        have h1 : (prog (firstOf v₁)).var = v₁ := (mem_varInstrSet prog v₁ _).mp (Finset.orderEmbOfFin_mem _ rfl _)
        have h2 : (prog (firstOf v₂)).var = v₂ := (mem_varInstrSet prog v₂ _).mp (Finset.orderEmbOfFin_mem _ rfl _)
        rw [← h1, ← h2, h]
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image firstOf))]
      · rw [Finset.prod_image (fun _ _ _ _ h => hinj h)]
        apply Finset.prod_congr rfl; intro v _
        have hvar : (prog (firstOf v)).var = v := (mem_varInstrSet prog v _).mp (Finset.orderEmbOfFin_mem _ rfl _)
        simp only [c, hvar, and_true]
      · intro i _ hnot
        have hne : i ≠ firstOf (prog i).var := fun h =>
          hnot (Finset.mem_image.mpr ⟨(prog i).var, Finset.mem_univ _, h.symm⟩)
        simp [c, hne]
    have hsign_eq :
        (Equiv.Perm.sign (assignPerm prog x) : ℤ) =
          ∏ v : Fin m, if x v then (-1 : ℤ) ^ ((varInstrSet prog v).card - 1) else 1 := by
      rw [sign_assignPerm prog (fun v => by have := hge2 v; omega) x]
      push_cast; apply Finset.prod_congr rfl; intro v _; split_ifs <;> simp
    have hcancel : (Equiv.Perm.sign (assignPerm prog x) : ℤ) * (∏ i : Fin N, c i) = 1 := by
      rw [hprod_c, hsign_eq, ← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro v _; split_ifs
      · rw [← mul_pow]; norm_num
      · simp
    rw [← Int.cast_mul, hcancel, Int.cast_one, one_mul]

/-- **Concrete Refutation of Printed `Theorem C.2` Entry `a_{i,0}`:**
On the 1-variable, 1-clause CNF `φ = (x_0)` padded to 2 instructions `i = 0: (x_0, 0, t)`,
`i = 1: (x_0, 1, 1)` over `M_2(R)` (`R` any nontrivial ring), the true sum of evaluations has
`(0, 0)`-entry `1 = #SAT(x_0)`, the repaired matrix `M_repaired` (using `a_{0,1} = t`) satisfies
`(cayleyDetMat M_repaired) 0 0 = 1`, whereas the literal printed matrix `M_printed` (using
`(-1)^{|I_0|-1} * a_{0,0} = 0` at `(0, 1)`) satisfies `(cayleyDetMat M_printed) 0 0 = 0 ≠ 1`. -/
theorem er14_thmC2_printed_a0_refutation (R : Type*) [Ring R] [Nontrivial R] :
    let prog : Fin 2 → ProductInstr (Matrix (Fin 2) (Fin 2) R) 1 :=
      fun i => if i = 0 then ⟨0, 0, matT R⟩ else ⟨0, 1, 1⟩
    let M_repaired : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) := !![0, -matT R; 1, 1]
    let M_printed : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) R) := !![0, -0; 1, 1]
    (∑ x : Fin 1 → Bool, orderedProd (fun i => (prog i).eval x)) 0 0 = (1 : R) ∧
    (cayleyDetMat M_repaired) 0 0 = (1 : R) ∧
    (cayleyDetMat M_printed) 0 0 = (0 : R) ∧
    (cayleyDetMat M_printed) 0 0 ≠ (cayleyDetMat M_repaired) 0 0 := by
  intro prog M_repaired M_printed
  have hsum : (∑ x : Fin 1 → Bool, orderedProd (fun i => (prog i).eval x)) = matT R := by
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f => f 0
        invFun := fun b _ => b
        left_inv := fun f => by funext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun b => orderedProd fun i => (prog i).eval (fun _ => b))
      (fun f => by congr 1; funext i; congr 1; funext j; fin_cases j; rfl)]
    simp [orderedProd, List.finRange_succ, prog, ProductInstr.eval]
  have hrep : cayleyDetMat M_repaired = matT R := by
    have hpair : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
    rw [cayleyDetMat, hpair, Finset.sum_pair hne]; simp [hsign, orderedProd, List.finRange_succ, M_repaired]
  have hprt : cayleyDetMat M_printed = 0 := by
    have hpair : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
    rw [cayleyDetMat, hpair, Finset.sum_pair hne]; simp [hsign, orderedProd, List.finRange_succ, M_printed]
  rw [hsum, hrep, hprt]; exact ⟨matT_apply_00 R, matT_apply_00 R, rfl, zero_ne_one⟩

/-- Pad a matrix-valued instruction list so every variable `v : Fin m` appears at least twice by
appending identity instructions `⟨v, 1, 1⟩`. -/
def padInstrList {R : Type*} [Ring R] {m : Nat}
    (L : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) :
    List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m) :=
  L ++ (List.finRange m).flatMap fun v => List.replicate (2 - instrVarCount L v) ⟨v, 1, 1⟩

/-- Helper: `padInstrList` preserves `evalInstrList`. -/
private theorem evalInstrList_padInstrList {R : Type*} [Ring R] {m : Nat}
    (L : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) (x : Fin m → Bool) :
    evalInstrList (padInstrList L) x = evalInstrList L x := by
  rw [padInstrList, evalInstrList_append]
  have h1 : ∀ M : List (Fin m),
      evalInstrList (M.flatMap fun v => List.replicate (2 - instrVarCount L v)
        (⟨v, 1, 1⟩ : ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) x = 1 := by
    intro M
    induction M with
    | nil => simp
    | cons v rest ih =>
        rw [List.flatMap_cons, evalInstrList_append, ih, mul_one]
        generalize 2 - instrVarCount L v = k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [List.replicate_succ]
            have hcons : ∀ (a : ProductInstr (Matrix (Fin 2) (Fin 2) R) m) t,
                evalInstrList (a :: t) x = a.eval x * evalInstrList t x := by
              intro a t; simp [evalInstrList]
            rw [hcons, ihk, mul_one]; cases x v <;> simp [ProductInstr.eval]
  rw [h1, mul_one]

/-- Exact variable count in `padInstrList L`: `max (instrVarCount L v) 2`. -/
private theorem instrVarCount_padInstrList {R : Type*} [Ring R] {m : Nat}
    (L : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) (v : Fin m) :
    instrVarCount (padInstrList L) v = max (instrVarCount L v) 2 := by
  rw [padInstrList, instrVarCount_append]
  have hrep : ∀ (M : List (Fin m)), M.Nodup →
      instrVarCount (M.flatMap fun u => List.replicate (2 - instrVarCount L u)
        (⟨u, 1, 1⟩ : ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) v =
      if v ∈ M then 2 - instrVarCount L v else 0 := by
    intro M hnd
    induction M with
    | nil => simp [instrVarCount]
    | cons u rest ih =>
        have hu_not : u ∉ rest := (List.nodup_cons.mp hnd).1; have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
        rw [List.flatMap_cons, instrVarCount_append, ih hnd_rest]
        have hc : instrVarCount (List.replicate (2 - instrVarCount L u)
            (⟨u, 1, 1⟩ : ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) v =
            if u = v then 2 - instrVarCount L u else 0 := by
          generalize 2 - instrVarCount L u = k
          induction k with
          | zero => simp [instrVarCount]
          | succ k ihk =>
              simp only [List.replicate_succ, instrVarCount, List.countP_cons] at ihk ⊢
              split_ifs with h1 h2 <;> simp_all
        rw [hc]
        by_cases huv : u = v
        · subst huv; simp [hu_not]
        · have hv_ne : v ≠ u := fun h => huv h.symm; simp [huv, hv_ne]
  rw [hrep (List.finRange m) (List.nodup_finRange m)]; simp only [List.mem_finRange, ↓reduceIte]; omega

/-- Length bound on `padInstrList L`: `(padInstrList L).length ≤ L.length + 2 * m`. -/
private theorem padInstrList_length_le {R : Type*} [Ring R] {m : Nat}
    (L : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) :
    (padInstrList L).length ≤ L.length + 2 * m := by
  simp only [padInstrList, List.length_append, List.length_flatMap]
  have hsum : ∀ M : List (Fin m),
      (M.map fun v => (List.replicate (2 - instrVarCount L v)
        (⟨v, 1, 1⟩ : ProductInstr (Matrix (Fin 2) (Fin 2) R) m)).length).sum ≤ 2 * M.length := by
    intro M
    induction M with
    | nil => simp
    | cons v rest ih =>
        simp only [List.length_replicate] at ih
        simp only [List.map_cons, List.sum_cons, List.length_replicate, List.length_cons]; omega
  have := hsum (List.finRange m); rw [List.length_finRange] at this; omega

/-- **Theorem 5.1 (`er14_thm51_sharp2sat3_reduction`):**
For every associative ring `R`, every `m ≥ 1`, and every `#2-SAT_3` instance `φ : BoolCNF m`
(`Is2CNF3 φ` — every clause has `1` or `2` literals and every variable occurs `≤ 3` times), there
exist `N ≤ 4 * φ.length + 2 * m`, a directed graph `G : DiGraph N` with `G.HasCompSizeBound 6`,
and matrices `A_perm, A_det : Matrix (Fin N) (Fin N) (Matrix (Fin 2) (Fin 2) R)` both supported on
`G` such that `(cayleyPermMat A_perm) 0 0 = (satCount m φ : R)` and
`(cayleyDetMat A_det) 0 0 = (satCount m φ : R)`. -/
theorem er14_thm51_sharp2sat3_reduction (R : Type*) [Ring R] {m : Nat} (hm : 1 ≤ m)
    (φ : BoolCNF m) (h23 : Is2CNF3 φ) :
    ∃ (N : Nat) (G : DiGraph N)
      (A_perm A_det : Matrix (Fin N) (Fin N) (Matrix (Fin 2) (Fin 2) R)),
      N ≤ 4 * φ.length + 2 * m ∧
      G.HasCompSizeBound 6 ∧
      MatrixSupportedOn G A_perm ∧
      MatrixSupportedOn G A_det ∧
      (cayleyPermMat A_perm) 0 0 = (satCount m φ : R) ∧
      (cayleyDetMat A_det) 0 0 = (satCount m φ : R) := by
  have hne : ∀ c ∈ φ, c ≠ [] := fun c hc hemp => by
    have := h23.1 c hc; simp [hemp] at this
  let rawL : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m) :=
    if hφ : φ = [] then
      leftMulFirst (matT R) (padInstrList [])
    else
      padInstrList (cnfMatInstrs R φ)
  have hraw_len : rawL.length ≤ 4 * φ.length + 2 * m := by
    by_cases hφ : φ = []
    · simp only [rawL, hφ, ↓reduceDIte, leftMulFirst_length]
      have := padInstrList_length_le (R := R) (m := m) []; simp at this; omega
    · simp only [rawL, hφ, ↓reduceDIte]
      have hpad := padInstrList_length_le (cnfMatInstrs R φ); have hcnf := cnfMatInstrs_length R φ hne
      have hbound : (φ.map fun c => 2 ^ c.length + 2 ^ (c.length - 1) - 2).sum ≤ 4 * φ.length := by
        have haux : ∀ (ψ : BoolCNF m), (∀ c ∈ ψ, c.length = 1 ∨ c.length = 2) →
            (ψ.map fun c => 2 ^ c.length + 2 ^ (c.length - 1) - 2).sum ≤ 4 * ψ.length := by
          intro ψ hψ
          induction ψ with
          | nil => simp
          | cons c rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]; have hc := hψ c List.mem_cons_self
              have hrest := ih fun c' hc' => hψ c' (List.mem_cons_of_mem c hc'); rcases hc with h1 | h2
              · simp [h1]; omega
              · simp [h2]; omega
        exact haux φ h23.1
      omega
  have hraw_var : ∀ v : Fin m, 2 ≤ instrVarCount rawL v ∧ instrVarCount rawL v ≤ 6 := by
    intro v
    by_cases hφ : φ = []
    · simp only [rawL, hφ, ↓reduceDIte, instrVarCount_leftMulFirst, instrVarCount_padInstrList]; simp [instrVarCount]
    · simp only [rawL, hφ, ↓reduceDIte, instrVarCount_padInstrList]
      have ⟨_, _, hcnt⟩ := er14_thmC1_cnf_product_program R φ hφ hne
      have h1 : instrVarCount (cnfMatInstrs R φ) v ≤ 2 * cnfVarOcc φ v := hcnt v h23.1; have h2 := h23.2 v; omega
  have hraw_eval : ∀ x : Fin m → Bool, evalInstrList rawL x = if φ.sat x then matT R else 0 := by
    intro x
    by_cases hφ : φ = []
    · subst hφ
      have hpad_ne : padInstrList ([] : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)) ≠ [] := by
        intro hemp
        have hcnt := instrVarCount_padInstrList ([] : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m))
          ⟨0, by omega⟩
        rw [hemp] at hcnt; simp [instrVarCount] at hcnt
      simp only [rawL, ↓reduceDIte, BoolCNF.sat, List.all_nil, ↓reduceIte]
      rw [evalInstrList_leftMulFirst (matT R) _ hpad_ne x, evalInstrList_padInstrList, evalInstrList_nil, mul_one]
    · simp only [rawL, hφ, ↓reduceDIte]
      rw [evalInstrList_padInstrList]; have ⟨_, hev, _⟩ := er14_thmC1_cnf_product_program R φ hφ hne
      simpa [ProductProgram.eval] using hev x
  let N := rawL.length
  let prog : Fin N → ProductInstr (Matrix (Fin 2) (Fin 2) R) m := fun i => rawL[i.val]'i.isLt
  have hcard_eq : ∀ v : Fin m, (varInstrSet prog v).card = instrVarCount rawL v := by
    intro v
    have haux : ∀ (L : List (ProductInstr (Matrix (Fin 2) (Fin 2) R) m)),
        (Finset.univ.filter fun i : Fin L.length => (L[i.val]'i.isLt).var = v).card = instrVarCount L v := by
      intro L
      induction L with
      | nil => simp [instrVarCount]
      | cons a rest ih =>
          rw [instrVarCount, List.countP_cons, ← instrVarCount, ← ih]
          have hcard :
              (Finset.univ.filter fun i : Fin (rest.length + 1) => ((a :: rest)[i.val]'i.isLt).var = v).card =
              (if a.var = v then 1 else 0) +
                (Finset.univ.filter fun i : Fin rest.length => (rest[i.val]'i.isLt).var = v).card := by
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl
          change (Finset.univ.filter fun i : Fin (rest.length + 1) => ((a :: rest)[i.val]'i.isLt).var = v).card = _
          rw [hcard]
          by_cases h : a.var = v
          · simp [h]; omega
          · simp [h]
    exact haux rawL
  have hge2 : ∀ v : Fin m, 2 ≤ (varInstrSet prog v).card := fun v => by rw [hcard_eq]; exact (hraw_var v).1
  have hle6 : ∀ v : Fin m, (varInstrSet prog v).card ≤ 6 := fun v => by rw [hcard_eq]; exact (hraw_var v).2
  have hord_eq : ∀ x : Fin m → Bool,
      orderedProd (fun i : Fin N => (prog i).eval x) = evalInstrList rawL x := by
    intro x; simp only [orderedProd, evalInstrList, prog]; congr 1
    have hfin : (List.finRange rawL.length).map (fun i => (rawL[i.val]'i.isLt).eval x) =
        rawL.map (fun inst => inst.eval x) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2; simp
    exact hfin
  have hsum00 :
      (∑ x : Fin m → Bool, orderedProd (fun i : Fin N => (prog i).eval x)) 0 0 = (satCount m φ : R) := by
    simp_rw [hord_eq, hraw_eval]; rw [Matrix.sum_apply]; simp only [satCount, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
  have ⟨hsuppP, hsuppD, hPerm, hDet⟩ := er14_thmC2_and_corC1_block_barber_pole prog hge2
  refine ⟨N, blockBarberPoleGraph prog, blockBarberPolePermMat prog,
    blockBarberPoleDetMat prog hge2, hraw_len, blockBarberPoleGraph_compSizeBound prog hle6,
    hsuppP, hsuppD, ?_, ?_⟩
  · rw [hPerm, hsum00]
  · rw [hDet, hsum00]

/-! ## Section 3: Three-Way Concrete Refutation of Falsified `Theorem 5.2` (Planar Crossover) -/

/-- The 4-vertex base directed graph `G` (`0 = u, 1 = v, 2 = u', 3 = v'`) with crossing edges
`(0, 1)` and `(2, 3)` plus return edges `(1, 2)` and `(3, 0)` forming a single 4-cycle. -/
def thm52BaseGraph : DiGraph 4 where
  adj i j := decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0))

/-- The 6-vertex graph `G'` produced by applying the printed `Theorem 5.2` planar crossover
replacement (`4 = a, 5 = b`), replacing `(0, 1)` and `(2, 3)` by
`{(4, 5), (5, 4), (2, 4), (4, 1), (0, 5), (5, 3)}`. -/
def thm52CrossoverGraph : DiGraph 6 where
  adj i j := decide ( (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
    (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 3))

/-- Concrete non-commuting matrix weights on `thm52BaseGraph` over `M_2(ℤ)`:
`w(0, 1) = !![1, 1; 0, 1]`, `w(1, 2) = 1`, `w(2, 3) = 1`, `w(3, 0) = !![1, 0; 1, 1]`. -/
def thm52BaseMat : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℤ) :=
  fun i j =>
    if i = 0 ∧ j = 1 then !![1, 1; 0, 1]
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then 1
    else if i = 3 ∧ j = 0 then !![1, 0; 1, 1]
    else 0

/-- Even after repairing the printed nonexistent-edge typo `(v, a) -> (a, v)` and `(v', b) -> (b, v')`,
the crossover-weighted matrix on `thm52CrossoverGraph` assigns `w'(4, 1) = !![1, 1; 0, 1]`,
`w'(3, 0) = !![1, 0; 1, 1]`, and `1` on all other edges of `thm52CrossoverGraph`. -/
def thm52CrossoverMat : Matrix (Fin 6) (Fin 6) (Matrix (Fin 2) (Fin 2) ℤ) :=
  fun i j =>
    if i = 4 ∧ j = 1 then !![1, 1; 0, 1]
    else if i = 3 ∧ j = 0 then !![1, 0; 1, 1]
    else if thm52CrossoverGraph.adj i j then 1
    else 0

/-- Scalar unit-weighted adjacency matrix of `thm52BaseGraph` over `ℤ`. -/
def thm52BaseScalarMat : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if thm52BaseGraph.adj i j then 1 else 0

/-- Scalar unit-weighted adjacency matrix of `thm52CrossoverGraph` over `ℤ`. -/
def thm52CrossoverScalarMat : Matrix (Fin 6) (Fin 6) ℤ := fun i j => if thm52CrossoverGraph.adj i j then 1 else 0

/-- **Three-Way Concrete Refutation of Falsified `Theorem 5.2` (Planar Crossover Gadget):**
1. **Missing edges in printed weight assignment:** Neither `(v, a) = (1, 4)` nor `(v', b) = (3, 5)`
   exists in `thm52CrossoverGraph`.
2. **Non-commutative Cayley order corruption:** Even after relocating weights onto the existing
   edges `(a, v) = (4, 1)` and `(b, v') = (5, 3)`, moving edge weights to rows `4, 5` after row `3`
   changes `cayleyPermMat` over `M_2(ℤ)` from `!![2, 1; 1, 1]` to `!![1, 1; 1, 2]` (disagreeing at
   entry `(0, 0)`: `2 ≠ 1`).
3. **Cycle-cover parity flip (`C-det` sign reversal even over commutative `ℤ`):** On the unit-weight
   instance, `cayleyDetMat thm52BaseScalarMat = -1` (single 4-cycle) whereas
   `cayleyDetMat thm52CrossoverScalarMat = 1` (two disjoint 3-cycles), so `C-det(G') ≠ C-det(G)`. -/
theorem er14_thm52_planar_crossover_refutation :
    thm52CrossoverGraph.adj 1 4 = false ∧
    thm52CrossoverGraph.adj 3 5 = false ∧
    cayleyPermMat thm52BaseMat ≠ cayleyPermMat thm52CrossoverMat ∧
    (cayleyPermMat thm52BaseMat) 0 0 = 2 ∧
    (cayleyPermMat thm52CrossoverMat) 0 0 = 1 ∧
    cayleyDetMat thm52BaseScalarMat = -1 ∧
    cayleyDetMat thm52CrossoverScalarMat = 1 := by
  have h14 : thm52CrossoverGraph.adj 1 4 = false := by decide
  have h35 : thm52CrossoverGraph.adj 3 5 = false := by decide
  -- Unique cycle cover of `thm52BaseGraph`: the 4-cycle `(0 1 2 3)`.
  let σ4 : Equiv.Perm (Fin 4) := finCycleShift 4
  have hcov4 : ∀ σ : Equiv.Perm (Fin 4), thm52BaseGraph.IsCycleCover σ ↔ σ = σ4 := by
    intro σ; constructor
    · intro h
      have h0 : σ 0 = 1 := by simpa [thm52BaseGraph] using h 0
      have h1 : σ 1 = 2 := by simpa [thm52BaseGraph] using h 1
      have h2 : σ 2 = 3 := by simpa [thm52BaseGraph] using h 2
      have h3 : σ 3 = 0 := by simpa [thm52BaseGraph] using h 3
      ext i; fin_cases i <;> simp [σ4, finCycleShift, h0, h1, h2, h3]
    · rintro rfl i; fin_cases i <;> decide
  -- Unique cycle cover of `thm52CrossoverGraph`: `(0 5 3)(1 2 4)`.
  let σ6 : Equiv.Perm (Fin 6) :=
    { toFun := ![5, 2, 4, 0, 1, 3]
      invFun := ![3, 4, 1, 5, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  have hcov6 : ∀ σ : Equiv.Perm (Fin 6), thm52CrossoverGraph.IsCycleCover σ ↔ σ = σ6 := by
    intro σ; constructor
    · intro h
      have h0 : σ 0 = 5 := by simpa [thm52CrossoverGraph] using h 0
      have h1 : σ 1 = 2 := by simpa [thm52CrossoverGraph] using h 1
      have h2 : σ 2 = 4 := by simpa [thm52CrossoverGraph] using h 2
      have h3 : σ 3 = 0 := by simpa [thm52CrossoverGraph] using h 3
      have h4 : σ 4 = 5 ∨ σ 4 = 1 := by simpa [thm52CrossoverGraph] using h 4
      have h4' : σ 4 = 1 := h4.resolve_left fun h45 => by
        have := σ.injective (h45.trans h0.symm); exact (by decide : (4 : Fin 6) ≠ 0) this
      have h5 : σ 5 = 4 ∨ σ 5 = 3 := by simpa [thm52CrossoverGraph] using h 5
      have h5' : σ 5 = 3 := h5.resolve_left fun h54 => by
        have := σ.injective (h54.trans h2.symm); exact (by decide : (5 : Fin 6) ≠ 2) this
      ext i; fin_cases i <;> simp [σ6, h0, h1, h2, h3, h4', h5']
    · rintro rfl i; fin_cases i <;> decide
  have hsupp4M : MatrixSupportedOn thm52BaseGraph thm52BaseMat := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [thm52BaseGraph, thm52BaseMat]
  have hsupp6M : MatrixSupportedOn thm52CrossoverGraph thm52CrossoverMat := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [thm52CrossoverGraph, thm52CrossoverMat]
  have hsupp4S : MatrixSupportedOn thm52BaseGraph thm52BaseScalarMat := by intro i j h; simp [thm52BaseScalarMat, h]
  have hsupp6S : MatrixSupportedOn thm52CrossoverGraph thm52CrossoverScalarMat := by
    intro i j h; simp [thm52CrossoverScalarMat, h]
  have hP4 : cayleyPermMat thm52BaseMat = !![2, 1; 1, 1] := by
    rw [cayleyPermMat_eq_sum_cycleCovers hsupp4M, Finset.sum_eq_single σ4]
    · rw [ite_eq_left_iff.mpr fun h => absurd ((hcov4 σ4).mpr rfl) h]
      simp only [orderedProd, List.finRange_succ, List.finRange_zero,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, σ4, finCycleShift, thm52BaseMat]
      refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
    · intro σ _ hne; simp [(hcov4 σ).not.mpr hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP6 : cayleyPermMat thm52CrossoverMat = !![1, 1; 1, 2] := by
    rw [cayleyPermMat_eq_sum_cycleCovers hsupp6M, Finset.sum_eq_single σ6]
    · rw [ite_eq_left_iff.mpr fun h => absurd ((hcov6 σ6).mpr rfl) h]
      simp only [orderedProd, List.finRange_succ, List.finRange_zero,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, σ6, Equiv.coe_fn_mk,
        thm52CrossoverMat, thm52CrossoverGraph]
      refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> decide
    · intro σ _ hne; simp [(hcov6 σ).not.mpr hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hD4 : cayleyDetMat thm52BaseScalarMat = -1 := by
    rw [cayleyDetMat_eq_sum_cycleCovers hsupp4S, Finset.sum_eq_single σ4]
    · have hs4 : Equiv.Perm.sign σ4 = -1 := by decide
      rw [ite_eq_left_iff.mpr fun h => absurd ((hcov4 σ4).mpr rfl) h, hs4]
      simp [orderedProd, List.finRange_succ, σ4, finCycleShift, thm52BaseScalarMat, thm52BaseGraph]
    · intro σ _ hne; simp [(hcov4 σ).not.mpr hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hD6 : cayleyDetMat thm52CrossoverScalarMat = 1 := by
    rw [cayleyDetMat_eq_sum_cycleCovers hsupp6S, Finset.sum_eq_single σ6]
    · have hs6 : Equiv.Perm.sign σ6 = 1 := by decide
      rw [ite_eq_left_iff.mpr fun h => absurd ((hcov6 σ6).mpr rfl) h, hs6]
      simp [orderedProd, List.finRange_succ, σ6, thm52CrossoverScalarMat, thm52CrossoverGraph]
    · intro σ _ hne; simp [(hcov6 σ).not.mpr hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hneMat : cayleyPermMat thm52BaseMat ≠ cayleyPermMat thm52CrossoverMat := by rw [hP4, hP6]; decide
  refine ⟨h14, h35, hneMat, ?_, ?_, hD4, hD6⟩
  · rw [hP4]; rfl
  · rw [hP6]; rfl

/-! ## Section 4: `nc-Sym_{n,n}`, `snc-Sym_{n,n}`, `Theorem 5.3`, and `Corollaries 5.1–5.2` -/

/-- Weighted full symmetric non-commutative polynomial `∑_{σ ∈ S_n} w(σ) · x_{σ 0} … x_{σ(n-1)}`. -/
noncomputable def weightedSymNN (F : Type*) [Semiring F] (n : Nat)
    (w : Equiv.Perm (Fin n) → F) : NCPoly F n :=
  ∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn σ) (w σ)

/-- Full non-commutative elementary symmetric polynomial `nc-Sym_{n,n}(x_0, …, x_{n-1})`. -/
noncomputable def ncSymNN (F : Type*) [Semiring F] (n : Nat) : NCPoly F n := weightedSymNN F n (fun _ => 1)

/-- Signed non-commutative elementary symmetric polynomial
`snc-Sym_{n,n}(x_0, …, x_{n-1}) = ∑_{σ ∈ S_n} sign(σ) · x_{σ 0} … x_{σ(n-1)}`
(fixing the printed `x_{i, σ(i)}` subscript typo in `Corollary 5.1`). -/
noncomputable def sncSymNN (F : Type*) [Ring F] (n : Nat) : NCPoly F n :=
  weightedSymNN F n (fun σ => ((Equiv.Perm.sign σ : ℤ) : F))

/-- General non-commutative elementary symmetric polynomial `nc-Sym_{n,d}` of degree `d`. -/
noncomputable def ncSym (F : Type*) [Semiring F] (n d : Nat) : NCPoly F n :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    if hS : S.card = d then
      ∑ σ : Equiv.Perm (Fin d), ncMonomial (List.ofFn fun j => S.orderEmbOfFin hS (σ j)) 1
    else 0

/-- At `d = n`, `ncSym F n n = ncSymNN F n`. -/
theorem ncSym_self_eq_ncSymNN (F : Type*) [Semiring F] (n : Nat) :
    ncSym F n n = ncSymNN F n := by
  have huniv : ((Finset.univ : Finset (Fin n)).powersetCard n) = {Finset.univ} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by subst h; simp⟩
  rw [ncSym, huniv, Finset.sum_singleton]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  simp only [hcard, ↓reduceDIte, ncSymNN, weightedSymNN]; apply Finset.sum_congr rfl; intro σ _; congr 2; funext j
  let idEmb : Fin n ↪o Fin n := ⟨Equiv.refl (Fin n), Iff.rfl⟩
  have hemb : (Finset.univ : Finset (Fin n)).orderEmbOfFin hcard = idEmb := by
    have huniq := Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) idEmb.strictMono
    exact RelEmbedding.ext fun i => (congrFun huniq i).symm
  rw [hemb]; rfl

/-- Left variable embedding `x_{i, j}` inside `Fin (n * n + n)`. -/
def xVarIdx (n : Nat) (p : Fin (n * n)) : Fin (n * n + n) := ⟨p.val, by omega⟩

/-- Right variable embedding `y_j` inside `Fin (n * n + n)`. -/
def yVarIdx (n : Nat) (j : Fin n) : Fin (n * n + n) := ⟨n * n + j.val, by omega⟩

/-- The alternating word `x_{0, f 0} y_{f 0} x_{1, f 1} y_{f 1} … x_{n-1, f(n-1)} y_{f(n-1)}`
of length `2 * n` associated with `f : Fin n → Fin n`. -/
def permFilterWord (n : Nat) (f : Fin n → Fin n) : Fin (2 * n) → Fin (n * n + n) :=
  fun k =>
    if k.val % 2 = 0 then
      xVarIdx n (matVarIdx n ⟨k.val / 2, by omega⟩ (f ⟨k.val / 2, by omega⟩))
    else
      yVarIdx n (f ⟨k.val / 2, by omega⟩)

/-- Explicit `O(n^2)`-size `NCABP F (n * n + n) (2 * n)` computing
`P(X, Y) = ∏_{i = 0}^{n - 1} (∑_{j = 0}^{n - 1} x_{i, j} y_j)` (`Theorem 5.3`). -/
def permFilterABP (F : Type*) [Semiring F] (n : Nat) : NCABP F (n * n + n) (2 * n) where
  width k := if k.val % 2 = 0 then 1 else n
  init _ := 1
  final _ := 1
  edge k hk idx :=
    if hev : k % 2 = 0 then
      fun _ q =>
        if idx.val = (matVarIdx n ⟨k / 2, by omega⟩ ⟨q.val, by
            have hq := q.isLt
            have hodd : ¬ (k + 1) % 2 = 0 := by omega
            simp only [hodd, ↓reduceIte] at hq
            exact hq⟩).val then 1 else 0
    else
      fun p _ => if idx.val = n * n + p.val then 1 else 0

/-- Exact total size of `permFilterABP F n` equals `n * n + n + 1`. -/
theorem permFilterABP_totalSize (F : Type*) [Semiring F] (n : Nat) :
    (permFilterABP F n).totalSize = n * n + n + 1 := by
  simp only [NCABP.totalSize, permFilterABP]
  have hsum : ∀ m : Nat,
      (∑ k : Fin (2 * m + 1), if k.val % 2 = 0 then 1 else n) = m * n + m + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
        have h1 :
            (∑ k : Fin (2 * (m + 1) + 1), if k.val % 2 = 0 then 1 else n) =
            (∑ k : Fin (2 * m + 1), if k.val % 2 = 0 then 1 else n) +
              (if (2 * m + 1) % 2 = 0 then 1 else n) +
              (if (2 * m + 2) % 2 = 0 then 1 else n) := by
          refine (Fintype.sum_equiv (finCongr heq) _
            (fun k : Fin ((2 * m + 1) + 1 + 1) => if k.val % 2 = 0 then 1 else n)
            (fun _ => rfl)).trans ?_
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
        rw [h1, ih]
        have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
        have heven : (2 * m + 2) % 2 = 0 := by omega
        simp only [hodd, heven, ↓reduceIte]; ring
  exact hsum n

/-- Exact word coefficient of `permFilterABP F n`: `1` iff `w = permFilterWord n f` for some
`f : Fin n → Fin n`, and `0` otherwise. -/
theorem permFilterABP_evalWordCoeff (F : Type*) [Semiring F] (n : Nat)
    (w : Fin (2 * n) → Fin (n * n + n)) :
    (permFilterABP F n).evalWordCoeff w = if ∃ f : Fin n → Fin n, w = permFilterWord n f then 1 else 0 := by
  have h0w : (permFilterABP F n).width ⟨0, Nat.zero_lt_succ (2 * n)⟩ = 1 := by simp [permFilterABP]
  have hdw : (permFilterABP F n).width ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ = 1 := by simp [permFilterABP]
  rw [(permFilterABP F n).evalWordCoeff_singleSourceSink h0w hdw (fun _ => rfl) (fun _ => rfl)]
  -- Prove by induction on `r ≤ n` for prefix of length `2 * r`.
  have hpre : ∀ (r : Nat) (hr : r ≤ n) (u : Fin (2 * r) → Fin (n * n + n)),
      (permFilterABP F n).evalPrefix (2 * r) (by omega) u
        ⟨0, by omega⟩ ⟨0, by simp [permFilterABP]⟩ =
      if ∀ i : Fin r, ∃ j : Fin n,
          u ⟨2 * i.val, by omega⟩ = xVarIdx n (matVarIdx n ⟨i.val, by omega⟩ j) ∧
          u ⟨2 * i.val + 1, by omega⟩ = yVarIdx n j then 1 else 0 := by
    intro r
    induction r with
    | zero => intro _ _; simp [NCABP.evalPrefix]
    | succ r ih =>
        intro hr u
        let uPrev : Fin (2 * r) → Fin (n * n + n) := fun i => u ⟨i.val, by omega⟩
        let a := u ⟨2 * r, by omega⟩
        let b := u ⟨2 * r + 1, by omega⟩
        have hstep :
            (permFilterABP F n).evalPrefix (2 * (r + 1)) (by omega) u
              ⟨0, by omega⟩ ⟨0, by simp [permFilterABP]⟩ =
            (permFilterABP F n).evalPrefix (2 * r) (by omega) uPrev
              ⟨0, by omega⟩ ⟨0, by simp [permFilterABP]⟩ *
              (∑ j : Fin n, (if a.val = (matVarIdx n ⟨r, by omega⟩ j).val then (1 : F) else 0) *
                (if b.val = n * n + j.val then (1 : F) else 0)) := by
          have hw2 : 0 < (permFilterABP F n).width ⟨2 * r + 1 + 1, by omega⟩ := by
            have hev2 : (2 * r + 1 + 1) % 2 = 0 := by omega
            simp [permFilterABP, hev2]
          change ((permFilterABP F n).evalPrefix (2 * r + 1) (by omega) (fun j => u j.castSucc) *
              (permFilterABP F n).edge (2 * r + 1) (by omega) b)
              ⟨0, by omega⟩ ⟨0, hw2⟩ = _
          have h2r1 :
              (permFilterABP F n).evalPrefix (2 * r + 1) (by omega) (fun j => u j.castSucc) =
              (permFilterABP F n).evalPrefix (2 * r) (by omega) uPrev *
                (permFilterABP F n).edge (2 * r) (by omega) a := rfl
          rw [h2r1, Matrix.mul_assoc, Matrix.mul_apply]
          have hsum1 : ∀ g : Fin ((permFilterABP F n).width ⟨2 * r, by omega⟩) → F,
              (∑ x, g x) = g ⟨0, by simp [permFilterABP]⟩ := by
            intro g
            rw [Finset.sum_eq_single ⟨0, by simp [permFilterABP]⟩]
            · intro x _ hx; exfalso; apply hx; apply Fin.ext; have hxlt := x.isLt; simp [permFilterABP] at hxlt; omega
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hsum1]; congr 1; rw [Matrix.mul_apply]
          have hodd : ¬ (2 * r + 1) % 2 = 0 := by omega
          have heven : (2 * r) % 2 = 0 := by omega
          have hw_odd : (permFilterABP F n).width ⟨2 * r + 1, by omega⟩ = n := by simp [permFilterABP]
          refine Fintype.sum_equiv (finCongr hw_odd) _ _ fun q => ?_; congr 1
          · simp only [permFilterABP, heven, ↓reduceDIte]
            apply if_congr _ rfl rfl; refine iff_of_eq (congrArg (fun x : Fin (n * n) => a.val = x.val) ?_)
            congr 1; exact Fin.ext (show 2 * r / 2 = r by omega)
          · simp only [permFilterABP, hodd, ↓reduceDIte]; rfl
        rw [hstep, ih (by omega) uPrev]
        have hsum_pair :
            (∑ j : Fin n, (if a.val = (matVarIdx n ⟨r, by omega⟩ j).val then (1 : F) else 0) *
              (if b.val = n * n + j.val then (1 : F) else 0)) =
            if ∃ j : Fin n, a = xVarIdx n (matVarIdx n ⟨r, by omega⟩ j) ∧ b = yVarIdx n j then 1 else 0 := by
          by_cases hex : ∃ j : Fin n, a = xVarIdx n (matVarIdx n ⟨r, by omega⟩ j) ∧ b = yVarIdx n j
          · obtain ⟨j0, ha0, hb0⟩ := hex
            rw [ite_eq_left_iff.mpr fun h => absurd ⟨j0, ha0, hb0⟩ h, Finset.sum_eq_single j0]
            · simp [ha0, hb0, xVarIdx, yVarIdx]
            · intro j _ hne
              have hbv : b.val ≠ n * n + j.val := by
                rw [hb0]; simp only [yVarIdx]; intro h; exact hne (Fin.ext (by omega))
              simp [hbv]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [ite_eq_right_iff.mpr fun h => absurd h hex]
            apply Finset.sum_eq_zero; intro j _
            by_cases ha : a.val = (matVarIdx n ⟨r, by omega⟩ j).val
            · have hb : b.val ≠ n * n + j.val := fun hb =>
                hex ⟨j, Fin.ext ha, Fin.ext hb⟩
              simp [hb]
            · simp [ha]
        rw [hsum_pair]
        have hiff :
            ((∀ i : Fin r, ∃ j : Fin n, uPrev ⟨2 * i.val, by omega⟩ = xVarIdx n (matVarIdx n ⟨i.val, by omega⟩ j) ∧
                uPrev ⟨2 * i.val + 1, by omega⟩ = yVarIdx n j) ∧
             (∃ j : Fin n, a = xVarIdx n (matVarIdx n ⟨r, by omega⟩ j) ∧ b = yVarIdx n j)) ↔
            (∀ i : Fin (r + 1), ∃ j : Fin n, u ⟨2 * i.val, by omega⟩ = xVarIdx n (matVarIdx n ⟨i.val, by omega⟩ j) ∧
                u ⟨2 * i.val + 1, by omega⟩ = yVarIdx n j) := by
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hir : i.val < r
            · exact h1 ⟨i.val, hir⟩
            · have hieq : i.val = r := by have := i.isLt; omega
              simpa [a, b, hieq] using h2
          · intro hall
            exact ⟨fun i => hall ⟨i.val, by omega⟩, hall ⟨r, Nat.lt_succ_self r⟩⟩
        by_cases h1 : ∀ i : Fin r, ∃ j : Fin n,
            uPrev ⟨2 * i.val, by omega⟩ = xVarIdx n (matVarIdx n ⟨i.val, by omega⟩ j) ∧
            uPrev ⟨2 * i.val + 1, by omega⟩ = yVarIdx n j
        · by_cases h2 : ∃ j : Fin n, a = xVarIdx n (matVarIdx n ⟨r, by omega⟩ j) ∧ b = yVarIdx n j
          · simp [h1, h2, hiff.mp ⟨h1, h2⟩]
          · simp [h1, h2, mt (fun h => (hiff.mpr h).2) h2]
        · simp [h1, mt (fun h => (hiff.mpr h).1) h1]
  rw [hpre n (le_refl n) w]
  have hiff :
      (∀ i : Fin n, ∃ j : Fin n, w ⟨2 * i.val, by omega⟩ = xVarIdx n (matVarIdx n i j) ∧
        w ⟨2 * i.val + 1, by omega⟩ = yVarIdx n j) ↔
      (∃ f : Fin n → Fin n, w = permFilterWord n f) := by
    constructor
    · intro hall
      choose f hf using hall
      refine ⟨f, funext fun k => ?_⟩; simp only [permFilterWord]
      by_cases hev : k.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hkeq : k = ⟨2 * (k.val / 2), by omega⟩ := Fin.ext (show k.val = 2 * (k.val / 2) by omega)
        rw [congrArg w hkeq, (hf ⟨k.val / 2, by omega⟩).1]
      · simp only [hev, ↓reduceIte]
        have hkeq : k = ⟨2 * (k.val / 2) + 1, by omega⟩ := Fin.ext (show k.val = 2 * (k.val / 2) + 1 by omega)
        rw [congrArg w hkeq, (hf ⟨k.val / 2, by omega⟩).2]
    · rintro ⟨f, rfl⟩ i
      refine ⟨f i, ?_, ?_⟩
      · simp [permFilterWord]
      · have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        simp [permFilterWord, hdiv]
  exact if_congr hiff rfl rfl

/-- Algebra homomorphism substituting `x_j ↦ (∑_{p : Fin (n*n)} x_p) * y_j` from `NCPoly F n` to
`NCPoly F (n * n + n)` (`Theorem 5.3`). -/
noncomputable def substEllYHom (F : Type*) [CommSemiring F] (n : Nat) :
    NCPoly F n →ₐ[F] NCPoly F (n * n + n) :=
  MonoidAlgebra.lift F (NCPoly F (n * n + n)) (FreeMonoid (Fin n))
    (FreeMonoid.lift fun j : Fin n => (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n j))

/-- Algebra homomorphism setting `x_p ↦ x_p` and `y_j ↦ 1` from `NCPoly F (n * n + n)` to
`NCPoly F (n * n)` (`Theorem 5.3`). -/
noncomputable def dropYHom (F : Type*) [CommSemiring F] (n : Nat) :
    NCPoly F (n * n + n) →ₐ[F] NCPoly F (n * n) :=
  MonoidAlgebra.lift F (NCPoly F (n * n)) (FreeMonoid (Fin (n * n + n)))
    (FreeMonoid.lift fun idx : Fin (n * n + n) => if h : idx.val < n * n then ncVar F ⟨idx.val, h⟩ else 1)

/-- Circuit substitution replacing each input variable `j : Fin n` by `(∑ p, x_p) * y_j`
(computing `substEllYHom F n C.eval` with size `≤ C.size + 2 * (n * n) + 2 * n + 3`). -/
theorem circuit_substEllY {F : Type*} [CommSemiring F] {n : Nat} (C : NCCircuit F n) :
    ∃ C' : NCCircuit F (n * n + n),
      C'.eval = substEllYHom F n C.eval ∧
      C'.size ≤ C.size + 2 * (n * n) + 2 * n + 3 := by
  -- Step 1: push all `x_p` variables and sum them into `ℓ = ∑ p, x_p`.
  have hxVars : ∀ (ps : List (Fin (n * n))) (b : NCGateBuilder F (n * n + n)),
      { res : NCGateBuilder F (n * n + n) × List Nat //
        b.Extends res.1 ∧
        res.2.length = ps.length ∧
        res.1.gates.length = b.gates.length + ps.length ∧
        (∀ idx ∈ res.2, idx < res.1.gates.length) ∧
        res.2.map (evalNCGates res.1.gates) = ps.map fun p => ncVar F (xVarIdx n p) } := by
    intro ps
    induction ps with
    | nil =>
        intro b
        exact ⟨(b, []), b.extends_refl, rfl, by simp, fun _ h => absurd h (List.not_mem_nil), rfl⟩
    | cons p rest ih =>
        intro b
        let b1 := b.push (.var (xVarIdx n p)) trivial
        obtain ⟨⟨b2, rIdxs⟩, hext, hlen, hsz, hmem, hmap⟩ := ih b1
        refine ⟨(b2, b.gates.length :: rIdxs), (b.extends_push _ _).trans hext,
          by simp [hlen], by simp [b1] at hsz ⊢; omega, ?_, ?_⟩
        · intro idx hidx
          simp only [List.mem_cons] at hidx; rcases hidx with rfl | hr
          · exact Nat.lt_of_lt_of_le (by simp [b1]) hext.length_le
          · exact hmem idx hr
        · simp only [List.map_cons, hmap]
          congr 1
          rw [hext.evalNC_eq (by simp [b1]), NCGateBuilder.evalNC_push_var]
  obtain ⟨⟨bX, xIdxs⟩, _, hxlen, hxsz, hxmem, hxmap⟩ :=
    hxVars (List.finRange (n * n)) (NCGateBuilder.empty F (n * n + n))
  dsimp only at hxlen hxsz hxmem hxmap; obtain ⟨⟨bEll, ellIdx⟩, _, hellLt, hellSz, hellEv⟩ := bX.pushSum xIdxs hxmem
  dsimp only at hellLt hellSz hellEv
  have hellPoly : evalNCGates bEll.gates ellIdx = ∑ p : Fin (n * n), ncVar F (xVarIdx n p) := by
    rw [hellEv, hxmap, (List.sum_toFinset _ (List.nodup_finRange (n * n))).symm]
    have htoF : (List.finRange (n * n)).toFinset = Finset.univ := by ext p; simp
    rw [htoF]
  -- Step 2: for each `j : Fin n`, push `y_j` and `ℓ * y_j`.
  have hyProds : ∀ (js : List (Fin n)) (b : NCGateBuilder F (n * n + n)) (_hext : bEll.Extends b),
      { res : NCGateBuilder F (n * n + n) × (Fin n → Nat) //
        b.Extends res.1 ∧
        res.1.gates.length = b.gates.length + 2 * js.length ∧
        ∀ j ∈ js, res.2 j < res.1.gates.length ∧
          evalNCGates res.1.gates (res.2 j) =
            (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n j) } := by
    intro js
    induction js with
    | nil =>
        intro b _
        exact ⟨(b, fun _ => 0), b.extends_refl, by simp, fun _ h => absurd h (List.not_mem_nil)⟩
    | cons j rest ih =>
        intro b hext
        let b1 := b.push (.var (yVarIdx n j)) trivial
        have hell1 : ellIdx < b1.gates.length :=
          Nat.lt_of_lt_of_le hellLt ((hext.trans (b.extends_push _ _)).length_le)
        let b2 := b1.push (.mul ellIdx b.gates.length) ⟨hell1, by simp [b1]⟩
        obtain ⟨⟨b3, mapR⟩, hext23, hszR, hinvR⟩ :=
          ih b2 (hext.trans ((b.extends_push _ _).trans (b1.extends_push _ _)))
        let map' : Fin n → Nat := fun j' => if j' = j then b1.gates.length else mapR j'
        refine ⟨(b3, map'), ((b.extends_push _ _).trans (b1.extends_push _ _)).trans hext23,
          by simp [b2, b1] at hszR ⊢; omega, ?_⟩
        intro j' hj'
        by_cases heq : j' = j
        · subst heq
          simp only [map', ↓reduceIte]
          refine ⟨Nat.lt_of_lt_of_le (by simp [b2]) hext23.length_le, ?_⟩
          rw [hext23.evalNC_eq (by simp [b2]), NCGateBuilder.evalNC_push_mul b1 hell1 (by simp [b1]),
            (hext.trans (b.extends_push _ _)).evalNC_eq hellLt, hellPoly,
            NCGateBuilder.evalNC_push_var]
        · simp only [map', heq, ↓reduceIte]; exact hinvR j' ((List.mem_cons.mp hj').resolve_left heq)
  obtain ⟨⟨bY, varIdx⟩, _, hYsz, hYinv⟩ := hyProds (List.finRange n) bEll bEll.extends_refl; dsimp only at hYsz hYinv
  -- Step 3: translate each gate of `C` in order.
  have hcopy : ∀ (r : Nat) (hr : r ≤ C.gates.length),
      { res : NCGateBuilder F (n * n + n) × ((k : Nat) → k < r → Nat) //
        bY.Extends res.1 ∧
        res.1.gates.length ≤ bY.gates.length + r ∧
        ∀ k (hk : k < r), res.2 k hk < res.1.gates.length ∧
          evalNCGates res.1.gates (res.2 k hk) = substEllYHom F n (evalNCGates C.gates k) } := by
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨(bY, fun _ hk => absurd hk (Nat.not_lt_zero _)), bY.extends_refl, by simp,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ r ih =>
        intro hr; obtain ⟨⟨b0, idx0⟩, hext0, hsz0, hinv0⟩ := ih (Nat.le_of_succ_le hr)
        dsimp only at hext0 hsz0 hinv0; have hwf := C.wf r hr
        have hstep :
            { p : NCGateBuilder F (n * n + n) × Nat //
              b0.Extends p.1 ∧ p.2 < p.1.gates.length ∧ p.1.gates.length ≤ b0.gates.length + 1 ∧
              evalNCGates p.1.gates p.2 = substEllYHom F n (evalNCGates C.gates r) } := by
          cases hgr : C.gates[r]'hr with
          | const c =>
              let b1 := b0.push (.const c) trivial
              refine ⟨(b1, b0.gates.length), b0.extends_push _ trivial, by simp [b1], by simp [b1], ?_⟩
              have hlt : r < C.gates.length := hr
              have hCr : evalNCGates C.gates r = ncConst c := by rw [evalNCGates]; simp only [hlt, ↓reduceDIte, hgr]
              rw [hCr, NCGateBuilder.evalNC_push_const]; have h1f : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
              simp only [substEllYHom, ncConst, ncMonomial, MonoidAlgebra.lift_single, h1f,
                map_one, Algebra.smul_def, mul_one]
              rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
                MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
          | var j =>
              have hj := hYinv j (List.mem_finRange j)
              refine ⟨(b0, varIdx j), b0.extends_refl, Nat.lt_of_lt_of_le hj.1 hext0.length_le,
                by dsimp only; omega, ?_⟩
              have hlt : r < C.gates.length := hr
              have hCr : evalNCGates C.gates r = ncVar F j := by rw [evalNCGates]; simp only [hlt, ↓reduceDIte, hgr]
              rw [hCr, hext0.evalNC_eq hj.1, hj.2]; simp [substEllYHom, ncVar, ncMonomial]
          | add l r' =>
              rw [hgr] at hwf; obtain ⟨hl, hr'⟩ := hwf
              let b1 := b0.push (.add (idx0 l hl) (idx0 r' hr'))
                ⟨(hinv0 l hl).1, (hinv0 r' hr').1⟩
              refine ⟨(b1, b0.gates.length),
                b0.extends_push (.add (idx0 l hl) (idx0 r' hr')) ⟨(hinv0 l hl).1, (hinv0 r' hr').1⟩,
                by simp [b1], by simp [b1], ?_⟩
              have hlt : r < C.gates.length := hr
              have hCr : evalNCGates C.gates r = evalNCGates C.gates l + evalNCGates C.gates r' := by
                rw [evalNCGates]; simp only [hlt, ↓reduceDIte, hgr, hl, hr']
              rw [hCr, map_add, NCGateBuilder.evalNC_push_add b0 (hinv0 l hl).1 (hinv0 r' hr').1,
                (hinv0 l hl).2, (hinv0 r' hr').2]
          | mul l r' =>
              rw [hgr] at hwf; obtain ⟨hl, hr'⟩ := hwf
              let b1 := b0.push (.mul (idx0 l hl) (idx0 r' hr'))
                ⟨(hinv0 l hl).1, (hinv0 r' hr').1⟩
              refine ⟨(b1, b0.gates.length),
                b0.extends_push (.mul (idx0 l hl) (idx0 r' hr')) ⟨(hinv0 l hl).1, (hinv0 r' hr').1⟩,
                by simp [b1], by simp [b1], ?_⟩
              have hlt : r < C.gates.length := hr
              have hCr : evalNCGates C.gates r = evalNCGates C.gates l * evalNCGates C.gates r' := by
                rw [evalNCGates]; simp only [hlt, ↓reduceDIte, hgr, hl, hr']
              rw [hCr, map_mul, NCGateBuilder.evalNC_push_mul b0 (hinv0 l hl).1 (hinv0 r' hr').1,
                (hinv0 l hl).2, (hinv0 r' hr').2]
        obtain ⟨⟨b1, idxR⟩, hext1, hltR, hsz1, hevR⟩ := hstep; dsimp only at hext1 hltR hsz1 hevR
        let idx1 : (k : Nat) → k < r + 1 → Nat := fun k hk => if hlt : k < r then idx0 k hlt else idxR
        refine ⟨(b1, idx1), hext0.trans hext1, by dsimp only; omega, ?_⟩
        intro k hk
        by_cases hlt : k < r
        · simp only [idx1, hlt, ↓reduceDIte]
          exact ⟨Nat.lt_of_lt_of_le (hinv0 k hlt).1 hext1.length_le,
            (hext1.evalNC_eq (hinv0 k hlt).1).trans (hinv0 k hlt).2⟩
        · have hkeq : k = r := by omega
          subst hkeq; simp only [idx1, lt_irrefl, ↓reduceDIte]; exact ⟨hltR, hevR⟩
  obtain ⟨⟨bF, idxF⟩, _, hFsz, hFinv⟩ := hcopy C.gates.length (le_refl _)
  dsimp only at hFsz hFinv; have hkLast : C.gates.length - 1 < C.gates.length := Nat.sub_lt C.hpos Nat.zero_lt_one
  obtain ⟨C', hC'sz, hC'ev⟩ := bF.finalize (idxF (C.gates.length - 1) hkLast) (hFinv _ hkLast).1; refine ⟨C', ?_, ?_⟩
  · rw [hC'ev, (hFinv _ hkLast).2]; rfl
  · simp only [NCGateBuilder.empty, List.length_nil, zero_add, List.length_finRange] at hxsz hxlen hYsz
    change C'.size ≤ C.gates.length + 2 * (n * n) + 2 * n + 3; omega

/-- Circuit specialization setting every `y_j` variable (`idx ≥ n * n`) to `1` without increasing
circuit size (`D'.size = D.size`). -/
theorem circuit_dropY {F : Type*} [CommSemiring F] {n : Nat} (D : NCCircuit F (n * n + n)) :
    ∃ D' : NCCircuit F (n * n), D'.eval = dropYHom F n D.eval ∧ D'.size = D.size := by
  let mapG : NCGate F (n * n + n) → NCGate F (n * n)
    | .const c => .const c
    | .var idx => if h : idx.val < n * n then .var ⟨idx.val, h⟩ else .const 1
    | .add l r => .add l r
    | .mul l r => .mul l r
  have hwf : ∀ (k : Nat) (hk : k < (D.gates.map mapG).length),
      ((D.gates.map mapG)[k]'hk).InputsLt k := by
    intro k hk
    have hk' : k < D.gates.length := by simpa using hk
    rw [List.getElem_map]; have h := D.wf k hk'
    cases hgk : D.gates[k]'hk' with
    | const _ => trivial
    | var idx => simp only [mapG]; split_ifs <;> trivial
    | add l r => rw [hgk] at h; exact h
    | mul l r => rw [hgk] at h; exact h
  let D' : NCCircuit F (n * n) := ⟨D.gates.map mapG, by simpa using D.hpos, hwf⟩
  have hev : ∀ k : Nat, evalNCGates D'.gates k = dropYHom F n (evalNCGates D.gates k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        rw [evalNCGates, evalNCGates]
        by_cases hk : k < D.gates.length
        · have hk' : k < D'.gates.length := by simpa [D'] using hk
          simp only [hk, hk', ↓reduceDIte, D', List.getElem_map]
          cases D.gates[k]'hk with
          | const c => simp [mapG, dropYHom, ncConst, ncMonomial, MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
          | var idx =>
              by_cases h : idx.val < n * n <;>
                simp [mapG, dropYHom, h, ncVar, ncMonomial, ncConst]
              rfl
          | add l r =>
              by_cases hl : l < k <;> by_cases hr : r < k
              · simp only [mapG, hl, hr, ↓reduceDIte, map_add]
                change evalNCGates D'.gates l + evalNCGates D'.gates r = _; rw [ih l hl, ih r hr]
              · simp [mapG, hl, hr]
              · simp [mapG, hl]
              · simp [mapG, hl]
          | mul l r =>
              by_cases hl : l < k <;> by_cases hr : r < k
              · simp only [mapG, hl, hr, ↓reduceDIte, map_mul]
                change evalNCGates D'.gates l * evalNCGates D'.gates r = _; rw [ih l hl, ih r hr]
              · simp [mapG, hl, hr]
              · simp [mapG, hl]
              · simp [mapG, hl]
        · have hk' : ¬ k < D'.gates.length := by simpa [D'] using hk
          simp [hk, hk']
  refine ⟨D', ?_, by simp [NCCircuit.size, D']⟩
  simpa [NCCircuit.eval, D'] using hev (D.gates.length - 1)

/-- Unified algebraic core of `Theorem 5.3` and `Corollary 5.1`:
for any permutation weight `w : Equiv.Perm (Fin n) → F`,
`dropYHom (ncHadamard (substEllYHom (weightedSymNN F n w)) (permFilterABP F n).evalPoly) =
∑ σ ∈ S_n, ncMonomial (List.ofFn (permWord n σ)) (w σ)`. -/
theorem er14_symWeight_hadamard_identity {F : Type*} [CommSemiring F] (n : Nat)
    (w : Equiv.Perm (Fin n) → F) :
    dropYHom F n (ncHadamard (substEllYHom F n (weightedSymNN F n w)) (permFilterABP F n).evalPoly) =
      ∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permWord n σ)) (w σ) := by
  -- First compute `ncHadamard (substEllYHom (weightedSymNN F n w)) (permFilterABP F n).evalPoly`.
  have hhad :
      ncHadamard (substEllYHom F n (weightedSymNN F n w)) (permFilterABP F n).evalPoly =
      ∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permFilterWord n σ)) (w σ) := by
    apply eq_of_isHomog_of_ncCoeff_ofFn
      (isHomogNCPoly_ncHadamard_right (permFilterABP F n).evalPoly_isHomog)
    · apply isHomogNCPoly_sum; intro σ _; simpa using isHomogNCPoly_ncMonomial (List.ofFn (permFilterWord n σ)) (w σ)
    · intro u
      rw [ncCoeff_ncHadamard, (permFilterABP F n).ncCoeff_evalPoly_ofFn u, permFilterABP_evalWordCoeff]
      by_cases hex : ∃ f : Fin n → Fin n, u = permFilterWord n f
      · obtain ⟨f, rfl⟩ := hex
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨f, rfl⟩ h, mul_one]
        -- Compute `ncCoeff (List.ofFn (permFilterWord n f)) (substEllYHom (weightedSymNN F n w))`.
        have hsubst_mon : ∀ (σ : Equiv.Perm (Fin n)),
            substEllYHom F n (ncMonomial (List.ofFn σ) (w σ)) =
              ∑ p : Fin n → Fin (n * n),
                ncMonomial
                  (List.ofFn fun k : Fin (2 * n) => if k.val % 2 = 0 then xVarIdx n (p ⟨k.val / 2, by omega⟩)
                    else yVarIdx n (σ ⟨k.val / 2, by omega⟩))
                  (w σ) := by
          intro σ
          have hlift :
              substEllYHom F n (ncMonomial (List.ofFn σ) (w σ)) =
                ncConst (w σ) *
                  orderedProd (fun i : Fin n =>
                    (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (σ i))) := by
            simp only [substEllYHom, ncMonomial, MonoidAlgebra.lift_single, Algebra.smul_def]
            have hsc : algebraMap F (NCPoly F (n * n + n)) (w σ) = ncConst (w σ) := by
              simp [ncConst, ncMonomial, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
                MonoidAlgebra.smul_single]
            rw [hsc]; congr 1
            have hof : ∀ {k : Nat} (g : Fin k → Fin n),
                FreeMonoid.lift (fun j : Fin n =>
                  (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n j))
                  (FreeMonoid.ofList (List.ofFn g)) =
                orderedProd (fun i : Fin k =>
                  (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (g i))) := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ih =>
                  intro g; rw [List.ofFn_succ]
                  have hcons : FreeMonoid.ofList (g 0 :: List.ofFn fun i : Fin k => g i.succ) =
                      FreeMonoid.of (g 0) * FreeMonoid.ofList (List.ofFn fun i : Fin k => g i.succ) := rfl
                  rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih]
                  simp [orderedProd, List.finRange_succ, List.map_map, Function.comp_def]
            exact hof σ
          rw [hlift]
          -- Expand `orderedProd` of sums over `p : Fin n → Fin (n * n)` by induction on `m`.
          have hexp : ∀ (m : Nat) (g : Fin m → Fin n),
              orderedProd (fun i : Fin m => (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (g i))) =
              ∑ p : Fin m → Fin (n * n),
                ncMonomial
                  (List.ofFn fun k : Fin (2 * m) => if k.val % 2 = 0 then xVarIdx n (p ⟨k.val / 2, by omega⟩)
                    else yVarIdx n (g ⟨k.val / 2, by omega⟩)) 1 := by
            intro m
            induction m with
            | zero =>
                intro g
                have h1 : (Finset.univ : Finset (Fin 0 → Fin (n * n))) = {Fin.elim0} := by
                  ext p; exact ⟨fun _ => by simp [Subsingleton.elim p Fin.elim0], fun _ => Finset.mem_univ _⟩
                rw [h1, Finset.sum_singleton]; simp [orderedProd, ncMonomial, MonoidAlgebra.one_def]
            | succ m ih =>
                intro g
                have hrec : orderedProd (fun i : Fin (m + 1) =>
                    (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (g i))) =
                  ((∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (g 0))) *
                    orderedProd (fun i : Fin m =>
                      (∑ p : Fin (n * n), ncVar F (xVarIdx n p)) * ncVar F (yVarIdx n (g i.succ))) := by
                  simp [orderedProd, List.finRange_succ, List.map_map, Function.comp_def]
                rw [hrec, ih (fun i => g i.succ), Finset.sum_mul, Finset.sum_mul]
                let eSplit : (Fin (m + 1) → Fin (n * n)) ≃ Fin (n * n) × (Fin m → Fin (n * n)) :=
                  { toFun := fun p => (p 0, fun i => p i.succ)
                    invFun := fun q i => Fin.cases q.1 q.2 i
                    left_inv := fun p => by funext i; cases i using Fin.cases <;> rfl
                    right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by funext i; rfl) }
                symm
                rw [Fintype.sum_equiv eSplit _ (fun q => ncMonomial (List.ofFn fun k : Fin (2 * (m + 1)) =>
                      if k.val % 2 = 0 then xVarIdx n (Fin.cases q.1 q.2 ⟨k.val / 2, by omega⟩)
                      else yVarIdx n (g ⟨k.val / 2, by omega⟩)) 1)
                  (fun p => by
                    congr 2; funext k; split_ifs
                    · congr 2; cases h : (⟨k.val / 2, by omega⟩ : Fin (m + 1)) using Fin.cases <;> rfl
                    · rfl)]
                rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro p0 _; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro prest _
                rw [mul_assoc, ncVar, ncVar, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul, one_mul]
                congr 1; apply List.ext_getElem
                · simp
                · intro k h1 h2
                  rcases k with _ | _ | k'
                  · simp
                  · simp
                  · have hmod : (k' + 2) % 2 = k' % 2 := by omega
                    have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
                    simp only [List.getElem_ofFn, hmod, hdiv, List.cons_append, List.nil_append,
                      List.getElem_cons_succ]
                    split_ifs <;> rfl
          rw [hexp n σ, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
          rw [ncConst, ncMonomial_mul_ncMonomial, List.nil_append, mul_one]
        rw [weightedSymNN, map_sum]; simp_rw [hsubst_mon, ncCoeff_sum]; apply Finset.sum_congr rfl; intro σ _
        by_cases hσf : (σ : Fin n → Fin n) = f
        · rw [Finset.sum_eq_single (fun i : Fin n => matVarIdx n i (f i))]
          · have hword :
                (List.ofFn fun k : Fin (2 * n) =>
                  if k.val % 2 = 0 then xVarIdx n (matVarIdx n ⟨k.val / 2, by omega⟩ (f ⟨k.val / 2, by omega⟩))
                  else yVarIdx n (σ ⟨k.val / 2, by omega⟩)) =
                List.ofFn (permFilterWord n f) := by
              congr 1; funext k; simp only [permFilterWord, hσf]
            rw [hword, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
            have hword2 : permFilterWord n σ = permFilterWord n f := by
              funext k; simp only [permFilterWord, hσf]
            simp [hword2]
          · intro p _ hne
            rw [ncCoeff_ncMonomial]
            have hneq :
                (List.ofFn fun k : Fin (2 * n) => if k.val % 2 = 0 then xVarIdx n (p ⟨k.val / 2, by omega⟩)
                  else yVarIdx n (σ ⟨k.val / 2, by omega⟩)) ≠ List.ofFn (permFilterWord n f) := by
              intro heq; apply hne; funext i; have hi := congrArg (fun l => l[2 * i.val]?) heq
              simp only [List.getElem?_ofFn, show 2 * i.val < 2 * n by omega, ↓reduceDIte,
                Option.some.injEq, permFilterWord, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_right _ (by omega : 0 < 2)] at hi
              exact Fin.ext (by simpa [xVarIdx] using congrArg Fin.val hi)
            simp [hneq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hR0 : ncCoeff (List.ofFn (permFilterWord n f))
              (ncMonomial (List.ofFn (permFilterWord n σ)) (w σ)) = 0 := by
            rw [ncCoeff_ncMonomial]
            have hne : List.ofFn (permFilterWord n σ) ≠ List.ofFn (permFilterWord n f) := by
              intro heq; apply hσf; funext i; have hi := congrArg (fun l => l[2 * i.val + 1]?) heq
              have hodd : ¬ (2 * i.val + 1) % 2 = 0 := by omega
              have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
              simp only [List.getElem?_ofFn, show 2 * i.val + 1 < 2 * n by omega, ↓reduceDIte,
                Option.some.injEq, permFilterWord, hodd, ↓reduceIte, hdiv] at hi
              have hv := congrArg Fin.val hi; simp only [yVarIdx] at hv
              exact Fin.ext (by simpa using hv)
            simp [hne]
          rw [hR0]; apply Finset.sum_eq_zero; intro p _; rw [ncCoeff_ncMonomial]
          have hne :
              (List.ofFn fun k : Fin (2 * n) => if k.val % 2 = 0 then xVarIdx n (p ⟨k.val / 2, by omega⟩)
                else yVarIdx n (σ ⟨k.val / 2, by omega⟩)) ≠ List.ofFn (permFilterWord n f) := by
            intro heq; apply hσf; funext i; have hi := congrArg (fun l => l[2 * i.val + 1]?) heq
            have hodd : ¬ (2 * i.val + 1) % 2 = 0 := by omega
            have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
            simp only [List.getElem?_ofFn, show 2 * i.val + 1 < 2 * n by omega, ↓reduceDIte,
              Option.some.injEq, permFilterWord, hodd, ↓reduceIte, hdiv] at hi
            have hv := congrArg Fin.val hi; simp only [yVarIdx] at hv
            exact Fin.ext (by simpa using hv)
          simp [hne]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hex, mul_zero]
        symm; rw [ncCoeff_sum]; apply Finset.sum_eq_zero; intro σ _; rw [ncCoeff_ncMonomial]
        have hne : List.ofFn (permFilterWord n σ) ≠ List.ofFn u := fun heq =>
          hex ⟨σ, funext fun k => by
            have := congrArg (fun l => l[k.val]?) heq; simp [k.isLt] at this; exact this.symm⟩
        simp [hne]
  rw [hhad, map_sum]; apply Finset.sum_congr rfl; intro σ _
  -- Show `dropYHom (ncMonomial (List.ofFn (permFilterWord n σ)) (w σ)) = ncMonomial (List.ofFn (permWord n σ)) (w σ)`.
  simp only [dropYHom, ncMonomial, MonoidAlgebra.lift_single, Algebra.smul_def]
  have hdrop_list : ∀ (m : Nat) (g : Fin m → Fin (n * n)) (h : Fin m → Fin n),
      FreeMonoid.lift (fun idx : Fin (n * n + n) =>
        if hlt : idx.val < n * n then ncVar F ⟨idx.val, hlt⟩ else 1)
        (FreeMonoid.ofList (List.ofFn fun k : Fin (2 * m) => if k.val % 2 = 0 then xVarIdx n (g ⟨k.val / 2, by omega⟩)
          else yVarIdx n (h ⟨k.val / 2, by omega⟩))) =
      ncMonomial (List.ofFn g) 1 := by
    intro m
    induction m with
    | zero => intro g _; simp [ncMonomial, MonoidAlgebra.one_def]
    | succ m ih =>
        intro g h
        have hcons :
            (List.ofFn fun k : Fin (2 * (m + 1)) => if k.val % 2 = 0 then xVarIdx n (g ⟨k.val / 2, by omega⟩)
              else yVarIdx n (h ⟨k.val / 2, by omega⟩)) =
            xVarIdx n (g 0) :: yVarIdx n (h 0) ::
              (List.ofFn fun k : Fin (2 * m) =>
                if k.val % 2 = 0 then xVarIdx n (g (⟨k.val / 2, by omega⟩ : Fin m).succ)
                else yVarIdx n (h (⟨k.val / 2, by omega⟩ : Fin m).succ)) := by
          apply List.ext_getElem
          · simp
          · intro k h1 h2
            rcases k with _ | _ | k'
            · simp
            · simp
            · have hmod : (k' + 2) % 2 = k' % 2 := by omega
              have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
              simp only [List.getElem_ofFn, hmod, hdiv, List.getElem_cons_succ]; split_ifs <;> rfl
        rw [hcons]
        have hof2 : ∀ (a b : Fin (n * n + n)) (t : List (Fin (n * n + n))),
            FreeMonoid.ofList (a :: b :: t) =
              FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.ofList t := fun _ _ _ => rfl
        rw [hof2, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of,
          ih (fun i => g i.succ) (fun i => h i.succ)]
        have hxlt : (xVarIdx n (g 0)).val < n * n := (g 0).isLt
        have hynot : ¬ (yVarIdx n (h 0)).val < n * n := by simp [yVarIdx]
        simp only [hxlt, hynot, ↓reduceDIte, mul_one]; rw [ncVar, ncMonomial_mul_ncMonomial, one_mul, List.ofFn_succ]
        rfl
  rw [show permFilterWord n σ = (fun k : Fin (2 * n) =>
      if k.val % 2 = 0 then xVarIdx n (permWord n σ ⟨k.val / 2, by omega⟩)
      else yVarIdx n (σ ⟨k.val / 2, by omega⟩)) from rfl,
    hdrop_list n (permWord n σ) σ, Algebra.algebraMap_eq_smul_one]
  simp [ncMonomial, MonoidAlgebra.one_def, MonoidAlgebra.smul_single]

/-- Shared helper reducing `ncWeightedSymNN F w` via `substEllY`, Hadamard with `permFilterABP`,
and `dropY`. -/
private theorem er14_weightedSym_hadamard_circuit {F : Type*} [CommSemiring F] {n : Nat}
    (w : Equiv.Perm (Fin n) → F) (C : NCCircuit F n) (hC : C.eval = weightedSymNN F n w) :
    ∃ D : NCCircuit F (n * n),
      D.eval = (∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permWord n σ)) (w σ)) ∧
      D.evalComm = ncToMvPoly (∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permWord n σ)) (w σ)) ∧
      D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
        3 * (n * n + n + 1) ^ 2 + 3 := by
  obtain ⟨C', hC'ev, hC'sz⟩ := circuit_substEllY C
  obtain ⟨H, hHev, hHsz⟩ := er14_hadamard_abp_circuit C' (permFilterABP F n)
  obtain ⟨D, hDev, hDsz⟩ := circuit_dropY H; rw [permFilterABP_totalSize] at hHsz; refine ⟨D, ?_, ?_, ?_⟩
  · rw [hDev, hHev, hC'ev, hC, er14_symWeight_hadamard_identity]
  · rw [D.evalComm_eq_ncToMvPoly, hDev, hHev, hC'ev, hC, er14_symWeight_hadamard_identity]
  · have hmul : C'.size * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) ≤
        (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right ((n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4)) hC'sz
    omega

/-- **Theorem 5.3 (`er14_thm53_ncSymNN_hard_for_perm`):**
Over every commutative semiring `F`, any non-commutative circuit `C : NCCircuit F n` computing
`ncSymNN F n` yields an explicit circuit `D : NCCircuit F (n * n)` computing BOTH `ncPerm F n`
(non-commutatively) AND the commutative permanent `ncToMvPoly (ncPerm F n)` (commutatively via
`D.evalComm`), of polynomial size
`D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
  3 * (n * n + n + 1) ^ 2 + 3`. -/
theorem er14_thm53_ncSymNN_hard_for_perm {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (hC : C.eval = ncSymNN F n) :
    ∃ D : NCCircuit F (n * n), D.eval = ncPerm F n ∧ D.evalComm = ncToMvPoly (ncPerm F n) ∧
      D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
        3 * (n * n + n + 1) ^ 2 + 3 :=
  er14_weightedSym_hadamard_circuit (fun _ => 1) C hC

/-- **Corollary 5.1 (`er14_cor51_sncSymNN_hard_for_ncDet`):**
Over every commutative ring `F`, any non-commutative circuit `C : NCCircuit F n` computing
`sncSymNN F n` yields an explicit circuit `D : NCCircuit F (n * n)` computing `ncDet F n` of the
exact same polynomial size. -/
theorem er14_cor51_sncSymNN_hard_for_ncDet {F : Type*} [CommRing F] {n : Nat}
    (C : NCCircuit F n) (hC : C.eval = sncSymNN F n) :
    ∃ D : NCCircuit F (n * n), D.eval = ncDet F n ∧
      D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
        3 * (n * n + n + 1) ^ 2 + 3 := by
  obtain ⟨D, hDev, _, hDsz⟩ := er14_weightedSym_hadamard_circuit (fun σ => ((Equiv.Perm.sign σ : Int) : F)) C hC
  exact ⟨D, hDev, hDsz⟩

/-- The rank-1 symbolic matrix `A[i, j] = x_j` over `NCPoly F n` (`Corollary 5.2`). -/
noncomputable def rankOneVarMat (F : Type*) [Semiring F] (n : Nat) :
    Matrix (Fin n) (Fin n) (NCPoly F n) :=
  fun _ j => ncVar F j

/-- **Corollary 5.2 (`er14_cor52_rankOne_cayley_hard`):**
Over every field `F`, the `n × n` symbolic matrix `A[i, j] = x_j` satisfies:
1. Every scalar specialization `a : Fin n → F` produces a matrix `(fun _ j => a j)` of `Matrix.rank ≤ 1`.
2. `cayleyPermMat (rankOneVarMat F n) = ncSymNN F n` and
   `cayleyDetMat (rankOneVarMat F n) = sncSymNN F n`.
3. Any `NCCircuit F n` computing `cayleyPermMat (rankOneVarMat F n)` yields a poly-size circuit
   for `ncPerm F n` and the commutative permanent, and any `NCCircuit F n` computing
   `cayleyDetMat (rankOneVarMat F n)` yields a poly-size circuit for `ncDet F n`. -/
theorem er14_cor52_rankOne_cayley_hard (F : Type*) [Field F] (n : Nat) :
    (∀ a : Fin n → F, (Matrix.of (fun (_ : Fin n) (j : Fin n) => a j)).rank ≤ 1) ∧
    cayleyPermMat (rankOneVarMat F n) = ncSymNN F n ∧
    cayleyDetMat (rankOneVarMat F n) = sncSymNN F n ∧
    (∀ C : NCCircuit F n, C.eval = cayleyPermMat (rankOneVarMat F n) → ∃ D : NCCircuit F (n * n),
        D.eval = ncPerm F n ∧
        D.evalComm = ncToMvPoly (ncPerm F n) ∧
        D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
          3 * (n * n + n + 1) ^ 2 + 3) ∧
    (∀ C : NCCircuit F n, C.eval = cayleyDetMat (rankOneVarMat F n) → ∃ D : NCCircuit F (n * n), D.eval = ncDet F n ∧
        D.size ≤ (C.size + 2 * (n * n) + 2 * n + 3) * (n * n + n + 1) ^ 2 * (2 * (n * n + n + 1) + 4) +
          3 * (n * n + n + 1) ^ 2 + 3) := by
  have hrank : ∀ a : Fin n → F, (Matrix.of (fun (_ : Fin n) (j : Fin n) => a j)).rank ≤ 1 := by
    intro a
    let L : Matrix (Fin n) (Fin 1) F := fun _ _ => 1
    let R : Matrix (Fin 1) (Fin n) F := fun _ j => a j
    have hfac : Matrix.of (fun (_ : Fin n) (j : Fin n) => a j) = L * R := by
      refine Matrix.ext fun i j => ?_; rw [Matrix.mul_apply]; simp [L, R]
    rw [hfac]
    calc
      (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width L
      _ = 1 := by simp
  have hord : ∀ (σ : Equiv.Perm (Fin n)),
      orderedProd (fun i : Fin n => rankOneVarMat F n i (σ i)) = ncMonomial (List.ofFn σ) 1 := by
    intro σ
    have haux : ∀ {k : Nat} (g : Fin k → Fin n),
        orderedProd (fun i : Fin k => ncVar F (g i)) = ncMonomial (List.ofFn g) 1 := by
      intro k
      induction k with
      | zero => intro _; simp [orderedProd, ncMonomial, MonoidAlgebra.one_def]
      | succ k ih =>
          intro g
          have hrec : orderedProd (fun i : Fin (k + 1) => ncVar F (g i)) =
              ncVar F (g 0) * orderedProd (fun i : Fin k => ncVar F (g i.succ)) := by
            simp [orderedProd, List.finRange_succ, List.map_map, Function.comp_def]
          rw [hrec, ih (fun i => g i.succ), ncVar, ncMonomial_mul_ncMonomial, one_mul, List.ofFn_succ]; rfl
    exact haux σ
  have hPerm : cayleyPermMat (rankOneVarMat F n) = ncSymNN F n := by
    unfold cayleyPermMat ncSymNN weightedSymNN; apply Finset.sum_congr rfl; intro σ _; exact hord σ
  have hDet : cayleyDetMat (rankOneVarMat F n) = sncSymNN F n := by
    unfold cayleyDetMat sncSymNN weightedSymNN; apply Finset.sum_congr rfl; intro σ _; rw [hord σ]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : NCPoly F n) = ncConst ((Equiv.Perm.sign σ : ℤ) : F) := by
      simp only [ncConst, ncMonomial]
      rw [← zsmul_one (Equiv.Perm.sign σ : ℤ), ← Int.cast_smul_eq_zsmul F,
        MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
      simp
    rw [hcast, ncConst, ncMonomial_mul_ncMonomial, List.nil_append, mul_one]
  refine ⟨hrank, hPerm, hDet, ?_, ?_⟩
  · intro C hC; rw [hPerm] at hC; exact er14_thm53_ncSymNN_hard_for_perm C hC
  · intro C hC; rw [hDet] at hC; exact er14_cor51_sncSymNN_hard_for_ncDet C hC

/-! ## Section 5: Non-Commutative Circuit Coefficient Problems (`Theorems 6.1–6.3`, `[ER14-E5]`) -/

/-! ### `Theorem 6.1`: Contiguous-Slice Bottom-Up DP for `mcoeff` -/

/-- Prefix of a contiguous slice `(w.drop a).take (b - a)` equals `(w.drop a).take (m - a)`
for `a ≤ m ≤ b`. -/
theorem list_slice_take {α : Type*} (w : List α) {a m b : Nat} (ham : a ≤ m) (hmb : m ≤ b) :
    ((w.drop a).take (b - a)).take (m - a) = (w.drop a).take (m - a) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]; omega
  · intro i h1 h2; simp only [List.getElem_take, List.getElem_drop]

/-- Suffix of a contiguous slice `(w.drop a).take (b - a)` equals `(w.drop m).take (b - m)`
for `a ≤ m ≤ b`. -/
theorem list_slice_drop {α : Type*} (w : List α) {a m b : Nat} (ham : a ≤ m) (hmb : m ≤ b) :
    ((w.drop a).take (b - a)).drop (m - a) = (w.drop m).take (b - m) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take]; omega
  · intro i h1 h2; simp only [List.getElem_drop, List.getElem_take]; congr 1; omega

/-- Bottom-up contiguous-slice DP for `mcoeff` (`Theorem 6.1`): entry `(k, a, b)` stores the
coefficient of `(w.drop a).take (b - a)` in gate `k` of `C`, fixing the missing-parameter and
off-by-one typos at `0 ≤ a ≤ b ≤ w.length`. -/
def mcoeffDP {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) (k a b : Nat) : F :=
  if hk : k < C.gates.length then
    match C.gates[k]'hk with
    | .const c => if a = b then c else 0
    | .var i =>
        if _h1 : a + 1 = b then
          if ha : a < w.length then (if w[a]'ha = i then 1 else 0) else 0
        else 0
    | .add l r =>
        if _hl : l < k then
          if _hr : r < k then mcoeffDP C w l a b + mcoeffDP C w r a b else 0
        else 0
    | .mul l r =>
        if _hl : l < k then
          if _hr : r < k then ∑ m ∈ Finset.Icc a b, mcoeffDP C w l a m * mcoeffDP C w r m b else 0
        else 0
  else 0
termination_by k

/-- Correctness of `mcoeffDP` against `evalNCGates` on every contiguous slice `0 ≤ a ≤ b ≤ w.length`. -/
theorem mcoeffDP_eq_ncCoeff {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) :
    ∀ (k a b : Nat), a ≤ b → b ≤ w.length →
      mcoeffDP C w k a b = ncCoeff ((w.drop a).take (b - a)) (evalNCGates C.gates k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro a b hab hbw; rw [mcoeffDP, evalNCGates]
      by_cases hk : k < C.gates.length
      · simp only [hk, ↓reduceDIte]
        have hwf := C.wf k hk
        cases hgk : C.gates[k]'hk with
        | const c =>
            simp only [ncCoeff_ncConst]
            have hlen : ((w.drop a).take (b - a)).length = b - a := by
              simp [List.length_take, List.length_drop]; omega
            by_cases heq : a = b
            · subst heq; simp
            · have hne : (w.drop a).take (b - a) ≠ [] := fun h =>
                heq (by have := congrArg List.length h; simp [hlen] at this; omega)
              simp [heq, hne]
        | var i =>
            simp only [ncCoeff_ncVar]
            have hlen : ((w.drop a).take (b - a)).length = b - a := by
              simp [List.length_take, List.length_drop]; omega
            by_cases h1 : a + 1 = b
            · have ha : a < w.length := by omega
              have hs : (w.drop a).take (b - a) = [w[a]'ha] := by
                apply List.ext_getElem
                · simp [hlen]; omega
                · intro p hp _; simp [List.getElem_take, List.getElem_drop, show p = 0 by omega]
              simp only [h1, ↓reduceDIte, ha, hs, List.cons.injEq, and_true, eq_comm]
            · have hne : (w.drop a).take (b - a) ≠ [i] := fun h =>
                h1 (by have := congrArg List.length h; simp [hlen] at this; omega)
              simp [h1, hne]
        | add l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            simp only [hl, hr, ↓reduceDIte, ncCoeff_add, ih l hl a b hab hbw, ih r hr a b hab hbw]
        | mul l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf; simp only [hl, hr, ↓reduceDIte, ncCoeff_mul]
            have hlen : ((w.drop a).take (b - a)).length = b - a := by
              simp [List.length_take, List.length_drop]; omega
            symm
            refine Finset.sum_bij
              (fun (j : Fin (((w.drop a).take (b - a)).length + 1)) _ => a + j.val)
              (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
              (fun j₁ _ j₂ _ h => Fin.ext (by omega))
              (fun m hm => ⟨⟨m - a, by rw [hlen]; have := (Finset.mem_Icc.mp hm).2; omega⟩, Finset.mem_univ _, by
                  have hm1 := (Finset.mem_Icc.mp hm).1; have hm2 := (Finset.mem_Icc.mp hm).2
                  change a + (m - a) = m; omega⟩)
              (fun j _ => ?_)
            have hm_le : a + j.val ≤ b := by have := j.isLt; omega
            have hs1 := list_slice_take w (Nat.le_add_right a j.val) hm_le
            have hs2 := list_slice_drop w (Nat.le_add_right a j.val) hm_le
            simp only [Nat.add_sub_cancel_left] at hs1 hs2
            rw [hs1, hs2, ih l hl a (a + j.val) (Nat.le_add_right a j.val) (by omega),
              ih r hr (a + j.val) b hm_le hbw, Nat.add_sub_cancel_left]
      · simp [hk]

/-- Arithmetic operations performed by the `mcoeffDP` table at a single gate across all
`0 ≤ a ≤ b ≤ d` pairs. -/
def mcoeffGateOps {F : Type*} {n : Nat} (d : Nat) : NCGate F n → Nat
  | .const _ | .var _ | .add _ _ => (d + 1) ^ 2
  | .mul _ _ => (d + 1) ^ 2 * (2 * (d + 1))

/-- Total arithmetic operation count of `mcoeffDP` across circuit `C` and degree `d`. -/
def mcoeffTotalOps {F : Type*} {n : Nat} (C : NCCircuit F n) (d : Nat) : Nat := (C.gates.map (mcoeffGateOps d)).sum

/-- Total DP table entries maintained by `mcoeffDP` (`(d + 1)^2` per gate). -/
def mcoeffTableEntries {F : Type*} {n : Nat} (C : NCCircuit F n) (d : Nat) : Nat := C.size * (d + 1) ^ 2

/-- **Theorem 6.1 (`er14_thm61_mcoeff_dp`):**
Over every semiring `F`, the bottom-up contiguous-slice DP `mcoeffDP C w` computes every slice
coefficient `ncCoeff ((w.drop a).take (b - a)) (evalNCGates C.gates k)` for `0 ≤ a ≤ b ≤ w.length`,
outputs `ncCoeff w C.eval` at `(C.gates.length - 1, 0, w.length)`, uses `C.size * (d + 1) ^ 2`
table entries, and executes `≤ 2 * (w.length + 1) ^ 3 * C.size` arithmetic operations. -/
theorem er14_thm61_mcoeff_dp {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) :
    mcoeffDP C w (C.gates.length - 1) 0 w.length = ncCoeff w C.eval ∧
    (∀ k a b, a ≤ b → b ≤ w.length → mcoeffDP C w k a b = ncCoeff ((w.drop a).take (b - a)) (evalNCGates C.gates k)) ∧
    mcoeffTableEntries C w.length = C.size * (w.length + 1) ^ 2 ∧
    mcoeffTotalOps C w.length ≤ 2 * (w.length + 1) ^ 3 * C.size := by
  refine ⟨?_, mcoeffDP_eq_ncCoeff C w, rfl, ?_⟩
  · have h := mcoeffDP_eq_ncCoeff C w (C.gates.length - 1) 0 w.length (Nat.zero_le _) (le_refl _)
    simpa [NCCircuit.eval] using h
  · unfold mcoeffTotalOps NCCircuit.size
    have hgate : ∀ g : NCGate F n, mcoeffGateOps w.length g ≤ 2 * (w.length + 1) ^ 3 := by
      intro g; have hpos : 0 < w.length + 1 := Nat.zero_lt_succ _
      cases g with
      | const _ | var _ | add _ _ =>
          simp only [mcoeffGateOps]
          calc
            (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 2 * (2 * (w.length + 1)) := Nat.le_mul_of_pos_right _ (by omega)
            _ = 2 * (w.length + 1) ^ 3 := by ring
      | mul _ _ => simp only [mcoeffGateOps]; ring_nf; rfl
    have hsum : ∀ (gs : List (NCGate F n)),
        (gs.map (mcoeffGateOps w.length)).sum ≤ 2 * (w.length + 1) ^ 3 * gs.length := by
      intro gs; induction gs with
      | nil => simp
      | cons g t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have hg := hgate g; nlinarith
    exact hsum C.gates

/-! ### `Theorem 6.2`: Repaired Contiguous-Slice `pcf(Y)` Circuit and `[ER14-E5]` Refutation -/

/-- Variable index `ℓ * n + j` inside `Fin (d * n)` for `pcf(Y)` position `ℓ < d` and
alphabet letter `j < n`. -/
def posVarIdx (n d : Nat) (ℓ : Fin d) (j : Fin n) : Fin (d * n) :=
  ⟨ℓ.val * n + j.val, calc
    ℓ.val * n + j.val < ℓ.val * n + n := by omega
    _ = (ℓ.val + 1) * n := by ring
    _ ≤ d * n := Nat.mul_le_mul_right n ℓ.isLt⟩

/-- Commutative position-indexed variable `Y_{ℓ, j}` in `MvPolynomial (Fin (d * n)) F`. -/
noncomputable def oneHotPos (F : Type*) [CommSemiring F] {n : Nat} (d : Nat)
    (ℓ : Fin d) (j : Fin n) : MvPolynomial (Fin (d * n)) F :=
  MvPolynomial.X (posVarIdx n d ℓ j)

/-- Product of `oneHotPos` variables along contiguous positions `[a, b)` for `u : Fin (b - a) → Fin n`. -/
noncomputable def sliceOneHot (F : Type*) [CommSemiring F] {n : Nat} (d a b : Nat)
    (hbd : b ≤ d) (u : Fin (b - a) → Fin n) : MvPolynomial (Fin (d * n)) F :=
  ∏ i : Fin (b - a), oneHotPos F d ⟨a + i.val, by have := i.isLt; omega⟩ (u i)

/-- `sliceOneHot` splits multiplicatively at every intermediate position `a ≤ k ≤ b ≤ d`. -/
theorem sliceOneHot_mul {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    {a k b : Nat} (hak : a ≤ k) (hkb : k ≤ b) (hbd : b ≤ d)
    (u : Fin (k - a) → Fin n) (v : Fin (b - k) → Fin n) :
    sliceOneHot F d a b hbd (fun i : Fin (b - a) => finWordAppend u v (Fin.cast (by omega) i)) =
      sliceOneHot F d a k (by omega) u * sliceOneHot F d k b hbd v := by
  have heq : b - a = (k - a) + (b - k) := by omega
  simp only [sliceOneHot]
  refine (Fintype.prod_equiv (finCongr heq) _
    (fun i : Fin ((k - a) + (b - k)) => oneHotPos F d ⟨a + i.val, by have := i.isLt; omega⟩ (finWordAppend u v i))
    (fun _ => rfl)).trans ?_
  rw [Fin.prod_univ_add]; congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.val < k - a := i.isLt; simp only [finWordAppend, Fin.val_castAdd, hi, ↓reduceDIte]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : ¬ (k - a) + j.val < k - a := by omega
    simp only [finWordAppend, Fin.val_natAdd, hnot, ↓reduceDIte]; congr 1
    · exact Fin.ext (by simp; omega)
    · congr 1; exact Fin.ext (by simp)

/-- Position-indexed slice polynomial `pc_f(Y^{a,b})_{b-a}` for `0 ≤ a ≤ b ≤ d`. -/
noncomputable def slicePCF (F : Type*) [CommSemiring F] {n : Nat} (d : Nat)
    (f : NCPoly F n) (a b : Nat) (_hab : a ≤ b) (hbd : b ≤ d) : MvPolynomial (Fin (d * n)) F :=
  ∑ u : Fin (b - a) → Fin n, MvPolynomial.C (ncCoeff (List.ofFn u) f) * sliceOneHot F d a b hbd u

/-- Total position-indexed evaluation `pcf(Y)` of degree `≤ d` (`∑_{D=1}^d pc_f(Y^{0,D})`). -/
noncomputable def pcfPoly (F : Type*) [CommSemiring F] {n : Nat} (d : Nat)
    (f : NCPoly F n) : MvPolynomial (Fin (d * n)) F :=
  ∑ D ∈ Finset.Icc 1 d, if hD : D ≤ d then slicePCF F d f 0 D (Nat.zero_le _) hD else 0

/-- Total optional wrapper `slicePCFOpt F d f a b` (`slicePCF` when `a ≤ b ≤ d`, else `0`). -/
noncomputable def slicePCFOpt (F : Type*) [CommSemiring F] {n : Nat} (d : Nat)
    (f : NCPoly F n) (a b : Nat) : MvPolynomial (Fin (d * n)) F :=
  if h : a ≤ b ∧ b ≤ d then slicePCF F d f a b h.1 h.2 else 0

/-- `slicePCF` of a constant `ncConst c`. -/
theorem slicePCF_const {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    (c : F) (a b : Nat) (hab : a ≤ b) (hbd : b ≤ d) :
    slicePCF F d (ncConst (n := n) c) a b hab hbd = if a = b then MvPolynomial.C c else 0 := by
  unfold slicePCF
  by_cases heq : a = b
  · subst heq
    let zeroFn : Fin (a - a) → Fin n := fun i => Fin.elim0 (Fin.cast (Nat.sub_self a) i)
    change ∑ u ∈ Finset.univ, _ = _; rw [Finset.sum_eq_single zeroFn]
    · simp [sliceOneHot]
    · intro u _ hne; exact absurd (funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self a) i)) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [heq, ↓reduceIte]
    apply Finset.sum_eq_zero; intro u _
    have hne : List.ofFn u ≠ [] := fun h => heq (by have := congrArg List.length h; simp at this; omega)
    simp [hne]

/-- `slicePCF` of a single variable `ncVar F j`. -/
theorem slicePCF_var {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    (j : Fin n) (a b : Nat) (hab : a ≤ b) (hbd : b ≤ d) :
    slicePCF F d (ncVar F j) a b hab hbd = if h : a + 1 = b then oneHotPos F d ⟨a, by omega⟩ j else 0 := by
  unfold slicePCF
  by_cases h1 : a + 1 = b
  · simp only [h1, ↓reduceDIte]
    have hlen : b - a = 1 := by omega
    let e : (Fin (b - a) → Fin n) ≃ Fin n :=
      { toFun := fun u => u ⟨0, by omega⟩
        invFun := fun i _ => i
        left_inv := fun u => funext fun k => congrArg u (Fin.ext (by have := k.isLt; omega))
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun i : Fin n => MvPolynomial.C (if [i] = [j] then (1 : F) else 0) *
          oneHotPos F d ⟨a, by omega⟩ i)
      (fun u => by
        have hlist : List.ofFn u = [u ⟨0, by omega⟩] := by
          apply List.ext_getElem
          · simp [hlen]
          · intro k hk h2; simp only [List.length_singleton] at h2
            have hk0 : k = 0 := Nat.lt_one_iff.mp h2; subst hk0; simp
        rw [ncCoeff_ncVar, hlist]; congr 1; simp only [sliceOneHot]
        rw [Finset.prod_eq_single ⟨0, by omega⟩]
        · rfl
        · intro i _ hne; exact absurd (Fin.ext (by have := i.isLt; omega)) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h1, ↓reduceDIte]
    apply Finset.sum_eq_zero; intro u _
    have hne : List.ofFn u ≠ [j] := fun h => h1 (by have := congrArg List.length h; simp at this; omega)
    simp [ncCoeff_ncVar, hne]

/-- Additivity of `slicePCF`. -/
theorem slicePCF_add {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    (g h : NCPoly F n) (a b : Nat) (hab : a ≤ b) (hbd : b ≤ d) :
    slicePCF F d (g + h) a b hab hbd = slicePCF F d g a b hab hbd + slicePCF F d h a b hab hbd := by
  simp only [slicePCF, ncCoeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- **Repaired Contiguous-Slice Multiplication Recurrence (`Theorem 6.2`, `[ER14-E5]`):**
Over every commutative semiring `F`,
`[pc_{g*h}(Y^{a,b})]_{b-a} = ∑_{k=a}^b [pc_g(Y^{a,k})]_{k-a} * [pc_h(Y^{k,b})]_{b-k}`. -/
theorem slicePCF_mul {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    (g h : NCPoly F n) (a b : Nat) (hab : a ≤ b) (hbd : b ≤ d) :
    slicePCF F d (g * h) a b hab hbd = ∑ k ∈ Finset.Icc a b, slicePCFOpt F d g a k * slicePCFOpt F d h k b := by
  unfold slicePCF
  have heq_sum : ∀ u : Fin (b - a) → Fin n,
      (∑ k : Fin ((List.ofFn u).length + 1),
        ncCoeff ((List.ofFn u).take k.val) g * ncCoeff ((List.ofFn u).drop k.val) h) =
      ∑ t : Fin (b - a + 1), ncCoeff ((List.ofFn u).take t.val) g * ncCoeff ((List.ofFn u).drop t.val) h :=
    fun u => Fintype.sum_equiv (finCongr (by rw [List.length_ofFn])) _ _ (fun _ => rfl)
  simp_rw [ncCoeff_mul, heq_sum, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_bij (fun (t : Fin (b - a + 1)) _ => a + t.val)
    (fun t _ => Finset.mem_Icc.mpr ⟨by omega, by have := t.isLt; simp at this; omega⟩)
    (fun t₁ _ t₂ _ heq => Fin.ext (by omega))
    (fun k hk => ⟨⟨k - a, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun t _ => ?_)
  let k := a + t.val
  have hak : a ≤ k := by omega
  have hkb : k ≤ b := by have := t.isLt; simp at this; omega
  let eSplit : (Fin (b - a) → Fin n) ≃ (Fin (k - a) → Fin n) × (Fin (b - k) → Fin n) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨(k - a) + j.val, by omega⟩)
      invFun := fun p i => finWordAppend p.1 p.2 (Fin.cast (by omega) i)
      left_inv := fun u => by
        funext i; simp only [finWordAppend, Fin.val_cast]
        split_ifs with hlt
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
        (by funext i; simp [finWordAppend, i.isLt])
        (by funext j; simp [finWordAppend, show ¬ (k - a) + j.val < k - a by omega]) }
  rw [Fintype.sum_equiv eSplit _ (fun p => MvPolynomial.C (ncCoeff (List.ofFn p.1) g * ncCoeff (List.ofFn p.2) h) *
        (sliceOneHot F d a k (by omega) p.1 * sliceOneHot F d k b hbd p.2))
    (fun u => by
      have htake : (List.ofFn u).take t.val = List.ofFn (eSplit u).1 := by
        apply List.ext_getElem
        · simp [k]; omega
        · intro i _ _; simp [eSplit]
      have hdrop : (List.ofFn u).drop t.val = List.ofFn (eSplit u).2 := by
        apply List.ext_getElem
        · simp [k]; omega
        · intro i _ _; simp [eSplit, k]
      have hu_app : u = fun i : Fin (b - a) =>
          finWordAppend (eSplit u).1 (eSplit u).2 (Fin.cast (by omega) i) :=
        (eSplit.left_inv u).symm
      rw [htake, hdrop]
      conv_lhs => arg 2; rw [hu_app]
      rw [sliceOneHot_mul d hak hkb hbd])]
  rw [Fintype.sum_prod_type]
  have h1 : a ≤ a + t.val ∧ a + t.val ≤ d := by omega
  have h2 : a + t.val ≤ b ∧ b ≤ d := by omega
  simp only [slicePCFOpt, eq_true h1.1, eq_true h1.2, eq_true h2.1, eq_true h2.2, and_self,
    ↓reduceDIte, slicePCF, map_mul]
  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring

/-- Helper: `ncToMvPoly` distributes over list sums. -/
theorem ncToMvPoly_list_sum {F : Type*} [CommSemiring F] {n : Nat} (L : List (NCPoly F n)) :
    ncToMvPoly L.sum = (L.map ncToMvPoly).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [map_add, ih]

/-- Helper: `slicePCFOpt` multiplication identity as a list sum over `List.range (b - a + 1)`. -/
theorem slicePCFOpt_mul_list {F : Type*} [CommSemiring F] {n : Nat} (d : Nat)
    (g h : NCPoly F n) {a b : Nat} (hab : a ≤ b) (hbd : b ≤ d) :
    slicePCFOpt F d (g * h) a b =
      ((List.range (b - a + 1)).map fun t => slicePCFOpt F d g a (a + t) * slicePCFOpt F d h (a + t) b).sum := by
  have hcond : a ≤ b ∧ b ≤ d := ⟨hab, hbd⟩
  have hL : slicePCFOpt F d (g * h) a b = slicePCF F d (g * h) a b hab hbd := by simp [slicePCFOpt, hcond]
  rw [hL, slicePCF_mul d g h a b hab hbd, (List.sum_toFinset _ List.nodup_range).symm, List.toFinset_range]
  refine Finset.sum_bij (fun k _ => k - a)
    (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
    (fun k₁ hk₁ k₂ hk₂ heq => by
      have h₁ := (Finset.mem_Icc.mp hk₁).1; have h₂ := (Finset.mem_Icc.mp hk₂).1; omega)
    (fun t ht => ⟨a + t, Finset.mem_Icc.mpr ⟨by omega, by
      simp only [Finset.mem_range] at ht; omega⟩, by omega⟩)
    (fun k hk => by rw [show a + (k - a) = k by have := (Finset.mem_Icc.mp hk).1; omega])

/-- Helper: build `slicePCFOpt` gates for circuit gate `k` across a list of `(a, b)` pairs. -/
private def buildPCFPairs {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (d : Nat) (k : Nat) (hk : k < C.gates.length)
    (prevIdx : (j : Nat) → j < k → Nat → Nat → Nat) :
    (ps : List (Nat × Nat)) → (b : NCGateBuilder F (d * n)) →
    (∀ j (hj : j < k) a b', a ≤ d → b' ≤ d → prevIdx j hj a b' < b.gates.length ∧
      evalCommGates b.gates (prevIdx j hj a b') = slicePCFOpt F d (evalNCGates C.gates j) a b') →
    { res : NCGateBuilder F (d * n) × (Nat → Nat → Nat) //
      b.Extends res.1 ∧
      res.1.gates.length ≤ b.gates.length + ps.length * (2 * d + 5) ∧
      ∀ a b', (a, b') ∈ ps → a ≤ d → b' ≤ d →
        res.2 a b' < res.1.gates.length ∧
        evalCommGates res.1.gates (res.2 a b') = slicePCFOpt F d (evalNCGates C.gates k) a b' }
  | [], b, _ => ⟨(b, fun _ _ => 0), b.extends_refl, by simp, fun _ _ h => absurd h (List.not_mem_nil)⟩
  | (a, q) :: rest, b, hprev => by
      have hpair :
          { step : NCGateBuilder F (d * n) × Nat //
            b.Extends step.1 ∧ step.2 < step.1.gates.length ∧
            step.1.gates.length ≤ b.gates.length + (2 * d + 5) ∧
            (a ≤ d → q ≤ d → evalCommGates step.1.gates step.2 =
              slicePCFOpt F d (evalNCGates C.gates k) a q) } := by
        have hwf := C.wf k hk
        cases hgk : C.gates[k]'hk with
        | const c =>
            by_cases hcond : a = q ∧ q ≤ d
            · let b1 := b.push (.const c) trivial
              refine ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1], by simp [b1], fun _ _ => ?_⟩
              have hCk : evalNCGates C.gates k = ncConst c := by rw [evalNCGates]; simp [hk, hgk]
              rw [hCk, evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_const, ncToMvPoly_ncConst]
              have hle : a ≤ q ∧ q ≤ d := ⟨le_of_eq hcond.1, hcond.2⟩
              simp [slicePCFOpt, hle, slicePCF_const, hcond.1]
            · let b1 := b.push (.const 0) trivial
              refine ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1], by simp [b1], fun _ hqd => ?_⟩
              have hCk : evalNCGates C.gates k = ncConst c := by rw [evalNCGates]; simp [hk, hgk]
              rw [hCk, evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_const, ncToMvPoly_ncConst]
              simp only [slicePCFOpt]; split_ifs
              · rw [slicePCF_const]; simp [show a ≠ q by intro h; exact hcond ⟨h, hqd⟩]
              · simp
        | var i =>
            by_cases hcond : a + 1 = q ∧ q ≤ d
            · let b1 := b.push (.var (posVarIdx n d ⟨a, by omega⟩ i)) trivial
              refine ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun _ _ => ?_⟩
              have hCk : evalNCGates C.gates k = ncVar F i := by rw [evalNCGates]; simp [hk, hgk]
              rw [hCk, evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_var, ncToMvPoly_ncVar]
              have hle : a ≤ q ∧ q ≤ d := ⟨by omega, hcond.2⟩
              simp only [slicePCFOpt, hle, ↓reduceDIte, slicePCF_var, hcond.1, ↓reduceDIte]; rfl
            · let b1 := b.push (.const 0) trivial
              refine ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun _ hqd => ?_⟩
              have hCk : evalNCGates C.gates k = ncVar F i := by rw [evalNCGates]; simp [hk, hgk]
              rw [hCk, evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_const, ncToMvPoly_ncConst]
              simp only [slicePCFOpt]; split_ifs
              · rw [slicePCF_var]; simp [show a + 1 ≠ q by intro h; exact hcond ⟨h, hqd⟩]
              · simp
        | add l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            by_cases hcond : a ≤ d ∧ q ≤ d
            · let b1 := b.push (.add (prevIdx l hl a q) (prevIdx r hr a q))
                ⟨(hprev l hl a q hcond.1 hcond.2).1, (hprev r hr a q hcond.1 hcond.2).1⟩
              refine ⟨(b1, b.gates.length), b.extends_push (.add (prevIdx l hl a q) (prevIdx r hr a q))
                  ⟨(hprev l hl a q hcond.1 hcond.2).1, (hprev r hr a q hcond.1 hcond.2).1⟩,
                by simp [b1], by simp [b1], fun had hqd => ?_⟩
              have hCk : evalNCGates C.gates k = evalNCGates C.gates l + evalNCGates C.gates r := by
                rw [evalNCGates]; simp [hk, hgk, hl, hr]
              rw [hCk, evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_add b (hprev l hl a q had hqd).1
                  (hprev r hr a q had hqd).1, map_add,
                ← evalCommGates_eq_ncToMvPoly, ← evalCommGates_eq_ncToMvPoly,
                (hprev l hl a q had hqd).2, (hprev r hr a q had hqd).2]
              simp only [slicePCFOpt]; split_ifs with hle
              · exact (slicePCF_add d _ _ a q hle.1 hle.2).symm
              · simp
            · let b1 := b.push (.const 0) trivial
              exact ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun had hqd => absurd ⟨had, hqd⟩ hcond⟩
        | mul l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            by_cases hcond : a ≤ q ∧ q ≤ d
            · have hprods : ∀ (ts : List Nat) (b0 : NCGateBuilder F (d * n))
                  (_h0 : b.Extends b0), (∀ t ∈ ts, t ≤ q - a) →
                  { pr : NCGateBuilder F (d * n) × List Nat //
                    b0.Extends pr.1 ∧ pr.2.length = ts.length ∧
                    pr.1.gates.length ≤ b0.gates.length + ts.length ∧
                    (∀ idx ∈ pr.2, idx < pr.1.gates.length) ∧
                    pr.2.map (evalCommGates pr.1.gates) = ts.map fun t =>
                      slicePCFOpt F d (evalNCGates C.gates l) a (a + t) *
                      slicePCFOpt F d (evalNCGates C.gates r) (a + t) q } := by
                intro ts
                induction ts with
                | nil =>
                    intro b0 _ _; exact ⟨(b0, []), b0.extends_refl, rfl, by simp,
                      fun _ h => absurd h (List.not_mem_nil), rfl⟩
                | cons t rt iht =>
                    intro b0 h0 hts
                    have ht_le : a + t ≤ d := by
                      have := hts t List.mem_cons_self; omega
                    have hlz : prevIdx l hl a (a + t) < b0.gates.length :=
                      Nat.lt_of_lt_of_le (hprev l hl a (a + t) (by omega) ht_le).1 h0.length_le
                    have hrz : prevIdx r hr (a + t) q < b0.gates.length :=
                      Nat.lt_of_lt_of_le (hprev r hr (a + t) q ht_le hcond.2).1 h0.length_le
                    let b1 := b0.push (.mul (prevIdx l hl a (a + t)) (prevIdx r hr (a + t) q))
                      ⟨hlz, hrz⟩
                    have h1len : b1.gates.length = b0.gates.length + 1 := b0.push_length _ _
                    let idxz := b0.gates.length
                    obtain ⟨⟨b2, restIdxs⟩, hext12, hlenR, hszR, hmemR, hmapR⟩ :=
                      iht b1 (h0.trans (b0.extends_push _ _))
                        (fun x hx => hts x (List.mem_cons_of_mem t hx))
                    dsimp only at hext12 hlenR hszR hmemR hmapR
                    refine ⟨(b2, idxz :: restIdxs), (b0.extends_push _ _).trans hext12,
                      by simp [hlenR], by simp only [List.length_cons]; omega, ?_, ?_⟩
                    · intro idx hidx; simp only [List.mem_cons] at hidx; rcases hidx with rfl | hrt
                      · exact Nat.lt_of_lt_of_le (by omega : idxz < b1.gates.length) hext12.length_le
                      · exact hmemR idx hrt
                    · simp only [List.map_cons, hmapR]; congr 1
                      rw [evalCommGates_eq_ncToMvPoly, hext12.evalNC_eq (by omega : idxz < b1.gates.length),
                        NCGateBuilder.evalNC_push_mul b0 hlz hrz, map_mul,
                        ← evalCommGates_eq_ncToMvPoly, ← evalCommGates_eq_ncToMvPoly,
                        h0.evalComm_eq (hprev l hl a (a + t) (by omega) ht_le).1,
                        h0.evalComm_eq (hprev r hr (a + t) q ht_le hcond.2).1,
                        (hprev l hl a (a + t) (by omega) ht_le).2,
                        (hprev r hr (a + t) q ht_le hcond.2).2]
              obtain ⟨⟨b1, pIdxs⟩, hext1, hplen, hbsz1, hpmem, hpmap⟩ :=
                hprods (List.range (q - a + 1)) b b.extends_refl
                  (fun t ht => by simp only [List.mem_range] at ht; omega)
              dsimp only at hext1 hplen hbsz1 hpmem hpmap
              obtain ⟨⟨b2, outIdx⟩, hext2, houtlt, hbsz2, hsumEq⟩ := b1.pushSum pIdxs hpmem
              dsimp only at hext2 houtlt hbsz2 hsumEq
              refine ⟨(b2, outIdx), hext1.trans hext2, houtlt, ?_, fun _ _ => ?_⟩
              · dsimp only; rw [hplen, List.length_range] at hbsz2; rw [List.length_range] at hbsz1; omega
              · have hCk : evalNCGates C.gates k = evalNCGates C.gates l * evalNCGates C.gates r := by
                  rw [evalNCGates]; simp [hk, hgk, hl, hr]
                rw [hCk, slicePCFOpt_mul_list d _ _ hcond.1 hcond.2, evalCommGates_eq_ncToMvPoly,
                  hsumEq, ncToMvPoly_list_sum, List.map_map]
                have hmapC : pIdxs.map (fun idx => ncToMvPoly (evalNCGates b1.gates idx)) =
                    pIdxs.map (evalCommGates b1.gates) := by
                  apply List.map_congr_left; intro idx _; rw [evalCommGates_eq_ncToMvPoly]
                change (pIdxs.map (fun idx => ncToMvPoly (evalNCGates b1.gates idx))).sum = _; rw [hmapC, hpmap]
            · let b1 := b.push (.const 0) trivial
              refine ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun _ _ => ?_⟩
              rw [evalCommGates_eq_ncToMvPoly, NCGateBuilder.evalNC_push_const, ncToMvPoly_ncConst]
              simp [slicePCFOpt, hcond]
      obtain ⟨⟨b1, idxAQ⟩, hext1, hidxlt, hbsz1, hidxev⟩ := hpair; dsimp only at hext1 hidxlt hbsz1 hidxev
      have hprev1 : ∀ j (hj : j < k) a' b', a' ≤ d → b' ≤ d →
          prevIdx j hj a' b' < b1.gates.length ∧
          evalCommGates b1.gates (prevIdx j hj a' b') =
            slicePCFOpt F d (evalNCGates C.gates j) a' b' := fun j hj a' b' ha' hb' =>
        ⟨Nat.lt_of_lt_of_le (hprev j hj a' b' ha' hb').1 hext1.length_le,
         (hext1.evalComm_eq (hprev j hj a' b' ha' hb').1).trans (hprev j hj a' b' ha' hb').2⟩
      obtain ⟨⟨b2, rowRest⟩, hext2, hbsz2, hrowRest⟩ := buildPCFPairs C d k hk prevIdx rest b1 hprev1
      dsimp only at hext2 hbsz2 hrowRest
      let row : Nat → Nat → Nat := fun a' b' => if a' = a ∧ b' = q then idxAQ else rowRest a' b'
      refine ⟨(b2, row), hext1.trans hext2, ?_, ?_⟩
      · simp only [List.length_cons]
        have hadd : (rest.length + 1) * (2 * d + 5) = (2 * d + 5) + rest.length * (2 * d + 5) := by ring
        omega
      · intro a' b' hmem ha' hb'; simp only [List.mem_cons, Prod.mk.injEq] at hmem
        by_cases heq : a' = a ∧ b' = q
        · rcases heq with ⟨rfl, rfl⟩; simp only [row, and_self, ↓reduceIte]
          exact ⟨Nat.lt_of_lt_of_le hidxlt hext2.length_le, (hext2.evalComm_eq hidxlt).trans (hidxev ha' hb')⟩
        · simp only [row, heq, ↓reduceIte]; exact hrowRest a' b' (hmem.resolve_left heq) ha' hb'

/-- Helper: build the `slicePCFOpt` DP table across the first `r ≤ C.gates.length` gates. -/
private def buildPCFTable {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (d : Nat) :
    (r : Nat) → (hr : r ≤ C.gates.length) →
    { res : NCGateBuilder F (d * n) × ((j : Nat) → j < r → Nat → Nat → Nat) //
      res.1.gates.length ≤ r * ((d + 1) ^ 2 * (2 * d + 5)) ∧
      ∀ j (hj : j < r) a b, a ≤ d → b ≤ d →
        res.2 j hj a b < res.1.gates.length ∧
        evalCommGates res.1.gates (res.2 j hj a b) = slicePCFOpt F d (evalNCGates C.gates j) a b }
  | 0, _ => ⟨(NCGateBuilder.empty F (d * n), fun _ hj _ _ => absurd hj (Nat.not_lt_zero _)),
      by simp [NCGateBuilder.empty], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
      obtain ⟨⟨b0, tbl0⟩, hsz0, hinv0⟩ := buildPCFTable C d r (Nat.le_of_succ_le hr); dsimp only at hsz0 hinv0
      let allPairs : List (Nat × Nat) :=
        (List.range (d + 1)).flatMap fun a => (List.range (d + 1)).map fun b => (a, b)
      have hall_len : allPairs.length = (d + 1) ^ 2 := by
        simp only [allPairs, List.length_flatMap, List.length_map, List.length_range]
        have hconst : ∀ (L : List Nat), (L.map fun _ => d + 1).sum = L.length * (d + 1) := by
          intro L; induction L with
          | nil => simp
          | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
        rw [hconst, List.length_range, sq]
      have hall_mem : ∀ a b, a ≤ d → b ≤ d → (a, b) ∈ allPairs := fun a b ha hb => by
        simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨a, by omega, b, by omega, rfl⟩
      obtain ⟨⟨b1, row⟩, hext, hsz1, hrow⟩ := buildPCFPairs C d r hr tbl0 allPairs b0 hinv0
      dsimp only at hext hsz1 hrow
      let tbl1 : (j : Nat) → j < r + 1 → Nat → Nat → Nat := fun j hj a b =>
        if hlt : j < r then tbl0 j hlt a b else row a b
      refine ⟨(b1, tbl1), ?_, ?_⟩
      · dsimp only; rw [hall_len] at hsz1
        have hmul : (r + 1) * ((d + 1) ^ 2 * (2 * d + 5)) =
            r * ((d + 1) ^ 2 * (2 * d + 5)) + (d + 1) ^ 2 * (2 * d + 5) := by ring
        omega
      · intro j hj a b had hbd
        by_cases hlt : j < r
        · simp only [tbl1, hlt, ↓reduceDIte]
          exact ⟨Nat.lt_of_lt_of_le (hinv0 j hlt a b had hbd).1 hext.length_le,
            (hext.evalComm_eq (hinv0 j hlt a b had hbd).1).trans
              (hinv0 j hlt a b had hbd).2⟩
        · have hjeq : j = r := by omega
          subst hjeq; simp only [tbl1, lt_irrefl, ↓reduceDIte]; exact hrow a b (hall_mem a b had hbd) had hbd

/-- **Theorem 6.2 (`er14_thm62_pcf_circuit`):**
Over every commutative semiring `F`, given ANY non-commutative circuit `C : NCCircuit F n` and
degree bound `d : Nat`, there exists an explicit circuit `D : NCCircuit F (d * n)` whose
commutative evaluation `D.evalComm` equals `pcfPoly F d C.eval`, with size
`D.size ≤ C.size * (d + 1) ^ 2 * (2 * d + 5) + d * (3 * n ^ 2 + 2) + d + 4`. -/
theorem er14_thm62_pcf_circuit {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (d : Nat) :
    ∃ D : NCCircuit F (d * n),
      D.evalComm = pcfPoly F d C.eval ∧
      D.size ≤ C.size * (d + 1) ^ 2 * (2 * d + 5) + d * (3 * n ^ 2 + 2) + d + 4 := by
  obtain ⟨⟨b0, tbl⟩, hsz0, hinv0⟩ := buildPCFTable C d C.gates.length (le_refl _); dsimp only at hsz0 hinv0
  let kLast : Nat := C.gates.length - 1
  have hkLast : kLast < C.gates.length := Nat.sub_lt C.hpos Nat.zero_lt_one
  let ds : List Nat := (List.range d).map (· + 1)
  let idxs : List Nat := ds.map fun D => tbl kLast hkLast 0 D
  have hmem : ∀ idx ∈ idxs, idx < b0.gates.length := by
    intro idx hidx; simp only [idxs, ds, List.mem_map] at hidx; rcases hidx with ⟨D, ⟨D0, hD0, rfl⟩, rfl⟩
    simp only [List.mem_range] at hD0
    exact (hinv0 kLast hkLast 0 (D0 + 1) (Nat.zero_le _) (by omega)).1
  obtain ⟨⟨b1, sumIdx⟩, _, hsumLt, hsz1, hsumEq⟩ := b0.pushSum idxs hmem; dsimp only at hsumLt hsz1 hsumEq
  obtain ⟨D_circ, hDsz, hDev⟩ := b1.finalize sumIdx hsumLt; refine ⟨D_circ, ?_, ?_⟩
  · rw [D_circ.evalComm_eq_ncToMvPoly, hDev, hsumEq, ncToMvPoly_list_sum, List.map_map]
    have hmap : idxs.map (fun idx => ncToMvPoly (evalNCGates b0.gates idx)) =
        ds.map fun D => slicePCFOpt F d C.eval 0 D := by
      simp only [idxs, List.map_map]; apply List.map_congr_left; intro D hD
      simp only [ds, List.mem_map, List.mem_range] at hD; rcases hD with ⟨D0, hD0, rfl⟩
      change ncToMvPoly (evalNCGates b0.gates (tbl kLast hkLast 0 (D0 + 1))) = slicePCFOpt F d C.eval 0 (D0 + 1)
      rw [← evalCommGates_eq_ncToMvPoly, (hinv0 kLast hkLast 0 (D0 + 1) (Nat.zero_le _) (by omega)).2]
      rfl
    change (idxs.map (fun idx => ncToMvPoly (evalNCGates b0.gates idx))).sum = pcfPoly F d C.eval; rw [hmap]
    have hds_nodup : ds.Nodup := List.nodup_range.map (fun _ _ h => by omega)
    have hds_toFinset : ds.toFinset = Finset.Icc 1 d := by
      ext x; simp only [List.mem_toFinset, ds, List.mem_map, List.mem_range, Finset.mem_Icc]; constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
    rw [(List.sum_toFinset _ hds_nodup).symm, hds_toFinset]; apply Finset.sum_congr rfl; intro D hD
    simp only [Finset.mem_Icc] at hD; simp [slicePCFOpt, hD.2]
  · have hilen : idxs.length = d := by simp [idxs, ds]
    have hassoc : C.gates.length * ((d + 1) ^ 2 * (2 * d + 5)) =
        C.size * (d + 1) ^ 2 * (2 * d + 5) := by simp [NCCircuit.size]; ring
    have hle3 : D_circ.size ≤ C.size * (d + 1) ^ 2 * (2 * d + 5) + d + 3 := by omega
    nlinarith

/-- Literal printed double sum from `Theorem 6.2` `Case 2` (`L771`, `[ER14-E5]`):
`∑_{i=0}^d ∑_{j=0}^D [pc_g(Y^{0,i})]_j * [pc_h(Y^{i,d})]_{D-j}` for `D ≤ d`. -/
noncomputable def printedDoubleSum {F : Type*} [CommSemiring F] {n : Nat}
    (d D : Nat) (g h : NCPoly F n) : MvPolynomial (Fin (d * n)) F :=
  ∑ i ∈ Finset.Icc 0 d, ∑ j ∈ Finset.Icc 0 D,
    (if hj : j ≤ i ∧ j ≤ d then slicePCF F d g 0 j (Nat.zero_le _) hj.2 else 0) *
    (if hd : i + (D - j) ≤ d then slicePCF F d h i (i + (D - j)) (Nat.le_add_right _ _) hd else 0)

/-- **Concrete Refutation of Printed `Theorem 6.2` `Case 2` Double Sum (`[ER14-E5]`):**
At `d = 2, D = 0, n = 1, g = ncConst 1, h = ncConst 1` over `ℤ`, the repaired contiguous-slice
`slicePCF` gives `1`, whereas the printed double sum overcounts every partition `i ∈ {0, 1, 2}`
and evaluates to `3 ≠ 1`. -/
theorem er14_thm62_printed_double_sum_refutation :
    slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by omega) = 1 ∧
    printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) = 3 ∧
    printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) ≠
      slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by omega) := by
  have h11 : ncConst (1 : ℤ) (n := 1) * ncConst 1 = ncConst 1 := by
    rw [ncConst, ncMonomial_mul_ncMonomial, List.nil_append, mul_one]
  have htrue : slicePCF ℤ (n := 1) 2 (ncConst (1 : ℤ) * ncConst 1) 0 0 (le_refl 0) (by omega) = 1 := by
    rw [h11, slicePCF_const]; simp
  have hbad : printedDoubleSum 2 0 (ncConst (1 : ℤ) (n := 1)) (ncConst 1) = 3 := by
    simp only [printedDoubleSum, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, add_zero]
    have hsum : (Finset.Icc 0 2 : Finset Nat) = {0, 1, 2} := by decide
    have hcard : ({x ∈ ({0, 1, 2} : Finset Nat) | x ≤ 2}).card = 3 := by decide
    rw [hsum]; simp [slicePCF_const, hcard]
  exact ⟨htrue, hbad, fun h => by
    have hev := congrArg (MvPolynomial.eval 0) h
    rw [htrue, hbad] at hev; simp only [map_ofNat, map_one] at hev; norm_num at hev⟩

/-! ### `Theorem 6.3`: Partial-Coefficient Non-Commutative Circuits (`pcoeff`) -/

/-- Partial-coefficient polynomial `pcoeff(f, w)` (`Theorem 6.3`, Section 6): for every suffix
word `u : List (Fin n)`, `ncCoeff u (ncPCoeff w f) = ncCoeff (w ++ u) f`. -/
noncomputable def ncPCoeff {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (f : NCPoly F n) : NCPoly F n :=
  MonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun u : FreeMonoid (Fin n) => FreeMonoid.ofList w * u) f.coeff
      (Set.injOn_of_injective (fun _ _ h => mul_left_cancel h)))

/-- Word coefficient characterization of `ncPCoeff w f`. -/
@[simp] theorem ncCoeff_ncPCoeff {F : Type*} [Semiring F] {n : Nat}
    (u w : List (Fin n)) (f : NCPoly F n) :
    ncCoeff u (ncPCoeff w f) = ncCoeff (w ++ u) f := by
  rw [ncCoeff, ncPCoeff, MonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]; rfl

/-- `ncPCoeff [] f = f`. -/
@[simp] theorem ncPCoeff_nil {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    ncPCoeff [] f = f := by apply ncCoeff_ext; intro u; simp

/-- `ncPCoeff w` of a constant `ncConst c`. -/
theorem ncPCoeff_const {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (c : F) :
    ncPCoeff w (ncConst c) = if w = [] then ncConst c else 0 := by
  apply ncCoeff_ext; intro u; by_cases hw : w = [] <;> simp [hw]

/-- `ncPCoeff w` of a variable `ncVar F i`. -/
theorem ncPCoeff_var {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (i : Fin n) :
    ncPCoeff w (ncVar F i) = if w = [] then ncVar F i else if w = [i] then ncConst 1 else 0 := by
  apply ncCoeff_ext; intro u; rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · by_cases hai : a = i <;> simp [hai]
  · simp

/-- Additivity of `ncPCoeff w`. -/
theorem ncPCoeff_add {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (g h : NCPoly F n) :
    ncPCoeff w (g + h) = ncPCoeff w g + ncPCoeff w h := by
  apply ncCoeff_ext; intro u; simp

/-- Multiplication recurrence for `ncPCoeff w (g * h)` (`Theorem 6.3`). -/
theorem ncPCoeff_mul {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (g h : NCPoly F n) :
    ncPCoeff w (g * h) =
      (∑ k : Fin w.length, ncConst (ncCoeff (w.take k.val) g) * ncPCoeff (w.drop k.val) h) +
      ncPCoeff w g * h := by
  apply ncCoeff_ext; intro u; rw [ncCoeff_ncPCoeff, ncCoeff_mul, ncCoeff_add, ncCoeff_sum]
  have hlen : (w ++ u).length + 1 = w.length + (u.length + 1) := by simp; omega
  refine (Fintype.sum_equiv (finCongr hlen) _ (fun j : Fin (w.length + (u.length + 1)) =>
      ncCoeff ((w ++ u).take j.val) g * ncCoeff ((w ++ u).drop j.val) h) (fun _ => rfl)).trans ?_
  rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hkle : k.val ≤ w.length := Nat.le_of_lt k.isLt
    simp only [Fin.val_castAdd, List.take_append_of_le_length hkle,
      List.drop_append_of_le_length hkle, ncCoeff_const_mul, ncCoeff_ncPCoeff]
  · rw [ncCoeff_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have htake : (w ++ u).take (w.length + r.val) = w ++ u.take r.val := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    have hdrop : (w ++ u).drop (w.length + r.val) = u.drop r.val := by rw [← List.drop_drop, List.drop_left]
    simp only [Fin.val_natAdd, htake, hdrop, ncCoeff_ncPCoeff]

/-- Helper: `ncPCoeff` multiplication recurrence along `w.drop a` as a list sum over
`List.range (w.length - a)`. -/
theorem ncPCoeff_mul_drop_list {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) (l r a : Nat) (hl : l < C.gates.length)
    (ha : a ≤ w.length) :
    ncPCoeff (w.drop a) (evalNCGates C.gates l * evalNCGates C.gates r) =
      ((List.range (w.length - a)).map fun t =>
        ncConst (mcoeffDP C w l a (a + t)) * ncPCoeff (w.drop (a + t)) (evalNCGates C.gates r)).sum +
      ncPCoeff (w.drop a) (evalNCGates C.gates l) * ncPCoeff (w.drop w.length) (evalNCGates C.gates r) := by
  have _ := hl; rw [List.drop_length, ncPCoeff_nil, ncPCoeff_mul (w.drop a)]; congr 1
  rw [(List.sum_toFinset _ (List.nodup_range)).symm, List.toFinset_range]
  have hdl : (w.drop a).length = w.length - a := List.length_drop
  refine Finset.sum_bij (fun (k : Fin (w.drop a).length) _ => k.val)
    (fun k _ => Finset.mem_range.mpr (by rw [← hdl]; exact k.isLt))
    (fun k₁ _ k₂ _ heq => Fin.ext heq)
    (fun t ht => ⟨⟨t, by rw [hdl]; exact Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ => ?_)
  have hle : a + k.val ≤ w.length := by rw [hdl] at k; omega
  have hdp := mcoeffDP_eq_ncCoeff C w l a (a + k.val) (Nat.le_add_right _ _) hle
  simp only [Nat.add_sub_cancel_left] at hdp; rw [hdp, List.drop_drop]

/-- Helper: arithmetic bound `(∑_{a=0}^d (3 * (d - a) + 3)) ≤ (d + 1) * (2 * d + 5)`. -/
theorem pcoeff_row_cost_le (d : Nat) :
    ((List.range (d + 1)).map fun a => 3 * (d - a) + 3).sum ≤ (d + 1) * (2 * d + 5) := by
  have htri : ∀ m : Nat, 2 * ((List.range (m + 1)).map fun a => m - a).sum = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hsub : ((List.range (m + 1)).map ((fun a => m + 1 - a) ∘ Nat.succ)).sum =
            ((List.range (m + 1)).map fun a => m - a).sum := by
          congr 1; apply List.map_congr_left; intro a _; simp
        rw [hsub, Nat.sub_zero]; nlinarith
  have hgen : ∀ L : List Nat,
      (L.map fun a => 3 * (d - a) + 3).sum = 3 * (L.map fun a => d - a).sum + 3 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  have hs := hgen (List.range (d + 1)); rw [List.length_range] at hs; have ht := htri d; nlinarith

/-- Helper: build `ncPCoeff (w.drop a) (evalNCGates C.gates k)` gates across `as : List Nat`. -/
private def buildPCoeffRow {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) (k : Nat) (hk : k < C.gates.length)
    (prevIdx : (j : Nat) → j < k → Nat → Nat) :
    (as : List Nat) → (b : NCGateBuilder F n) →
    (∀ j (hj : j < k) a, a ≤ w.length → prevIdx j hj a < b.gates.length ∧
      evalNCGates b.gates (prevIdx j hj a) = ncPCoeff (w.drop a) (evalNCGates C.gates j)) →
    { res : NCGateBuilder F n × (Nat → Nat) //
      b.Extends res.1 ∧
      res.1.gates.length ≤ b.gates.length + (as.map fun a => 3 * (w.length - a) + 3).sum ∧
      ∀ a ∈ as, a ≤ w.length → res.2 a < res.1.gates.length ∧
        evalNCGates res.1.gates (res.2 a) = ncPCoeff (w.drop a) (evalNCGates C.gates k) }
  | [], b, _ => ⟨(b, fun _ => 0), b.extends_refl, by simp, fun _ h => absurd h (List.not_mem_nil)⟩
  | a :: rest, b, hprev => by
      have hstep :
          { st : NCGateBuilder F n × Nat //
            b.Extends st.1 ∧ st.2 < st.1.gates.length ∧
            st.1.gates.length ≤ b.gates.length + (3 * (w.length - a) + 3) ∧
            (a ≤ w.length → evalNCGates st.1.gates st.2 =
              ncPCoeff (w.drop a) (evalNCGates C.gates k)) } := by
        have hwf := C.wf k hk
        cases hgk : C.gates[k]'hk with
        | const c =>
            let g : NCGate F n := if a = w.length then .const c else .const 0
            have hg : g.InputsLt b.gates.length := by simp only [g]; split_ifs <;> trivial
            let b1 := b.push g hg
            refine ⟨(b1, b.gates.length), b.extends_push g hg, by simp [b1],
              by simp [b1], fun haw => ?_⟩
            have hCk : evalNCGates C.gates k = ncConst c := by rw [evalNCGates]; simp [hk, hgk]
            rw [hCk, ncPCoeff_const]
            by_cases heq : a = w.length
            · subst heq; simp [b1, g, NCGateBuilder.evalNC_push_const]
            · have hne : w.drop a ≠ [] := fun h =>
                heq (by have := congrArg List.length h; simp at this; omega)
              simp [b1, g, heq, hne, NCGateBuilder.evalNC_push_const, ncConst, ncMonomial]
        | var i =>
            let g : NCGate F n :=
              if a = w.length then .var i
              else if ha : a + 1 = w.length then if w[a]'(by omega) = i then .const 1 else .const 0
              else .const 0
            have hg : g.InputsLt b.gates.length := by simp only [g]; split_ifs <;> trivial
            let b1 := b.push g hg
            refine ⟨(b1, b.gates.length), b.extends_push g hg, by simp [b1],
              by simp [b1], fun haw => ?_⟩
            have hCk : evalNCGates C.gates k = ncVar F i := by rw [evalNCGates]; simp [hk, hgk]
            rw [hCk, ncPCoeff_var]
            by_cases heq : a = w.length
            · subst heq; simp [b1, g, NCGateBuilder.evalNC_push_var]
            · have hne0 : w.drop a ≠ [] := fun h =>
                heq (by have := congrArg List.length h; simp at this; omega)
              by_cases h1 : a + 1 = w.length
              · have hdrop : w.drop a = [w[a]'(by omega)] := by
                  apply List.ext_getElem
                  · simp; omega
                  · simp; rintro k _ rfl; rfl
                by_cases hwi : w[a]'(by omega) = i
                · simp [b1, g, heq, h1, hwi, NCGateBuilder.evalNC_push_const, hdrop]
                · simp [b1, g, heq, h1, hwi, NCGateBuilder.evalNC_push_const, hdrop,
                    ncConst, ncMonomial]
              · have hne1 : w.drop a ≠ [i] := fun h =>
                  h1 (by have := congrArg List.length h; simp at this; omega)
                simp [b1, g, heq, h1, hne0, hne1, NCGateBuilder.evalNC_push_const, ncConst, ncMonomial]
        | add l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            by_cases haw : a ≤ w.length
            · let b1 := b.push (.add (prevIdx l hl a) (prevIdx r hr a))
                ⟨(hprev l hl a haw).1, (hprev r hr a haw).1⟩
              refine ⟨(b1, b.gates.length), b.extends_push (.add (prevIdx l hl a) (prevIdx r hr a))
                  ⟨(hprev l hl a haw).1, (hprev r hr a haw).1⟩,
                by simp [b1], by simp [b1], fun _ => ?_⟩
              have hCk : evalNCGates C.gates k = evalNCGates C.gates l + evalNCGates C.gates r := by
                rw [evalNCGates]; simp [hk, hgk, hl, hr]
              rw [hCk, ncPCoeff_add, NCGateBuilder.evalNC_push_add b (hprev l hl a haw).1
                (hprev r hr a haw).1, (hprev l hl a haw).2, (hprev r hr a haw).2]
            · let b1 := b.push (.const 0) trivial
              exact ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun h => absurd h haw⟩
        | mul l r =>
            rw [hgk] at hwf; obtain ⟨hl, hr⟩ := hwf
            by_cases haw : a ≤ w.length
            · have hterms : ∀ (ts : List Nat) (b0 : NCGateBuilder F n)
                  (_h0 : b.Extends b0), (∀ t ∈ ts, a + t ≤ w.length) →
                  { pr : NCGateBuilder F n × List Nat //
                    b0.Extends pr.1 ∧ pr.2.length = ts.length ∧
                    pr.1.gates.length ≤ b0.gates.length + 2 * ts.length ∧
                    (∀ idx ∈ pr.2, idx < pr.1.gates.length) ∧
                    pr.2.map (evalNCGates pr.1.gates) = ts.map fun t =>
                      ncConst (mcoeffDP C w l a (a + t)) *
                      ncPCoeff (w.drop (a + t)) (evalNCGates C.gates r) } := by
                intro ts
                induction ts with
                | nil =>
                    intro b0 _ _; exact ⟨(b0, []), b0.extends_refl, rfl, by simp,
                      fun _ h => absurd h (List.not_mem_nil), rfl⟩
                | cons t rt iht =>
                    intro b0 h0 hts; have htle : a + t ≤ w.length := hts t List.mem_cons_self
                    let b1 := b0.push (.const (mcoeffDP C w l a (a + t))) trivial
                    have hrz : prevIdx r hr (a + t) < b1.gates.length :=
                      Nat.lt_of_lt_of_le (hprev r hr (a + t) htle).1
                        ((h0.trans (b0.extends_push _ _)).length_le)
                    let b2 := b1.push (.mul b0.gates.length (prevIdx r hr (a + t)))
                      ⟨by simp [b1], hrz⟩
                    have h2len : b2.gates.length = b0.gates.length + 2 := by simp [b2, b1]
                    let idxz := b1.gates.length
                    obtain ⟨⟨b3, restIdxs⟩, hext23, hlenR, hszR, hmemR, hmapR⟩ :=
                      iht b2 (h0.trans ((b0.extends_push _ _).trans (b1.extends_push _ _)))
                        (fun x hx => hts x (List.mem_cons_of_mem t hx))
                    dsimp only at hext23 hlenR hszR hmemR hmapR
                    refine ⟨(b3, idxz :: restIdxs), ((b0.extends_push _ _).trans (b1.extends_push _ _)).trans hext23,
                      by simp [hlenR], by simp only [List.length_cons]; omega, ?_, ?_⟩
                    · intro idx hidx; simp only [List.mem_cons] at hidx; rcases hidx with rfl | hrt
                      · exact Nat.lt_of_lt_of_le (by simp [b2, idxz]) hext23.length_le
                      · exact hmemR idx hrt
                    · simp only [List.map_cons, hmapR]; congr 1
                      rw [hext23.evalNC_eq (by simp [b2, idxz]), NCGateBuilder.evalNC_push_mul b1 (by simp [b1]) hrz,
                        b0.evalNC_push_const,
                        (h0.trans (b0.extends_push _ _)).evalNC_eq (hprev r hr (a + t) htle).1,
                        (hprev r hr (a + t) htle).2]
              obtain ⟨⟨b1, pIdxs⟩, hext1, hplen, hbsz1, hpmem, hpmap⟩ :=
                hterms (List.range (w.length - a)) b b.extends_refl
                  (fun t ht => by simp only [List.mem_range] at ht; omega)
              dsimp only at hext1 hplen hbsz1 hpmem hpmap
              have hlz : prevIdx l hl a < b1.gates.length := Nat.lt_of_lt_of_le (hprev l hl a haw).1 hext1.length_le
              have hrz : prevIdx r hr w.length < b1.gates.length :=
                Nat.lt_of_lt_of_le (hprev r hr w.length (le_refl _)).1 hext1.length_le
              let b2 := b1.push (.mul (prevIdx l hl a) (prevIdx r hr w.length)) ⟨hlz, hrz⟩
              have h2len : b2.gates.length = b1.gates.length + 1 := b1.push_length _ _
              let lastIdx := b1.gates.length
              have hall_mem : ∀ idx ∈ pIdxs ++ [lastIdx], idx < b2.gates.length := by
                intro idx hidx; simp only [List.mem_append, List.mem_singleton] at hidx; rcases hidx with hp | rfl
                · exact Nat.lt_of_lt_of_le (hpmem idx hp) (b1.extends_push _ _).length_le
                · simp [b2, lastIdx]
              obtain ⟨⟨b3, outIdx⟩, hext3, houtlt, hbsz3, hsumEq⟩ := b2.pushSum (pIdxs ++ [lastIdx]) hall_mem
              dsimp only at hext3 houtlt hbsz3 hsumEq
              refine ⟨(b3, outIdx), hext1.trans ((b1.extends_push _ _).trans hext3), houtlt, ?_, fun _ => ?_⟩
              · rw [List.length_append, List.length_singleton, hplen, List.length_range] at hbsz3
                rw [List.length_range] at hbsz1; dsimp only; omega
              · have hCk : evalNCGates C.gates k = evalNCGates C.gates l * evalNCGates C.gates r := by
                  rw [evalNCGates]; simp [hk, hgk, hl, hr]
                rw [hCk, ncPCoeff_mul_drop_list C w l r a (Nat.lt_trans hl hk) haw, hsumEq,
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
                congr 1
                · rw [List.map_congr_left (fun idx hidx =>
                      (b1.extends_push _ _).evalNC_eq (hpmem idx hidx)), hpmap]
                · rw [NCGateBuilder.evalNC_push_mul b1 hlz hrz, hext1.evalNC_eq (hprev l hl a haw).1,
                    hext1.evalNC_eq (hprev r hr w.length (le_refl _)).1,
                    (hprev l hl a haw).2, (hprev r hr w.length (le_refl _)).2]
            · let b1 := b.push (.const 0) trivial
              exact ⟨(b1, b.gates.length), b.extends_push _ trivial, by simp [b1],
                by simp [b1], fun h => absurd h haw⟩
      obtain ⟨⟨b1, idxA⟩, hext1, hidxlt, hbsz1, hidxev⟩ := hstep; dsimp only at hext1 hidxlt hbsz1 hidxev
      have hprev1 : ∀ j (hj : j < k) a', a' ≤ w.length →
          prevIdx j hj a' < b1.gates.length ∧
          evalNCGates b1.gates (prevIdx j hj a') = ncPCoeff (w.drop a') (evalNCGates C.gates j) :=
        fun j hj a' ha' =>
          ⟨Nat.lt_of_lt_of_le (hprev j hj a' ha').1 hext1.length_le,
           (hext1.evalNC_eq (hprev j hj a' ha').1).trans (hprev j hj a' ha').2⟩
      obtain ⟨⟨b2, rowRest⟩, hext2, hbsz2, hrowRest⟩ := buildPCoeffRow C w k hk prevIdx rest b1 hprev1
      dsimp only at hext2 hbsz2 hrowRest
      let row : Nat → Nat := fun a' => if a' = a then idxA else rowRest a'
      refine ⟨(b2, row), hext1.trans hext2, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · intro a' ha' ha'w; simp only [List.mem_cons] at ha'
        by_cases heq : a' = a
        · subst heq; simp only [row, ↓reduceIte]
          exact ⟨Nat.lt_of_lt_of_le hidxlt hext2.length_le, (hext2.evalNC_eq hidxlt).trans (hidxev ha'w)⟩
        · simp only [row, heq, ↓reduceIte]; exact hrowRest a' (ha'.resolve_left heq) ha'w

/-- Helper: build the `ncPCoeff (w.drop a)` DP table across the first `r ≤ C.gates.length` gates. -/
private def buildPCoeffTable {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) :
    (r : Nat) → (hr : r ≤ C.gates.length) →
    { res : NCGateBuilder F n × ((j : Nat) → j < r → Nat → Nat) //
      res.1.gates.length ≤ r * ((w.length + 1) * (2 * w.length + 5)) ∧
      ∀ j (hj : j < r) a, a ≤ w.length →
        res.2 j hj a < res.1.gates.length ∧
        evalNCGates res.1.gates (res.2 j hj a) = ncPCoeff (w.drop a) (evalNCGates C.gates j) }
  | 0, _ => ⟨(NCGateBuilder.empty F n, fun _ hj _ => absurd hj (Nat.not_lt_zero _)),
      by simp [NCGateBuilder.empty], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
      obtain ⟨⟨b0, tbl0⟩, hsz0, hinv0⟩ := buildPCoeffTable C w r (Nat.le_of_succ_le hr); dsimp only at hsz0 hinv0
      obtain ⟨⟨b1, row⟩, hext, hsz1, hrow⟩ := buildPCoeffRow C w r hr tbl0 (List.range (w.length + 1)) b0 hinv0
      dsimp only at hext hsz1 hrow; have hcost := pcoeff_row_cost_le w.length
      let tbl1 : (j : Nat) → j < r + 1 → Nat → Nat := fun j hj a => if hlt : j < r then tbl0 j hlt a else row a
      refine ⟨(b1, tbl1), ?_, ?_⟩
      · dsimp only
        have hmul : (r + 1) * ((w.length + 1) * (2 * w.length + 5)) =
            r * ((w.length + 1) * (2 * w.length + 5)) + (w.length + 1) * (2 * w.length + 5) := by
          ring
        omega
      · intro j hj a haw
        by_cases hlt : j < r
        · simp only [tbl1, hlt, ↓reduceDIte]
          exact ⟨Nat.lt_of_lt_of_le (hinv0 j hlt a haw).1 hext.length_le,
            (hext.evalNC_eq (hinv0 j hlt a haw).1).trans (hinv0 j hlt a haw).2⟩
        · have hjeq : j = r := by omega
          subst hjeq; simp only [tbl1, lt_irrefl, ↓reduceDIte]
          exact hrow a (List.mem_range.mpr (by omega)) haw

/-- **Theorem 6.3 (`er14_thm63_pcoeff_circuit`):**
Over every commutative semiring `F`, given ANY non-commutative circuit `C : NCCircuit F n` and
any target word `w : List (Fin n)`, there exists an explicit non-commutative circuit
`D : NCCircuit F n` computing `ncPCoeff w C.eval` with
`D.size ≤ C.size * (w.length + 1) * (2 * w.length + 5) + 3`. -/
theorem er14_thm63_pcoeff_circuit {F : Type*} [CommSemiring F] {n : Nat}
    (C : NCCircuit F n) (w : List (Fin n)) :
    ∃ D : NCCircuit F n,
      D.eval = ncPCoeff w C.eval ∧
      D.size ≤ C.size * (w.length + 1) * (2 * w.length + 5) + 3 := by
  obtain ⟨⟨b0, tbl⟩, hsz0, hinv0⟩ := buildPCoeffTable C w C.gates.length (le_refl _); dsimp only at hsz0 hinv0
  let kLast : Nat := C.gates.length - 1
  have hkLast : kLast < C.gates.length := Nat.sub_lt C.hpos Nat.zero_lt_one
  obtain ⟨D, hDsz, hDev⟩ := b0.finalize (tbl kLast hkLast 0) (hinv0 kLast hkLast 0 (Nat.zero_le _)).1
  refine ⟨D, ?_, ?_⟩
  · rw [hDev, (hinv0 kLast hkLast 0 (Nat.zero_le _)).2, List.drop_zero]; rfl
  · have hassoc : C.gates.length * ((w.length + 1) * (2 * w.length + 5)) =
        C.size * (w.length + 1) * (2 * w.length + 5) := by simp [NCCircuit.size]; ring
    omega

end PNP.ER14HardnessAndCoeffCircuit
