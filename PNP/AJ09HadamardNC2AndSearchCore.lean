/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 and MIT licenses.
See LICENSE file for details.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AJ09AutomataPolyBridgeCore
import PNP.BCP83ParallelMatrixPowerNC2Core

/-!
# Hadamard Product, NC² Parallel Identity Testing, Monomial Search, and Circuit Closure

This module formalizes four core algebraic-automata results in non-commutative polynomial
complexity:

1. **Hadamard Product & Rank Sub-Multiplicativity (Definition 4, Proposition 1, Lemma 2, Theorem 7):**
   Coefficient-wise Hadamard multiplication `ncHadamard f g` satisfies
   `rank(M ∘ N) ≤ rank(M) * rank(N)` on Nisan communication matrices (`nisanMat`) and closes
   homogeneous layered ABPs (`HomogNCABP`, `NCABP`) under Hadamard products with multiplicative
   width `W₁ * W₂`.

2. **Deterministic Polynomial-Time Monomial Search (Theorem 5):**
   Prefix self-reduction using a `(p.length + 2)`-state prefix DFA (`prefixDFA`) and the
   Corollary 1(1) zero test (`abpDFAFilterZeroTest`) deterministically finds a nonzero monomial
   (or proves `P = 0`) using at most `1 + d * n` PIT queries.

3. **NC² Parallel Identity Testing over `ℤ` and `ℚ` (Theorem 8):**
   Using Hadamard squaring `P ∘ P` evaluated at the all-ones vector, `2 × 2` nonnegative
   sign-block matrix lifting (`liftIntMat`), and balanced binary-tree parallel `ℕ`-matrix
   multiplication built on `BCP83.BoolCirc` gadgets (`parDotProdBool`, `parCmpPow2Circ`),
   identity testing for `HomogNCABP ℤ` and `HomogNCABP ℚ` lies in log-squared depth (`O(log² N)`)
   and polynomial size, with an explicit `ZMod 2` negative control showing positive-characteristic
   failure.

4. **Circuit × ABP Hadamard Closure (Theorem 9):**
   Given a homogeneous circuit `C : HomogNCCircuit F n d` (or general `NCCircuit` homogenized via
   `NCCircuit.homogenize`) and an ABP `B : HomogNCABP F n d W`, constructs a homogeneous circuit
   computing `C ∘ B` of size `O(n + C.size * d * W ^ 3)`.
-/

open PNP.RS59FiniteAutomataCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.BCP83ParallelMatrixPowerNC2Core
open PNP.AJ09AutomataPolyBridgeCore

namespace PNP.AJ09HadamardNC2AndSearchCore

/-! ## Section 1: Hadamard Product, Matrix Rank, and ABP Closure (Def 4, Prop 1, Lem 2, Thm 7) -/

section HadamardProduct

/-- Coefficient-wise Hadamard product `f ∘ g` of two non-commutative polynomials (Definition 4). -/
noncomputable def ncHadamard {F : Type*} [Semiring F] {n : Nat}
    (f g : Nisan91NonCommABPCore.NCPoly F n) : Nisan91NonCommABPCore.NCPoly F n :=
  ∑ m ∈ f.coeff.support, MonoidAlgebra.single m (f.coeff m * g.coeff m)

/-- Exact coefficient characterization of `ncHadamard`. -/
@[simp]
theorem ncCoeff_ncHadamard {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (f g : Nisan91NonCommABPCore.NCPoly F n) :
    ncCoeff w (ncHadamard f g) = ncCoeff w f * ncCoeff w g := by
  let m : FreeMonoid (Fin n) := FreeMonoid.ofList w
  change (ncHadamard f g).coeff m = f.coeff m * g.coeff m
  unfold ncHadamard
  rw [coeff_finset_sum]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro habs; exact absurd hm habs
  · have hf0 : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hf0, zero_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ m := fun h => hm (h ▸ hx)
    simp [hne]

/-- Zero on the left annihilates `ncHadamard`. -/
@[simp]
theorem ncHadamard_zero_left {F : Type*} [Semiring F] {n : Nat}
    (g : Nisan91NonCommABPCore.NCPoly F n) : ncHadamard 0 g = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- Zero on the right annihilates `ncHadamard`. -/
@[simp]
theorem ncHadamard_zero_right {F : Type*} [Semiring F] {n : Nat}
    (f : Nisan91NonCommABPCore.NCPoly F n) : ncHadamard f 0 = 0 := by
  apply ncCoeff_ext; intro w; simp

/-- Left additivity of `ncHadamard`. -/
theorem ncHadamard_add_left {F : Type*} [Semiring F] {n : Nat}
    (f₁ f₂ g : Nisan91NonCommABPCore.NCPoly F n) :
    ncHadamard (f₁ + f₂) g = ncHadamard f₁ g + ncHadamard f₂ g := by
  apply ncCoeff_ext; intro w; simp [add_mul]

/-- Right additivity of `ncHadamard`. -/
theorem ncHadamard_add_right {F : Type*} [Semiring F] {n : Nat}
    (f g₁ g₂ : Nisan91NonCommABPCore.NCPoly F n) :
    ncHadamard f (g₁ + g₂) = ncHadamard f g₁ + ncHadamard f g₂ := by
  apply ncCoeff_ext; intro w; simp [mul_add]

/-- Commutativity of `ncHadamard` over a commutative semiring. -/
theorem ncHadamard_comm {F : Type*} [CommSemiring F] {n : Nat}
    (f g : Nisan91NonCommABPCore.NCPoly F n) :
    ncHadamard f g = ncHadamard g f := by
  apply ncCoeff_ext; intro w; simp [mul_comm]

/-- `ncHadamard` preserves homogeneity of its left (or right) factor. -/
theorem isHomogNCPoly_ncHadamard_left {F : Type*} [Semiring F] {n d : Nat}
    {f g : Nisan91NonCommABPCore.NCPoly F n} (hf : IsHomogNCPoly d f) :
    IsHomogNCPoly d (ncHadamard f g) := by
  intro w hw
  rw [ncCoeff_ncHadamard] at hw
  exact hf w (fun h0 => hw (by simp [h0]))

/-- Evaluating `ncHadamard f f` at the all-ones vector sums the squared coefficients of `f`. -/
theorem evalNCPolyAlg_ones_ncHadamard_self {F : Type*} [CommRing F] {n : Nat}
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    evalNCPolyAlg (fun _ : Fin n => (1 : F)) (ncHadamard f f) =
      ∑ m ∈ f.coeff.support, f.coeff m * f.coeff m := by
  have hlift : ∀ x : FreeMonoid (Fin n), FreeMonoid.lift (fun _ : Fin n => (1 : F)) x = (1 : F) := by
    intro x
    induction x using FreeMonoid.recOn with
    | one => simp
    | of_mul i xs ih => rw [map_mul, FreeMonoid.lift_eval_of, ih, one_mul]
  unfold ncHadamard
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalNCPolyAlg, MonoidAlgebra.lift_single]
  simp [hlift m]

/-- Over a linearly ordered strict-ordered domain (such as `ℤ` or `ℚ`), `ncHadamard f f`
evaluated at the all-ones vector vanishes iff `f = 0`. -/
theorem evalNCPolyAlg_ones_ncHadamard_self_eq_zero_iff {F : Type*}
    [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (f : Nisan91NonCommABPCore.NCPoly F n) :
    evalNCPolyAlg (fun _ : Fin n => (1 : F)) (ncHadamard f f) = 0 ↔ f = 0 := by
  rw [evalNCPolyAlg_ones_ncHadamard_self]
  constructor
  · intro hsum
    have hterm : ∀ m ∈ f.coeff.support, f.coeff m * f.coeff m = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg (f.coeff m)).mp hsum
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_zero]
    let m : FreeMonoid (Fin n) := FreeMonoid.ofList w
    change f.coeff m = 0
    by_cases hm : m ∈ f.coeff.support
    · exact mul_self_eq_zero.mp (hterm m hm)
    · exact Finsupp.notMem_support_iff.mp hm
  · intro hf
    subst hf
    simp

/-- Entrywise Hadamard product of two matrices of identical shape. -/
def matHadamard {R : Type*} [Mul R] {α β : Type*} (M N : Matrix α β R) : Matrix α β R :=
  fun i j => M i j * N i j

/-- `nisanMat` commutes with `ncHadamard`. -/
theorem nisanMat_ncHadamard {F : Type*} [Semiring F] {n : Nat}
    (f g : Nisan91NonCommABPCore.NCPoly F n) (d k : Nat) :
    nisanMat (ncHadamard f g) d k = matHadamard (nisanMat f d k) (nisanMat g d k) := by
  ext u v
  simp [nisanMat, matHadamard]

/-- Khatri-Rao left factor combining `U₁ : Matrix α (Fin r₁) F` and `U₂ : Matrix α (Fin r₂) F`. -/
private def khatriLeft {F : Type*} [Mul F] {α : Type*} {r₁ r₂ : Nat}
    (U₁ : Matrix α (Fin r₁) F) (U₂ : Matrix α (Fin r₂) F) : Matrix α (Fin r₁ × Fin r₂) F :=
  fun a p => U₁ a p.1 * U₂ a p.2

/-- Khatri-Rao right factor combining `V₁ : Matrix (Fin r₁) β F` and `V₂ : Matrix (Fin r₂) β F`. -/
private def khatriRight {F : Type*} [Mul F] {β : Type*} {r₁ r₂ : Nat}
    (V₁ : Matrix (Fin r₁) β F) (V₂ : Matrix (Fin r₂) β F) : Matrix (Fin r₁ × Fin r₂) β F :=
  fun p b => V₁ p.1 b * V₂ p.2 b

private theorem matHadamard_mul_eq_khatri {F : Type*} [CommRing F]
    {α β : Type*} {r₁ r₂ : Nat}
    (U₁ : Matrix α (Fin r₁) F) (V₁ : Matrix (Fin r₁) β F)
    (U₂ : Matrix α (Fin r₂) F) (V₂ : Matrix (Fin r₂) β F) :
    matHadamard (U₁ * V₁) (U₂ * V₂) = khatriLeft U₁ U₂ * khatriRight V₁ V₂ := by
  ext a b
  simp only [matHadamard, Matrix.mul_apply, khatriLeft, khatriRight, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Rank factorization for an arbitrary matrix `M : Matrix α β F` of rank `M.rank` over a field. -/
private theorem exists_mul_eq_of_rank {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β F) :
    ∃ (U : Matrix α (Fin M.rank) F) (V : Matrix (Fin M.rank) β F), M = U * V := by
  let b : Module.Basis (Fin M.rank) F (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq F (LinearMap.range M.mulVecLin) rfl
  let colVec (j : β) : LinearMap.range M.mulVecLin :=
    ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  let U : Matrix α (Fin M.rank) F := fun i c => (b c).val i
  let V : Matrix (Fin M.rank) β F := fun c j => b.repr (colVec j) c
  refine ⟨U, V, ?_⟩
  ext i j
  have hcol : M.mulVecLin (Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum : (∑ c : Fin M.rank, V c j • (b c).val) = M.mulVecLin (Pi.single j 1) := by
    have hlin := congrArg Subtype.val (b.sum_repr (colVec j))
    rw [AddSubmonoidClass.coe_finsetSum] at hlin
    simpa only [SetLike.val_smul] using hlin
  have hpt := congrFun hsum i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcol] at hpt
  rw [← hpt, Matrix.mul_apply]
  dsimp only [U, V]
  refine Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- **Proposition 1:** Over any field `F`, the matrix rank of the entrywise Hadamard product
`matHadamard M₁ M₂` is at most `M₁.rank * M₂.rank`. -/
theorem rank_matHadamard_le {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M₁ M₂ : Matrix α β F) :
    (matHadamard M₁ M₂).rank ≤ M₁.rank * M₂.rank := by
  rcases exists_mul_eq_of_rank M₁ with ⟨U₁, V₁, hM₁⟩
  rcases exists_mul_eq_of_rank M₂ with ⟨U₂, V₂, hM₂⟩
  have hprod : matHadamard M₁ M₂ = khatriLeft U₁ U₂ * khatriRight V₁ V₂ := by
    calc matHadamard M₁ M₂ = matHadamard (U₁ * V₁) (U₂ * V₂) := congrArg₂ matHadamard hM₁ hM₂
      _ = khatriLeft U₁ U₂ * khatriRight V₁ V₂ := matHadamard_mul_eq_khatri U₁ V₁ U₂ V₂
  rw [hprod]
  calc (khatriLeft U₁ U₂ * khatriRight V₁ V₂).rank
      ≤ (khatriLeft U₁ U₂).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin M₁.rank × Fin M₂.rank) := Matrix.rank_le_card_width _
    _ = M₁.rank * M₂.rank := by simp

/-- **Lemma 2 (Rank Bound on Nisan Matrices):**
`(nisanMat (ncHadamard f g) d k).rank ≤ (nisanMat f d k).rank * (nisanMat g d k).rank`. -/
theorem rank_nisanMat_ncHadamard_le {F : Type*} [Field F] {n : Nat}
    (f g : Nisan91NonCommABPCore.NCPoly F n) (d k : Nat) :
    (nisanMat (ncHadamard f g) d k).rank ≤
      (nisanMat f d k).rank * (nisanMat g d k).rank := by
  rw [nisanMat_ncHadamard]
  exact rank_matHadamard_le _ _

-- Index pairing between `Fin W₁ × Fin W₂` and `Fin (W₁ * W₂)`.
private def prodW {W₁ W₂ : Nat} (u : Fin W₁) (v : Fin W₂) : Fin (W₁ * W₂) :=
  ⟨u.val * W₂ + v.val, by have := u.isLt; have := v.isLt; nlinarith⟩

private def fstW {W₁ W₂ : Nat} (hW : 0 < W₂) (x : Fin (W₁ * W₂)) : Fin W₁ :=
  ⟨x.val / W₂, (Nat.div_lt_iff_lt_mul hW).mpr x.isLt⟩

private def sndW {W₁ W₂ : Nat} (hW : 0 < W₂) (x : Fin (W₁ * W₂)) : Fin W₂ :=
  ⟨x.val % W₂, Nat.mod_lt _ hW⟩

private theorem prodW_fst_snd {W₁ W₂ : Nat} (hW : 0 < W₂) (x : Fin (W₁ * W₂)) :
    prodW (fstW hW x) (sndW hW x) = x := by
  apply Fin.ext
  change (x.val / W₂) * W₂ + x.val % W₂ = x.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val W₂

private theorem fstW_prodW {W₁ W₂ : Nat} (hW : 0 < W₂) (u : Fin W₁) (v : Fin W₂) :
    fstW hW (prodW u v) = u := by
  apply Fin.ext
  change (u.val * W₂ + v.val) / W₂ = u.val
  rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

private theorem sndW_prodW {W₁ W₂ : Nat} (hW : 0 < W₂) (u : Fin W₁) (v : Fin W₂) :
    sndW hW (prodW u v) = v := by
  apply Fin.ext
  change (u.val * W₂ + v.val) % W₂ = v.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

private theorem sum_fin_prodW {M : Type*} [AddCommMonoid M] {W₁ W₂ : Nat} (hW : 0 < W₂)
    (g : Fin (W₁ * W₂) → M) :
    (∑ x : Fin (W₁ * W₂), g x) = ∑ u : Fin W₁, ∑ v : Fin W₂, g (prodW u v) := by
  let e : Fin W₁ × Fin W₂ ≃ Fin (W₁ * W₂) :=
    { toFun := fun p => prodW p.1 p.2
      invFun := fun x => (fstW hW x, sndW hW x)
      left_inv := fun p => Prod.ext (fstW_prodW hW p.1 p.2) (sndW_prodW hW p.1 p.2)
      right_inv := prodW_fst_snd hW }
  rw [← Equiv.sum_comp e]
  exact Fintype.sum_prod_type (fun p : Fin W₁ × Fin W₂ => g (prodW p.1 p.2))

/-- **Theorem 7 (`HomogNCABP` Hadamard Product):**
Given homogeneous ABPs `A` (width `W₁`) and `B` (width `W₂`), constructs a homogeneous ABP
`homogABPHadamard A B` of width `W₁ * W₂` computing `ncHadamard A.evalFormal B.evalFormal`. -/
def homogABPHadamard {R : Type*} [Zero R] [Mul R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂) : HomogNCABP R n d (W₁ * W₂) where
  startVec := fun x =>
    if hW : 0 < W₂ then A.startVec (fstW hW x) * B.startVec (sndW hW x) else 0
  layerWeight := fun t i x y =>
    if hW : 0 < W₂ then
      A.layerWeight t i (fstW hW x) (fstW hW y) * B.layerWeight t i (sndW hW x) (sndW hW y)
    else 0
  acceptVec := fun x =>
    if hW : 0 < W₂ then A.acceptVec (fstW hW x) * B.acceptVec (sndW hW x) else 0

-- Base-case helper when `W₂ = 0`.
private theorem homogABPHadamard_eq_zero_of_W2_zero {R : Type*} [CommRing R] {n d W₁ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d 0) :
    (homogABPHadamard A B).evalFormal = 0 ∧
      ncHadamard A.evalFormal B.evalFormal = 0 := by
  have hB0 : B.evalFormal = 0 := by unfold HomogNCABP.evalFormal; simp
  have hprod0 : (homogABPHadamard A B).evalFormal = 0 := by unfold HomogNCABP.evalFormal; simp
  exact ⟨hprod0, by rw [hB0, ncHadamard_zero_right]⟩

private theorem homogABPHadamard_startVec {R : Type*} [Zero R] [Mul R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂)
    (hW : 0 < W₂) (u : Fin W₁) (v : Fin W₂) :
    (homogABPHadamard A B).startVec (prodW u v) = A.startVec u * B.startVec v := by
  dsimp only [homogABPHadamard]
  simp only [hW, ↓reduceDIte, fstW_prodW hW, sndW_prodW hW]

private theorem homogABPHadamard_acceptVec {R : Type*} [Zero R] [Mul R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂)
    (hW : 0 < W₂) (u : Fin W₁) (v : Fin W₂) :
    (homogABPHadamard A B).acceptVec (prodW u v) = A.acceptVec u * B.acceptVec v := by
  dsimp only [homogABPHadamard]
  simp only [hW, ↓reduceDIte, fstW_prodW hW, sndW_prodW hW]

private theorem homogABPHadamard_layerWeight {R : Type*} [Zero R] [Mul R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂)
    (hW : 0 < W₂) (t : Fin d) (i : Fin n) (u₁ u₂ : Fin W₁) (v₁ v₂ : Fin W₂) :
    (homogABPHadamard A B).layerWeight t i (prodW u₁ v₁) (prodW u₂ v₂) =
      A.layerWeight t i u₁ u₂ * B.layerWeight t i v₁ v₂ := by
  dsimp only [homogABPHadamard]
  simp only [hW, ↓reduceDIte, fstW_prodW hW, sndW_prodW hW]

private theorem homogABPHadamard_stateFormal {R : Type*} [CommRing R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂) (hW : 0 < W₂) :
    ∀ (t : Nat) (ht : t ≤ d) (u : Fin W₁) (v : Fin W₂) (w : NCMonomial n),
      ((homogABPHadamard A B).stateFormal t ht (prodW u v)).coeff w =
        (A.stateFormal t ht u).coeff w * (B.stateFormal t ht v).coeff w := by
  intro t
  induction t with
  | zero =>
    intro ht u v w
    simp only [HomogNCABP.stateFormal]
    rw [homogABPHadamard_startVec A B hW u v]
    rw [ncC_eq_single, ncC_eq_single, ncC_eq_single]
    rw [coeff_single_apply, coeff_single_apply, coeff_single_apply]
    split_ifs <;> simp
  | succ t ih =>
    intro ht u v w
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
      rw [HomogNCABP.coeff_stateFormal_mul_of (homogABPHadamard A B) t ht w' i (prodW u v)]
      rw [HomogNCABP.coeff_stateFormal_mul_of A t ht w' i u]
      rw [HomogNCABP.coeff_stateFormal_mul_of B t ht w' i v]
      simp only [HomogNCABP.stepRow]
      rw [sum_fin_prodW hW]
      have hterm : ∀ x₁ x₂,
          ((homogABPHadamard A B).stateFormal t (Nat.le_of_succ_le ht) (prodW x₁ x₂)).coeff w' *
            (homogABPHadamard A B).layerWeight ⟨t, ht⟩ i (prodW x₁ x₂) (prodW u v) =
          ((A.stateFormal t (Nat.le_of_succ_le ht) x₁).coeff w' * A.layerWeight ⟨t, ht⟩ i x₁ u) *
            ((B.stateFormal t (Nat.le_of_succ_le ht) x₂).coeff w' * B.layerWeight ⟨t, ht⟩ i x₂ v) := by
        intro x₁ x₂
        rw [ih (Nat.le_of_succ_le ht) x₁ x₂ w', homogABPHadamard_layerWeight A B hW]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul_sum]
    · rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne _ (t + 1) ht _ w hlen]
      rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne A (t + 1) ht u w hlen]
      rw [HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne B (t + 1) ht v w hlen]
      ring

/-- **Theorem 7 (`HomogNCABP` correctness):**
`(homogABPHadamard A B).evalFormal = ncHadamard A.evalFormal B.evalFormal`. -/
theorem evalFormal_homogABPHadamard {R : Type*} [CommRing R] {n d W₁ W₂ : Nat}
    (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂) :
    (homogABPHadamard A B).evalFormal = ncHadamard A.evalFormal B.evalFormal := by
  rcases Nat.eq_zero_or_pos W₂ with rfl | hW
  · have h := homogABPHadamard_eq_zero_of_W2_zero A B
    rw [h.1, h.2]
  · apply ncCoeff_ext
    intro wList
    let w : NCMonomial n := FreeMonoid.ofList wList
    change (homogABPHadamard A B).evalFormal.coeff w =
      ncCoeff wList (ncHadamard A.evalFormal B.evalFormal)
    rw [ncCoeff_ncHadamard, HomogNCABP.coeff_evalFormal]
    simp only [HomogNCABP.dotVec]
    rw [sum_fin_prodW hW]
    have hterm : ∀ u v,
        ((homogABPHadamard A B).stateFormal d le_rfl (prodW u v)).coeff w *
          (homogABPHadamard A B).acceptVec (prodW u v) =
        ((A.stateFormal d le_rfl u).coeff w * A.acceptVec u) *
          ((B.stateFormal d le_rfl v).coeff w * B.acceptVec v) := by
      intro u v
      rw [homogABPHadamard_stateFormal A B hW d le_rfl u v w,
        homogABPHadamard_acceptVec A B hW u v]
      ring
    simp_rw [hterm, ← Finset.sum_mul_sum]
    change _ = A.evalFormal.coeff w * B.evalFormal.coeff w
    rw [HomogNCABP.coeff_evalFormal, HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec,
      HomogNCABP.dotVec]

/-- **Theorem 7 (`NCABP` Hadamard Product):**
Constructs the layerwise product `NCABP` with layer widths `A.width k * B.width k` computing
`ncHadamard A.evalPoly B.evalPoly`. -/
@[reducible] def ncabpHadamard {F : Type*} [Zero F] [Mul F] {n d : Nat}
    (A B : NCABP F n d) : NCABP F n d where
  width := fun k => A.width k * B.width k
  init := fun x =>
    if hW : 0 < B.width ⟨0, Nat.zero_lt_succ d⟩ then
      A.init (fstW hW x) * B.init (sndW hW x)
    else 0
  final := fun x =>
    if hW : 0 < B.width ⟨d, Nat.lt_succ_self d⟩ then
      A.final (fstW hW x) * B.final (sndW hW x)
    else 0
  edge := fun k hk i x y =>
    if hW₁ : 0 < B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ then
      if hW₂ : 0 < B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩ then
        A.edge k hk i (fstW hW₁ x) (fstW hW₂ y) * B.edge k hk i (sndW hW₁ x) (sndW hW₂ y)
      else 0
    else 0

private theorem ncabpHadamard_init {F : Type*} [Zero F] [Mul F] {n d : Nat}
    (A B : NCABP F n d) (hW : 0 < B.width ⟨0, Nat.zero_lt_succ d⟩)
    (u : Fin (A.width ⟨0, Nat.zero_lt_succ d⟩)) (v : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) :
    (ncabpHadamard A B).init (prodW u v) = A.init u * B.init v := by
  dsimp only [ncabpHadamard]
  simp only [hW, ↓reduceDIte, fstW_prodW hW, sndW_prodW hW]

private theorem ncabpHadamard_final {F : Type*} [Zero F] [Mul F] {n d : Nat}
    (A B : NCABP F n d) (hW : 0 < B.width ⟨d, Nat.lt_succ_self d⟩)
    (u : Fin (A.width ⟨d, Nat.lt_succ_self d⟩)) (v : Fin (B.width ⟨d, Nat.lt_succ_self d⟩)) :
    (ncabpHadamard A B).final (prodW u v) = A.final u * B.final v := by
  dsimp only [ncabpHadamard]
  simp only [hW, ↓reduceDIte, fstW_prodW hW, sndW_prodW hW]

private theorem ncabpHadamard_edge {F : Type*} [Zero F] [Mul F] {n d : Nat}
    (A B : NCABP F n d) (k : Nat) (hk : k + 1 ≤ d) (i : Fin n)
    (hW₁ : 0 < B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
    (hW₂ : 0 < B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩)
    (u₁ : Fin (A.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩))
    (v₁ : Fin (B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩))
    (u₂ : Fin (A.width ⟨k + 1, Nat.lt_succ_of_le hk⟩))
    (v₂ : Fin (B.width ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    (ncabpHadamard A B).edge k hk i (prodW u₁ v₁) (prodW u₂ v₂) =
      A.edge k hk i u₁ u₂ * B.edge k hk i v₁ v₂ := by
  dsimp only [ncabpHadamard]
  simp only [hW₁, hW₂, ↓reduceDIte, fstW_prodW hW₁, fstW_prodW hW₂, sndW_prodW hW₁, sndW_prodW hW₂]

private theorem ncabpHadamard_evalPrefix {F : Type*} [CommSemiring F] {n d : Nat}
    (A B : NCABP F n d)
    (hpos : ∀ j : Fin (d + 1), 0 < B.width j) :
    ∀ (k : Nat) (hk : k ≤ d) (w : Fin k → Fin n)
      (u₀ : Fin (A.width ⟨0, Nat.zero_lt_succ d⟩))
      (v₀ : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩))
      (u : Fin (A.width ⟨k, Nat.lt_succ_of_le hk⟩))
      (v : Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)),
      (ncabpHadamard A B).evalPrefix k hk w (prodW u₀ v₀) (prodW u v) =
        A.evalPrefix k hk w u₀ u * B.evalPrefix k hk w v₀ v := by
  intro k
  induction k with
  | zero =>
    intro hk w u₀ v₀ u v
    have hW₀ := hpos ⟨0, Nat.zero_lt_succ d⟩
    change (1 : Matrix (Fin (A.width ⟨0, Nat.zero_lt_succ d⟩ * B.width ⟨0, Nat.zero_lt_succ d⟩))
        (Fin (A.width ⟨0, Nat.zero_lt_succ d⟩ * B.width ⟨0, Nat.zero_lt_succ d⟩)) F)
        (prodW u₀ v₀) (prodW u v) =
      (1 : Matrix (Fin (A.width ⟨0, Nat.zero_lt_succ d⟩))
        (Fin (A.width ⟨0, Nat.zero_lt_succ d⟩)) F) u₀ u *
      (1 : Matrix (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩))
        (Fin (B.width ⟨0, Nat.zero_lt_succ d⟩)) F) v₀ v
    rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    have hiff : ∀ u₁ u₂ : Fin (A.width ⟨0, Nat.zero_lt_succ d⟩), ∀ v₁ v₂ : Fin (B.width ⟨0, Nat.zero_lt_succ d⟩),
        prodW u₁ v₁ = prodW u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
      fun u₁ u₂ v₁ v₂ =>
        ⟨fun h => ⟨by have h1 := congrArg (fstW hW₀) h; rwa [fstW_prodW hW₀, fstW_prodW hW₀] at h1,
            by have h1 := congrArg (sndW hW₀) h; rwa [sndW_prodW hW₀, sndW_prodW hW₀] at h1⟩,
          by rintro ⟨rfl, rfl⟩; rfl⟩
    by_cases hu : u₀ = u <;> by_cases hv : v₀ = v
    · have hp : prodW u₀ v₀ = prodW u v := by subst hu hv; rfl
      rw [ite_eq_left_of_eq_true (1 : F) 0 (eq_true hp), ite_eq_left_of_eq_true (1 : F) 0 (eq_true hu),
        ite_eq_left_of_eq_true (1 : F) 0 (eq_true hv), one_mul]
    · have hp : prodW u₀ v₀ ≠ prodW u v := fun h => hv ((hiff _ _ _ _).mp h).2
      rw [ite_eq_right_of_eq_false (1 : F) 0 (eq_false hp), ite_eq_left_of_eq_true (1 : F) 0 (eq_true hu),
        ite_eq_right_of_eq_false (1 : F) 0 (eq_false hv), mul_zero]
    · have hp : prodW u₀ v₀ ≠ prodW u v := fun h => hu ((hiff _ _ _ _).mp h).1
      rw [ite_eq_right_of_eq_false (1 : F) 0 (eq_false hp), ite_eq_right_of_eq_false (1 : F) 0 (eq_false hu),
        ite_eq_left_of_eq_true (1 : F) 0 (eq_true hv), zero_mul]
    · have hp : prodW u₀ v₀ ≠ prodW u v := fun h => hu ((hiff _ _ _ _).mp h).1
      rw [ite_eq_right_of_eq_false (1 : F) 0 (eq_false hp), ite_eq_right_of_eq_false (1 : F) 0 (eq_false hu),
        ite_eq_right_of_eq_false (1 : F) 0 (eq_false hv), zero_mul]
  | succ k ih =>
    intro hk w u₀ v₀ u v
    have hWk := hpos ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
    have hWk1 := hpos ⟨k + 1, Nat.lt_succ_of_le hk⟩
    change (∑ x : Fin (A.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ *
          B.width ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        (ncabpHadamard A B).evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
          (prodW u₀ v₀) x *
        (ncabpHadamard A B).edge k hk (w ⟨k, Nat.lt_succ_self k⟩) x (prodW u v)) =
      (∑ um, A.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) u₀ um *
        A.edge k hk (w ⟨k, Nat.lt_succ_self k⟩) um u) *
      (∑ vm, B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) v₀ vm *
        B.edge k hk (w ⟨k, Nat.lt_succ_self k⟩) vm v)
    rw [sum_fin_prodW hWk]
    have hterm : ∀ um vm,
        (ncabpHadamard A B).evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc)
          (prodW u₀ v₀) (prodW um vm) *
        (ncabpHadamard A B).edge k hk (w ⟨k, Nat.lt_succ_self k⟩) (prodW um vm) (prodW u v) =
        (A.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) u₀ um *
          A.edge k hk (w ⟨k, Nat.lt_succ_self k⟩) um u) *
        (B.evalPrefix k (Nat.le_of_succ_le hk) (fun j => w j.castSucc) v₀ vm *
          B.edge k hk (w ⟨k, Nat.lt_succ_self k⟩) vm v) := by
      intro um vm
      rw [ih (Nat.le_of_succ_le hk) (fun j => w j.castSucc) u₀ v₀ um vm,
        ncabpHadamard_edge A B k hk _ hWk hWk1]
      ring
    simp_rw [hterm, ← Finset.sum_mul_sum]

-- If some layer width of `B` is zero, then `B.evalWordCoeff w = 0` for every word `w`.
private theorem ncabp_evalWordCoeff_eq_zero_of_width_zero_aux {F : Type*} [CommSemiring F]
    {n d : Nat} (B : NCABP F n d) (w : Fin d → Fin n) (j m : Nat) (hjm : j + m = d)
    (hj : B.width ⟨j, by omega⟩ = 0) : B.evalWordCoeff w = 0 := by
  subst hjm
  let w₁ : Fin j → Fin n := fun t => w ⟨t.val, by omega⟩
  let w₂ : Fin m → Fin n := fun t => w ⟨j + t.val, by omega⟩
  have hw : w = finWordAppend w₁ w₂ := by
    funext t; simp only [w₁, w₂, finWordAppend]
    split_ifs with hlt
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  rw [NCABP.evalWordCoeff, hw, B.evalPrefix_add j m (le_refl _) w₁ w₂]
  have hzero : B.evalPrefix j (by omega) w₁ * B.evalSeg j m (le_refl _) w₂ = 0 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro u _
    exfalso; have := u.isLt; omega
  rw [hzero, Matrix.zero_mulVec, dotProduct_zero]

private theorem ncabp_evalPoly_eq_zero_of_width_zero {F : Type*} [CommSemiring F] {n d : Nat}
    (X : NCABP F n d) (j : Fin (d + 1)) (hj : X.width j = 0) : X.evalPoly = 0 := by
  apply ncCoeff_ext; intro wList; rw [ncCoeff_zero]
  by_cases hlen : wList.length = d
  · let w : Fin d → Fin n := fun i => wList[i.val]'(by omega)
    have hwList : List.ofFn w = wList := by apply List.ext_getElem <;> simp [hlen, w]
    rw [← hwList, X.ncCoeff_evalPoly_ofFn]
    exact ncabp_evalWordCoeff_eq_zero_of_width_zero_aux X w j.val (d - j.val)
      (Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)) (by simpa using hj)
  · by_contra hne; exact hlen (X.evalPoly_isHomog wList hne)

/-- **Theorem 7 (`NCABP` correctness):**
`(ncabpHadamard A B).evalPoly = ncHadamard A.evalPoly B.evalPoly`. -/
theorem evalPoly_ncabpHadamard {F : Type*} [CommSemiring F] {n d : Nat}
    (A B : NCABP F n d) :
    (ncabpHadamard A B).evalPoly = ncHadamard A.evalPoly B.evalPoly := by
  by_cases hpos : ∀ j : Fin (d + 1), 0 < B.width j
  · apply ncCoeff_ext
    intro wList
    by_cases hlen : wList.length = d
    · let w : Fin d → Fin n := fun i => wList[i.val]'(by omega)
      have hwList : List.ofFn w = wList := by apply List.ext_getElem <;> simp [hlen, w]
      rw [← hwList, ncCoeff_ncHadamard, NCABP.ncCoeff_evalPoly_ofFn,
        NCABP.ncCoeff_evalPoly_ofFn, NCABP.ncCoeff_evalPoly_ofFn]
      simp only [NCABP.evalWordCoeff, dotProduct, Matrix.mulVec]
      have hW0 := hpos ⟨0, Nat.zero_lt_succ d⟩
      have hWd := hpos ⟨d, Nat.lt_succ_self d⟩
      change (∑ x : Fin (A.width ⟨0, Nat.zero_lt_succ d⟩ * B.width ⟨0, Nat.zero_lt_succ d⟩),
          (ncabpHadamard A B).init x *
            ∑ y : Fin (A.width ⟨d, Nat.lt_succ_self d⟩ * B.width ⟨d, Nat.lt_succ_self d⟩),
              (ncabpHadamard A B).evalPrefix d (le_refl d) w x y *
                (ncabpHadamard A B).final y) = _
      rw [sum_fin_prodW hW0]
      have hrow : ∀ u₀ v₀,
          (ncabpHadamard A B).init (prodW u₀ v₀) *
            (∑ y : Fin (A.width ⟨d, Nat.lt_succ_self d⟩ * B.width ⟨d, Nat.lt_succ_self d⟩),
              (ncabpHadamard A B).evalPrefix d (le_refl d) w (prodW u₀ v₀) y *
                (ncabpHadamard A B).final y) =
          (A.init u₀ * ∑ u, A.evalPrefix d (le_refl d) w u₀ u * A.final u) *
            (B.init v₀ * ∑ v, B.evalPrefix d (le_refl d) w v₀ v * B.final v) := by
        intro u₀ v₀
        rw [ncabpHadamard_init A B hW0, sum_fin_prodW hWd]
        have hcol : ∀ u v,
            (ncabpHadamard A B).evalPrefix d (le_refl d) w (prodW u₀ v₀) (prodW u v) *
              (ncabpHadamard A B).final (prodW u v) =
            (A.evalPrefix d (le_refl d) w u₀ u * A.final u) *
              (B.evalPrefix d (le_refl d) w v₀ v * B.final v) := by
          intro u v
          rw [ncabpHadamard_evalPrefix A B hpos d (le_refl d) w u₀ v₀ u v,
            ncabpHadamard_final A B hWd]
          ring
        simp_rw [hcol, ← Finset.sum_mul_sum]; ring
      simp_rw [hrow, ← Finset.sum_mul_sum]
    · rw [ncCoeff_ncHadamard]
      have h1 : ncCoeff wList (ncabpHadamard A B).evalPoly = 0 := by
        by_contra hne; exact hlen ((ncabpHadamard A B).evalPoly_isHomog wList hne)
      have h2 : ncCoeff wList B.evalPoly = 0 := by
        by_contra hne; exact hlen (B.evalPoly_isHomog wList hne)
      rw [h1, h2, mul_zero]
  · push Not at hpos
    rcases hpos with ⟨j, hj⟩
    have hj0 : B.width j = 0 := Nat.eq_zero_of_le_zero hj
    rw [ncabp_evalPoly_eq_zero_of_width_zero (ncabpHadamard A B) j (by simp [hj0]),
      ncabp_evalPoly_eq_zero_of_width_zero B j hj0, ncHadamard_zero_right]

/-- Rank bound on Nisan matrices for `ncabpHadamard`:
`(nisanMat (ncabpHadamard A B).evalPoly d k).rank ≤ A.width k * B.width k`. -/
theorem rank_nisanMat_ncabpHadamard_le {F : Type*} [Field F] {n d : Nat}
    (A B : NCABP F n d) (k : Nat) (hk : k ≤ d) :
    (nisanMat (ncabpHadamard A B).evalPoly d k).rank ≤
      A.width ⟨k, Nat.lt_succ_of_le hk⟩ * B.width ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have h1 : (nisanMat A.evalPoly d k).rank ≤ A.width ⟨k, Nat.lt_succ_of_le hk⟩ := by
    rw [nisanMat_evalPoly_eq_mul A k hk]
    calc (A.prefixMat k hk * A.suffixMat k hk).rank
        ≤ (A.prefixMat k hk).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin (A.width ⟨k, Nat.lt_succ_of_le hk⟩)) := Matrix.rank_le_card_width _
      _ = A.width ⟨k, Nat.lt_succ_of_le hk⟩ := Fintype.card_fin _
  have h2 : (nisanMat B.evalPoly d k).rank ≤ B.width ⟨k, Nat.lt_succ_of_le hk⟩ := by
    rw [nisanMat_evalPoly_eq_mul B k hk]
    calc (B.prefixMat k hk * B.suffixMat k hk).rank
        ≤ (B.prefixMat k hk).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)) := Matrix.rank_le_card_width _
      _ = B.width ⟨k, Nat.lt_succ_of_le hk⟩ := Fintype.card_fin _
  rw [evalPoly_ncabpHadamard]
  exact (rank_nisanMat_ncHadamard_le A.evalPoly B.evalPoly d k).trans (Nat.mul_le_mul h1 h2)

end HadamardProduct

/-! ## Section 2: Deterministic Polynomial-Time Monomial Search (Theorem 5) -/

section MonomialSearch

/-- Prefix-recognizing DFA of `p.length + 2` states: accepts iff input word starts with `p`.
States `0 .. p.length - 1` record matched prefix length; `p.length` is an accepting sink;
`p.length + 1` is a dead sink. -/
def prefixDFA (n : Nat) (p : List (Fin n)) : RS59DFA (Fin (p.length + 2)) (Fin n) where
  start := ⟨0, Nat.zero_lt_succ _⟩
  step := fun q a =>
    if hlt : q.val < p.length then
      if p[q.val]'hlt = a then ⟨q.val + 1, by omega⟩ else ⟨p.length + 1, by omega⟩
    else if q.val = p.length then
      ⟨p.length, by omega⟩
    else
      ⟨p.length + 1, by omega⟩
  accept := fun q => decide (q.val = p.length)

private theorem prefixDFA_evalFrom_accept_sink (n : Nat) (p w : List (Fin n)) :
    (prefixDFA n p).evalFrom ⟨p.length, by omega⟩ w = ⟨p.length, by omega⟩ := by
  induction w with
  | nil => simp [RS59DFA.evalFrom_nil]
  | cons a ws ih =>
    rw [RS59DFA.evalFrom_cons]
    have hstep : (prefixDFA n p).step ⟨p.length, by omega⟩ a = ⟨p.length, by omega⟩ := by
      simp [prefixDFA]
    rw [hstep, ih]

private theorem prefixDFA_evalFrom_dead_sink (n : Nat) (p w : List (Fin n)) :
    (prefixDFA n p).evalFrom ⟨p.length + 1, by omega⟩ w = ⟨p.length + 1, by omega⟩ := by
  induction w with
  | nil => simp [RS59DFA.evalFrom_nil]
  | cons a ws ih =>
    rw [RS59DFA.evalFrom_cons]
    have hstep : (prefixDFA n p).step ⟨p.length + 1, by omega⟩ a = ⟨p.length + 1, by omega⟩ := by
      simp [prefixDFA]
    rw [hstep, ih]

private theorem prefixDFA_accept_evalFrom_drop (n : Nat) (p w : List (Fin n)) :
    ∀ (k : Nat) (hk : k ≤ p.length),
      (prefixDFA n p).accept ((prefixDFA n p).evalFrom ⟨k, by omega⟩ w) =
        decide (p.drop k <+: w) := by
  induction w with
  | nil =>
    intro k hk
    rw [RS59DFA.evalFrom_nil]
    dsimp only [prefixDFA]
    by_cases hk_eq : k = p.length
    · subst hk_eq; simp [List.drop_length]
    · have hdrop_ne : p.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hnot : ¬ (p.drop k <+: ([] : List (Fin n))) := fun h =>
        hdrop_ne (List.eq_nil_of_prefix_nil h)
      simp [hk_eq, hnot]
  | cons a ws ih =>
    intro k hk
    rw [RS59DFA.evalFrom_cons]
    by_cases hlt : k < p.length
    · have hdrop : p.drop k = p[k]'hlt :: p.drop (k + 1) := List.drop_eq_getElem_cons hlt
      by_cases ha : p[k]'hlt = a
      · have hstep : (prefixDFA n p).step ⟨k, by omega⟩ a = ⟨k + 1, by omega⟩ := by
          simp [prefixDFA, hlt, ha]
        rw [hstep, ih (k + 1) hlt, hdrop, ha]
        simp [List.cons_prefix_cons]
      · have hstep : (prefixDFA n p).step ⟨k, by omega⟩ a = ⟨p.length + 1, by omega⟩ := by
          simp [prefixDFA, hlt, ha]
        rw [hstep, prefixDFA_evalFrom_dead_sink]
        have hnot : ¬ (p.drop k <+: a :: ws) := by
          rw [hdrop, List.cons_prefix_cons]
          intro h; exact ha h.1
        simp [prefixDFA, hnot]
    · have hk_eq : k = p.length := by omega
      subst hk_eq
      have hstep : (prefixDFA n p).step ⟨p.length, by omega⟩ a = ⟨p.length, by omega⟩ := by
        simp [prefixDFA]
      rw [hstep, prefixDFA_evalFrom_accept_sink]
      simp [prefixDFA, List.drop_length]

/-- Exact language characterization of `prefixDFA`: `(prefixDFA n p).accepts w ↔ p <+: w`. -/
theorem prefixDFA_accepts_iff {n : Nat} (p w : List (Fin n)) :
    (prefixDFA n p).accepts w ↔ p <+: w := by
  change (prefixDFA n p).accept ((prefixDFA n p).evalFrom ⟨0, Nat.zero_lt_succ _⟩ w) = true ↔ _
  rw [prefixDFA_accept_evalFrom_drop n p w 0 (Nat.zero_le _)]
  simp

/-- Boolean prefix oracle testing whether `P : HomogNCABP F n d W` has any nonzero coefficient
on words starting with prefix `p`. -/
def abpPrefixNonzero {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) (p : List (Fin n)) : Bool :=
  !(abpDFAFilterZeroTest (prefixDFA n p) P true)

/-- Soundness and completeness of `abpPrefixNonzero`. -/
theorem abpPrefixNonzero_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) (p : List (Fin n)) :
    abpPrefixNonzero P p = true ↔
      ∃ w : List (Fin n), p <+: w ∧ w.length = d ∧ ncCoeff w P.evalFormal ≠ 0 := by
  rw [abpPrefixNonzero, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    thm1_cor1_abp_pit_divDFA]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_polyDivDFA, ncCoeff_zero]
    by_cases ha : (prefixDFA n p).accepts w
    · have hp : p <+: w := (prefixDFA_accepts_iff p w).mp ha
      simp only [ha, ↓reduceIte]
      by_cases hlen : w.length = d
      · exact hnone w hp hlen
      · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne P (FreeMonoid.ofList w)
          (by change w.length ≠ d; exact hlen)
    · simp only [ha, ↓reduceIte]
  · rintro ⟨w, hp, _, hcw⟩ h0
    apply hcw
    have h := congrArg (ncCoeff w) h0
    rw [ncCoeff_polyDivDFA, ncCoeff_zero] at h
    have ha : (prefixDFA n p).accepts w := (prefixDFA_accepts_iff p w).mpr hp
    simpa [ha] using h

/-- Greedy prefix extension loop of `rem` steps extending `p` while preserving
`abpPrefixNonzero P p = true`. -/
def abpExtendLoop {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) : Nat → List (Fin n) → List (Fin n)
  | 0, p => p
  | rem + 1, p =>
      match (List.finRange n).find? (fun a => abpPrefixNonzero P (p ++ [a])) with
      | some a => abpExtendLoop P rem (p ++ [a])
      | none => p

private theorem exists_ext_of_prefix_lt {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    {P : HomogNCABP F n d W} {p : List (Fin n)} (hp_lt : p.length < d)
    (hp : abpPrefixNonzero P p = true) :
    ∃ a : Fin n, abpPrefixNonzero P (p ++ [a]) = true := by
  rcases (abpPrefixNonzero_eq_true_iff P p).mp hp with ⟨w, ⟨suf, hsuf⟩, hlen, hcw⟩
  cases suf with
  | nil =>
      rw [List.append_nil] at hsuf
      subst hsuf
      omega
  | cons a rest =>
      refine ⟨a, (abpPrefixNonzero_eq_true_iff P (p ++ [a])).mpr ?_⟩
      refine ⟨w, ⟨rest, by simpa [List.append_assoc] using hsuf⟩, hlen, hcw⟩

private theorem abpExtendLoop_spec {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) :
    ∀ (rem : Nat) (p : List (Fin n)),
      p.length + rem = d → abpPrefixNonzero P p = true →
      (abpExtendLoop P rem p).length = d ∧
        ncCoeff (abpExtendLoop P rem p) P.evalFormal ≠ 0
  | 0, p, hlen, hp => by
      have hp_eq : p.length = d := by omega
      rcases (abpPrefixNonzero_eq_true_iff P p).mp hp with ⟨w, ⟨suf, hsuf⟩, hwlen, hcw⟩
      have hsuf_nil : suf = [] := by
        have := congrArg List.length hsuf
        simp at this
        have hnil : suf.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero hnil
      subst hsuf_nil
      rw [List.append_nil] at hsuf
      subst hsuf
      exact ⟨hp_eq, hcw⟩
  | rem + 1, p, hlen, hp => by
      have hp_lt : p.length < d := by omega
      have hex := exists_ext_of_prefix_lt hp_lt hp
      have hfind : ∃ a : Fin n,
          (List.finRange n).find? (fun a => abpPrefixNonzero P (p ++ [a])) = some a ∧
            abpPrefixNonzero P (p ++ [a]) = true := by
        rcases hex with ⟨a₀, ha₀⟩
        cases hres : (List.finRange n).find? (fun a => abpPrefixNonzero P (p ++ [a])) with
        | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hres a₀ (List.mem_finRange a₀)
            simp [ha₀] at hfalse
        | some a =>
            exact ⟨a, rfl, @List.find?_some (Fin n) (fun x => abpPrefixNonzero P (p ++ [x])) _ _ hres⟩
      rcases hfind with ⟨a, hfa, ha_nz⟩
      dsimp only [abpExtendLoop]
      rw [hfa]
      exact abpExtendLoop_spec P rem (p ++ [a]) (by simp; omega) ha_nz

/-- **Theorem 5 (Deterministic Polynomial-Time Monomial Search):**
Deterministically returns `some w` with `w.length = d` and `ncCoeff w P.evalFormal ≠ 0` when
`P.evalFormal ≠ 0`, or `none` when `P.evalFormal = 0`, using at most `1 + d * n` prefix PIT
queries. -/
def abpMonomialSearch {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) : Option (List (Fin n)) :=
  if abpPrefixNonzero P [] then some (abpExtendLoop P d []) else none

/-- Query complexity count of `abpExtendLoop`. -/
def abpExtendLoopQueries (n : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => n + abpExtendLoopQueries n rem

/-- Exact upper bound on `abpDFAFilterZeroTest` oracle calls made by `abpMonomialSearch`:
at most `1 + d * n`. -/
theorem abpMonomialSearch_queries_le (n d : Nat) :
    1 + abpExtendLoopQueries n d ≤ 1 + d * n := by
  induction d with
  | zero => simp [abpExtendLoopQueries]
  | succ d ih =>
      simp only [abpExtendLoopQueries]
      have hmul : (d + 1) * n = d * n + n := Nat.succ_mul d n
      omega

/-- Soundness on `some w`: `abpMonomialSearch P = some w` returns a degree-`d` monomial in the
support of `P.evalFormal`. -/
theorem thm5_abp_monomial_search_some {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) {w : List (Fin n)} (hw : abpMonomialSearch P = some w) :
    w.length = d ∧ ncCoeff w P.evalFormal ≠ 0 := by
  unfold abpMonomialSearch at hw
  by_cases hp : abpPrefixNonzero P [] = true
  · simp only [hp, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    exact abpExtendLoop_spec P d [] (by simp) hp
  · simp only [hp] at hw; cases hw

/-- Completeness on `none`: `abpMonomialSearch P = none ↔ P.evalFormal = 0`. -/
theorem thm5_abp_monomial_search_none_iff {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (P : HomogNCABP F n d W) :
    abpMonomialSearch P = none ↔ P.evalFormal = 0 := by
  unfold abpMonomialSearch
  constructor
  · intro hnone
    by_cases hp : abpPrefixNonzero P [] = true
    · simp only [hp, ↓reduceIte] at hnone; cases hnone
    · have hfalse : abpPrefixNonzero P [] = false := Bool.eq_false_iff.mpr hp
      apply ncCoeff_ext; intro w; rw [ncCoeff_zero]
      by_cases hlen : w.length = d
      · by_contra hcw
        have htrue : abpPrefixNonzero P [] = true :=
          (abpPrefixNonzero_eq_true_iff P []).mpr ⟨w, List.nil_prefix, hlen, hcw⟩
        rw [htrue] at hfalse; cases hfalse
      · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne P (FreeMonoid.ofList w)
          (by change w.length ≠ d; exact hlen)
  · intro h0
    have hp : ¬ (abpPrefixNonzero P [] = true) := by
      intro htrue
      rcases (abpPrefixNonzero_eq_true_iff P []).mp htrue with ⟨w, _, _, hcw⟩
      apply hcw; rw [h0, ncCoeff_zero]
    simp [hp]

/-- Non-commutative formula wrapper for Theorem 5 monomial search over degree slices `k ≤ synDeg`. -/
def ncFormulaMonomialSearch {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NonCommutativeFormulaAndABP.NCFormula F n) : Option (List (Fin n)) :=
  (List.finRange (Fform.synDeg + 1)).findSome? fun k =>
    abpMonomialSearch (ncFormulaToHomogSlice Fform k.val)

private theorem ncFormula_coeff_eq_slice_coeff {F : Type*} [CommRing F] {n : Nat}
    (Fform : NonCommutativeFormulaAndABP.NCFormula F n) (w : List (Fin n))
    (hw : w.length ≤ Fform.synDeg) :
    ncCoeff w (ncFormulaToHomogSlice Fform w.length).evalFormal = ncCoeff w Fform.evalFormal := by
  have hsum := evalFormal_ncFormulaToHomogSlice_sum Fform
  change (ncFormulaToHomogSlice Fform w.length).evalFormal.coeff (FreeMonoid.ofList w) =
    Fform.evalFormal.coeff (FreeMonoid.ofList w)
  rw [← hsum, NonCommutativeFormulaAndABP.coeff_finset_sum]
  symm
  rw [Finset.sum_eq_single w.length]
  · intro j _ hjk
    exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice Fform j)
      (FreeMonoid.ofList w) (by change w.length ≠ j; exact Ne.symm hjk)
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)) hmem

/-- Soundness of `ncFormulaMonomialSearch`: any returned word has nonzero coefficient in `Fform`. -/
theorem ncFormulaMonomialSearch_some {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NonCommutativeFormulaAndABP.NCFormula F n) {w : List (Fin n)}
    (hw : ncFormulaMonomialSearch Fform = some w) :
    ncCoeff w Fform.evalFormal ≠ 0 := by
  unfold ncFormulaMonomialSearch at hw
  rcases List.findSome?_eq_some_iff.mp hw with ⟨_, k, _, _, hk, _⟩
  have hspec := thm5_abp_monomial_search_some (ncFormulaToHomogSlice Fform k.val) hk
  have hlen : w.length = k.val := hspec.1
  have hle : w.length ≤ Fform.synDeg := by omega
  rw [← ncFormula_coeff_eq_slice_coeff Fform w hle, hlen]
  exact hspec.2

/-- Completeness of `ncFormulaMonomialSearch`: returns `none` iff `Fform.evalFormal = 0`. -/
theorem ncFormulaMonomialSearch_none_iff {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NonCommutativeFormulaAndABP.NCFormula F n) :
    ncFormulaMonomialSearch Fform = none ↔ Fform.evalFormal = 0 := by
  rw [ncFormulaMonomialSearch, List.findSome?_eq_none_iff]
  simp only [List.mem_finRange, true_implies, thm5_abp_monomial_search_none_iff]
  rw [evalFormal_ncFormulaToHomogSlice_eq_zero_iff]
  constructor
  · intro h k hk
    exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · intro h k
    exact h k.val (Nat.lt_succ_iff.mp k.isLt)

end MonomialSearch

/-! ## Section 3: NC² Parallel Identity Testing over `ℤ` and `ℚ` (Theorem 8) -/

section NC2IdentityTest

/-- Decompose `z : ℤ` into nonnegative parts `(z⁺, z⁻)` with `(z⁺ : ℤ) - (z⁻ : ℤ) = z`. -/
private theorem int_eq_toNat_sub (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  omega

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : Nat)
    (f : Fin (2 * m) → M) :
    (∑ k : Fin (2 * m), f k) =
      ∑ k : Fin m, (f ⟨2 * k.val, by omega⟩ + f ⟨2 * k.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun x => (⟨x.val / 2, by omega⟩, ⟨x.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun p => by
        rcases p with ⟨i, b⟩
        ext <;> simp <;> omega
      right_inv := fun x => by
        ext; simp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- `2m × 2m` nonnegative integer sign-block lifting of an `m × m` integer matrix `A`:
entry `(2i+a, 2j+b)` stores `A(i, j)⁺` when `a = b` and `A(i, j)⁻` when `a ≠ b`. -/
def liftIntMat {m : Nat} (A : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) Nat :=
  fun r c =>
    let i : Fin m := ⟨r.val / 2, by omega⟩
    let j : Fin m := ⟨c.val / 2, by omega⟩
    if r.val % 2 = c.val % 2 then (A i j).toNat else (-A i j).toNat

/-- Symmetry predicate for `2m × 2m` `ℕ`-matrices encoding `m × m` `ℤ`-matrices. -/
def IsSignBlock {m : Nat} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat) : Prop :=
  ∀ i j : Fin m,
    M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
      M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ ∧
    M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ =
      M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩

/-- Projection from a `2m × 2m` sign-block `ℕ`-matrix back to `Matrix (Fin m) (Fin m) ℤ`. -/
def projSignBlock {m : Nat} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    (M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ : ℤ) -
      (M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ : ℤ)

private theorem liftIntMat_isSignBlock {m : Nat} (A : Matrix (Fin m) (Fin m) ℤ) :
    IsSignBlock (liftIntMat A) := by
  intro i j
  simp only [liftIntMat]
  have hdiv0 : (2 * i.val) / 2 = i.val := by omega
  have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hj0 : (2 * j.val) / 2 = j.val := by omega
  have hj1 : (2 * j.val + 1) / 2 = j.val := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
  have hjm0 : (2 * j.val) % 2 = 0 := by omega
  have hjm1 : (2 * j.val + 1) % 2 = 1 := by omega
  constructor
  · simp [hdiv1, hdiv0, hj1, hj0, hm1, hm0, hjm1, hjm0]
  · simp [hdiv1, hdiv0, hj1, hj0, hm1, hm0, hjm1, hjm0]

private theorem projSignBlock_liftIntMat {m : Nat} (A : Matrix (Fin m) (Fin m) ℤ) :
    projSignBlock (liftIntMat A) = A := by
  ext i j
  simp only [projSignBlock, liftIntMat]
  have hdiv0 : (2 * i.val) / 2 = i.val := by omega
  have hj0 : (2 * j.val) / 2 = j.val := by omega
  have hj1 : (2 * j.val + 1) / 2 = j.val := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hjm0 : (2 * j.val) % 2 = 0 := by omega
  have hjm1 : (2 * j.val + 1) % 2 = 1 := by omega
  simp [hdiv0, hj0, hj1, hm0, hjm0, hjm1]
  omega

private theorem isSignBlock_one {m : Nat} :
    IsSignBlock (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat) := by
  intro i j
  simp only [Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne11 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val + 1, by omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hne00 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val, by omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hne10 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; simp at this; omega
    have hne01 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [hne11, hne00, hne10, hne01]

private theorem projSignBlock_one {m : Nat} :
    projSignBlock (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat) = 1 := by
  ext i j
  simp only [projSignBlock, Matrix.one_apply]
  have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [hne, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne0 : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * j.val, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
    simp [hij, hne0]

private theorem isSignBlock_mul {m : Nat}
    {M₁ M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat}
    (h₁ : IsSignBlock M₁) (h₂ : IsSignBlock M₂) :
    IsSignBlock (M₁ * M₂) := by
  intro i j
  simp only [Matrix.mul_apply, sum_fin_two_mul m]
  constructor
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h₁ i k).1, (h₁ i k).2, (h₂ k j).1, (h₂ k j).2]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [(h₁ i k).1, (h₁ i k).2, (h₂ k j).1, (h₂ k j).2]; ring

private theorem projSignBlock_mul {m : Nat}
    {M₁ M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) Nat}
    (_h₁ : IsSignBlock M₁) (h₂ : IsSignBlock M₂) :
    projSignBlock (M₁ * M₂) = projSignBlock M₁ * projSignBlock M₂ := by
  ext i j
  simp only [projSignBlock, Matrix.mul_apply, sum_fin_two_mul m]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h21 : M₂ ⟨2 * k.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ =
      M₂ ⟨2 * k.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := (h₂ k j).2
  have h22 : M₂ ⟨2 * k.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ =
      M₂ ⟨2 * k.val, by omega⟩ ⟨2 * j.val, by omega⟩ := (h₂ k j).1
  rw [h21, h22]
  ring

/-- Left-to-right product of a list of square `ℕ`-matrices. -/
def natListMatProd {m : Nat} : List (Matrix (Fin m) (Fin m) Nat) → Matrix (Fin m) (Fin m) Nat
  | [] => 1
  | A :: As => A * natListMatProd As

private theorem natListMatProd_append {m : Nat} (As Bs : List (Matrix (Fin m) (Fin m) Nat)) :
    natListMatProd (As ++ Bs) = natListMatProd As * natListMatProd Bs := by
  induction As with
  | nil => simp [natListMatProd]
  | cons A As ih => simp [natListMatProd, ih, Matrix.mul_assoc]

private theorem natListMatProd_replicate_one {m : Nat} :
    ∀ k : Nat, natListMatProd (List.replicate k (1 : Matrix (Fin m) (Fin m) Nat)) = 1
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, natListMatProd, natListMatProd_replicate_one k]

private theorem listMatProd_liftIntMat {m : Nat} :
    ∀ As : List (Matrix (Fin m) (Fin m) ℤ),
      IsSignBlock (natListMatProd (As.map liftIntMat)) ∧
        projSignBlock (natListMatProd (As.map liftIntMat)) = listMatProd As
  | [] => ⟨isSignBlock_one, projSignBlock_one⟩
  | A :: As => by
      have ih := listMatProd_liftIntMat As
      simp only [List.map_cons, natListMatProd, listMatProd]
      exact ⟨isSignBlock_mul (liftIntMat_isSignBlock A) ih.1, by
        rw [projSignBlock_mul (liftIntMat_isSignBlock A) ih.1,
          projSignBlock_liftIntMat, ih.2]⟩

private theorem listMatProd_replicate_one {R : Type*} [Ring R] {m : Nat} :
    ∀ k : Nat, listMatProd (List.replicate k (1 : Matrix (Fin m) (Fin m) R)) = 1
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, listMatProd, listMatProd_replicate_one k, Matrix.one_mul]

/-- Initial vector matrix of a `HomogNCABP ℤ n d W` padded to size `max 1 W × max 1 W`. -/
def abpInitIntMat {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    Matrix (Fin (max 1 W)) (Fin (max 1 W)) ℤ :=
  fun r c => if r.val = 0 then if hc : c.val < W then Q.startVec ⟨c.val, hc⟩ else 0 else 0

/-- Step matrix of a `HomogNCABP ℤ n d W` at layer `t` under all-ones assignment. -/
def abpStepIntMat {n d W : Nat} (Q : HomogNCABP ℤ n d W) (t : Fin d) :
    Matrix (Fin (max 1 W)) (Fin (max 1 W)) ℤ :=
  fun r c =>
    if hr : r.val < W then
      if hc : c.val < W then ∑ i : Fin n, Q.layerWeight t i ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0

/-- Acceptance column matrix of a `HomogNCABP ℤ n d W` padded to `max 1 W × max 1 W`. -/
def abpAcceptIntMat {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    Matrix (Fin (max 1 W)) (Fin (max 1 W)) ℤ :=
  fun r c => if c.val = 0 then if hr : r.val < W then Q.acceptVec ⟨r.val, hr⟩ else 0 else 0

/-- Chain of `d + 2` integer matrices encoding `Q.evalPoint (fun _ => 1)` in entry `(0, 0)`. -/
def abpToIntMatList {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    List (Matrix (Fin (max 1 W)) (Fin (max 1 W)) ℤ) :=
  [abpInitIntMat Q] ++ (List.finRange d).map (abpStepIntMat Q) ++ [abpAcceptIntMat Q]

private theorem finRange_succ_append (t : Nat) :
    List.finRange (t + 1) = (List.finRange t).map Fin.castSucc ++ [Fin.last t] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.length_finRange] at hi₁
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
    split_ifs with hlt
    · simp
    · exact Fin.ext (by simp; omega)

private theorem sum_castLE_ite {M : Type*} [AddCommMonoid M] {W : Nat} (f : Fin W → M) :
    (∑ x : Fin (max 1 W), if hx : x.val < W then f ⟨x.val, hx⟩ else 0) = ∑ u : Fin W, f u := by
  have heq : ∀ x : Fin (max 1 W),
      (if hx : x.val < W then f ⟨x.val, hx⟩ else 0) =
        ∑ u : Fin W, if u.val = x.val then f u else 0 := by
    intro x
    by_cases hx : x.val < W
    · simp only [hx, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨x.val, hx⟩]
      · simp
      · intro u _ hne; have hne' : u.val ≠ x.val := fun h => hne (Fin.ext h); simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hx, ↓reduceDIte]; symm
      apply Finset.sum_eq_zero; intro u _
      have hne' : u.val ≠ x.val := fun h => hx (h ▸ u.isLt); simp [hne']
  simp_rw [heq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => by
    rw [Finset.sum_eq_single (Fin.castLE (le_max_right 1 W) u)]
    · simp
    · intro x _ hne; have : u.val ≠ x.val := fun h => hne (Fin.ext h.symm); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem abpInitIntMat_mul_steps {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    ∀ (t : Nat) (ht : t ≤ d) (c : Fin (max 1 W)),
      (abpInitIntMat Q * listMatProd ((List.finRange t).map fun j =>
          abpStepIntMat Q ⟨j.val, by omega⟩)) ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩ c =
        if hc : c.val < W then Q.statePoint (fun _ => 1) t ht ⟨c.val, hc⟩ else 0 := by
  intro t
  induction t with
  | zero =>
    intro ht c
    simp [listMatProd, abpInitIntMat, HomogNCABP.statePoint]
  | succ t ih =>
    intro ht c
    have hmap : ((List.finRange (t + 1)).map fun j => abpStepIntMat Q ⟨j.val, by omega⟩) =
        ((List.finRange t).map fun j => abpStepIntMat Q ⟨j.val, by omega⟩) ++
          [abpStepIntMat Q ⟨t, ht⟩] := by
      rw [finRange_succ_append t, List.map_append, List.map_map]; rfl
    rw [hmap, listMatProd_append]
    simp only [listMatProd, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hc : c.val < W
    · simp only [hc, ↓reduceDIte]
      have hrow : ∀ u : Fin (max 1 W),
          (abpInitIntMat Q * listMatProd ((List.finRange t).map fun j =>
              abpStepIntMat Q ⟨j.val, by omega⟩))
              ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩ u *
            abpStepIntMat Q ⟨t, ht⟩ u c =
          if hu : u.val < W then
            Q.statePoint (fun _ => 1) t (Nat.le_of_succ_le ht) ⟨u.val, hu⟩ *
              ∑ i : Fin n, Q.layerWeight ⟨t, ht⟩ i ⟨u.val, hu⟩ ⟨c.val, hc⟩
          else 0 := by
        intro u
        rw [ih (Nat.le_of_succ_le ht) u]
        dsimp only [abpStepIntMat]
        by_cases hu : u.val < W <;> simp [hu, hc]
      simp_rw [hrow]
      rw [sum_castLE_ite (f := fun u =>
        Q.statePoint (fun _ => 1) t (Nat.le_of_succ_le ht) u *
          ∑ i : Fin n, Q.layerWeight ⟨t, ht⟩ i u ⟨c.val, hc⟩)]
      change _ = ∑ i : Fin n, (∑ u : Fin W, Q.statePoint (fun _ => 1) t (Nat.le_of_succ_le ht) u *
        Q.layerWeight ⟨t, ht⟩ i u ⟨c.val, hc⟩) * 1
      simp only [mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    · simp only [hc, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro u _
      dsimp only [abpStepIntMat]; simp [hc]

/-- Entry `(0, 0)` of `listMatProd (abpToIntMatList Q)` equals `Q.evalPoint (fun _ => 1)`. -/
theorem evalPoint_ones_eq_intMatProd {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    listMatProd (abpToIntMatList Q)
      ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩
      ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩ =
      Q.evalPoint (fun _ => 1) := by
  unfold abpToIntMatList
  rw [listMatProd_append, listMatProd_append]
  simp only [listMatProd, Matrix.mul_one]
  rw [Matrix.mul_apply]
  have htake : (List.finRange d).map (abpStepIntMat Q) =
      (List.finRange d).map fun j => abpStepIntMat Q ⟨j.val, j.isLt⟩ :=
    List.map_congr_left fun _ _ => rfl
  rw [htake]
  have hterm : ∀ v : Fin (max 1 W),
      (abpInitIntMat Q * listMatProd ((List.finRange d).map fun j =>
          abpStepIntMat Q ⟨j.val, j.isLt⟩))
          ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩ v *
        abpAcceptIntMat Q v ⟨0, Nat.lt_of_lt_of_le (by omega) (le_max_left 1 W)⟩ =
      if hv : v.val < W then
        Q.statePoint (fun _ => 1) d le_rfl ⟨v.val, hv⟩ * Q.acceptVec ⟨v.val, hv⟩
      else 0 := by
    intro v
    rw [abpInitIntMat_mul_steps Q d le_rfl v]
    dsimp only [abpAcceptIntMat]
    by_cases hv : v.val < W <;> simp [hv]
  simp_rw [hterm]
  rw [sum_castLE_ite (f := fun v => Q.statePoint (fun _ => 1) d le_rfl v * Q.acceptVec v)]
  rfl

/-- Parallel matrix multiplier `parMatMulBool M r` taking two `M × M` matrices encoded in
`B = 2 ^ r` bits each and outputting `A * B` in `B` bits. -/
def parMatMulBool (m r : Nat) : BoolCirc (2 * (m * m * 2 ^ r)) (m * m * 2 ^ r) :=
  let B := 2 ^ r
  BoolCirc.parBlocks fun idx : Fin (m * m) =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd idx.isLt (by simp)
      · exact h
    let i := idx.val / m
    let j := idx.val % m
    have hi : i < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    have hj : j < m := Nat.mod_lt _ hm
    let wirePair : BoolCirc (2 * (m * m * B)) (2 * (m * B)) :=
      BoolCirc.wire fun p =>
        if hp : p.val < m * B then
          let k := p.val / B
          let b := p.val % B
          have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
          have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
          have hb : b < B := Nat.mod_lt _ hB
          ⟨(i * m + k) * B + b, by
            have h1 : i * m + k < m * m := by nlinarith
            have h2 : (i * m + k) * B + b < (m * m) * B := by nlinarith
            omega⟩
        else
          let p' := p.val - m * B
          let k := p' / B
          let b := p' % B
          have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
          have hp' : p' < m * B := by omega
          have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp' (Nat.mul_comm _ _))
          have hb : b < B := Nat.mod_lt _ hB
          ⟨m * m * B + (k * m + j) * B + b, by
            have h1 : k * m + j < m * m := by nlinarith
            have h2 : (k * m + j) * B + b < (m * m) * B := by nlinarith
            omega⟩
    wirePair.comp (parDotProdBool m r)

private theorem encodeMatBits_congr {m r : Nat} (A : Matrix (Fin m) (Fin m) Nat)
    {a b : Fin (m * m * 2 ^ r)} (h : a.val = b.val) :
    encodeMatBits r A a = encodeMatBits r A b := by
  congr 1; exact Fin.ext h

private theorem bitsToNat_sliceBits_encodeMatBits {m : Nat} (r : Nat)
    (A : Matrix (Fin m) (Fin m) Nat) (hA : ∀ i j : Fin m, A i j < 2 ^ (2 ^ r))
    (i j : Fin m) :
    bitsToNat (sliceBits (encodeMatBits r A) ⟨i.val * m + j.val, by nlinarith [i.isLt, j.isLt]⟩) =
      A i j := by
  have hdec := decodeMatBits_encodeMatBits r A hA
  have hij := congrFun (congrFun hdec i) j
  simpa [decodeMatBits, vecToMat, Nat.mul_comm] using hij

private theorem sliceBits_encodeMatBits {m : Nat} (r : Nat)
    (A : Matrix (Fin m) (Fin m) Nat) (idx : Fin (m * m)) (b : Fin (2 ^ r)) :
    sliceBits (encodeMatBits r A) idx b =
      (A ⟨idx.val / m, Nat.div_lt_of_lt_mul (by
          rcases Nat.eq_zero_or_pos m with rfl | _
          · exact absurd idx.isLt (by simp)
          · exact Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
        ⟨idx.val % m, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact absurd idx.isLt (by simp)
          · exact hm)⟩).testBit b.val := by
  unfold sliceBits encodeMatBits
  dsimp only
  have hB : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have hdiv : (idx.val * 2 ^ r + b.val) / 2 ^ r = idx.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (idx.val * 2 ^ r + b.val) % 2 ^ r = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  simp only [matToVec, hmod]
  congr 2
  · exact Fin.ext (by simp [hdiv])
  · exact Fin.ext (by simp [hdiv])

/-- Exact correctness of `parMatMulBool` under entrywise no-overflow bounds. -/
theorem eval_parMatMulBool {m : Nat} (r : Nat)
    (A B : Matrix (Fin m) (Fin m) Nat)
    (hA : ∀ i j : Fin m, A i j < 2 ^ (2 ^ r))
    (hB : ∀ i j : Fin m, B i j < 2 ^ (2 ^ r))
    (hAB : ∀ i j : Fin m, (A * B) i j < 2 ^ (2 ^ r)) :
    (parMatMulBool m r).eval (fun idx =>
      if h : idx.val < m * m * 2 ^ r then
        encodeMatBits r A ⟨idx.val, h⟩
      else encodeMatBits r B ⟨idx.val - m * m * 2 ^ r, by omega⟩) =
      encodeMatBits r (A * B) := by
  let v : Fin (2 * (m * m * 2 ^ r)) → Bool := fun idx =>
    if h : idx.val < m * m * 2 ^ r then
      encodeMatBits r A ⟨idx.val, h⟩
    else encodeMatBits r B ⟨idx.val - m * m * 2 ^ r, by omega⟩
  have hslice_eq : ∀ idx : Fin (m * m),
      sliceBits ((parMatMulBool m r).eval v) idx = sliceBits (encodeMatBits r (A * B)) idx := by
    intro idx
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd idx.isLt (by simp)
      · exact hm
    let i : Fin m :=
      ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
    let j : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm⟩
    let wirePair : BoolCirc (2 * (m * m * 2 ^ r)) (2 * (m * 2 ^ r)) :=
      BoolCirc.wire fun p =>
        if hp : p.val < m * 2 ^ r then
          let k := p.val / 2 ^ r
          let b := p.val % 2 ^ r
          have hBpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
          have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
          have hb : b < 2 ^ r := Nat.mod_lt _ hBpos
          ⟨(i.val * m + k) * 2 ^ r + b, by nlinarith [i.isLt]⟩
        else
          let p' := p.val - m * 2 ^ r
          let k := p' / 2 ^ r
          let b := p' % 2 ^ r
          have hBpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
          have hp' : p' < m * 2 ^ r := by omega
          have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp' (Nat.mul_comm _ _))
          have hb : b < 2 ^ r := Nat.mod_lt _ hBpos
          ⟨m * m * 2 ^ r + (k * m + j.val) * 2 ^ r + b, by nlinarith [j.isLt]⟩
    let w : Fin (2 * (m * 2 ^ r)) → Bool := wirePair.eval v
    have hrow : ∀ k : Fin m,
        bitsToNat (sliceBits (fun p : Fin (m * 2 ^ r) => w ⟨p.val, by omega⟩) k) = A i k := by
      intro k
      have hbits : sliceBits (fun p : Fin (m * 2 ^ r) => w ⟨p.val, by omega⟩) k =
          sliceBits (encodeMatBits r A) ⟨i.val * m + k.val, by nlinarith [i.isLt, k.isLt]⟩ := by
        ext b
        simp only [sliceBits, w, wirePair, BoolCirc.eval_wire, v]
        have hBpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        have hlt1 : k.val * 2 ^ r + b.val < m * 2 ^ r := by nlinarith [k.isLt, b.isLt]
        have hdiv : (k.val * 2 ^ r + b.val) / 2 ^ r = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod : (k.val * 2 ^ r + b.val) % 2 ^ r = b.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hlt2 : (i.val * m + k.val) * 2 ^ r + b.val < m * m * 2 ^ r := by
          have : i.val * m + k.val < m * m := by nlinarith [i.isLt, k.isLt]
          nlinarith [b.isLt]
        simp only [hlt1, hdiv, hmod, hlt2, ↓reduceDIte]
      rw [hbits]
      exact bitsToNat_sliceBits_encodeMatBits r A hA i k
    have hcol : ∀ k : Fin m,
        bitsToNat (sliceBits (fun p : Fin (m * 2 ^ r) => w ⟨m * 2 ^ r + p.val, by omega⟩) k) =
          B k j := by
      intro k
      have hbits : sliceBits (fun p : Fin (m * 2 ^ r) => w ⟨m * 2 ^ r + p.val, by omega⟩) k =
          sliceBits (encodeMatBits r B) ⟨k.val * m + j.val, by nlinarith [k.isLt, j.isLt]⟩ := by
        ext b
        simp only [sliceBits, w, wirePair, BoolCirc.eval_wire, v]
        have hBpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
        have hge1 : ¬ (m * 2 ^ r + (k.val * 2 ^ r + b.val) < m * 2 ^ r) := by omega
        have hsub1 : m * 2 ^ r + (k.val * 2 ^ r + b.val) - m * 2 ^ r = k.val * 2 ^ r + b.val := by
          omega
        have hdiv : (k.val * 2 ^ r + b.val) / 2 ^ r = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        have hmod : (k.val * 2 ^ r + b.val) % 2 ^ r = b.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hge2 : ¬ (m * m * 2 ^ r + (k.val * m + j.val) * 2 ^ r + b.val < m * m * 2 ^ r) := by
          omega
        simp only [hge1, hsub1, hdiv, hmod, hge2, ↓reduceDIte]
        exact encodeMatBits_congr _ (by dsimp only; omega)
      rw [hbits]
      exact bitsToNat_sliceBits_encodeMatBits r B hB k j
    have hdot := eval_parDotProdBool m r w (by simp only [hrow, hcol]; exact hAB i j)
    simp only [hrow, hcol] at hdot
    have hblock : sliceBits ((parMatMulBool m r).eval v) idx = (parDotProdBool m r).eval w := by
      ext b
      change ((parMatMulBool m r).eval v ⟨idx.val * 2 ^ r + b.val, _⟩) = _
      dsimp only [parMatMulBool]
      rw [BoolCirc.eval_parBlocks, BoolCirc.eval_comp]
    have hnat : ((parDotProdBool m r).eval w) = natToBits (2 ^ r) ((A * B) i j) := by
      rw [← natToBits_bitsToNat ((parDotProdBool m r).eval w), hdot]; rfl
    rw [hblock, hnat]
    ext b
    rw [sliceBits_encodeMatBits r (A * B) idx b]
    rfl
  ext pos
  have hBpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  let idx : Fin (m * m) :=
    ⟨pos.val / 2 ^ r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.isLt (Nat.mul_comm _ _))⟩
  let b : Fin (2 ^ r) := ⟨pos.val % 2 ^ r, Nat.mod_lt _ hBpos⟩
  have hpos_eq : idx.val * 2 ^ r + b.val = pos.val := by
    dsimp only [idx, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod pos.val (2 ^ r)
  have hcongr := congrFun (hslice_eq idx) b
  simpa [sliceBits, hpos_eq] using hcongr

/-- Depth bound of `parMatMulBool`: `depth ≤ 12 * Nat.clog 2 m + 18 * r + 13`. -/
theorem depth_parMatMulBool_le (m r : Nat) :
    (parMatMulBool m r).depth ≤ 12 * Nat.clog 2 m + 18 * r + 13 := by
  dsimp only [parMatMulBool]
  refine BoolCirc.depth_parBlocks_le _ fun idx => ?_
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.zero_add]
  exact depth_parDotProdBool_le m r

/-- Size bound of `parMatMulBool`: `size ≤ m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2)`. -/
theorem size_parMatMulBool_le (m r : Nat) :
    (parMatMulBool m r).size ≤ m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2) := by
  dsimp only [parMatMulBool]
  rw [BoolCirc.size_parBlocks]
  calc (∑ _idx : Fin (m * m), _)
      ≤ ∑ _idx : Fin (m * m), (172 * m + 55) * (2 ^ r) ^ 2 := by
        refine Finset.sum_le_sum fun _ _ => ?_
        simp only [BoolCirc.size_comp, BoolCirc.size_wire, Nat.zero_add]
        exact size_parDotProdBool_le m r
    _ = m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

/-- Balanced binary tree parallel matrix-product `BoolCirc` multiplying `2 ^ k` `m × m` matrices
over `ℕ` encoded in `2 ^ r`-bit blocks. -/
def parMatTreeBool (m r : Nat) :
    ∀ k : Nat, BoolCirc (2 ^ k * (m * m * 2 ^ r)) (m * m * 2 ^ r)
  | 0 => BoolCirc.wire (Fin.cast (Nat.one_mul (m * m * 2 ^ r)).symm)
  | k + 1 =>
      let W := m * m * 2 ^ r
      let leftW : BoolCirc (2 ^ (k + 1) * W) (2 ^ k * W) :=
        BoolCirc.wire fun p => ⟨p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩
      let rightW : BoolCirc (2 ^ (k + 1) * W) (2 ^ k * W) :=
        BoolCirc.wire fun p =>
          ⟨2 ^ k * W + p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩
      let pair : BoolCirc (2 ^ (k + 1) * W) (2 * W) :=
        BoolCirc.castOut (by ring)
          ((leftW.comp (parMatTreeBool m r k)).par (rightW.comp (parMatTreeBool m r k)))
      pair.comp (parMatMulBool m r)

/-- Encode a list of `L` matrices of size `m × m` over `ℕ` into a bit vector of length
`L * (m * m * 2 ^ r)`. -/
def encodeMatList {m : Nat} (r : Nat) (mats : List (Matrix (Fin m) (Fin m) Nat)) :
    Fin (mats.length * (m * m * 2 ^ r)) → Bool :=
  fun pos =>
    let W := m * m * 2 ^ r
    if hW : W = 0 then false
    else
      let idx := pos.val / W
      let off := pos.val % W
      have hWpos : 0 < W := Nat.pos_of_ne_zero hW
      have hidx : idx < mats.length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.isLt (Nat.mul_comm _ _))
      have hoff : off < W := Nat.mod_lt _ hWpos
      encodeMatBits r (mats[idx]'hidx) ⟨off, hoff⟩

private theorem encodeMatList_get {m r : Nat} (mats : List (Matrix (Fin m) (Fin m) Nat))
    {pos : Fin (mats.length * (m * m * 2 ^ r))} (hW : m * m * 2 ^ r ≠ 0)
    {i : Nat} (hi : i < mats.length) (hi_eq : pos.val / (m * m * 2 ^ r) = i)
    {off : Fin (m * m * 2 ^ r)} (hoff_eq : pos.val % (m * m * 2 ^ r) = off.val) :
    encodeMatList r mats pos = encodeMatBits r (mats[i]'hi) off := by
  simp only [encodeMatList, hW, ↓reduceDIte]
  have hget : mats[pos.val / (m * m * 2 ^ r)]'(Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_eq pos.isLt (Nat.mul_comm _ _))) = mats[i]'hi := by
    subst hi_eq; rfl
  rw [hget]
  exact encodeMatBits_congr _ hoff_eq

private theorem nat_mul_add_div_eq (a b c : Nat) (hb : 0 < b) : (a * b + c) / b = a + c / b := by
  have h := Nat.mul_add_div hb a c
  rwa [Nat.mul_comm b a] at h

private theorem nat_mul_add_mod_eq (a b c : Nat) : (a * b + c) % b = c % b := by
  have h := Nat.mul_add_mod b a c
  rwa [Nat.mul_comm b a] at h

private theorem encodeMatList_congr {m r : Nat} (mats : List (Matrix (Fin m) (Fin m) Nat))
    {a b : Fin (mats.length * (m * m * 2 ^ r))} (h : a.val = b.val) :
    encodeMatList r mats a = encodeMatList r mats b := by
  congr 1; exact Fin.ext h

private theorem encodeMatList_take_drop {m r k : Nat}
    (mats : List (Matrix (Fin m) (Fin m) Nat)) (hlen : mats.length = 2 ^ (k + 1)) :
    (∀ p : Fin (2 ^ k * (m * m * 2 ^ r)),
      encodeMatList r mats ⟨p.val, Nat.lt_of_lt_of_le p.isLt
          (Nat.mul_le_mul_right _ (by rw [hlen, pow_succ']; omega))⟩ =
        encodeMatList r (mats.take (2 ^ k)) ⟨p.val, by
          have htk : (mats.take (2 ^ k)).length = 2 ^ k := by
            rw [List.length_take, hlen, min_eq_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))]
          exact Nat.lt_of_lt_of_eq p.isLt (congrArg (· * (m * m * 2 ^ r)) htk.symm)⟩) ∧
    (∀ p : Fin (2 ^ k * (m * m * 2 ^ r)),
      encodeMatList r mats ⟨2 ^ k * (m * m * 2 ^ r) + p.val, by
          have hadd := Nat.add_lt_add_left p.isLt (2 ^ k * (m * m * 2 ^ r))
          have h2 : 2 ^ k * (m * m * 2 ^ r) + 2 ^ k * (m * m * 2 ^ r) = mats.length * (m * m * 2 ^ r) := by
            rw [hlen, pow_succ', Nat.two_mul, Nat.add_mul]
          exact Nat.lt_of_lt_of_eq hadd h2⟩ =
        encodeMatList r (mats.drop (2 ^ k)) ⟨p.val, by
          have hdr : (mats.drop (2 ^ k)).length = 2 ^ k := by
            rw [List.length_drop, hlen, pow_succ']; omega
          exact Nat.lt_of_lt_of_eq p.isLt (congrArg (· * (m * m * 2 ^ r)) hdr.symm)⟩) := by
  set W := m * m * 2 ^ r
  have htk : (mats.take (2 ^ k)).length = 2 ^ k := by
    rw [List.length_take, hlen, min_eq_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))]
  have hdr : (mats.drop (2 ^ k)).length = 2 ^ k := by rw [List.length_drop, hlen, pow_succ']; omega
  constructor <;> intro p
  · have hp : p.val < 2 ^ k * W := p.isLt
    have hW : W ≠ 0 := by intro h; rw [h, mul_zero] at hp; omega
    have hWpos : 0 < W := Nat.pos_of_ne_zero hW
    have hi_k : p.val / W < 2 ^ k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
    have hi_tk : p.val / W < (mats.take (2 ^ k)).length := Nat.lt_of_lt_of_eq hi_k htk.symm
    have hi_m : p.val / W < mats.length := lt_of_lt_of_le hi_k (by rw [hlen, pow_succ']; omega)
    have hoff : p.val % W < W := Nat.mod_lt _ hWpos
    rw [encodeMatList_get mats hW hi_m rfl (off := ⟨p.val % W, hoff⟩) rfl,
      encodeMatList_get (mats.take (2 ^ k)) hW hi_tk rfl (off := ⟨p.val % W, hoff⟩) rfl]
    simp only [List.getElem_take]
  · have hp : p.val < 2 ^ k * W := p.isLt
    have hW : W ≠ 0 := by intro h; rw [h, mul_zero] at hp; omega
    have hWpos : 0 < W := Nat.pos_of_ne_zero hW
    have hi_k : p.val / W < 2 ^ k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
    have hi_dr : p.val / W < (mats.drop (2 ^ k)).length := Nat.lt_of_lt_of_eq hi_k hdr.symm
    have hi_m : 2 ^ k + p.val / W < mats.length := by rw [hlen, pow_succ']; omega
    rw [encodeMatList_get mats hW hi_m (nat_mul_add_div_eq (2 ^ k) W p.val hWpos)
        (off := ⟨p.val % W, Nat.mod_lt _ hWpos⟩) (nat_mul_add_mod_eq (2 ^ k) W p.val),
      encodeMatList_get (mats.drop (2 ^ k)) hW hi_dr rfl (off := ⟨p.val % W, Nat.mod_lt _ hWpos⟩) rfl,
      List.getElem_drop]

private theorem listMatProd_entry_bound {m : Nat} (hm : 0 < m) (E : Nat) :
    ∀ (mats : List (Matrix (Fin m) (Fin m) Nat))
      (_hbound : ∀ A ∈ mats, ∀ i j : Fin m, A i j ≤ E) (i j : Fin m),
      natListMatProd mats i j ≤ m ^ (mats.length - 1) * E ^ mats.length
  | [], _hbound, i, j => by
      simp only [natListMatProd, List.length_nil, Nat.zero_sub, pow_zero, one_mul, Matrix.one_apply]
      split_ifs <;> omega
  | A :: mats, hbound, i, j => by
      cases mats with
      | nil =>
          simp only [natListMatProd, Matrix.mul_one, List.length_singleton, Nat.sub_self, pow_zero,
            one_mul, pow_one]
          exact hbound A (by simp) i j
      | cons B rest =>
          have ih := listMatProd_entry_bound hm E (B :: rest) (fun X hX => hbound X (by simp [hX]))
          simp only [natListMatProd, Matrix.mul_apply]
          calc (∑ u : Fin m, A i u * natListMatProd (B :: rest) u j)
              ≤ ∑ _u : Fin m, E * (m ^ ((B :: rest).length - 1) * E ^ (B :: rest).length) := by
                refine Finset.sum_le_sum fun u _ => ?_
                exact Nat.mul_le_mul (hbound A (by simp) i u) (ih u j)
            _ = m * (E * (m ^ rest.length * E ^ (rest.length + 1))) := by
                simp [Finset.sum_const, smul_eq_mul]
            _ = m ^ (rest.length + 1) * E ^ (rest.length + 2) := by
                rw [pow_succ' m rest.length, pow_succ' E (rest.length + 1)]
                ring

/-- Exact correctness of `parMatTreeBool` on any list of `2 ^ k` matrices over `ℕ`. -/
theorem eval_parMatTreeBool {m : Nat} (hm : 0 < m) (r E : Nat) :
    ∀ (k : Nat) (mats : List (Matrix (Fin m) (Fin m) Nat)) (hlen : mats.length = 2 ^ k)
      (hbound : ∀ A ∈ mats, ∀ i j : Fin m, A i j ≤ E)
      (_hno : m ^ (2 ^ k - 1) * E ^ (2 ^ k) < 2 ^ (2 ^ r)),
      (parMatTreeBool m r k).eval (fun pos => encodeMatList r mats (Fin.cast (by rw [hlen]) pos)) =
        encodeMatBits r (natListMatProd mats)
  | 0, mats, hlen, _hbound, _hno => by
      rcases mats with _ | ⟨A, tl⟩
      · simp at hlen
      · have hlen0 : tl.length = 0 := by simp only [List.length_cons, pow_zero] at hlen; omega
        have htl : tl = [] := List.eq_nil_of_length_eq_zero hlen0
        subst htl
        ext pos
        dsimp only [parMatTreeBool]
        rw [BoolCirc.eval_wire]
        simp only [encodeMatList, show m * m * 2 ^ r ≠ 0 by positivity, ↓reduceDIte,
          natListMatProd, Matrix.mul_one, Fin.val_cast]
        have hlt : pos.val < m * m * 2 ^ r := Nat.lt_of_lt_of_eq pos.isLt (by simp)
        simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        rfl
  | k + 1, mats, hlen, hbound, hno => by
      let W := m * m * 2 ^ r
      have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      have hno_sub : m ^ (2 ^ k - 1) * E ^ (2 ^ k) < 2 ^ (2 ^ r) := by
        have hk1 : m ^ (2 ^ k - 1) * E ^ (2 ^ k) ≤ m ^ (2 ^ (k + 1) - 1) * E ^ (2 ^ (k + 1)) := by
          rcases Nat.eq_zero_or_pos E with rfl | hEpos
          · simp
          · exact Nat.mul_le_mul (Nat.pow_le_pow_right hm (by omega))
              (Nat.pow_le_pow_right hEpos hpow_le)
        exact lt_of_le_of_lt hk1 hno
      let matsL := mats.take (2 ^ k)
      let matsR := mats.drop (2 ^ k)
      have hlenL : matsL.length = 2 ^ k := by
        dsimp only [matsL]; rw [List.length_take, hlen, min_eq_left hpow_le]
      have hlenR : matsR.length = 2 ^ k := by
        dsimp only [matsR]; rw [List.length_drop, hlen, pow_succ']; omega
      have hsplit_mats : matsL ++ matsR = mats := List.take_append_drop (2 ^ k) mats
      have hbL : ∀ A ∈ matsL, ∀ i j : Fin m, A i j ≤ E := fun A hA =>
        hbound A (List.mem_of_mem_take hA)
      have hbR : ∀ A ∈ matsR, ∀ i j : Fin m, A i j ≤ E := fun A hA =>
        hbound A (List.mem_of_mem_drop hA)
      have ihL := eval_parMatTreeBool hm r E k matsL hlenL hbL hno_sub
      have ihR := eval_parMatTreeBool hm r E k matsR hlenR hbR hno_sub
      have hmatL : ∀ i j : Fin m, (natListMatProd matsL) i j < 2 ^ (2 ^ r) := fun i j =>
        lt_of_le_of_lt (by rw [← hlenL]; exact listMatProd_entry_bound hm E matsL hbL i j) hno_sub
      have hmatR : ∀ i j : Fin m, (natListMatProd matsR) i j < 2 ^ (2 ^ r) := fun i j =>
        lt_of_le_of_lt (by rw [← hlenR]; exact listMatProd_entry_bound hm E matsR hbR i j) hno_sub
      have hmatLR : ∀ i j : Fin m, (natListMatProd matsL * natListMatProd matsR) i j < 2 ^ (2 ^ r) := by
        intro i j
        have hprod_eq : natListMatProd matsL * natListMatProd matsR = natListMatProd mats := by
          rw [← natListMatProd_append, hsplit_mats]
        rw [hprod_eq]
        exact lt_of_le_of_lt (by rw [← hlen]; exact listMatProd_entry_bound hm E mats hbound i j) hno
      have htd := encodeMatList_take_drop (r := r) mats hlen
      let v : Fin (2 ^ (k + 1) * W) → Bool := fun pos =>
        encodeMatList r mats (Fin.cast (by rw [hlen]) pos)
      have hpair_eval : (BoolCirc.castOut (by ring)
          (((BoolCirc.wire fun p : Fin (2 ^ k * W) =>
              ⟨p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩).comp
              (parMatTreeBool m r k)).par
            ((BoolCirc.wire fun p : Fin (2 ^ k * W) =>
              ⟨2 ^ k * W + p.val,
                by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩).comp
              (parMatTreeBool m r k)))).eval v =
          fun pos : Fin (2 * W) =>
            if h : pos.val < W then encodeMatBits r (natListMatProd matsL) ⟨pos.val, h⟩
            else encodeMatBits r (natListMatProd matsR) ⟨pos.val - W, by omega⟩ := by
        ext pos
        rw [BoolCirc.eval_castOut]
        by_cases hp : pos.val < W
        · simp only [hp, ↓reduceDIte]
          rw [BoolCirc.eval_par_left _ _ v _ hp, BoolCirc.eval_comp]
          have hvL : (BoolCirc.wire fun p : Fin (2 ^ k * W) =>
              ⟨p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩).eval v =
              fun p => encodeMatList r matsL (Fin.cast (by rw [hlenL]) p) := by
            funext p; rw [BoolCirc.eval_wire]
            exact (encodeMatList_congr mats rfl).trans ((htd.1 p).trans (encodeMatList_congr matsL rfl))
          rw [hvL, ihL]
        · simp only [hp, ↓reduceDIte]
          rw [BoolCirc.eval_par_right _ _ v _ hp, BoolCirc.eval_comp]
          have hvR : (BoolCirc.wire fun p : Fin (2 ^ k * W) =>
              ⟨2 ^ k * W + p.val,
                by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩).eval v =
              fun p => encodeMatList r matsR (Fin.cast (by rw [hlenR]) p) := by
            funext p; rw [BoolCirc.eval_wire]
            exact (encodeMatList_congr mats rfl).trans ((htd.2 p).trans (encodeMatList_congr matsR rfl))
          rw [hvR, ihR]
      change (parMatTreeBool m r (k + 1)).eval v = encodeMatBits r (natListMatProd mats)
      dsimp only [parMatTreeBool]
      rw [BoolCirc.eval_comp_fun, hpair_eval, eval_parMatMulBool r _ _ hmatL hmatR hmatLR,
        ← natListMatProd_append, hsplit_mats]

/-- Depth bound of `parMatTreeBool`: `depth ≤ k * (12 * Nat.clog 2 m + 18 * r + 13)`. -/
theorem depth_parMatTreeBool_le (m r : Nat) :
    ∀ k : Nat, (parMatTreeBool m r k).depth ≤ k * (12 * Nat.clog 2 m + 18 * r + 13)
  | 0 => by simp [parMatTreeBool]
  | k + 1 => by
      dsimp only [parMatTreeBool]
      refine le_trans (BoolCirc.depth_comp_le _ _) ?_
      rw [BoolCirc.depth_castOut]
      let W := m * m * 2 ^ r
      let leftW : BoolCirc (2 ^ (k + 1) * W) (2 ^ k * W) :=
        BoolCirc.wire fun p => ⟨p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩
      let rightW : BoolCirc (2 ^ (k + 1) * W) (2 ^ k * W) :=
        BoolCirc.wire fun p =>
          ⟨2 ^ k * W + p.val, by nlinarith [p.isLt, show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]⟩
      have hpar := BoolCirc.depth_par_le (leftW.comp (parMatTreeBool m r k)) (rightW.comp (parMatTreeBool m r k))
      have hcL : (leftW.comp (parMatTreeBool m r k)).depth ≤ (parMatTreeBool m r k).depth := by
        refine le_trans (BoolCirc.depth_comp_le _ _) ?_; simp [leftW]
      have hcR : (rightW.comp (parMatTreeBool m r k)).depth ≤ (parMatTreeBool m r k).depth := by
        refine le_trans (BoolCirc.depth_comp_le _ _) ?_; simp [rightW]
      have hleft : (BoolCirc.par (leftW.comp (parMatTreeBool m r k))
          (rightW.comp (parMatTreeBool m r k))).depth ≤ (parMatTreeBool m r k).depth :=
        le_trans hpar (max_le hcL hcR)
      dsimp only [leftW, rightW, W] at hleft
      have ih := depth_parMatTreeBool_le m r k
      have hm := depth_parMatMulBool_le m r
      rw [Nat.add_mul, one_mul]; omega

private theorem size_parMatTreeBool_le_strong (m r : Nat) :
    ∀ k : Nat, (parMatTreeBool m r k).size ≤ (2 ^ k - 1) * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2))
  | 0 => by simp [parMatTreeBool]
  | k + 1 => by
      dsimp only [parMatTreeBool]
      simp only [BoolCirc.size_comp, BoolCirc.size_castOut, BoolCirc.size_par,
        BoolCirc.size_wire, Nat.zero_add]
      have ih := size_parMatTreeBool_le_strong m r k
      have hm := size_parMatMulBool_le m r
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hsub : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by rw [pow_succ']; omega
      calc (parMatTreeBool m r k).size + (parMatTreeBool m r k).size + (parMatMulBool m r).size
          ≤ ((2 ^ k - 1) + (2 ^ k - 1) + 1) * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2)) := by
            rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
        _ = (2 ^ (k + 1) - 1) * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2)) := by rw [hsub]

/-- Size bound of `parMatTreeBool`: `size ≤ 2 ^ k * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2))`. -/
theorem size_parMatTreeBool_le (m r k : Nat) :
    (parMatTreeBool m r k).size ≤ 2 ^ k * (m ^ 2 * ((172 * m + 55) * (2 ^ r) ^ 2)) :=
  (size_parMatTreeBool_le_strong m r k).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Compute maximal absolute value + `1` upper bound across all matrices in `abpToIntMatList Q`. -/
def abpIntMaxAbs {n d W : Nat} (Q : HomogNCABP ℤ n d W) : Nat :=
  (abpToIntMatList Q).foldl
    (fun acc M => max acc ((Finset.univ.sup fun i : Fin (max 1 W) =>
      Finset.univ.sup fun j : Fin (max 1 W) => (M i j).natAbs))) 1

private theorem abpIntMaxAbs_fold_ge {m : Nat}
    (l : List (Matrix (Fin m) (Fin m) ℤ)) (init : Nat) :
    init ≤ l.foldl (fun acc M => max acc (Finset.univ.sup fun i =>
      Finset.univ.sup fun j => (M i j).natAbs)) init ∧
    ∀ X ∈ l, ∀ i j : Fin m,
      (X i j).natAbs ≤ l.foldl (fun acc M => max acc (Finset.univ.sup fun i =>
        Finset.univ.sup fun j => (M i j).natAbs)) init := by
  induction l generalizing init with
  | nil => simp
  | cons A tl ih =>
      simp only [List.foldl_cons]
      have hstep := ih (max init (Finset.univ.sup fun i : Fin m =>
        Finset.univ.sup fun j : Fin m => (A i j).natAbs))
      refine ⟨le_trans (le_max_left _ _) hstep.1, fun X hX i j => ?_⟩
      rcases List.mem_cons.mp hX with hXA | hmem
      · subst hXA
        refine le_trans (le_trans (Finset.le_sup (f := fun j => (X i j).natAbs) (Finset.mem_univ j))
          (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (X i j).natAbs)
            (Finset.mem_univ i))) (le_trans (le_max_right _ _) hstep.1)
      · exact hstep.2 X hmem i j

private theorem abpToIntMatList_lift_entry_le {n d W : Nat} (Q : HomogNCABP ℤ n d W) :
    ∀ M ∈ (abpToIntMatList Q).map liftIntMat,
      ∀ i j : Fin (2 * max 1 W), M i j ≤ abpIntMaxAbs Q := by
  intro M hM i j
  rcases List.mem_map.mp hM with ⟨A, hA, rfl⟩
  have hnat : (A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩).natAbs ≤ abpIntMaxAbs Q :=
    (abpIntMaxAbs_fold_ge (abpToIntMatList Q) 1).2 A hA _ _
  dsimp only [liftIntMat]
  split_ifs <;> omega

private def matTreeZeroDiffWire (M r : Nat) (hM : 2 ≤ M) : BoolCirc (M * M * 2 ^ r) (2 * 2 ^ r) :=
  have hle : 2 * 2 ^ r ≤ M * M * 2 ^ r := Nat.mul_le_mul_right _ (by nlinarith)
  BoolCirc.wire fun p =>
    if hp : p.val < 2 ^ r then ⟨p.val, by omega⟩ else ⟨2 ^ r + (p.val - 2 ^ r), by omega⟩

/-- NC² circuit comparing the `(0, 0)` and `(0, 1)` entries of a `2 ^ k`-length product of
`M × M` matrices (`2 ≤ M`) encoded in `2 ^ r` bits. Output bit `0` is `decide (P₀₀ = P₀₁)`. -/
def matTreeZeroDiffCirc (M r k : Nat) (hM : 2 ≤ M) :
    BoolCirc (2 ^ k * (M * M * 2 ^ r)) 2 :=
  (parMatTreeBool M r k).comp ((matTreeZeroDiffWire M r hM).comp (parCmpPow2Circ r))

/-- Explicit tree depth `k = ⌈log₂(d + 2)⌉` and bit-width exponent `r` for `HomogNCABP ℤ` PIT. -/
def abpIntNC2Params {n d W : Nat} (P : HomogNCABP ℤ n d W) : Nat × Nat :=
  let Q := homogABPHadamard P P
  let M := 2 * max 1 (W * W)
  let E := abpIntMaxAbs Q
  let k := Nat.clog 2 (d + 2)
  let bits := 2 ^ k * (Nat.clog 2 (M * E + 2) + 1) + 1
  (k, Nat.clog 2 bits)

/-- **Theorem 8 (NC² Parallel Zero-Test Circuit over `ℤ`):**
Constructs a `BoolCirc` of depth `O(log² N)` and polynomial size whose output bit `0` on the
padded lifted matrix list equals `decide (P.evalFormal = 0)`. -/
def abpIntZeroTestNC2Circ {n d W : Nat} (P : HomogNCABP ℤ n d W) :
    let params := abpIntNC2Params P
    let M := 2 * max 1 (W * W)
    BoolCirc (2 ^ params.1 * (M * M * 2 ^ params.2)) 2 :=
  let params := abpIntNC2Params P
  matTreeZeroDiffCirc (2 * max 1 (W * W)) params.2 params.1 (by omega)

/-- Encoded input bit vector for `abpIntZeroTestNC2Circ P`. -/
def abpIntZeroTestInput {n d W : Nat} (P : HomogNCABP ℤ n d W) :
    let params := abpIntNC2Params P
    let M := 2 * max 1 (W * W)
    Fin (2 ^ params.1 * (M * M * 2 ^ params.2)) → Bool :=
  let params := abpIntNC2Params P
  let Q := homogABPHadamard P P
  let lifted := (abpToIntMatList Q).map liftIntMat
  let pad := 2 ^ params.1 - lifted.length
  let mats := lifted ++ List.replicate pad 1
  fun pos =>
    encodeMatList params.2 mats (Fin.cast (by
      simp only [mats, pad, List.length_append, List.length_replicate]
      have hlen : lifted.length = d + 2 := by
        simp [lifted, abpToIntMatList]
      have hle : d + 2 ≤ 2 ^ params.1 := Nat.le_pow_clog (by omega) (d + 2)
      have hlen_eq : lifted.length + (2 ^ params.1 - lifted.length) = 2 ^ params.1 := by
        dsimp only [params] at hle ⊢; omega
      exact congrArg (· * (2 * max 1 (W * W) * (2 * max 1 (W * W)) * 2 ^ params.2)) hlen_eq.symm) pos)

/-- **Theorem 8 (`ℤ` Soundness & Completeness):**
`(abpIntZeroTestNC2Circ P).eval (abpIntZeroTestInput P) 0 = decide (P.evalFormal = 0)`. -/
theorem thm8_abpIntZeroTestNC2Circ_sound {n d W : Nat} (P : HomogNCABP ℤ n d W) :
    (abpIntZeroTestNC2Circ P).eval (abpIntZeroTestInput P) 0 = decide (P.evalFormal = 0) := by
  let Q := homogABPHadamard P P
  let m := max 1 (W * W)
  let M := 2 * m
  let E := abpIntMaxAbs Q
  let k := Nat.clog 2 (d + 2)
  let bits := 2 ^ k * (Nat.clog 2 (M * E + 2) + 1) + 1
  let r := Nat.clog 2 bits
  have hm : 0 < m := by omega
  have hM : 2 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hE1 : 1 ≤ E := (abpIntMaxAbs_fold_ge (abpToIntMatList Q) 1).1
  have hno : M ^ (2 ^ k - 1) * E ^ (2 ^ k) < 2 ^ (2 ^ r) := by
    have hlog : M * E + 1 ≤ 2 ^ (Nat.clog 2 (M * E + 2)) :=
      le_trans (Nat.le_succ _) (Nat.le_pow_clog (by omega : 1 < 2) (M * E + 2))
    have hbase : M ^ (2 ^ k - 1) * E ^ (2 ^ k) ≤ (M * E + 1) ^ (2 ^ k) := by
      have h1 : M ^ (2 ^ k - 1) ≤ M ^ (2 ^ k) :=
        Nat.pow_le_pow_right hMpos (Nat.sub_le _ _)
      have h2 : M ^ (2 ^ k) * E ^ (2 ^ k) = (M * E) ^ (2 ^ k) := (Nat.mul_pow M E (2 ^ k)).symm
      exact le_trans (Nat.mul_le_mul_right _ h1)
        (by rw [h2]; exact Nat.pow_le_pow_left (Nat.le_succ _) _)
    have hpow_bits : (M * E + 1) ^ (2 ^ k) ≤ 2 ^ (2 ^ k * Nat.clog 2 (M * E + 2)) := by
      rw [Nat.mul_comm (2 ^ k), pow_mul]
      exact Nat.pow_le_pow_left hlog _
    have hbits_le : 2 ^ k * Nat.clog 2 (M * E + 2) < 2 ^ r := by
      have hbr : bits ≤ 2 ^ r := Nat.le_pow_clog (by omega) bits
      have h1 : 2 ^ k * Nat.clog 2 (M * E + 2) < bits := by
        dsimp only [bits]; nlinarith [Nat.one_le_pow k 2 (by omega)]
      exact lt_of_lt_of_le h1 hbr
    exact lt_of_le_of_lt (le_trans hbase hpow_bits) (Nat.pow_lt_pow_right (by omega) hbits_le)
  let lifted := (abpToIntMatList Q).map liftIntMat
  let pad := 2 ^ k - lifted.length
  let mats := lifted ++ List.replicate pad 1
  have hlen : mats.length = 2 ^ k := by
    simp only [mats, pad, List.length_append, List.length_replicate]
    have hl : lifted.length = d + 2 := by simp [lifted, abpToIntMatList]
    have hle : d + 2 ≤ 2 ^ k := Nat.le_pow_clog (by omega) (d + 2)
    omega
  have hbound : ∀ A ∈ mats, ∀ i j : Fin M, A i j ≤ E := by
    intro A hA i j
    rcases List.mem_append.mp hA with hL | hR
    · exact abpToIntMatList_lift_entry_le Q A hL i j
    · rw [List.mem_replicate] at hR
      rcases hR with ⟨_, rfl⟩
      simp only [Matrix.one_apply]
      split_ifs <;> omega
  have htree := eval_parMatTreeBool hMpos r E k mats hlen hbound hno
  have hprod_eq : natListMatProd mats = natListMatProd lifted := by
    dsimp only [mats]
    rw [natListMatProd_append, natListMatProd_replicate_one, Matrix.mul_one]
  have hprod_bound : ∀ i j : Fin M, (natListMatProd mats) i j < 2 ^ (2 ^ r) := fun i j =>
    lt_of_le_of_lt (by rw [← hlen]; exact listMatProd_entry_bound hMpos E mats hbound i j) hno
  have heval_circ : (abpIntZeroTestNC2Circ P).eval (abpIntZeroTestInput P) 0 =
      decide ((natListMatProd mats) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (natListMatProd mats) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    dsimp only [abpIntZeroTestNC2Circ, matTreeZeroDiffCirc]
    rw [BoolCirc.eval_comp, BoolCirc.eval_comp]
    have hpt : (parMatTreeBool (2 * max 1 (W * W)) (abpIntNC2Params P).2 (abpIntNC2Params P).1).eval
        (abpIntZeroTestInput P) = encodeMatBits r (natListMatProd mats) := htree
    rw [hpt]
    change (parCmpPow2Circ r).eval ((matTreeZeroDiffWire M r (by omega)).eval
      (encodeMatBits r (natListMatProd mats))) 0 = _
    have hcmp := (eval_parCmpPow2Circ r ((matTreeZeroDiffWire M r (by omega)).eval
      (encodeMatBits r (natListMatProd mats)))).1
    rw [hcmp]
    have h0 : bitsToNat (fun i : Fin (2 ^ r) => (matTreeZeroDiffWire M r (by omega)).eval
        (encodeMatBits r (natListMatProd mats)) ⟨i.val, by omega⟩) =
        (natListMatProd mats) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      have hbits : (fun i : Fin (2 ^ r) => (matTreeZeroDiffWire M r (by omega)).eval
          (encodeMatBits r (natListMatProd mats)) ⟨i.val, by omega⟩) =
          sliceBits (encodeMatBits r (natListMatProd mats))
            ⟨0, by have h1 : 2 ≤ 2 * max 1 (W * W) := hM; nlinarith⟩ := by
        ext b; simp [matTreeZeroDiffWire, BoolCirc.eval_wire, sliceBits, b.isLt]
      rw [hbits]
      simpa using bitsToNat_sliceBits_encodeMatBits r (natListMatProd mats) hprod_bound ⟨0, by omega⟩ ⟨0, by omega⟩
    have h1 : bitsToNat (fun i : Fin (2 ^ r) => (matTreeZeroDiffWire M r (by omega)).eval
        (encodeMatBits r (natListMatProd mats)) ⟨2 ^ r + i.val, by omega⟩) =
        (natListMatProd mats) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have hbits : (fun i : Fin (2 ^ r) => (matTreeZeroDiffWire M r (by omega)).eval
          (encodeMatBits r (natListMatProd mats)) ⟨2 ^ r + i.val, by omega⟩) =
          sliceBits (encodeMatBits r (natListMatProd mats))
            ⟨1, by have h1 : 2 ≤ 2 * max 1 (W * W) := hM; nlinarith⟩ := by
        ext b; simp [matTreeZeroDiffWire, BoolCirc.eval_wire, sliceBits]
      rw [hbits]
      simpa using bitsToNat_sliceBits_encodeMatBits r (natListMatProd mats) hprod_bound ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [h0, h1]
  rw [heval_circ, hprod_eq]
  have hproj := (listMatProd_liftIntMat (abpToIntMatList Q)).2
  have h00_diff : ((natListMatProd lifted ⟨0, by omega⟩ ⟨0, by omega⟩ : ℤ) -
      (natListMatProd lifted ⟨0, by omega⟩ ⟨1, by omega⟩ : ℤ)) =
      Q.evalPoint (fun _ => 1) := by
    have h := congrFun (congrFun hproj ⟨0, by omega⟩) ⟨0, by omega⟩
    dsimp only [projSignBlock] at h
    rw [h, evalPoint_ones_eq_intMatProd]
  have hiff_zero : natListMatProd lifted ⟨0, by omega⟩ ⟨0, by omega⟩ =
      natListMatProd lifted ⟨0, by omega⟩ ⟨1, by omega⟩ ↔ P.evalFormal = 0 := by
    have h1 : natListMatProd lifted ⟨0, by omega⟩ ⟨0, by omega⟩ =
        natListMatProd lifted ⟨0, by omega⟩ ⟨1, by omega⟩ ↔ Q.evalPoint (fun _ => 1) = 0 := by
      omega
    rw [h1, ← HomogNCABP.evalNCPolyAlg_evalFormal, show Q.evalFormal = ncHadamard P.evalFormal P.evalFormal
      from evalFormal_homogABPHadamard P P, evalNCPolyAlg_ones_ncHadamard_self_eq_zero_iff]
  simp [hiff_zero]

/-- **Theorem 8 (`ℤ` NC² Depth Bound):**
`abpIntZeroTestNC2Circ P` has depth at most
`k * (12 * Nat.clog 2 M + 18 * r + 13) + (2 * r + 3)` where `k = ⌈log₂(d + 2)⌉` and
`r = ⌈log₂(2 ^ k * (⌈log₂(M * E + 2)⌉ + 1) + 1)⌉ = O(log N)`. -/
theorem thm8_abpIntZeroTestNC2Circ_depth_le {n d W : Nat} (P : HomogNCABP ℤ n d W) :
    let params := abpIntNC2Params P
    let M := 2 * max 1 (W * W)
    (abpIntZeroTestNC2Circ P).depth ≤
      params.1 * (12 * Nat.clog 2 M + 18 * params.2 + 13) + (2 * params.2 + 3) := by
  dsimp only [abpIntZeroTestNC2Circ, matTreeZeroDiffCirc, matTreeZeroDiffWire]
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  refine Nat.add_le_add (depth_parMatTreeBool_le _ _ _) ?_
  refine le_trans (BoolCirc.depth_comp_le _ _) ?_
  simp only [BoolCirc.depth_wire, Nat.zero_add]
  exact depth_parCmpPow2Circ_le _

/-- **Theorem 8 (`ℤ` Polynomial Size Bound):**
`abpIntZeroTestNC2Circ P` has circuit size bounded polynomially in `(d, W, 2 ^ r)`. -/
theorem thm8_abpIntZeroTestNC2Circ_size_le {n d W : Nat} (P : HomogNCABP ℤ n d W) :
    let params := abpIntNC2Params P
    let M := 2 * max 1 (W * W)
    (abpIntZeroTestNC2Circ P).size ≤
      2 ^ params.1 * (M ^ 2 * ((172 * M + 55) * (2 ^ params.2) ^ 2)) + 9 * 2 ^ params.2 := by
  dsimp only [abpIntZeroTestNC2Circ, matTreeZeroDiffCirc, matTreeZeroDiffWire]
  simp only [BoolCirc.size_comp, BoolCirc.size_wire, Nat.zero_add]
  have h1 := size_parMatTreeBool_le (2 * max 1 (W * W)) (abpIntNC2Params P).2 (abpIntNC2Params P).1
  have h2 := size_parCmpPow2Circ_le (abpIntNC2Params P).2
  omega

/-- Common positive integer denominator across all rational entries of `P : HomogNCABP ℚ n d W`. -/
def abpRatCommonDenom {n d W : Nat} (P : HomogNCABP ℚ n d W) : Nat :=
  (∏ u : Fin W, (P.startVec u).den) *
    (∏ t : Fin d, ∏ i : Fin n, ∏ u : Fin W, ∏ v : Fin W, (P.layerWeight t i u v).den) *
    (∏ v : Fin W, (P.acceptVec v).den)

/-- Positivity of `abpRatCommonDenom`. -/
theorem abpRatCommonDenom_pos {n d W : Nat} (P : HomogNCABP ℚ n d W) :
    0 < abpRatCommonDenom P := by
  unfold abpRatCommonDenom
  positivity

private theorem int_mul_rat_eq (D : Nat) (q : ℚ) (hq : q.den ∣ D) :
    ((q.num * ((D / q.den : Nat) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q := by
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp q.den_pos)
  have hmul : (D : ℚ) = (D / q.den : Nat) * (q.den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hq).symm
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [Int.cast_mul, Int.cast_natCast]
  conv_rhs => lhs; rw [hmul]
  conv_rhs => rhs; rw [hq_eq]
  field_simp

/-- Integralized homogeneous ABP `abpRatClearDenom P : HomogNCABP ℤ n d W` obtained by scaling all
entries of `P` by `abpRatCommonDenom P`. -/
def abpRatClearDenom {n d W : Nat} (P : HomogNCABP ℚ n d W) : HomogNCABP ℤ n d W where
  startVec := fun u => (P.startVec u).num * ((abpRatCommonDenom P / (P.startVec u).den : Nat) : ℤ)
  layerWeight := fun t i u v =>
    (P.layerWeight t i u v).num * ((abpRatCommonDenom P / (P.layerWeight t i u v).den : Nat) : ℤ)
  acceptVec := fun v => (P.acceptVec v).num * ((abpRatCommonDenom P / (P.acceptVec v).den : Nat) : ℤ)

private theorem coeff_abpRatClearDenom_stateFormal {n d W : Nat} (P : HomogNCABP ℚ n d W) :
    ∀ (t : Nat) (ht : t ≤ d) (v : Fin W) (w : List (Fin n)),
      ((ncCoeff w ((abpRatClearDenom P).stateFormal t ht v) : ℤ) : ℚ) =
        ((abpRatCommonDenom P : ℚ) ^ (t + 1)) * ncCoeff w (P.stateFormal t ht v) := by
  intro t
  let D : ℚ := abpRatCommonDenom P
  induction t with
  | zero =>
    intro ht v w
    have hdvd : (P.startVec v).den ∣ abpRatCommonDenom P := by
      unfold abpRatCommonDenom
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) _) _
    simp only [HomogNCABP.stateFormal, abpRatClearDenom, ncC_eq_single]
    change (((MonoidAlgebra.single (1 : FreeMonoid (Fin n)) _).coeff (FreeMonoid.ofList w) : ℤ) : ℚ) =
      D ^ 1 * (MonoidAlgebra.single (1 : FreeMonoid (Fin n)) (P.startVec v)).coeff (FreeMonoid.ofList w)
    rw [coeff_single_apply, coeff_single_apply]
    by_cases hw : (1 : FreeMonoid (Fin n)) = FreeMonoid.ofList w
    · simp only [hw, ↓reduceIte, pow_one]
      exact int_mul_rat_eq (abpRatCommonDenom P) (P.startVec v) hdvd
    · simp [hw]
  | succ t ih =>
    intro ht v w
    by_cases hlen : w.length = t + 1
    · have hne : w ≠ [] := fun h => by subst h; simp at hlen
      let w' := w.dropLast
      let i := w.getLast hne
      have hdecomp : FreeMonoid.ofList w = FreeMonoid.ofList w' * FreeMonoid.of i := by
        exact congrArg FreeMonoid.ofList (List.dropLast_append_getLast hne).symm
      change (((abpRatClearDenom P).stateFormal (t + 1) ht v).coeff (FreeMonoid.ofList w) : ℚ) =
        D ^ (t + 2) * (P.stateFormal (t + 1) ht v).coeff (FreeMonoid.ofList w)
      rw [hdecomp, HomogNCABP.coeff_stateFormal_mul_of, HomogNCABP.coeff_stateFormal_mul_of]
      simp only [HomogNCABP.stepRow, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hlayer : ((abpRatClearDenom P).layerWeight ⟨t, ht⟩ i u v : ℚ) =
          D * P.layerWeight ⟨t, ht⟩ i u v := by
        have hdvd : (P.layerWeight ⟨t, ht⟩ i u v).den ∣ abpRatCommonDenom P := by
          unfold abpRatCommonDenom
          refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨t, ht⟩))
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ u))
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
        exact int_mul_rat_eq (abpRatCommonDenom P) (P.layerWeight ⟨t, ht⟩ i u v) hdvd
      have hih := ih (Nat.le_of_succ_le ht) u w'; unfold ncCoeff at hih
      rw [hih, hlayer]
      change D ^ (t + 1) * (P.stateFormal t (Nat.le_of_succ_le ht) u).coeff (FreeMonoid.ofList w') *
          (D * P.layerWeight ⟨t, ht⟩ i u v) =
        D ^ (t + 2) * ((P.stateFormal t (Nat.le_of_succ_le ht) u).coeff (FreeMonoid.ofList w') *
          P.layerWeight ⟨t, ht⟩ i u v)
      rw [pow_succ]; ring
    · have h1 := HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne (abpRatClearDenom P)
        (t + 1) ht v (FreeMonoid.ofList w) (by change w.length ≠ t + 1; exact hlen)
      have h2 := HomogNCABP.coeff_stateFormal_eq_zero_of_length_ne P
        (t + 1) ht v (FreeMonoid.ofList w) (by change w.length ≠ t + 1; exact hlen)
      change (((abpRatClearDenom P).stateFormal (t + 1) ht v).coeff (FreeMonoid.ofList w) : ℚ) =
        D ^ (t + 2) * (P.stateFormal (t + 1) ht v).coeff (FreeMonoid.ofList w)
      rw [h1, h2]; simp

/-- Coefficient scaling identity: `ncCoeff w (abpRatClearDenom P).evalFormal = D ^ (d + 2) * ncCoeff w P.evalFormal`. -/
theorem coeff_abpRatClearDenom_evalFormal {n d W : Nat} (P : HomogNCABP ℚ n d W)
    (w : List (Fin n)) :
    ((ncCoeff w (abpRatClearDenom P).evalFormal : ℤ) : ℚ) =
      ((abpRatCommonDenom P : ℚ) ^ (d + 2)) * ncCoeff w P.evalFormal := by
  let D : ℚ := abpRatCommonDenom P
  change (((abpRatClearDenom P).evalFormal.coeff (FreeMonoid.ofList w) : ℤ) : ℚ) =
    D ^ (d + 2) * P.evalFormal.coeff (FreeMonoid.ofList w)
  rw [HomogNCABP.coeff_evalFormal, HomogNCABP.coeff_evalFormal]
  simp only [HomogNCABP.dotVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hacc : ((abpRatClearDenom P).acceptVec v : ℚ) = D * P.acceptVec v := by
    have hdvd : (P.acceptVec v).den ∣ abpRatCommonDenom P := by
      unfold abpRatCommonDenom
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) _
    exact int_mul_rat_eq (abpRatCommonDenom P) (P.acceptVec v) hdvd
  have hs := coeff_abpRatClearDenom_stateFormal P d le_rfl v w; unfold ncCoeff at hs
  rw [hs, hacc, show d + 2 = (d + 1) + 1 from rfl, pow_succ]
  ring

/-- Rational NC² PIT circuit obtained by clearing denominators and applying `abpIntZeroTestNC2Circ`. -/
def abpRatZeroTestNC2Circ {n d W : Nat} (P : HomogNCABP ℚ n d W) :
    let params := abpIntNC2Params (abpRatClearDenom P)
    let M := 2 * max 1 (W * W)
    BoolCirc (2 ^ params.1 * (M * M * 2 ^ params.2)) 2 :=
  abpIntZeroTestNC2Circ (abpRatClearDenom P)

/-- **Theorem 8 (`ℚ` Soundness & Completeness):**
`(abpRatZeroTestNC2Circ P).eval (abpIntZeroTestInput (abpRatClearDenom P)) 0 = decide (P.evalFormal = 0)`. -/
theorem thm8_abpRatZeroTestNC2Circ_sound {n d W : Nat} (P : HomogNCABP ℚ n d W) :
    (abpRatZeroTestNC2Circ P).eval (abpIntZeroTestInput (abpRatClearDenom P)) 0 =
      decide (P.evalFormal = 0) := by
  rw [abpRatZeroTestNC2Circ, thm8_abpIntZeroTestNC2Circ_sound]
  have hiff : (abpRatClearDenom P).evalFormal = 0 ↔ P.evalFormal = 0 := by
    have hD : (abpRatCommonDenom P : ℚ) ^ (d + 2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (abpRatCommonDenom_pos P)))
    constructor <;> intro h0 <;> apply ncCoeff_ext <;> intro w <;> rw [ncCoeff_zero]
    · have hc := coeff_abpRatClearDenom_evalFormal P w
      rw [h0, ncCoeff_zero, Int.cast_zero, eq_comm, mul_eq_zero] at hc
      exact hc.resolve_left hD
    · have hc := coeff_abpRatClearDenom_evalFormal P w
      rw [h0, ncCoeff_zero, mul_zero, Int.cast_eq_zero] at hc
      exact hc
  simp [hiff]

/-- **Theorem 8 (`ZMod 2` Negative Control):**
In characteristic `2`, evaluating `(P ∘ P)` at all-`1`s fails as an identity test: for
`P = x₀ + x₁` over `ZMod 2`, `P ≠ 0` yet `(homogABPHadamard P P).evalPoint (fun _ => 1) = 0`. -/
theorem thm8_zmod2_negative_control :
    ∃ (P : HomogNCABP (ZMod 2) 2 1 1),
      P.evalFormal ≠ 0 ∧ (homogABPHadamard P P).evalPoint (fun _ => 1) = 0 := by
  let P : HomogNCABP (ZMod 2) 2 1 1 :=
    { startVec := fun _ => 1
      layerWeight := fun _ _ _ _ => 1
      acceptVec := fun _ => 1 }
  refine ⟨P, ?_, ?_⟩
  · intro h0
    have hc := congrArg (ncCoeff [0]) h0
    rw [ncCoeff_zero] at hc
    change (P.evalFormal).coeff (FreeMonoid.ofList [0]) = 0 at hc
    rw [HomogNCABP.coeff_evalFormal] at hc
    have hP0 : P.stateFormal 1 (le_refl 1) 0 = ncX (0 : Fin 2) + ncX (1 : Fin 2) := by
      simp [P, HomogNCABP.stateFormal, Fin.sum_univ_two, ncC_eq_single, ← MonoidAlgebra.one_def]
    simp only [P, HomogNCABP.dotVec, Fin.sum_univ_one, Fin.isValue, mul_one, hP0] at hc
    rw [MonoidAlgebra.coeff_add, ncX, ncX] at hc
    change (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : ZMod 2)).coeff (FreeMonoid.ofList [0]) +
      (MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : ZMod 2)).coeff (FreeMonoid.ofList [0]) = 0 at hc
    rw [coeff_single_apply, coeff_single_apply] at hc
    have h0 : (FreeMonoid.of (0 : Fin 2) : FreeMonoid (Fin 2)) = FreeMonoid.ofList [0] := rfl
    have h1 : (FreeMonoid.of (1 : Fin 2) : FreeMonoid (Fin 2)) ≠ FreeMonoid.ofList [0] := fun h => by
      have := congrArg FreeMonoid.toList h; simp at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1)] at hc
    simp at hc
  · simp [P, homogABPHadamard, HomogNCABP.evalPoint, HomogNCABP.dotVec, HomogNCABP.statePoint]
    decide

end NC2IdentityTest

/-! ## Section 4: Circuit × ABP Hadamard Closure (Theorem 9) -/

section CircuitABPHadamard

private theorem ncC_mul_eq_smul {F : Type*} [CommRing F] {n : Nat} (a : F)
    (p : Nisan91NonCommABPCore.NCPoly F n) : ncC a * p = a • p := by
  have hca : MonoidAlgebra.single (1 : FreeMonoid (Fin n)) a =
      a • (1 : Nisan91NonCommABPCore.NCPoly F n) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [ncC_eq_single, hca, smul_mul_assoc, one_mul]

private theorem mul_ncC_eq_smul {F : Type*} [CommRing F] {n : Nat} (a : F)
    (p : Nisan91NonCommABPCore.NCPoly F n) : p * ncC a = a • p := by
  have hca : MonoidAlgebra.single (1 : FreeMonoid (Fin n)) a =
      a • (1 : Nisan91NonCommABPCore.NCPoly F n) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [ncC_eq_single, hca, mul_smul_comm, mul_one]

/-- Segment polynomial of `B : HomogNCABP F n d W` from layer `t₁` of length `len` (`t₁ + len ≤ d`)
between vertex `u` at layer `t₁` and vertex `v` at layer `t₁ + len`. -/
noncomputable def segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) (t₁ : Nat) :
    (len : Nat) → t₁ + len ≤ d → Fin W → Fin W → Nisan91NonCommABPCore.NCPoly F n
  | 0, _, u, v => if u = v then 1 else 0
  | len + 1, ht, u, v =>
      ∑ i : Fin n, ∑ w : Fin W,
        segFormalFrom B t₁ len (by omega) u w *
          ncC (B.layerWeight ⟨t₁ + len, by omega⟩ i w v) * ncX i

/-- `segFormalFrom B t₁ len` is homogeneous of degree `len`. -/
theorem isHomogNCPoly_segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) (t₁ : Nat) :
    ∀ (len : Nat) (ht : t₁ + len ≤ d) (u v : Fin W),
      IsHomogNCPoly len (segFormalFrom B t₁ len ht u v)
  | 0, ht, u, v => by
      dsimp only [segFormalFrom]
      split_ifs
      · rw [show (1 : Nisan91NonCommABPCore.NCPoly F n) = ncMonomial ([] : List (Fin n)) (1 : F) by
          rw [ncMonomial, MonoidAlgebra.one_def]; rfl]
        exact isHomogNCPoly_ncMonomial _ _
      · exact isHomogNCPoly_zero 0
  | len + 1, ht, u, v => by
      dsimp only [segFormalFrom]
      apply isHomogNCPoly_sum; intro i _
      apply isHomogNCPoly_sum; intro w _
      have ih := isHomogNCPoly_segFormalFrom B t₁ len (by omega) u w
      have hc : IsHomogNCPoly 0 (ncC (B.layerWeight ⟨t₁ + len, by omega⟩ i w v) :
          Nisan91NonCommABPCore.NCPoly F n) := by
        rw [show (ncC (B.layerWeight ⟨t₁ + len, by omega⟩ i w v) :
            Nisan91NonCommABPCore.NCPoly F n) =
            ncMonomial ([] : List (Fin n)) (B.layerWeight ⟨t₁ + len, by omega⟩ i w v) from by
          rw [ncC_eq_single, ncMonomial]; rfl]
        exact isHomogNCPoly_ncMonomial _ _
      have hx : IsHomogNCPoly 1 (ncX i : Nisan91NonCommABPCore.NCPoly F n) := by
        rw [show (ncX i : Nisan91NonCommABPCore.NCPoly F n) =
            ncMonomial ([i] : List (Fin n)) (1 : F) from by rw [ncX, ncMonomial]; rfl]
        exact isHomogNCPoly_ncMonomial _ _
      have hmul := isHomogNCPoly_mul (isHomogNCPoly_mul ih hc) hx
      rwa [Nat.add_zero] at hmul

private theorem stateFormal_eq_segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) :
    ∀ (t : Nat) (ht : t ≤ d) (v : Fin W),
      B.stateFormal t ht v =
        ∑ u : Fin W, ncC (B.startVec u) * segFormalFrom B 0 t (by omega) u v
  | 0, ht, v => by
      simp only [HomogNCABP.stateFormal, segFormalFrom]
      symm
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | t + 1, ht, v => by
      simp only [HomogNCABP.stateFormal, segFormalFrom]
      simp_rw [stateFormal_eq_segFormalFrom B t (Nat.le_of_succ_le ht)]
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun w _ => by simp [mul_assoc]

/-- Decomposition of `B.evalFormal` in terms of `segFormalFrom B 0 d`. -/
theorem evalFormal_eq_segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) :
    B.evalFormal =
      ∑ u : Fin W, ∑ v : Fin W,
        ncC (B.startVec u * B.acceptVec v) * segFormalFrom B 0 d (by omega) u v := by
  simp only [HomogNCABP.evalFormal, stateFormal_eq_segFormalFrom B d le_rfl]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [ncC_mul_eq_smul, mul_ncC_eq_smul, ncC_mul_eq_smul, mul_comm (B.startVec u), mul_smul]

/-- Chapman-Kolmogorov composition of `segFormalFrom` across an intermediate layer. -/
theorem segFormalFrom_add {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) (t₁ l₁ : Nat) :
    ∀ (l₂ : Nat) (ht : t₁ + (l₁ + l₂) ≤ d) (u v : Fin W),
      segFormalFrom B t₁ (l₁ + l₂) ht u v =
        ∑ w : Fin W,
          segFormalFrom B t₁ l₁ (by omega) u w * segFormalFrom B (t₁ + l₁) l₂ (by omega) w v
  | 0, ht, u, v => by
      simp only [Nat.add_zero, segFormalFrom]
      symm
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | l₂ + 1, ht, u, v => by
      have ih := segFormalFrom_add B t₁ l₁ l₂ (by omega)
      change segFormalFrom B t₁ ((l₁ + l₂) + 1) ht u v = _
      dsimp only [segFormalFrom]
      simp_rw [ih u, Finset.sum_mul, Finset.mul_sum]
      have hidx : t₁ + l₁ + l₂ = t₁ + (l₁ + l₂) := by omega
      simp_rw [hidx]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun w' _ => by simp [mul_assoc]

/-- Key Hadamard factorization across `segFormalFrom`:
for homogeneous `p` (degree `l₁`) and `q` (degree `l₂`),
`(p * q) ∘ segFrom t₁ (l₁ + l₂) u v = ∑ w, (p ∘ segFrom t₁ l₁ u w) * (q ∘ segFrom (t₁ + l₁) l₂ w v)`. -/
theorem ncHadamard_mul_segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) {p q : Nisan91NonCommABPCore.NCPoly F n}
    {t₁ l₁ l₂ : Nat} (ht : t₁ + (l₁ + l₂) ≤ d) (u v : Fin W)
    (hp : IsHomogNCPoly l₁ p) (hq : IsHomogNCPoly l₂ q) :
    ncHadamard (p * q) (segFormalFrom B t₁ (l₁ + l₂) ht u v) =
      ∑ w : Fin W,
        ncHadamard p (segFormalFrom B t₁ l₁ (by omega) u w) *
          ncHadamard q (segFormalFrom B (t₁ + l₁) l₂ (by omega) w v) := by
  apply ncCoeff_ext
  intro wList
  by_cases hw : wList.length = l₁ + l₂
  · rw [ncCoeff_ncHadamard, ncCoeff_mul_of_isHomog hp hq hw, segFormalFrom_add B t₁ l₁ l₂ ht u v,
      ncCoeff_sum, ncCoeff_sum]
    have hRHS : ∀ x : Fin W,
        ncCoeff wList (ncHadamard p (segFormalFrom B t₁ l₁ (by omega) u x) *
          ncHadamard q (segFormalFrom B (t₁ + l₁) l₂ (by omega) x v)) =
        (ncCoeff (wList.take l₁) p * ncCoeff (wList.drop l₁) q) *
          (ncCoeff (wList.take l₁) (segFormalFrom B t₁ l₁ (by omega) u x) *
            ncCoeff (wList.drop l₁) (segFormalFrom B (t₁ + l₁) l₂ (by omega) x v)) := by
      intro x
      rw [ncCoeff_mul_of_isHomog (isHomogNCPoly_ncHadamard_left hp) (isHomogNCPoly_ncHadamard_left hq) hw,
        ncCoeff_ncHadamard, ncCoeff_ncHadamard]
      ring
    have hLHS : ∀ x : Fin W,
        ncCoeff wList (segFormalFrom B t₁ l₁ (by omega) u x *
          segFormalFrom B (t₁ + l₁) l₂ (by omega) x v) =
        ncCoeff (wList.take l₁) (segFormalFrom B t₁ l₁ (by omega) u x) *
          ncCoeff (wList.drop l₁) (segFormalFrom B (t₁ + l₁) l₂ (by omega) x v) := by
      intro x
      exact ncCoeff_mul_of_isHomog (isHomogNCPoly_segFormalFrom B t₁ l₁ (by omega) u x)
        (isHomogNCPoly_segFormalFrom B (t₁ + l₁) l₂ (by omega) x v) hw
    simp_rw [hRHS, hLHS, Finset.mul_sum]
  · rw [ncCoeff_ncHadamard, ncCoeff_sum]
    have hpq0 : ncCoeff wList (p * q) = 0 := by
      by_contra hne; exact hw (isHomogNCPoly_mul hp hq wList hne)
    rw [hpq0, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_contra hne
    exact hw (isHomogNCPoly_mul (isHomogNCPoly_ncHadamard_left hp)
      (isHomogNCPoly_ncHadamard_left hq) wList hne)

/-- Variable base case for Hadamard product against `segFormalFrom`:
`ncVar F i ∘ segFrom t₁ 1 u v = ncConst (B.layerWeight ⟨t₁, _⟩ i u v) * ncVar F i`. -/
theorem ncHadamard_var_segFormalFrom {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) {t₁ : Nat} (ht : t₁ + 1 ≤ d) (i : Fin n) (u v : Fin W) :
    ncHadamard (ncVar F i) (segFormalFrom B t₁ 1 ht u v) =
      ncConst (B.layerWeight ⟨t₁, by omega⟩ i u v) * ncVar F i := by
  apply ncCoeff_ext
  intro wList
  rw [ncCoeff_ncHadamard]
  have hL : ncCoeff wList (ncVar F i) = if wList = [i] then 1 else 0 := by
    simp [ncVar, eq_comm]
  have hR : ncCoeff wList (ncConst (B.layerWeight ⟨t₁, by omega⟩ i u v) * ncVar F i) =
      if wList = [i] then B.layerWeight ⟨t₁, by omega⟩ i u v else 0 := by
    simp only [ncConst, ncVar, ncMonomial_mul_ncMonomial, List.nil_append, ncCoeff_ncMonomial]
    by_cases hw : wList = [i]
    · simp [hw]
    · have hne : [i] ≠ wList := fun h => hw h.symm
      simp [hw, hne]
  rw [hL, hR]
  by_cases hw : wList = [i]
  · subst hw
    simp only [↓reduceIte, one_mul]
    dsimp only [segFormalFrom]
    rw [ncCoeff_sum, Finset.sum_eq_single i]
    · rw [ncCoeff_sum, Finset.sum_eq_single u]
      · simp only [↓reduceIte]
        change ((1 : Nisan91NonCommABPCore.NCPoly F n) *
            ncC (B.layerWeight ⟨t₁, by omega⟩ i u v) * ncX i).coeff (FreeMonoid.ofList [i]) = _
        rw [one_mul, ncC_eq_single, ncX, MonoidAlgebra.single_mul_single,
          one_mul, mul_one, coeff_single_apply,
          show (FreeMonoid.of i : FreeMonoid (Fin n)) = FreeMonoid.ofList [i] from rfl]
        simp
      · intro x _ hxu
        simp [hxu.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hji
      rw [ncCoeff_sum]
      apply Finset.sum_eq_zero; intro x _
      by_cases hxu : u = x
      · subst hxu
        simp only [↓reduceIte, one_mul]
        change (ncC (B.layerWeight ⟨t₁, by omega⟩ j u v) * ncX j).coeff (FreeMonoid.ofList [i]) = 0
        rw [ncC_eq_single, ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one,
          coeff_single_apply]
        have hne : (FreeMonoid.of j : FreeMonoid (Fin n)) ≠ FreeMonoid.of i := fun h => by
          have := congrArg FreeMonoid.toList h; simp at this; exact hji this
        simp [hne]
      · simp [hxu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [hw]

/-- Preamble gate size `(1 + n + d)` for `homogCircuitABPHadamard`. -/
private def hcaPreSize (n d : Nat) : Nat := 1 + n + d

private def hcaZeroIdx (n k : Nat) : Nat :=
  if k = 0 then 0 else n + k

private def hcaVarIdx (i : Nat) : Nat := 1 + i

private def hcaSlotW (W : Nat) : Nat := 2 * W + 2

private def hcaBase (n d W v t₁ u vtx : Nat) : Nat :=
  hcaPreSize n d + ((v * (d + 1) + t₁) * (W * W) + (u * W + vtx)) * hcaSlotW W

private def hcaProdIdx (n d W v t₁ u vtx w : Nat) : Nat :=
  hcaBase n d W v t₁ u vtx + w

private def hcaSumIdx (n d W v t₁ u vtx c : Nat) : Nat :=
  hcaBase n d W v t₁ u vtx + W + c

private def hcaAuxIdx (n d W v t₁ u vtx : Nat) : Nat :=
  hcaBase n d W v t₁ u vtx + 2 * W

private def hcaOutIdx (n d W v t₁ u vtx : Nat) : Nat :=
  hcaBase n d W v t₁ u vtx + 2 * W + 1

private def hcaFinBase (n d W sizeC : Nat) : Nat :=
  hcaPreSize n d + sizeC * (d + 1) * (W * W) * hcaSlotW W

private def hcaFinConstIdx (n d W sizeC p : Nat) : Nat :=
  hcaFinBase n d W sizeC + 3 * p

private def hcaFinTermIdx (n d W sizeC p : Nat) : Nat :=
  hcaFinBase n d W sizeC + 3 * p + 1

private def hcaFinAccIdx (n d W sizeC p : Nat) : Nat :=
  hcaFinBase n d W sizeC + 3 * p + 2

private theorem hcaZeroIdx_lt_preSize {n d k : Nat} (hk : k ≤ d) :
    hcaZeroIdx n k < hcaPreSize n d := by
  unfold hcaZeroIdx hcaPreSize; split_ifs <;> omega

private theorem hcaVarIdx_lt_preSize {n d i : Nat} (hi : i < n) :
    hcaVarIdx i < hcaPreSize n d := by
  unfold hcaVarIdx hcaPreSize; omega

private theorem hcaOutIdx_lt_base_of_lt {n d W v₁ v₂ t₁ t₂ u₁ u₂ vtx₁ vtx₂ : Nat}
    (hv : v₁ < v₂) (ht₁ : t₁ < d + 1) (hu₁ : u₁ < W) (hvtx₁ : vtx₁ < W) :
    hcaOutIdx n d W v₁ t₁ u₁ vtx₁ < hcaBase n d W v₂ t₂ u₂ vtx₂ := by
  unfold hcaOutIdx hcaBase hcaSlotW
  have h1 : u₁ * W + vtx₁ + 1 ≤ W * W := by nlinarith
  have h2 : v₁ * (d + 1) + t₁ + 1 ≤ v₂ * (d + 1) := by nlinarith
  have h3 : (v₁ * (d + 1) + t₁) * (W * W) + (u₁ * W + vtx₁) + 1 ≤
      (v₂ * (d + 1) + t₂) * (W * W) + (u₂ * W + vtx₂) := by nlinarith
  nlinarith

private theorem hcaOutIdx_lt_finBase {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W) :
    hcaOutIdx n d W v t₁ u vtx < hcaFinBase n d W C.size := by
  unfold hcaOutIdx hcaBase hcaFinBase hcaSlotW
  have h1 : u * W + vtx + 1 ≤ W * W := by nlinarith
  have h2 : v * (d + 1) + t₁ + 1 ≤ C.size * (d + 1) := by nlinarith
  have h3 : (v * (d + 1) + t₁) * (W * W) + (u * W + vtx) + 1 ≤ C.size * (d + 1) * (W * W) := by nlinarith
  nlinarith

private theorem hcaBase_lt_finBase {n d W sizeC v t₁ u vtx r : Nat}
    (hv : v < sizeC) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W) (hr : r < hcaSlotW W) :
    hcaBase n d W v t₁ u vtx + r < hcaFinBase n d W sizeC := by
  unfold hcaBase hcaFinBase hcaSlotW at *
  have h1 : u * W + vtx + 1 ≤ W * W := by nlinarith
  have h2 : v * (d + 1) + t₁ + 1 ≤ sizeC * (d + 1) := by nlinarith
  have h3 : (v * (d + 1) + t₁) * (W * W) + (u * W + vtx) + 1 ≤ sizeC * (d + 1) * (W * W) := by nlinarith
  nlinarith

private theorem hcaCoord_decode {n d W v t₁ u vtx r : Nat}
    (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W) (hr : r < hcaSlotW W) :
    let idx := hcaBase n d W v t₁ u vtx + r
    let off := idx - hcaPreSize n d
    let sw := hcaSlotW W
    let block := off / sw
    let uv := block % (W * W)
    let vt := block / (W * W)
    off % sw = r ∧ uv / W = u ∧ uv % W = vtx ∧ vt / (d + 1) = v ∧ vt % (d + 1) = t₁ := by
  have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hsw : 0 < hcaSlotW W := by unfold hcaSlotW; omega
  have hoff : hcaBase n d W v t₁ u vtx + r - hcaPreSize n d =
      ((v * (d + 1) + t₁) * (W * W) + (u * W + vtx)) * hcaSlotW W + r := by unfold hcaBase; omega
  have hblock : (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W =
      (v * (d + 1) + t₁) * (W * W) + (u * W + vtx) := by
    rw [hoff, Nat.mul_comm _ (hcaSlotW W), Nat.mul_add_div hsw, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hr_eq : (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) % hcaSlotW W = r := by
    rw [hoff, Nat.mul_comm _ (hcaSlotW W), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have huv_lt : u * W + vtx < W * W := by nlinarith
  have huv_eq : ((hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W) % (W * W) = u * W + vtx := by
    rw [hblock, Nat.mul_comm _ (W * W), Nat.mul_add_mod, Nat.mod_eq_of_lt huv_lt]
  have hvt_eq : ((hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W) / (W * W) = v * (d + 1) + t₁ := by
    rw [hblock, Nat.mul_comm _ (W * W), Nat.mul_add_div (Nat.mul_pos hWpos hWpos),
      Nat.div_eq_of_lt huv_lt, Nat.add_zero]
  refine ⟨hr_eq, ?_, ?_, ?_, ?_⟩
  · rw [huv_eq, Nat.mul_comm u W, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hvtx, Nat.add_zero]
  · rw [huv_eq, Nat.mul_comm u W, Nat.mul_add_mod, Nat.mod_eq_of_lt hvtx]
  · rw [hvt_eq, Nat.mul_comm v (d + 1), Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt ht₁, Nat.add_zero]
  · rw [hvt_eq, Nat.mul_comm v (d + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt ht₁]

private def hcaDeg {F : Type*} {n d : Nat}
    (W : Nat) (C : HomogNCCircuit F n d) (idx : Nat) : Nat :=
  if idx < hcaPreSize n d then
    if idx = 0 then 0
    else if idx < 1 + n then min 1 d
    else idx - n
  else if idx < hcaFinBase n d W C.size then
    if W = 0 then 0
    else
      let off := idx - hcaPreSize n d
      let sw := hcaSlotW W
      let block := off / sw
      let r := off % sw
      let vt := block / (W * W)
      let v := vt / (d + 1)
      let t₁ := vt % (d + 1)
      if hv : v < C.size then
        if r < 2 * W then
          match C.gate ⟨v, hv⟩ with
          | .mul _ _ => if t₁ + C.deg ⟨v, hv⟩ ≤ d then C.deg ⟨v, hv⟩ else 0
          | _ => 0
        else if r = 2 * W then 0
        else C.deg ⟨v, hv⟩
      else 0
  else
    if W = 0 then 0
    else
      let q := (idx - hcaFinBase n d W C.size) % 3
      if q = 0 then 0 else d

private theorem hcaDeg_zeroIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {k : Nat} (hk : k ≤ d) : hcaDeg W C (hcaZeroIdx n k) = k := by
  have hlt := hcaZeroIdx_lt_preSize (n := n) hk
  unfold hcaDeg
  simp only [hlt, ↓reduceIte]
  by_cases hk0 : k = 0
  · subst hk0; simp [hcaZeroIdx]
  · have h1 : hcaZeroIdx n k ≠ 0 := by unfold hcaZeroIdx; simp [hk0]
    have h2 : ¬ (hcaZeroIdx n k < 1 + n) := by unfold hcaZeroIdx; simp [hk0]; omega
    simp only [h1, ↓reduceIte, h2]
    unfold hcaZeroIdx; simp [hk0]

private theorem hcaDeg_varIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {i : Nat} (hi : i < n) (hd : 1 ≤ d) : hcaDeg W C (hcaVarIdx i) = 1 := by
  have hlt : 1 + i < hcaPreSize n d := hcaVarIdx_lt_preSize (d := d) hi
  unfold hcaDeg hcaVarIdx
  have h2 : 1 + i < 1 + n := by omega
  simp [hlt, h2, hd]

private theorem hcaDeg_body_eval {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx r : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W)
    (hr : r < hcaSlotW W) :
    hcaDeg W C (hcaBase n d W v t₁ u vtx + r) =
      if r < 2 * W then
        match C.gate ⟨v, hv⟩ with
        | .mul _ _ => if t₁ + C.deg ⟨v, hv⟩ ≤ d then C.deg ⟨v, hv⟩ else 0
        | _ => 0
      else if r = 2 * W then 0 else C.deg ⟨v, hv⟩ := by
  have hWne : W ≠ 0 := by omega
  have hnot_pre : ¬ (hcaBase n d W v t₁ u vtx + r < hcaPreSize n d) := by unfold hcaBase; omega
  have hfin : hcaBase n d W v t₁ u vtx + r < hcaFinBase n d W C.size :=
    hcaBase_lt_finBase (n := n) (sizeC := C.size) hv ht₁ hu hvtx hr
  have hc := hcaCoord_decode (n := n) (v := v) ht₁ hu hvtx hr
  have hr_eq : (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) % hcaSlotW W = r := hc.1
  have hv_eq : (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W / (W * W) / (d + 1) = v :=
    hc.2.2.2.1
  have ht_eq : (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W / (W * W) % (d + 1) = t₁ :=
    hc.2.2.2.2
  unfold hcaDeg; dsimp only; simp only [hnot_pre, ↓reduceIte, hfin, hWne]
  generalize (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) % hcaSlotW W = r' at hr_eq ⊢
  generalize (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W / (W * W) / (d + 1) = v' at hv_eq ⊢
  generalize (hcaBase n d W v t₁ u vtx + r - hcaPreSize n d) / hcaSlotW W / (W * W) % (d + 1) = t₁' at ht_eq ⊢
  subst hr_eq hv_eq ht_eq
  simp only [hv, ↓reduceDIte]

private theorem hcaDeg_outIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W) :
    hcaDeg W C (hcaOutIdx n d W v t₁ u vtx) = C.deg ⟨v, hv⟩ := by
  have heq : hcaOutIdx n d W v t₁ u vtx = hcaBase n d W v t₁ u vtx + (2 * W + 1) := by
    unfold hcaOutIdx; omega
  rw [heq, hcaDeg_body_eval C hv ht₁ hu hvtx (by unfold hcaSlotW; omega)]
  simp [show ¬ (2 * W + 1 < 2 * W) by omega]

private theorem hcaDeg_auxIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W) :
    hcaDeg W C (hcaAuxIdx n d W v t₁ u vtx) = 0 := by
  have heq : hcaAuxIdx n d W v t₁ u vtx = hcaBase n d W v t₁ u vtx + 2 * W := rfl
  rw [heq, hcaDeg_body_eval C hv ht₁ hu hvtx (by unfold hcaSlotW; omega)]
  simp

private theorem hcaDeg_prodIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx w : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W)
    (hw : w < W) {g₁ g₂ : Fin v} (hg : C.gate ⟨v, hv⟩ = .mul g₁ g₂) (hact : t₁ + C.deg ⟨v, hv⟩ ≤ d) :
    hcaDeg W C (hcaProdIdx n d W v t₁ u vtx w) = C.deg ⟨v, hv⟩ := by
  have heq : hcaProdIdx n d W v t₁ u vtx w = hcaBase n d W v t₁ u vtx + w := rfl
  rw [heq, hcaDeg_body_eval C hv ht₁ hu hvtx (by unfold hcaSlotW; omega)]
  simp [show w < 2 * W by omega, hg, hact]

private theorem hcaDeg_sumIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    {v t₁ u vtx c : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1) (hu : u < W) (hvtx : vtx < W)
    (hc_lt : c < W) {g₁ g₂ : Fin v} (hg : C.gate ⟨v, hv⟩ = .mul g₁ g₂) (hact : t₁ + C.deg ⟨v, hv⟩ ≤ d) :
    hcaDeg W C (hcaSumIdx n d W v t₁ u vtx c) = C.deg ⟨v, hv⟩ := by
  have heq : hcaSumIdx n d W v t₁ u vtx c = hcaBase n d W v t₁ u vtx + (W + c) := by
    unfold hcaSumIdx; omega
  rw [heq, hcaDeg_body_eval C hv ht₁ hu hvtx (by unfold hcaSlotW; omega)]
  simp [show W + c < 2 * W by omega, hg, hact]

private theorem hcaDeg_finConstIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    (hW : W ≠ 0) (p : Nat) : hcaDeg W C (hcaFinConstIdx n d W C.size p) = 0 := by
  unfold hcaDeg
  simp [show ¬ (hcaFinConstIdx n d W C.size p < hcaPreSize n d) by unfold hcaFinConstIdx hcaFinBase; omega,
    show ¬ (hcaFinConstIdx n d W C.size p < hcaFinBase n d W C.size) by unfold hcaFinConstIdx; omega,
    hW, show (hcaFinConstIdx n d W C.size p - hcaFinBase n d W C.size) % 3 = 0 by unfold hcaFinConstIdx; omega]

private theorem hcaDeg_finTermIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    (hW : W ≠ 0) (p : Nat) : hcaDeg W C (hcaFinTermIdx n d W C.size p) = d := by
  unfold hcaDeg
  simp [show ¬ (hcaFinTermIdx n d W C.size p < hcaPreSize n d) by unfold hcaFinTermIdx hcaFinBase; omega,
    show ¬ (hcaFinTermIdx n d W C.size p < hcaFinBase n d W C.size) by unfold hcaFinTermIdx; omega,
    hW, show (hcaFinTermIdx n d W C.size p - hcaFinBase n d W C.size) % 3 = 1 by unfold hcaFinTermIdx; omega]

private theorem hcaDeg_finAccIdx {F : Type*} {n d W : Nat} (C : HomogNCCircuit F n d)
    (hW : W ≠ 0) (p : Nat) : hcaDeg W C (hcaFinAccIdx n d W C.size p) = d := by
  unfold hcaDeg
  simp [show ¬ (hcaFinAccIdx n d W C.size p < hcaPreSize n d) by unfold hcaFinAccIdx hcaFinBase; omega,
    show ¬ (hcaFinAccIdx n d W C.size p < hcaFinBase n d W C.size) by unfold hcaFinAccIdx; omega,
    hW, show (hcaFinAccIdx n d W C.size p - hcaFinBase n d W C.size) % 3 = 2 by unfold hcaFinAccIdx; omega]

private theorem hcaZeroIdx_lt_base_sum {n d W v t₁ u vtx r idx k : Nat}
    (hk : k ≤ d) (h : hcaBase n d W v t₁ u vtx + r = idx) : hcaZeroIdx n k < idx :=
  lt_of_lt_of_le (hcaZeroIdx_lt_preSize hk) (by unfold hcaBase at h; omega)

private def hcaBodyGate {F : Type*} [Semiring F] {n d W : Nat}
    (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W)
    (v t₁ u vtx r idx : Nat) (hv : v < C.size) (ht₁ : t₁ < d + 1)
    (hu : u < W) (hvtx : vtx < W) (hr : r < hcaSlotW W)
    (hidx_eq : hcaBase n d W v t₁ u vtx + r = idx) : NCGate F n idx :=
  if hr2w : r < 2 * W then
    match hCg : C.gate ⟨v, hv⟩ with
    | .mul g₁ g₂ =>
        if hact : t₁ + C.deg ⟨v, hv⟩ ≤ d then
          if hrw : r < W then
            .mul ⟨hcaOutIdx n d W g₁.val t₁ u r,
                Nat.lt_of_lt_of_le (hcaOutIdx_lt_base_of_lt g₁.isLt ht₁ hu hrw (d := d) (t₂ := t₁) (u₂ := u))
                  (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
              ⟨hcaOutIdx n d W g₂.val (t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) r vtx, by
                have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
                have ht₂ : t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩ < d + 1 := by
                  have := C.deg_le ⟨v, hv⟩; omega
                exact Nat.lt_of_lt_of_le (hcaOutIdx_lt_base_of_lt g₂.isLt ht₂ hrw hvtx (d := d) (t₂ := t₁))
                  (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
          else
            let c := r - W
            if hc0 : c = 0 then
              .add
                ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
                ⟨hcaProdIdx n d W v t₁ u vtx 0, by
                  have hc' : r = W := by dsimp only [c] at hc0; omega
                  have hlt : hcaProdIdx n d W v t₁ u vtx 0 < hcaBase n d W v t₁ u vtx + r := by
                    unfold hcaProdIdx; omega
                  exact hlt.trans_eq hidx_eq⟩
            else
              .add
                ⟨hcaSumIdx n d W v t₁ u vtx (c - 1), by
                  have hlt_c : c < W := by dsimp only [c]; omega
                  have hlt : hcaSumIdx n d W v t₁ u vtx (c - 1) < hcaBase n d W v t₁ u vtx + r := by
                    unfold hcaSumIdx; dsimp only [c] at *; omega
                  exact hlt.trans_eq hidx_eq⟩
                ⟨hcaProdIdx n d W v t₁ u vtx c, by
                  have hlt_c : c < W := by dsimp only [c]; omega
                  have hlt : hcaProdIdx n d W v t₁ u vtx c < hcaBase n d W v t₁ u vtx + r := by
                    unfold hcaProdIdx; dsimp only [c] at *; omega
                  exact hlt.trans_eq hidx_eq⟩
        else .const 0
    | _ => .const 0
  else if hr2weq : r = 2 * W then
    match C.gate ⟨v, hv⟩ with
    | .var i =>
        if ht1d : t₁ < d then .const (B.layerWeight ⟨t₁, ht1d⟩ i ⟨u, hu⟩ ⟨vtx, hvtx⟩)
        else .const 0
    | _ => .const 0
  else
    match C.gate ⟨v, hv⟩ with
    | .const c =>
        if hact : t₁ + C.deg ⟨v, hv⟩ ≤ d then .const (if u = vtx then c else 0) else .const 0
    | .var i =>
        if hact : t₁ + C.deg ⟨v, hv⟩ ≤ d then
          .mul
            ⟨hcaAuxIdx n d W v t₁ u vtx, by
              have hr2w1 : r = 2 * W + 1 := by unfold hcaSlotW at hr; omega
              have hlt : hcaAuxIdx n d W v t₁ u vtx < hcaBase n d W v t₁ u vtx + r := by
                unfold hcaAuxIdx; rw [hr2w1]; omega
              exact hlt.trans_eq hidx_eq⟩
            ⟨hcaVarIdx i.val, by
              have hlt := hcaVarIdx_lt_preSize (d := d) i.isLt
              unfold hcaBase at hidx_eq; omega⟩
        else
          .add ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
            ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
    | .add g₁ g₂ =>
        if hact : t₁ + C.deg ⟨v, hv⟩ ≤ d then
          .add ⟨hcaOutIdx n d W g₁.val t₁ u vtx,
              Nat.lt_of_lt_of_le (hcaOutIdx_lt_base_of_lt g₁.isLt ht₁ hu hvtx (d := d) (t₂ := t₁))
                (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
            ⟨hcaOutIdx n d W g₂.val t₁ u vtx,
              Nat.lt_of_lt_of_le (hcaOutIdx_lt_base_of_lt g₂.isLt ht₁ hu hvtx (d := d) (t₂ := t₁))
                (le_trans (Nat.le_add_right _ _) hidx_eq.le)⟩
        else
          .add ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
            ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
    | .mul _ _ =>
        if hact : t₁ + C.deg ⟨v, hv⟩ ≤ d then
          .add ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
            ⟨hcaSumIdx n d W v t₁ u vtx (W - 1), by
              have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
              have hr2w1 : r = 2 * W + 1 := by unfold hcaSlotW at hr; omega
              have hlt : hcaSumIdx n d W v t₁ u vtx (W - 1) < hcaBase n d W v t₁ u vtx + r := by
                unfold hcaSumIdx; rw [hr2w1]; omega
              exact hlt.trans_eq hidx_eq⟩
        else
          .add ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩
            ⟨hcaZeroIdx n (C.deg ⟨v, hv⟩), hcaZeroIdx_lt_base_sum (C.deg_le ⟨v, hv⟩) hidx_eq⟩

private theorem hcaBodyGate_congr {F : Type*} [Semiring F] {n d W : Nat}
    (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W)
    {v₁ v₂ t₁ t₂ u₁ u₂ vtx₁ vtx₂ r₁ r₂ idx : Nat}
    (hv₁ : v₁ < C.size) (hv₂ : v₂ < C.size)
    (ht₁ : t₁ < d + 1) (ht₂ : t₂ < d + 1)
    (hu₁ : u₁ < W) (hu₂ : u₂ < W)
    (hvtx₁ : vtx₁ < W) (hvtx₂ : vtx₂ < W)
    (hr₁ : r₁ < hcaSlotW W) (hr₂ : r₂ < hcaSlotW W)
    (h₁ : hcaBase n d W v₁ t₁ u₁ vtx₁ + r₁ = idx)
    (h₂ : hcaBase n d W v₂ t₂ u₂ vtx₂ + r₂ = idx)
    (hv : v₁ = v₂) (ht : t₁ = t₂) (hu : u₁ = u₂) (hvtx : vtx₁ = vtx₂) (hr : r₁ = r₂) :
    hcaBodyGate C B v₁ t₁ u₁ vtx₁ r₁ idx hv₁ ht₁ hu₁ hvtx₁ hr₁ h₁ =
      hcaBodyGate C B v₂ t₂ u₂ vtx₂ r₂ idx hv₂ ht₂ hu₂ hvtx₂ hr₂ h₂ := by
  subst hv ht hu hvtx hr; rfl

private theorem hca_decode_idx_eq (n d W v t₁ u vtx r off sw block uv vt idx : Nat)
    (hoff_eq : off = idx - hcaPreSize n d) (hge : hcaPreSize n d ≤ idx) (hsw : sw = hcaSlotW W)
    (hblock : block = off / sw) (hr : r = off % sw) (huv : uv = block % (W * W))
    (hu : u = uv / W) (hvtx : vtx = uv % W) (hvt : vt = block / (W * W))
    (hv : v = vt / (d + 1)) (ht₁ : t₁ = vt % (d + 1)) :
    hcaBase n d W v t₁ u vtx + r = idx := by
  unfold hcaBase
  have h1 : u * W + vtx = uv := by
    have h := Nat.div_add_mod uv W; rw [Nat.mul_comm, ← hu, ← hvtx] at h; exact h
  have h2 : v * (d + 1) + t₁ = vt := by
    have h := Nat.div_add_mod vt (d + 1); rw [Nat.mul_comm, ← hv, ← ht₁] at h; exact h
  have h3 : vt * (W * W) + uv = block := by
    have h := Nat.div_add_mod block (W * W); rw [Nat.mul_comm, ← hvt, ← huv] at h; exact h
  have h4 : block * hcaSlotW W + r = idx - hcaPreSize n d := by
    have h := Nat.div_add_mod off sw; rw [Nat.mul_comm, ← hblock, ← hr, hsw, hoff_eq] at h; exact h
  rw [h1, h2, h3]; omega

private theorem hcaZeroIdx_pred_lt {n idx : Nat} (h1 : 1 + n ≤ idx) :
    hcaZeroIdx n (idx - (1 + n)) < idx := by unfold hcaZeroIdx; split_ifs <;> omega

private theorem hcaVarIdx0_lt {n idx : Nat} (hn : 0 < n) (h1 : 1 + n ≤ idx) :
    hcaVarIdx 0 < idx := by unfold hcaVarIdx; omega

private theorem hcaZeroIdx_lt_finBase_le {n d W sizeC idx : Nat} (h1 : hcaFinBase n d W sizeC ≤ idx) :
    hcaZeroIdx n d < idx :=
  lt_of_lt_of_le (hcaZeroIdx_lt_preSize (n := n) (d := d) (le_refl d))
    (le_trans (by unfold hcaFinBase; exact Nat.le_add_right _ _) h1)

private theorem hcaFinConstIdx_lt_bound {n d W sizeC idx : Nat}
    (h1 : hcaFinBase n d W sizeC ≤ idx) (h2 : (idx - hcaFinBase n d W sizeC) % 3 = 1) :
    hcaFinConstIdx n d W sizeC ((idx - hcaFinBase n d W sizeC) / 3) < idx := by
  unfold hcaFinConstIdx; omega

private theorem hcaFinTermIdx_lt_bound {n d W sizeC idx : Nat}
    (h1 : hcaFinBase n d W sizeC ≤ idx) (h2 : (idx - hcaFinBase n d W sizeC) % 3 = 2) :
    hcaFinTermIdx n d W sizeC ((idx - hcaFinBase n d W sizeC) / 3) < idx := by
  unfold hcaFinTermIdx; omega

private theorem hcaFinAccIdx_lt_bound {n d W sizeC idx : Nat}
    (h1 : hcaFinBase n d W sizeC ≤ idx) (h2 : (idx - hcaFinBase n d W sizeC) % 3 = 2)
    (h3 : (idx - hcaFinBase n d W sizeC) / 3 ≠ 0) :
    hcaFinAccIdx n d W sizeC ((idx - hcaFinBase n d W sizeC) / 3 - 1) < idx := by
  unfold hcaFinAccIdx; omega

private theorem hcaDeg_match_le {F : Type*} {n d : Nat} (C : HomogNCCircuit F n d)
    (t₁ : Nat) {v : Nat} (hv : v < C.size) :
    (match C.gate ⟨v, hv⟩ with
      | .mul _ _ => if t₁ + C.deg ⟨v, hv⟩ ≤ d then C.deg ⟨v, hv⟩ else 0 | _ => 0) ≤ d := by
  cases C.gate ⟨v, hv⟩ <;> dsimp only <;>
    first | exact Nat.zero_le _ | (split_ifs <;> first | exact C.deg_le _ | exact Nat.zero_le _)

private theorem hcaDeg_le {F : Type*} {n d : Nat} (W : Nat) (C : HomogNCCircuit F n d)
    (idx : Nat) : hcaDeg W C idx ≤ d := by
  unfold hcaDeg
  by_cases hpre : idx < hcaPreSize n d
  · simp only [hpre, ↓reduceIte]; split_ifs <;> first | omega | (unfold hcaPreSize at hpre; omega)
  · simp only [hpre, ↓reduceIte]
    by_cases hbody : idx < hcaFinBase n d W C.size
    · by_cases hW : W = 0
      · simp [hW]
      · simp only [hbody, ↓reduceIte, hW]
        by_cases hv : (idx - hcaPreSize n d) / hcaSlotW W / (W * W) / (d + 1) < C.size
        · simp only [hv, ↓reduceDIte]
          by_cases hr2w : (idx - hcaPreSize n d) % hcaSlotW W < 2 * W
          · simp only [hr2w, ↓reduceIte]; exact hcaDeg_match_le C _ hv
          · simp only [hr2w, ↓reduceIte]; split_ifs <;> first | exact Nat.zero_le _ | exact C.deg_le _
        · simp [hv]
    · simp only [hbody, ↓reduceIte]; split_ifs <;> omega

private def ncGateDegOK {F : Type*} {n d : Nat} (W : Nat) (C : HomogNCCircuit F n d)
    (idx : Nat) (g : NCGate F n idx) : Prop :=
  match g with
  | .const _ => hcaDeg W C idx = 0 | .var _ => hcaDeg W C idx = 1
  | .add a b => hcaDeg W C a.val = hcaDeg W C idx ∧ hcaDeg W C b.val = hcaDeg W C idx
  | .mul a b => hcaDeg W C a.val + hcaDeg W C b.val = hcaDeg W C idx

private theorem hcaBodyGate_deg_ok {F : Type*} [Semiring F] {n d W : Nat}
    (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W)
    {v t₁ u vtx r idx : Nat} (hv : v < C.size) (ht₁ : t₁ < d + 1)
    (hu : u < W) (hvtx : vtx < W) (hr : r < hcaSlotW W)
    (hidx_eq : hcaBase n d W v t₁ u vtx + r = idx) (hWpos : 0 < W)
    (hdeg_self : hcaDeg W C idx =
      if r < 2 * W then
        match C.gate ⟨v, hv⟩ with
        | .mul _ _ => if t₁ + C.deg ⟨v, hv⟩ ≤ d then C.deg ⟨v, hv⟩ else 0
        | _ => 0
      else if r = 2 * W then 0 else C.deg ⟨v, hv⟩) :
    ncGateDegOK W C idx (hcaBodyGate C B v t₁ u vtx r idx hv ht₁ hu hvtx hr hidx_eq) := by
  by_cases hr2w : r < 2 * W
  · obtain ⟨g, hg_eq⟩ : ∃ g, hcaBodyGate C B v t₁ u vtx r idx hv ht₁ hu hvtx hr hidx_eq = g := ⟨_, rfl⟩
    rw [hg_eq]; unfold hcaBodyGate at hg_eq; simp only [hr2w, ↓reduceDIte] at hg_eq
    split at hg_eq
    · rename_i g₁ g₂ hCg; rw [← hg_eq]; clear hg_eq g; dsimp only [ncGateDegOK]
      have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
      by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
      · simp only [hact, ↓reduceDIte]
        by_cases hrw : r < W
        · simp only [hrw, ↓reduceDIte]
          rw [hcaDeg_outIdx C (Nat.lt_trans g₁.isLt hv) ht₁ hu hrw,
            hcaDeg_outIdx C (Nat.lt_trans g₂.isLt hv) (by omega) hrw hvtx, hdeg_self]
          simp [hr2w, hCg, hact, hok]
        · simp only [hrw, ↓reduceDIte]
          by_cases hc0 : r - W = 0
          · simp only [hc0, ↓reduceDIte]
            rw [hcaDeg_zeroIdx C (C.deg_le ⟨v, hv⟩),
              hcaDeg_prodIdx C hv ht₁ hu hvtx hWpos hCg hact, hdeg_self]; simp [hr2w, hCg, hact]
          · simp only [hc0, ↓reduceDIte]
            have hclt : r - W < W := by unfold hcaSlotW at hr; omega
            rw [hcaDeg_sumIdx C hv ht₁ hu hvtx (by omega : r - W - 1 < W) hCg hact,
              hcaDeg_prodIdx C hv ht₁ hu hvtx hclt hCg hact, hdeg_self]; simp [hr2w, hCg, hact]
      · simp [hdeg_self, hr2w, hCg, hact]
    · subst hg_eq; dsimp only [ncGateDegOK]; rw [hdeg_self]; simp only [hr2w, ↓reduceIte]
  · unfold hcaBodyGate; simp only [hr2w, ↓reduceDIte]
    by_cases hr2weq : r = 2 * W
    · simp only [hr2weq, ↓reduceDIte]; dsimp only [ncGateDegOK]
      cases hCg : C.gate ⟨v, hv⟩ with
      | var i => by_cases ht1d : t₁ < d <;> simp [hdeg_self, hr2weq, ht1d]
      | _ => simp [hdeg_self, hr2weq]
    · simp only [hr2weq, ↓reduceDIte]; dsimp only [ncGateDegOK]
      cases hCg : C.gate ⟨v, hv⟩ with
      | const _ =>
          have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
          split_ifs <;> simp [hdeg_self, hr2w, hr2weq, hok]
      | var i =>
          have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
          by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
          · simp only [hact, ↓reduceDIte]
            have hd1 : 1 ≤ d := by have := C.deg_le ⟨v, hv⟩; omega
            rw [hcaDeg_auxIdx C hv ht₁ hu hvtx, hcaDeg_varIdx C i.isLt hd1, hdeg_self]
            simp [hr2w, hr2weq, hok]
          · simp only [hact, ↓reduceDIte]
            rw [hcaDeg_zeroIdx C (C.deg_le ⟨v, hv⟩), hdeg_self]; simp [hr2w, hr2weq]
      | add g₁ g₂ =>
          have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
          by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
          · simp only [hact, ↓reduceDIte]
            rw [hcaDeg_outIdx C (Nat.lt_trans g₁.isLt hv) ht₁ hu hvtx,
              hcaDeg_outIdx C (Nat.lt_trans g₂.isLt hv) ht₁ hu hvtx, hdeg_self]; simp [hr2w, hr2weq, hok]
          · simp only [hact, ↓reduceDIte]
            rw [hcaDeg_zeroIdx C (C.deg_le ⟨v, hv⟩), hdeg_self]; simp [hr2w, hr2weq]
      | mul _ _ =>
          by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
          · simp only [hact, ↓reduceDIte]
            rw [hcaDeg_zeroIdx C (C.deg_le ⟨v, hv⟩),
              hcaDeg_sumIdx C hv ht₁ hu hvtx (Nat.sub_lt hWpos Nat.zero_lt_one) hCg hact, hdeg_self]
            simp [hr2w, hr2weq]
          · simp only [hact, ↓reduceDIte]
            rw [hcaDeg_zeroIdx C (C.deg_le ⟨v, hv⟩), hdeg_self]; simp [hr2w, hr2weq]

private theorem hcaSlotW_pos (W : Nat) : 0 < hcaSlotW W := by unfold hcaSlotW; omega

private theorem hca_sub_lt_of_finBase {n d W s idx : Nat}
    (h1 : ¬ idx < hcaPreSize n d) (h2 : idx < hcaFinBase n d W s) :
    idx - hcaPreSize n d < s * (d + 1) * (W * W) * hcaSlotW W := by
  unfold hcaFinBase at h2; omega

/-- **Theorem 9 (Circuit × ABP Hadamard Closure):**
Given a homogeneous non-commutative circuit `C : HomogNCCircuit F n d` (`0 < n`) and
homogeneous ABP `B : HomogNCABP F n d W`, builds a homogeneous circuit
`homogCircuitABPHadamard hn C B : HomogNCCircuit F n d` of size
`1 + n + d + C.size * (d + 1) * W ^ 2 * (2 * W + 2) + 3 * W ^ 2 = O(n + C.size * d * W ^ 3)`
computing `ncHadamard C.toNCCircuit.evalOut B.evalFormal`. -/
def homogCircuitABPHadamard {F : Type*} [Semiring F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W) :
    HomogNCCircuit F n d where
  size := hcaFinBase n d W C.size + 3 * (W * W)
  gate := fun ⟨idx, hidx⟩ =>
    if hpre : idx < hcaPreSize n d then
      if h0 : idx = 0 then .const 0
      else if hvar : idx < 1 + n then
        if hd : 1 ≤ d then .var ⟨idx - 1, by omega⟩ else .const 0
      else .mul ⟨hcaZeroIdx n (idx - (1 + n)), hcaZeroIdx_pred_lt (n := n) (le_of_not_gt hvar)⟩
        ⟨hcaVarIdx 0, hcaVarIdx0_lt hn (le_of_not_gt hvar)⟩
    else if hbody : idx < hcaFinBase n d W C.size then
      if hW : W = 0 then .const 0
      else
        have hWpos : 0 < W := Nat.pos_of_ne_zero hW
        let off := idx - hcaPreSize n d; let sw := hcaSlotW W
        have hsw : 0 < sw := hcaSlotW_pos W
        let block := off / sw; let r := off % sw; let uv := block % (W * W)
        let u := uv / W; let vtx := uv % W; let vt := block / (W * W)
        let v := vt / (d + 1); let t₁ := vt % (d + 1)
        have hoff : off < C.size * (d + 1) * (W * W) * sw := hca_sub_lt_of_finBase hpre hbody
        have hblock : block < C.size * (d + 1) * (W * W) :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff (Nat.mul_comm _ _))
        have hvt : vt < C.size * (d + 1) :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hblock (Nat.mul_comm _ _))
        have hv : v < C.size := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hvt (Nat.mul_comm _ _))
        have ht₁ : t₁ < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
        have huv : uv < W * W := Nat.mod_lt _ (Nat.mul_pos hWpos hWpos)
        have hu : u < W := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq huv (Nat.mul_comm _ _))
        have hvtx : vtx < W := Nat.mod_lt _ hWpos; have hr : r < sw := Nat.mod_lt _ hsw
        have hidx_eq : hcaBase n d W v t₁ u vtx + r = idx := hca_decode_idx_eq n d W v t₁ u vtx r off sw block
          uv vt idx rfl (Nat.le_of_not_gt hpre) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcaBodyGate C B v t₁ u vtx r idx hv ht₁ hu hvtx hr hidx_eq
    else
      if hW : W = 0 then .const 0
      else
        have hWpos : 0 < W := Nat.pos_of_ne_zero hW
        let foff := idx - hcaFinBase n d W C.size
        let p := foff / 3; let q := foff % 3; let u := p / W; let vtx := p % W
        have hfoff : foff < 3 * (W * W) := by dsimp only [foff]; omega
        have hp : p < W * W := Nat.div_lt_of_lt_mul (by omega)
        have hu : u < W := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
        have hvtx : vtx < W := Nat.mod_lt _ hWpos
        if hq0 : q = 0 then .const (B.startVec ⟨u, hu⟩ * B.acceptVec ⟨vtx, hvtx⟩)
        else if hq1 : q = 1 then
          .mul ⟨hcaFinConstIdx n d W C.size p,
              hcaFinConstIdx_lt_bound (n := n) (d := d) (W := W) (sizeC := C.size) (le_of_not_gt hbody) hq1⟩
            ⟨hcaOutIdx n d W C.out.val 0 u vtx,
              lt_of_lt_of_le (hcaOutIdx_lt_finBase C C.out.isLt (Nat.succ_pos d) hu hvtx)
                (le_of_not_gt hbody)⟩
        else
          have hq2 : q = 2 := by dsimp only [q] at hq0 hq1 ⊢; omega
          if hp0 : p = 0 then
            .add ⟨hcaZeroIdx n d,
                hcaZeroIdx_lt_finBase_le (n := n) (d := d) (W := W) (sizeC := C.size)
                  (le_of_not_gt hbody)⟩
              ⟨hcaFinTermIdx n d W C.size 0, by
                rw [← hp0]
                exact hcaFinTermIdx_lt_bound (n := n) (d := d) (W := W) (sizeC := C.size)
                  (le_of_not_gt hbody) hq2⟩
          else
            .add ⟨hcaFinAccIdx n d W C.size (p - 1),
                hcaFinAccIdx_lt_bound (n := n) (d := d) (W := W) (sizeC := C.size)
                  (le_of_not_gt hbody) hq2 hp0⟩
              ⟨hcaFinTermIdx n d W C.size p,
                hcaFinTermIdx_lt_bound (n := n) (d := d) (W := W) (sizeC := C.size)
                  (le_of_not_gt hbody) hq2⟩
  out :=
    if hW : W = 0 then ⟨hcaZeroIdx n d,
      lt_of_lt_of_le (hcaZeroIdx_lt_preSize (n := n) (d := d) (le_refl d))
        (by unfold hcaFinBase; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
    else ⟨hcaFinAccIdx n d W C.size (W * W - 1), by
      have hWW : 0 < W * W := Nat.mul_pos (Nat.pos_of_ne_zero hW) (Nat.pos_of_ne_zero hW)
      unfold hcaFinAccIdx; rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (by omega) _⟩
  deg := fun ⟨idx, _⟩ => hcaDeg W C idx
  deg_le := fun ⟨idx, _⟩ => hcaDeg_le W C idx
  deg_out := by
    dsimp only; by_cases hW : W = 0 <;> simp only [hW, ↓reduceDIte]
    · exact hcaDeg_zeroIdx C (le_refl d)
    · exact hcaDeg_finAccIdx C hW (W * W - 1)
  deg_ok := fun ⟨idx, hidx⟩ => by
    dsimp only
    by_cases hpre : idx < hcaPreSize n d
    · simp only [hpre, ↓reduceDIte]
      by_cases h0 : idx = 0
      · subst h0; simp [hcaDeg, hpre]
      · simp only [h0, ↓reduceDIte]
        by_cases hvar : idx < 1 + n
        · (by_cases hd : 1 ≤ d <;> simp [hpre, h0, hvar, hd, hcaDeg]); omega
        · simp only [hvar, ↓reduceDIte]
          have hk : idx - (1 + n) ≤ d := by unfold hcaPreSize at hpre; omega
          have hd1 : 1 ≤ d := by unfold hcaPreSize at hpre; omega
          rw [hcaDeg_zeroIdx C hk, hcaDeg_varIdx C hn hd1]
          unfold hcaDeg; simp only [hpre, ↓reduceIte, h0, hvar]; omega
    · simp only [hpre, ↓reduceDIte]
      by_cases hbody : idx < hcaFinBase n d W C.size
      · simp only [hbody, ↓reduceDIte]
        by_cases hW : W = 0
        · simp [hW, hcaDeg, hpre]
        · have hWpos : 0 < W := Nat.pos_of_ne_zero hW
          simp only [hW, ↓reduceDIte]
          let off := idx - hcaPreSize n d; let block := off / hcaSlotW W; let r := off % hcaSlotW W
          let uv := block % (W * W); let u := uv / W; let vtx := uv % W
          let vt := block / (W * W); let v := vt / (d + 1); let t₁ := vt % (d + 1)
          have hoff : off < C.size * (d + 1) * (W * W) * hcaSlotW W := by
            unfold hcaFinBase at hbody; dsimp only [off]; omega
          have hblock : block < C.size * (d + 1) * (W * W) :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff (Nat.mul_comm _ _))
          have hvt : vt < C.size * (d + 1) :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hblock (Nat.mul_comm _ _))
          have hv : v < C.size := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hvt (Nat.mul_comm _ _))
          have ht₁ : t₁ < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
          have huv : uv < W * W := Nat.mod_lt _ (Nat.mul_pos hWpos hWpos)
          have hu : u < W := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq huv (Nat.mul_comm _ _))
          have hvtx : vtx < W := Nat.mod_lt _ hWpos
          have hr : r < hcaSlotW W := Nat.mod_lt _ (by unfold hcaSlotW; omega)
          have hidx_eq : hcaBase n d W v t₁ u vtx + r = idx :=
            hca_decode_idx_eq n d W v t₁ u vtx r off (hcaSlotW W) block uv vt idx rfl (by omega)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hdeg_self : hcaDeg W C idx =
              if r < 2 * W then
                match C.gate ⟨v, hv⟩ with
                | .mul _ _ => if t₁ + C.deg ⟨v, hv⟩ ≤ d then C.deg ⟨v, hv⟩ else 0
                | _ => 0
              else if r = 2 * W then 0 else C.deg ⟨v, hv⟩ := by
            unfold hcaDeg; simp only [hpre, ↓reduceIte, hbody, hW,
              show (idx - hcaPreSize n d) / hcaSlotW W / (W * W) / (d + 1) < C.size from hv, ↓reduceDIte]; rfl
          rw [hcaBodyGate_congr C B _ hv _ ht₁ _ hu _ hvtx _ hr _ hidx_eq rfl rfl rfl rfl rfl]
          have hok := hcaBodyGate_deg_ok C B hv ht₁ hu hvtx hr hidx_eq hWpos hdeg_self
          generalize hcaBodyGate C B v t₁ u vtx r idx hv ht₁ hu hvtx hr hidx_eq = g at hok ⊢; cases g <;> exact hok
      · simp only [hbody, ↓reduceDIte]
        by_cases hW : W = 0
        · simp [hW, hcaDeg, hpre]
        · have hWpos : 0 < W := Nat.pos_of_ne_zero hW
          simp only [hW, ↓reduceDIte]
          set foff := idx - hcaFinBase n d W C.size
          set p := foff / 3; set q := foff % 3; set u := p / W; set vtx := p % W
          have hfoff : foff < 3 * (W * W) := by dsimp only [foff]; omega
          have hp : p < W * W := Nat.div_lt_of_lt_mul (by omega)
          have hu : u < W := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp (Nat.mul_comm _ _))
          have hvtx : vtx < W := Nat.mod_lt _ hWpos
          have hq_eq : (idx - hcaFinBase n d W C.size) % 3 = q := rfl
          have hp_eq : (idx - hcaFinBase n d W C.size) / 3 = p := rfl
          have hdeg_self : hcaDeg W C idx = if q = 0 then 0 else d := by
            unfold hcaDeg; simp only [hpre, ↓reduceIte, hbody, hW, hq_eq]
          by_cases hq0 : q = 0
          · simp [hq0, hq_eq, hdeg_self]
          · simp only [hq0, hq_eq, ↓reduceDIte]
            by_cases hq1 : q = 1
            · simp only [hq1, ↓reduceDIte, hp_eq]
              have hu_eq : p / W = u := rfl; have hv_eq : p % W = vtx := rfl
              rw [hu_eq, hv_eq, hcaDeg_finConstIdx C hW p, hcaDeg_outIdx C C.out.isLt (Nat.succ_pos d) hu hvtx,
                C.deg_out, hdeg_self]; simp [hq0]
            · simp only [hq1, ↓reduceDIte, hp_eq]
              split_ifs with hp_cond <;> dsimp only
              · rw [hcaDeg_zeroIdx (W := W) C (le_refl d), hcaDeg_finTermIdx C hW 0, hdeg_self]; simp [hq0]
              · rw [hcaDeg_finAccIdx C hW (p - 1), hcaDeg_finTermIdx C hW p, hdeg_self]; simp [hq0]

private theorem hca_evalGate_zeroIdx {F : Type*} [Semiring F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W) :
    ∀ (k : Nat) (hk : k ≤ d),
      (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate
        ⟨hcaZeroIdx n k, by
          have := hcaZeroIdx_lt_preSize (n := n) hk
          dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ = 0
  | 0, hk => by
      have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨hcaZeroIdx n 0, by
            have := hcaZeroIdx_lt_preSize (n := n) hk
            dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ = .const 0 := by
        simp [homogCircuitABPHadamard, hcaZeroIdx, hcaPreSize]
      rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_const _ _ hg, ncConst]; apply ncCoeff_ext; simp
  | k + 1, hk => by
      have hlt : hcaZeroIdx n (k + 1) < hcaPreSize n d := hcaZeroIdx_lt_preSize hk
      have hne0 : hcaZeroIdx n (k + 1) ≠ 0 := by simp [hcaZeroIdx]
      have hnvar : ¬ (hcaZeroIdx n (k + 1) < 1 + n) := by simp [hcaZeroIdx]; omega
      have hk1 : hcaZeroIdx n (k + 1) = n + (k + 1) := by simp [hcaZeroIdx]
      have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate
          ⟨hcaZeroIdx n (k + 1), by
            dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ =
          .mul ⟨hcaZeroIdx n k, by
              have := hcaZeroIdx_lt_preSize (n := n) (by omega : k ≤ d)
              dsimp only; rw [hk1]; unfold hcaZeroIdx; split_ifs <;> omega⟩
            ⟨hcaVarIdx 0, by
              have := hcaVarIdx_lt_preSize (d := d) hn
              dsimp only; rw [hk1]; unfold hcaVarIdx; omega⟩ := by
        dsimp only [homogCircuitABPHadamard]; simp only [hlt, ↓reduceDIte, hne0, hnvar]
        have hksub : hcaZeroIdx n (k + 1) - (1 + n) = k := by simp [hcaZeroIdx]; omega
        refine congrArg₂ NCGate.mul (Fin.ext (by simp [hksub])) (Fin.ext rfl)
      rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_mul _ _ _ hg,
        hca_evalGate_zeroIdx hn C B k (by omega), zero_mul]

private theorem hca_evalGate_varIdx {F : Type*} [Semiring F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W)
    (i : Fin n) (hd : 1 ≤ d) :
    (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate
      ⟨hcaVarIdx i.val, by
        have := hcaVarIdx_lt_preSize (d := d) i.isLt
        dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ = ncVar F i := by
  have hlt := hcaVarIdx_lt_preSize (d := d) i.isLt
  have hne0 : hcaVarIdx i.val ≠ 0 := by unfold hcaVarIdx; omega
  have hvar : hcaVarIdx i.val < 1 + n := by unfold hcaVarIdx; omega
  have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate
      ⟨hcaVarIdx i.val, by dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ = .var i := by
    dsimp only [homogCircuitABPHadamard]; simp only [hlt, ↓reduceDIte, hne0, hvar, hd]
    have hisub : hcaVarIdx i.val - 1 = i.val := by unfold hcaVarIdx; omega
    exact congrArg NCGate.var (Fin.ext hisub)
  exact (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_var _ _ hg

private theorem hca_block_gate {F : Type*} [Semiring F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W)
    {v t₁ u vtx r : Nat} (idx : Nat) (hv : v < C.size) (ht₁ : t₁ < d + 1)
    (hu : u < W) (hvtx : vtx < W) (hr : r < hcaSlotW W)
    (hidx_eq : hcaBase n d W v t₁ u vtx + r = idx) :
    have hidx : idx < (homogCircuitABPHadamard hn C B).size := by
      have := hcaBase_lt_finBase (n := n) (sizeC := C.size) hv ht₁ hu hvtx hr
      dsimp only [homogCircuitABPHadamard]; omega
    (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨idx, hidx⟩ =
      hcaBodyGate C B v t₁ u vtx r idx hv ht₁ hu hvtx hr hidx_eq := by
  subst hidx_eq
  have hWne : W ≠ 0 := by omega
  have hnot_pre : ¬ (hcaBase n d W v t₁ u vtx + r < hcaPreSize n d) := by unfold hcaBase; omega
  have hfin := hcaBase_lt_finBase (n := n) (sizeC := C.size) hv ht₁ hu hvtx hr
  have hc := hcaCoord_decode (n := n) (v := v) ht₁ hu hvtx hr
  dsimp only [homogCircuitABPHadamard]; simp only [hnot_pre, ↓reduceDIte, hfin, hWne]
  exact hcaBodyGate_congr C B _ hv _ ht₁ _ hu _ hvtx _ hr _ rfl hc.2.2.2.1 hc.2.2.2.2 hc.2.1 hc.2.2.1 hc.1

private theorem sum_fin_prefix_step {M : Type*} [AddCommMonoid M] {N k : Nat}
    (hk : k + 1 < N) (f : Fin N → M) :
    (∑ x : Fin N, if x.val ≤ k then f x else 0) + f ⟨k + 1, hk⟩ =
      ∑ x : Fin N, if x.val ≤ k + 1 then f x else 0 := by
  have hsplit : ∀ x : Fin N, (if x.val ≤ k + 1 then f x else 0) =
      (if x.val ≤ k then f x else 0) + (if x = ⟨k + 1, hk⟩ then f x else 0) := by
    intro x
    by_cases hxk : x.val ≤ k
    · have hne : x ≠ ⟨k + 1, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hxk, show x.val ≤ k + 1 by omega, hne]
    · by_cases hxe : x = ⟨k + 1, hk⟩
      · subst hxe; simp [hxk]
      · have hne' : x.val ≠ k + 1 := fun h => hxe (Fin.ext h)
        simp [hxk, show ¬ (x.val ≤ k + 1) by omega, hxe]
  symm; simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_eq_single ⟨k + 1, hk⟩] <;> simp (config := { contextual := true })

private theorem segFormalFrom_deg_congr {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) {t₁ k₁ k₂ : Nat} (hk : k₁ = k₂) (h1 : t₁ + k₁ ≤ d) (h2 : t₁ + k₂ ≤ d)
    (u vtx : Fin W) : segFormalFrom B t₁ k₁ h1 u vtx = segFormalFrom B t₁ k₂ h2 u vtx := by
  subst hk; rfl

private theorem hca_evalGate_out {F : Type*} [CommRing F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W) :
    ∀ (v : Nat) (hv : v < C.size) (t₁ : Nat) (ht₁ : t₁ < d + 1) (u vtx : Fin W),
      (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate ⟨hcaOutIdx n d W v t₁ u.val vtx.val, by
          have := hcaOutIdx_lt_finBase C hv ht₁ u.isLt vtx.isLt
          dsimp only [homogCircuitABPHadamard]; omega⟩ =
        if ht : t₁ + C.deg ⟨v, hv⟩ ≤ d then
          ncHadamard (C.toNCCircuit.evalGate ⟨v, hv⟩) (segFormalFrom B t₁ (C.deg ⟨v, hv⟩) ht u vtx)
        else 0 := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv t₁ ht₁ u vtx
    have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have hr_out : 2 * W + 1 < hcaSlotW W := by unfold hcaSlotW; omega
    have hgate := hca_block_gate hn C B (hcaOutIdx n d W v t₁ u.val vtx.val) hv ht₁ u.isLt vtx.isLt
      hr_out (by unfold hcaOutIdx; omega)
    unfold hcaBodyGate at hgate
    simp only [show ¬ (2 * W + 1 < 2 * W) by omega, show 2 * W + 1 ≠ 2 * W by omega, ↓reduceDIte] at hgate
    cases hCg : C.gate ⟨v, hv⟩ with
    | const c =>
        have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
        rw [C.toNCCircuit.evalGate_const ⟨v, hv⟩ c hCg]; simp only [hCg] at hgate
        by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_const _ _ hgate]
          apply ncCoeff_ext; intro wList; rw [ncCoeff_ncHadamard, ncCoeff_ncConst]
          have hseg0 : segFormalFrom B t₁ (C.deg ⟨v, hv⟩) hact u vtx = if u = vtx then ncConst (1 : F) else 0 := by
            have h0 := hok; generalize C.deg ⟨v, hv⟩ = k at hact h0; subst h0
            simp only [segFormalFrom]; split_ifs <;> simp [ncConst, ncMonomial, MonoidAlgebra.one_def]
          rw [hseg0]
          by_cases huv : u = vtx
          · subst huv; by_cases hw0 : wList = [] <;> simp [hw0, ncCoeff_ncConst]
          · have huv_ne : u.val ≠ vtx.val := fun h => huv (Fin.ext h); simp [huv, huv_ne]
        · exfalso; omega
    | var i =>
        have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
        rw [C.toNCCircuit.evalGate_var ⟨v, hv⟩ i hCg]; simp only [hCg] at hgate
        by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_mul _ _ _ hgate,
            hca_evalGate_varIdx hn C B i (by omega)]
          have haux := hca_block_gate hn C B (hcaAuxIdx n d W v t₁ u.val vtx.val) hv ht₁ u.isLt
            vtx.isLt (by unfold hcaSlotW; omega : 2 * W < hcaSlotW W) (by rfl)
          unfold hcaBodyGate at haux
          simp only [show ¬ (2 * W < 2 * W) by omega, hCg, show t₁ < d by omega, ↓reduceDIte] at haux
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_const _ _ haux,
            segFormalFrom_deg_congr B hok hact (by omega), ncHadamard_var_segFormalFrom B (by omega) i u vtx]
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hgate,
            hca_evalGate_zeroIdx hn C B _ (C.deg_le ⟨v, hv⟩), add_zero]
    | add g₁ g₂ =>
        have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
        rw [C.toNCCircuit.evalGate_add ⟨v, hv⟩ g₁ g₂ hCg]; simp only [hCg] at hgate
        by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hgate]
          have hg₁ := ih g₁.val g₁.isLt (Nat.lt_trans g₁.isLt hv) t₁ ht₁ u vtx
          have hg₂ := ih g₂.val g₂.isLt (Nat.lt_trans g₂.isLt hv) t₁ ht₁ u vtx
          have hact1 : t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩ ≤ d := by omega
          have hact2 : t₁ + C.deg ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩ ≤ d := by omega
          simp only [hact1, ↓reduceDIte] at hg₁; simp only [hact2, ↓reduceDIte] at hg₂
          rw [hg₁, hg₂, ncHadamard_add_left, segFormalFrom_deg_congr B hok.1, segFormalFrom_deg_congr B hok.2]
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hgate,
            hca_evalGate_zeroIdx hn C B _ (C.deg_le ⟨v, hv⟩), add_zero]
    | mul g₁ g₂ =>
        have hok := C.deg_ok ⟨v, hv⟩; simp only [hCg] at hok
        rw [C.toNCCircuit.evalGate_mul ⟨v, hv⟩ g₁ g₂ hCg]; simp only [hCg] at hgate
        by_cases hact : t₁ + C.deg ⟨v, hv⟩ ≤ d
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          have hact1 : t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩ ≤ d := by omega
          have hact2 : (t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) +
              C.deg ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩ ≤ d := by omega
          let termFn := fun w : Fin W =>
            ncHadamard (C.toNCCircuit.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩)
              (segFormalFrom B t₁ (C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) hact1 u w) *
            ncHadamard (C.toNCCircuit.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩)
              (segFormalFrom B (t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩)
                (C.deg ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) hact2 w vtx)
          have hprod : ∀ w : Fin W, (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate
                ⟨hcaProdIdx n d W v t₁ u.val vtx.val w.val, by
                  have := hcaBase_lt_finBase (n := n) (sizeC := C.size) hv ht₁ u.isLt vtx.isLt
                    (by unfold hcaSlotW; omega : w.val < hcaSlotW W)
                  dsimp only [homogCircuitABPHadamard]; unfold hcaProdIdx at *; omega⟩ = termFn w := by
            intro w
            have hpw := hca_block_gate hn C B (hcaProdIdx n d W v t₁ u.val vtx.val w.val) hv ht₁
              u.isLt vtx.isLt (by unfold hcaSlotW; omega : w.val < hcaSlotW W) rfl
            unfold hcaBodyGate at hpw; simp only [show w.val < 2 * W by omega, ↓reduceDIte] at hpw
            split at hpw <;> first
              | (exfalso; simp_all; done)
              | (rename_i g₁' g₂' heq; rw [hCg] at heq; cases heq; simp only [hact, w.isLt, ↓reduceDIte] at hpw)
            rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_mul _ _ _ hpw]
            have hg₁ := ih g₁.val g₁.isLt (Nat.lt_trans g₁.isLt hv) t₁ ht₁ u w
            have hg₂ := ih g₂.val g₂.isLt (Nat.lt_trans g₂.isLt hv)
              (t₁ + C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩) (by omega) w vtx
            simp only [hact1, ↓reduceDIte] at hg₁; simp only [hact2, ↓reduceDIte] at hg₂; rw [hg₁, hg₂]
          have hsum : ∀ (k : Nat) (hk : k < W), (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate
                ⟨hcaSumIdx n d W v t₁ u.val vtx.val k, by
                  have := hcaBase_lt_finBase (n := n) (sizeC := C.size) hv ht₁ u.isLt vtx.isLt
                    (by unfold hcaSlotW; omega : W + k < hcaSlotW W)
                  dsimp only [homogCircuitABPHadamard]; unfold hcaSumIdx at *; omega⟩ =
                ∑ w : Fin W, if w.val ≤ k then termFn w else 0 := by
            intro k
            induction k with
            | zero =>
                intro hk
                have hsw0 := hca_block_gate hn C B (hcaSumIdx n d W v t₁ u.val vtx.val 0) hv ht₁
                  u.isLt vtx.isLt (by unfold hcaSlotW; omega : W + 0 < hcaSlotW W) (by unfold hcaSumIdx; omega)
                unfold hcaBodyGate at hsw0; simp only [show W + 0 < 2 * W by omega, ↓reduceDIte] at hsw0
                split at hsw0 <;> first
                  | (exfalso; simp_all; done)
                  | (rename_i g₁' g₂' heq; rw [hCg] at heq; cases heq;
                      simp only [hact, show ¬ (W + 0 < W) by omega,
                        show W + 0 - W = 0 by omega, ↓reduceDIte] at hsw0)
                rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hsw0,
                  hca_evalGate_zeroIdx hn C B _ (C.deg_le ⟨v, hv⟩), zero_add, hprod ⟨0, hk⟩]
                symm; rw [Finset.sum_eq_single ⟨0, hk⟩]
                · simp
                · intro w _ hne; have hne0 : w.val ≠ 0 := fun h => hne (Fin.ext h); simp [hne0]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
            | succ k ihk =>
                intro hk
                have hswk := hca_block_gate hn C B (hcaSumIdx n d W v t₁ u.val vtx.val (k + 1)) hv ht₁
                  u.isLt vtx.isLt (by unfold hcaSlotW; omega : W + (k + 1) < hcaSlotW W) (by unfold hcaSumIdx; omega)
                unfold hcaBodyGate at hswk; simp only [show W + (k + 1) < 2 * W by omega, ↓reduceDIte] at hswk
                split at hswk <;> first
                  | (exfalso; simp_all; done)
                  | (rename_i g₁' g₂' heq; rw [hCg] at heq; cases heq;
                      simp only [hact, show ¬ (W + (k + 1) < W) by omega, show W + (k + 1) - W = k + 1 by omega,
                        show k + 1 ≠ 0 by omega, Nat.add_sub_cancel, ↓reduceDIte] at hswk)
                rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hswk,
                  ihk (Nat.lt_of_succ_lt hk), hprod ⟨k + 1, hk⟩, sum_fin_prefix_step hk]
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hgate,
            hca_evalGate_zeroIdx hn C B _ (C.deg_le ⟨v, hv⟩), zero_add, hsum (W - 1) (by omega),
            show (∑ w : Fin W, if w.val ≤ W - 1 then termFn w else 0) = ∑ w : Fin W, termFn w from
              Finset.sum_congr rfl fun w _ => by simp [Nat.le_sub_one_of_lt w.isLt]]
          have hhad := ncHadamard_mul_segFormalFrom B
            (p := C.toNCCircuit.evalGate ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩)
            (q := C.toNCCircuit.evalGate ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩)
            (by omega : t₁ + (C.deg ⟨g₁.val, Nat.lt_trans g₁.isLt hv⟩ +
              C.deg ⟨g₂.val, Nat.lt_trans g₂.isLt hv⟩) ≤ d) u vtx
            (C.evalGate_isHomog _) (C.evalGate_isHomog _)
          rw [← hhad, segFormalFrom_deg_congr B hok]
        · simp only [hact, ↓reduceDIte] at hgate ⊢
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hgate,
            hca_evalGate_zeroIdx hn C B _ (C.deg_le ⟨v, hv⟩), add_zero]

/-- **Theorem 9 (`HomogNCCircuit` Correctness):**
`(homogCircuitABPHadamard hn C B).toNCCircuit.evalOut = ncHadamard C.toNCCircuit.evalOut B.evalFormal`. -/
theorem evalOut_homogCircuitABPHadamard {F : Type*} [CommRing F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W) :
    (homogCircuitABPHadamard hn C B).toNCCircuit.evalOut =
      ncHadamard C.toNCCircuit.evalOut B.evalFormal := by
  by_cases hW : W = 0
  · subst hW
    change (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate (homogCircuitABPHadamard hn C B).out = _
    have hout : (homogCircuitABPHadamard hn C B).out = ⟨hcaZeroIdx n d, by
        have := hcaZeroIdx_lt_preSize (n := n) (d := d) (le_refl d)
        dsimp only [homogCircuitABPHadamard]; unfold hcaFinBase; omega⟩ := by
      simp [homogCircuitABPHadamard]
    rw [hout, hca_evalGate_zeroIdx hn C B d (le_refl d), show B.evalFormal = 0 by
      simp [HomogNCABP.evalFormal], ncHadamard_zero_right]
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW
    have hWW : 0 < W * W := Nat.mul_pos hWpos hWpos
    let finTerm : Fin (W * W) → Nisan91NonCommABPCore.NCPoly F n := fun p =>
      ncC (B.startVec ⟨p.val / W, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩ *
        B.acceptVec ⟨p.val % W, Nat.mod_lt _ hWpos⟩) *
        ncHadamard C.toNCCircuit.evalOut
          (segFormalFrom B 0 d (by omega)
            ⟨p.val / W, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩
            ⟨p.val % W, Nat.mod_lt _ hWpos⟩)
    have hconst : ∀ p : Fin (W * W),
        (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate ⟨hcaFinConstIdx n d W C.size p.val,
            by dsimp only [homogCircuitABPHadamard]; unfold hcaFinConstIdx; omega⟩ =
          ncC (B.startVec ⟨p.val / W, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩ *
            B.acceptVec ⟨p.val % W, Nat.mod_lt _ hWpos⟩) := by
      intro p
      have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨hcaFinConstIdx n d W C.size p.val,
            by dsimp only [homogCircuitABPHadamard]; unfold hcaFinConstIdx; omega⟩ =
          .const (B.startVec ⟨p.val / W, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩ *
            B.acceptVec ⟨p.val % W, Nat.mod_lt _ hWpos⟩) := by
        dsimp only [homogCircuitABPHadamard]
        simp only [show ¬ (hcaFinConstIdx n d W C.size p.val < hcaPreSize n d) by
            unfold hcaFinConstIdx hcaFinBase; omega, ↓reduceDIte,
          show ¬ (hcaFinConstIdx n d W C.size p.val < hcaFinBase n d W C.size) by unfold hcaFinConstIdx; omega,
          hW, show (hcaFinConstIdx n d W C.size p.val - hcaFinBase n d W C.size) / 3 = p.val by
            unfold hcaFinConstIdx; omega,
          show (hcaFinConstIdx n d W C.size p.val - hcaFinBase n d W C.size) % 3 = 0 by
            unfold hcaFinConstIdx; omega]
      rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_const _ _ hg, ncConst, ncC_eq_single, ncMonomial]; rfl
    have hterm : ∀ p : Fin (W * W),
        (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate ⟨hcaFinTermIdx n d W C.size p.val,
            by dsimp only [homogCircuitABPHadamard]; unfold hcaFinTermIdx; omega⟩ = finTerm p := by
      intro p
      have hu : p.val / W < W := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))
      have hvtx : p.val % W < W := Nat.mod_lt _ hWpos
      have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨hcaFinTermIdx n d W C.size p.val,
            by dsimp only [homogCircuitABPHadamard]; unfold hcaFinTermIdx; omega⟩ =
          .mul ⟨hcaFinConstIdx n d W C.size p.val, by dsimp only; unfold hcaFinTermIdx hcaFinConstIdx; omega⟩
            ⟨hcaOutIdx n d W C.out.val 0 (p.val / W) (p.val % W), by
              have hlt := hcaOutIdx_lt_finBase C C.out.isLt (Nat.succ_pos d) hu hvtx
              dsimp only; unfold hcaFinTermIdx; omega⟩ := by
        dsimp only [homogCircuitABPHadamard]
        simp only [show ¬ (hcaFinTermIdx n d W C.size p.val < hcaPreSize n d) by
            unfold hcaFinTermIdx hcaFinBase; omega, ↓reduceDIte,
          show ¬ (hcaFinTermIdx n d W C.size p.val < hcaFinBase n d W C.size) by unfold hcaFinTermIdx; omega,
          hW, show (hcaFinTermIdx n d W C.size p.val - hcaFinBase n d W C.size) / 3 = p.val by
            unfold hcaFinTermIdx; omega,
          show (hcaFinTermIdx n d W C.size p.val - hcaFinBase n d W C.size) % 3 = 1 by
            unfold hcaFinTermIdx; omega, show (1 : Nat) ≠ 0 by omega]
      rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_mul _ _ _ hg, hconst p]
      have hout := hca_evalGate_out hn C B C.out.val C.out.isLt 0 (Nat.succ_pos d) ⟨p.val / W, hu⟩ ⟨p.val % W, hvtx⟩
      have hact : 0 + C.deg ⟨C.out.val, C.out.isLt⟩ ≤ d := by change 0 + C.deg C.out ≤ d; rw [C.deg_out]; omega
      simp only [hact, ↓reduceDIte] at hout; rw [hout]; dsimp only [finTerm]
      rw [segFormalFrom_deg_congr B C.deg_out]; rfl
    have hacc : ∀ (k : Nat) (hk : k < W * W),
        (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate ⟨hcaFinAccIdx n d W C.size k,
            by dsimp only [homogCircuitABPHadamard]; unfold hcaFinAccIdx; omega⟩ =
          ∑ p : Fin (W * W), if p.val ≤ k then finTerm p else 0 := by
      intro k
      induction k with
      | zero =>
          intro hk
          have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨hcaFinAccIdx n d W C.size 0,
                by dsimp only [homogCircuitABPHadamard]; unfold hcaFinAccIdx; omega⟩ =
              .add ⟨hcaZeroIdx n d, by
                  have := hcaZeroIdx_lt_preSize (n := n) (d := d) (le_refl d)
                  dsimp only; unfold hcaFinAccIdx hcaFinBase; omega⟩
                ⟨hcaFinTermIdx n d W C.size 0, by dsimp only; unfold hcaFinAccIdx hcaFinTermIdx; omega⟩ := by
            dsimp only [homogCircuitABPHadamard]
            simp only [show ¬ (hcaFinAccIdx n d W C.size 0 < hcaPreSize n d) by
                unfold hcaFinAccIdx hcaFinBase; omega, ↓reduceDIte,
              show ¬ (hcaFinAccIdx n d W C.size 0 < hcaFinBase n d W C.size) by unfold hcaFinAccIdx; omega,
              hW, show (hcaFinAccIdx n d W C.size 0 - hcaFinBase n d W C.size) / 3 = 0 by
                unfold hcaFinAccIdx; omega,
              show (hcaFinAccIdx n d W C.size 0 - hcaFinBase n d W C.size) % 3 = 2 by
                unfold hcaFinAccIdx; omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega]
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hg,
            hca_evalGate_zeroIdx hn C B d (le_refl d), zero_add, hterm ⟨0, hk⟩]
          symm; rw [Finset.sum_eq_single ⟨0, hk⟩]
          · simp
          · intro p _ hne; simp [show p.val ≠ 0 from fun h => hne (Fin.ext h)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      | succ k ihk =>
          intro hk
          have hg : (homogCircuitABPHadamard hn C B).toNCCircuit.gate ⟨hcaFinAccIdx n d W C.size (k + 1),
                by dsimp only [homogCircuitABPHadamard]; unfold hcaFinAccIdx; omega⟩ =
              .add ⟨hcaFinAccIdx n d W C.size k, by dsimp only; unfold hcaFinAccIdx; omega⟩
                ⟨hcaFinTermIdx n d W C.size (k + 1), by dsimp only; unfold hcaFinAccIdx hcaFinTermIdx; omega⟩ := by
            dsimp only [homogCircuitABPHadamard]
            simp only [show ¬ (hcaFinAccIdx n d W C.size (k + 1) < hcaPreSize n d) by
                unfold hcaFinAccIdx hcaFinBase; omega, ↓reduceDIte,
              show ¬ (hcaFinAccIdx n d W C.size (k + 1) < hcaFinBase n d W C.size) by unfold hcaFinAccIdx; omega,
              hW, show (hcaFinAccIdx n d W C.size (k + 1) - hcaFinBase n d W C.size) / 3 = k + 1 by
                unfold hcaFinAccIdx; omega,
              show (hcaFinAccIdx n d W C.size (k + 1) - hcaFinBase n d W C.size) % 3 = 2 by
                unfold hcaFinAccIdx; omega,
              show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
              show k + 1 ≠ 0 by omega, Nat.add_sub_cancel]
          rw [(homogCircuitABPHadamard hn C B).toNCCircuit.evalGate_add _ _ _ hg,
            ihk (Nat.lt_of_succ_lt hk), hterm ⟨k + 1, hk⟩, sum_fin_prefix_step hk]
    change (homogCircuitABPHadamard hn C B).toNCCircuit.evalGate (homogCircuitABPHadamard hn C B).out = _
    have hout : (homogCircuitABPHadamard hn C B).out = ⟨hcaFinAccIdx n d W C.size (W * W - 1),
        by dsimp only [homogCircuitABPHadamard]; unfold hcaFinAccIdx; omega⟩ := by simp [homogCircuitABPHadamard, hW]
    rw [hout, hacc (W * W - 1) (Nat.sub_lt hWW Nat.zero_lt_one)]
    have hfin_all : (∑ p : Fin (W * W), if p.val ≤ W * W - 1 then finTerm p else 0) =
        ∑ u : Fin W, ∑ vtx : Fin W,
          ncC (B.startVec u * B.acceptVec vtx) *
            ncHadamard C.toNCCircuit.evalOut (segFormalFrom B 0 d (by omega) u vtx) := by
      rw [show (∑ p : Fin (W * W), if p.val ≤ W * W - 1 then finTerm p else 0) = ∑ p : Fin (W * W), finTerm p from
            Finset.sum_congr rfl fun p _ => by simp [Nat.le_sub_one_of_lt p.isLt], sum_fin_prodW hWpos]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun vtx _ => ?_
      have hu_eq : (⟨(prodW u vtx).val / W, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq (prodW u vtx).isLt (Nat.mul_comm _ _))⟩ : Fin W) = u := fstW_prodW hWpos u vtx
      have hv_eq : (⟨(prodW u vtx).val % W, Nat.mod_lt _ hWpos⟩ : Fin W) = vtx := sndW_prodW hWpos u vtx
      dsimp only [finTerm]; rw [hu_eq, hv_eq]
    rw [hfin_all, evalFormal_eq_segFormalFrom B]
    apply ncCoeff_ext; intro wList
    rw [ncCoeff_ncHadamard, ncCoeff_sum, ncCoeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ncCoeff_sum, ncCoeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vtx _ => ?_
    rw [ncC_mul_eq_smul, ncC_mul_eq_smul, ncCoeff_smul, ncCoeff_smul, ncCoeff_ncHadamard]; ring

/-- Polynomial size of `homogCircuitABPHadamard`. -/
theorem size_homogCircuitABPHadamard {F : Type*} [Semiring F] {n d W : Nat}
    (hn : 0 < n) (C : HomogNCCircuit F n d) (B : HomogNCABP F n d W) :
    (homogCircuitABPHadamard hn C B).size =
      (1 + n + d) + C.size * (d + 1) * (W * W) * (2 * W + 2) + 3 * (W * W) := rfl

/-- General-circuit wrapper for Theorem 9 via `NCCircuit.homogenize`. -/
def circuitABPHadamard {F : Type*} [Semiring F] {n : Nat} (hn : 0 < n) (d : Nat) (hd : 1 ≤ d)
    (C : NCCircuit F n) {W : Nat} (B : HomogNCABP F n d W) : HomogNCCircuit F n d :=
  homogCircuitABPHadamard hn (C.homogenize hn d hd) B

/-- Correctness of `circuitABPHadamard` against `C.evalOut` and `B.evalFormal`. -/
theorem evalOut_circuitABPHadamard {F : Type*} [CommRing F] {n : Nat}
    (hn : 0 < n) (d : Nat) (hd : 1 ≤ d) (C : NCCircuit F n) {W : Nat}
    (B : HomogNCABP F n d W) :
    (circuitABPHadamard hn d hd C B).toNCCircuit.evalOut =
      ncHadamard C.evalOut B.evalFormal := by
  rw [circuitABPHadamard, evalOut_homogCircuitABPHadamard, (C.homogenize_spec hn d hd).1]
  apply ncCoeff_ext; intro wList
  rw [ncCoeff_ncHadamard, ncCoeff_ncHadamard]
  by_cases hw : wList.length = d
  · simp [ncCoeff_homogPart, hw]
  · have hB0 : ncCoeff wList B.evalFormal = 0 :=
      HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne B (FreeMonoid.ofList wList)
        (by change wList.length ≠ d; exact hw)
    rw [hB0, mul_zero, mul_zero]

/-- Explicit size bound of `circuitABPHadamard`:
`O(n + C.size * d ^ 3 * W ^ 3)`. -/
theorem size_circuitABPHadamard {F : Type*} [Semiring F] {n : Nat}
    (hn : 0 < n) (d : Nat) (hd : 1 ≤ d) (C : NCCircuit F n) {W : Nat}
    (B : HomogNCABP F n d W) :
    (circuitABPHadamard hn d hd C B).size =
      (1 + n + d) + ((d + 2) + C.size * (d + 1) * (2 * d + 1)) *
        (d + 1) * (W * W) * (2 * W + 2) + 3 * (W * W) := by
  rw [circuitABPHadamard, size_homogCircuitABPHadamard, (C.homogenize_spec hn d hd).2]

end CircuitABPHadamard

end PNP.AJ09HadamardNC2AndSearchCore


