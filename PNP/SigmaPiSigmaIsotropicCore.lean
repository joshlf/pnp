/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShpilkaWigdersonDepth3CircuitCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic

/-!
# Isotropic Subspaces, Formal Affine Substitution, and Ordered-Field `ΣΠΣ` Lower Bounds for `S^2_n`

This module develops the characteristic-free quadratic-form, formal polynomial substitution,
and isotropic-subspace framework of Jaikumar Radhakrishnan, Pranab Sen, and Sundar Vishwanathan,
*"Depth-3 Arithmetic Circuits for `S^2_n(X)` and Extensions of the Graham–Pollak Theorem"*
(*FSTTCS 2000*, LNCS 1974, `https://doi.org/10.1007/3-540-44450-5_14`,
`https://arxiv.org/abs/cs/0110031`), focusing on Sections 4.1 and 4.4 (formal affine
substitution, coordinate-eliminated equation systems, isotropic subspaces, and exact bounds over
ordered fields):

1. **Quadratic Form `sym2Quad`, Polarization `sym2Bilin`, and Formal Substitution (Section 1):**
   - Proves `esym_two_eq_sum_lt` identifying `esym F n 2 = ∑_{i < j} X_i X_j` over every
     commutative semiring, together with the characteristic-free identities
     `2 * sym2Quad x = (coordSum x)^2 - dotProd x x` and
     `sym2Quad (x + y) = sym2Quad x + sym2Quad y + sym2Bilin x y`.
   - Proves that formal homogeneous linear substitution `esym2SubstHom M` into `esym F n 2`
     vanishes in `MvPolynomial (Fin m) F` if and only if the column space of `M` is
     `IsSym2Isotropic`, working purely at the polynomial level (valid over finite and infinite
     fields alike).
2. **Formal `MvPolynomial` Affine Substitution (`Lemma 8`, Section 2):**
   - Constructs by greedy gate-by-gate restriction an affine subspace `(u₀, W)` of dimension
     `finrank F W ≥ n - C.size` on which every product gate of an unrestricted (possibly
     inhomogeneous, empty-factor, or constant-factor) circuit `C : SigmaPiSigma F n` reduces
     formally to a constant polynomial in `MvPolynomial (Fin m) F`.
   - Deduces both the coordinate-free isotropic subspace theorem
     `exists_sym2Isotropic_of_sigmaPiSigma` and the coordinate-eliminated `Lemma 8` form
     `lemma8_exists_homog_subst_zero` (with an explicit permutation `σ` and `r × (n - r)` linear
     substitution matrix `L`).
3. **Equations `(15)–(19)` & Range-Correction Negative Control (Section 3):**
   - Extracts Equations `(15)–(18)` (and `(19)` when `(2 : F) ≠ 0`) across the full index range
     `j : Fin (n - r)` (`1 ≤ j ≤ n - r`), repairing the printed `1 ≤ j ≤ r` range typo in
     Equation `(15)`.
   - Exhibits an explicit `n = 5, r = 2` rational witness (`eq15_printed_range_refutation_n5_r2`)
     satisfying Equation `(15)` for `j < r` (`j ∈ {0, 1}`) while violating Equation `(15)` at
     `j = 2 < n - r` and giving a nonzero substituted polynomial.
4. **Universal Isotropic Inclusion `W ≤ (W ∩ ker s)^⊥` (Section 4):**
   - Proves exact dot-product orthogonality `finrank F U + finrank F (dotOrth U) = n` over every
     field `F` and establishes `W ≤ dotOrth (W ⊓ ker coordSumLin)` for every `IsSym2Isotropic`
     subspace `W`, immediately yielding `2 * finrank F W ≤ n + 1`.
5. **Exact `n - 1` Characterization over Ordered Fields (`Theorem 8`, Section 5):**
   - Proves `finrank F W ≤ 1` for every `IsSym2Isotropic` subspace over any ordered field
     `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, establishing `Theorem 8`
     (`n - 1 ≤ C.size` for every unrestricted `SigmaPiSigma F n` circuit computing `esym F n 2`,
     specialized to `ℝ` and `ℚ`).
   - Constructs the matching `(n - 1)`-gate homogeneous degree-2 circuit `starESym2HomogCircuit`
     over every commutative semiring, proving exact optimality `n - 1` over ordered fields and
     strictly improving upon the `(n + 1)`-gate Newton circuit `newtonESym2Circuit`.
-/

set_option autoImplicit false

namespace PNP.SigmaPiSigmaIsotropicCore

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore

/-! ## Section 1: Quadratic Form `sym2Quad`, Polarization `sym2Bilin`, & `esym F n 2` -/

private theorem coeff_add_apply {σ F : Type} [CommSemiring F]
    (p q : MvPolynomial σ F) (μ : σ →₀ Nat) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp [AddMonoidAlgebra.coeff_add]

private theorem coeff_zero_apply {σ F : Type} [CommSemiring F] (μ : σ →₀ Nat) :
    (0 : MvPolynomial σ F).coeff μ = 0 := by
  simp [AddMonoidAlgebra.coeff_zero]

private theorem sum_lt_eq_sum_powersetCard_two {R : Type} [CommSemiring R] {n : Nat}
    (f : Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ k ∈ S, f k := by
  let pairSet : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) =
        ∑ p ∈ pairSet, f p.1 * f p.2 := by
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_pair (ne_of_lt hlt)]
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
    have hlt₁ : a₁.val < b₁.val := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : a₂.val < b₂.val := (Finset.mem_filter.mp hp₂).2
    have h1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hEq]; simp
    have h2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by rw [← hEq]; simp
    have h3 : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    have ha : a₁.val = a₂.val := by
      rcases h1 with h1 | h1
      · exact congrArg Fin.val h1
      · exfalso
        have h1v := congrArg Fin.val h1
        rcases h3 with h3 | h3 <;> have h3v := congrArg Fin.val h3 <;> omega
    have hb : b₁.val = b₂.val := by
      rcases h2 with h2 | h2
      · exfalso; have h2v := congrArg Fin.val h2; omega
      · exact congrArg Fin.val h2
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  · intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.prod_pair (ne_of_lt hlt)]

/-- Coordinate sum `s(x) = ∑ i : Fin n, x i` of a vector `x : Fin n → F`. -/
def coordSum {F : Type} [AddCommMonoid F] {n : Nat} (x : Fin n → F) : F :=
  ∑ i : Fin n, x i

/-- Coordinate sum as an `F`-linear functional `(Fin n → F) →ₗ[F] F`. -/
def coordSumLin (F : Type) [Semiring F] (n : Nat) : (Fin n → F) →ₗ[F] F where
  toFun := coordSum
  map_add' x y := by simp [coordSum, Finset.sum_add_distrib]
  map_smul' c x := by simp [coordSum, Finset.mul_sum]

/-- Standard dot product `x · y = ∑ i : Fin n, x i * y i` on `Fin n → F`. -/
def dotProd {F : Type} [CommSemiring F] {n : Nat} (x y : Fin n → F) : F :=
  ∑ i : Fin n, x i * y i

/-- Second elementary symmetric quadratic form `Q(x) = ∑_{i < j} x_i x_j` on `Fin n → F`. -/
def sym2Quad {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0

/-- Symmetric bilinear polarization `B(x, y) = s(x) s(y) - x · y` associated with `sym2Quad`. -/
def sym2Bilin {F : Type} [CommRing F] {n : Nat} (x y : Fin n → F) : F :=
  coordSum x * coordSum y - dotProd x y

/-- `coordSum` distributes over vector addition. -/
@[simp] theorem coordSum_add {F : Type} [AddCommMonoid F] {n : Nat} (x y : Fin n → F) :
    coordSum (x + y) = coordSum x + coordSum y := by
  simp [coordSum, Finset.sum_add_distrib]

/-- `coordSum` commutes with scalar multiplication. -/
@[simp] theorem coordSum_smul {F : Type} [Semiring F] {n : Nat} (c : F) (x : Fin n → F) :
    coordSum (c • x) = c * coordSum x := by
  simp [coordSum, Finset.mul_sum]

/-- `coordSum` vanishes on the zero vector. -/
@[simp] theorem coordSum_zero {F : Type} [AddCommMonoid F] {n : Nat} :
    coordSum (0 : Fin n → F) = 0 := by
  simp [coordSum]

/-- `dotProd` is symmetric. -/
theorem dotProd_comm {F : Type} [CommSemiring F] {n : Nat} (x y : Fin n → F) :
    dotProd x y = dotProd y x := by
  unfold dotProd
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

/-- `dotProd` is additive in the left argument. -/
@[simp] theorem dotProd_add_left {F : Type} [CommSemiring F] {n : Nat} (x y z : Fin n → F) :
    dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp [dotProd, add_mul, Finset.sum_add_distrib]

/-- `dotProd` is additive in the right argument. -/
@[simp] theorem dotProd_add_right {F : Type} [CommSemiring F] {n : Nat} (x y z : Fin n → F) :
    dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp [dotProd, mul_add, Finset.sum_add_distrib]

/-- `dotProd` pulls out scalars on the left. -/
@[simp] theorem dotProd_smul_left {F : Type} [CommSemiring F] {n : Nat} (c : F) (x y : Fin n → F) :
    dotProd (c • x) y = c * dotProd x y := by
  simp [dotProd, mul_assoc, Finset.mul_sum]

/-- `dotProd` pulls out scalars on the right. -/
@[simp] theorem dotProd_smul_right {F : Type} [CommSemiring F] {n : Nat}
    (c : F) (x y : Fin n → F) :
    dotProd x (c • y) = c * dotProd x y := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

/-- `dotProd` with `0` on the left is `0`. -/
@[simp] theorem dotProd_zero_left {F : Type} [CommSemiring F] {n : Nat} (y : Fin n → F) :
    dotProd 0 y = 0 := by
  simp [dotProd]

/-- `dotProd` with `0` on the right is `0`. -/
@[simp] theorem dotProd_zero_right {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F) :
    dotProd x 0 = 0 := by
  simp [dotProd]

/-- `sym2Bilin` is symmetric. -/
theorem sym2Bilin_comm {F : Type} [CommRing F] {n : Nat} (x y : Fin n → F) :
    sym2Bilin x y = sym2Bilin y x := by
  unfold sym2Bilin
  rw [mul_comm (coordSum x), dotProd_comm]

/-- `sym2Bilin` is additive in the left argument. -/
theorem sym2Bilin_add_left {F : Type} [CommRing F] {n : Nat} (x y z : Fin n → F) :
    sym2Bilin (x + y) z = sym2Bilin x z + sym2Bilin y z := by
  unfold sym2Bilin
  rw [coordSum_add, dotProd_add_left]
  ring

/-- `sym2Bilin` is additive in the right argument. -/
theorem sym2Bilin_add_right {F : Type} [CommRing F] {n : Nat} (x y z : Fin n → F) :
    sym2Bilin x (y + z) = sym2Bilin x y + sym2Bilin x z := by
  rw [sym2Bilin_comm, sym2Bilin_add_left, sym2Bilin_comm y x, sym2Bilin_comm z x]

/-- `sym2Bilin` scales linearly in the left argument. -/
theorem sym2Bilin_smul_left {F : Type} [CommRing F] {n : Nat} (c : F) (x y : Fin n → F) :
    sym2Bilin (c • x) y = c * sym2Bilin x y := by
  unfold sym2Bilin
  rw [coordSum_smul, dotProd_smul_left]
  ring

/-- `sym2Bilin` scales linearly in the right argument. -/
theorem sym2Bilin_smul_right {F : Type} [CommRing F] {n : Nat} (c : F) (x y : Fin n → F) :
    sym2Bilin x (c • y) = c * sym2Bilin x y := by
  rw [sym2Bilin_comm, sym2Bilin_smul_left, sym2Bilin_comm]

/-- Splitting a double sum over `Fin n × Fin n` into strict upper, diagonal, and strict lower
parts yields `(∑ i, x i) * (∑ j, y j) = (∑_{i < j} (x_i y_j + x_j y_i)) + ∑ i, x_i y_i`. -/
theorem coordSum_mul_coordSum_split {F : Type} [CommSemiring F] {n : Nat} (x y : Fin n → F) :
    coordSum x * coordSum y =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * y j + x j * y i else 0) + dotProd x y := by
  unfold coordSum dotProd
  rw [Finset.sum_mul]
  have h1 :
      (∑ i : Fin n, x i * ∑ j : Fin n, y j) =
        ∑ i : Fin n, ∑ j : Fin n, x i * y j :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [h1]
  have hsplit : ∀ i j : Fin n,
      x i * y j =
        (if i < j then x i * y j else 0) +
        (if j < i then x i * y j else 0) +
        (if i = j then x i * y j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hne, hnot]
    · simp
    · have hne : i ≠ j := ne_of_gt hgt
      have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hne, hnot]
  calc
    ∑ i : Fin n, ∑ j : Fin n, x i * y j
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then x i * y j else 0) +
             (if j < i then x i * y j else 0) +
             (if i = j then x i * y j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * y j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * y j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i = j then x i * y j else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * y j + x j * y i else 0) +
        ∑ i : Fin n, x i * y i := by
          have hswap :
              (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * y j else 0) =
                ∑ i : Fin n, ∑ j : Fin n, if i < j then x j * y i else 0 := Finset.sum_comm
          have hdiag :
              (∑ i : Fin n, ∑ j : Fin n, if i = j then x i * y j else 0) =
                ∑ i : Fin n, x i * y i :=
            Finset.sum_congr rfl fun i _ => by simp
          rw [hswap, hdiag]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp

/-- `sym2Bilin x y` equals the symmetric cross-term sum `∑_{i < j} (x_i y_j + x_j y_i)`. -/
theorem sym2Bilin_eq_sum_lt {F : Type} [CommRing F] {n : Nat} (x y : Fin n → F) :
    sym2Bilin x y = ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * y j + x j * y i else 0 := by
  unfold sym2Bilin
  rw [coordSum_mul_coordSum_split]
  ring

/-- Characteristic-free polarization identity `Q(x + y) = Q(x) + Q(y) + B(x, y)`. -/
theorem sym2Quad_add {F : Type} [CommRing F] {n : Nat} (x y : Fin n → F) :
    sym2Quad (x + y) = sym2Quad x + sym2Quad y + sym2Bilin x y := by
  rw [sym2Bilin_eq_sum_lt]
  unfold sym2Quad
  simp only [Pi.add_apply]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (x i + y i) * (x j + y j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then x i * x j else 0) +
           (if i < j then y i * y j else 0) +
           (if i < j then x i * y j + x j * y i else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · simp
  rw [h1]
  simp only [Finset.sum_add_distrib]

/-- `sym2Quad` is homogeneous of degree `2`: `Q(c • x) = c ^ 2 * Q(x)`. -/
theorem sym2Quad_smul {F : Type} [CommSemiring F] {n : Nat} (c : F) (x : Fin n → F) :
    sym2Quad (c • x) = c ^ 2 * sym2Quad x := by
  unfold sym2Quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp [Pi.smul_apply, smul_eq_mul, pow_two]; ring
  · simp

/-- `sym2Quad` vanishes at `0`. -/
@[simp] theorem sym2Quad_zero {F : Type} [CommSemiring F] {n : Nat} :
    sym2Quad (0 : Fin n → F) = 0 := by
  simp [sym2Quad]

/-- Characteristic-free identity `2 * sym2Quad x = (coordSum x) ^ 2 - dotProd x x`. -/
theorem two_mul_sym2Quad {F : Type} [CommRing F] {n : Nat} (x : Fin n → F) :
    2 * sym2Quad x = coordSum x ^ 2 - dotProd x x := by
  have h := coordSum_mul_coordSum_split x x
  rw [← pow_two] at h
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j + x j * x i else 0) =
        2 * sym2Quad x := by
    unfold sym2Quad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · simp
  rw [h2] at h
  rw [h]
  ring

/-- `sym2Bilin x x = 2 * sym2Quad x` over every commutative ring. -/
theorem sym2Bilin_self {F : Type} [CommRing F] {n : Nat} (x : Fin n → F) :
    sym2Bilin x x = 2 * sym2Quad x := by
  unfold sym2Bilin
  rw [← pow_two, two_mul_sym2Quad]

/-- `sym2Quad` is invariant under coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem sym2Quad_comp_perm {F : Type} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → F) :
    sym2Quad (x ∘ σ) = sym2Quad x := by
  unfold sym2Quad
  rw [sum_lt_eq_sum_powersetCard_two (x ∘ σ), sum_lt_eq_sum_powersetCard_two x]
  refine Finset.sum_bij (fun S _ => S.image σ) ?_ ?_ ?_ ?_
  · intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ σ.injective, hcard]
  · intro S₁ _ S₂ _ hEq
    ext k
    have hk := Finset.ext_iff.mp hEq (σ k)
    simpa [σ.injective.eq_iff] using hk
  · intro T hT
    have hcard : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
    refine ⟨T.image σ.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]
    · ext k
      simp [Finset.mem_image]
  · intro S _
    rw [Finset.prod_image (fun a _ b _ h => σ.injective h)]
    rfl

/-- `coordSum` is invariant under coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem coordSum_comp_perm {F : Type} [AddCommMonoid F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → F) :
    coordSum (x ∘ σ) = coordSum x := by
  unfold coordSum
  exact Equiv.sum_comp σ x

/-- `dotProd` is invariant under simultaneous coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem dotProd_comp_perm {F : Type} [CommSemiring F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → F) :
    dotProd (x ∘ σ) (y ∘ σ) = dotProd x y := by
  unfold dotProd
  exact Equiv.sum_comp σ (fun i => x i * y i)

/-- `sym2Bilin` is invariant under simultaneous coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem sym2Bilin_comp_perm {F : Type} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (x y : Fin n → F) :
    sym2Bilin (x ∘ σ) (y ∘ σ) = sym2Bilin x y := by
  unfold sym2Bilin
  rw [coordSum_comp_perm, coordSum_comp_perm, dotProd_comp_perm]

/-- Explicit ordered-pair expansion `esym F n 2 = ∑_{i < j} X_i X_j` over any commutative
semiring `F`. -/
theorem esym_two_eq_sum_lt (F : Type) [CommSemiring F] (n : Nat) :
    esym F n 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (MvPolynomial.X i : MvPolynomial (Fin n) F) * MvPolynomial.X j else 0 := by
  rw [esym, ← esymmOn_univ, esymmOn]
  exact (sum_lt_eq_sum_powersetCard_two (fun i : Fin n => (MvPolynomial.X i :
    MvPolynomial (Fin n) F))).symm

/-- Evaluation of `esym F n 2` at `x : Fin n → F` equals `sym2Quad x`. -/
theorem eval_esym_two {F : Type} [CommSemiring F] {n : Nat} (x : Fin n → F) :
    MvPolynomial.eval x (esym F n 2) = sym2Quad x := by
  rw [esym_two_eq_sum_lt, sym2Quad, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- A subspace `W ≤ (Fin n → F)` is `S^2_n`-isotropic if both `sym2Quad` and `sym2Bilin` vanish
identically on `W`. -/
def IsSym2Isotropic {F : Type} [CommRing F] {n : Nat} (W : Submodule F (Fin n → F)) : Prop :=
  (∀ u ∈ W, sym2Quad u = 0) ∧ (∀ u ∈ W, ∀ v ∈ W, sym2Bilin u v = 0)

/-- Coordinate-permuted image `permSubmodule σ W = { w ∘ σ | w ∈ W }` of a subspace `W`. -/
def permSubmodule {F : Type} [CommRing F] {n : Nat} (σ : Equiv.Perm (Fin n))
    (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  W.comap (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap

/-- Membership in `permSubmodule σ W`: `v ∈ permSubmodule σ W ↔ v ∘ σ.symm ∈ W`. -/
@[simp] theorem mem_permSubmodule {F : Type} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) (W : Submodule F (Fin n → F)) (v : Fin n → F) :
    v ∈ permSubmodule σ W ↔ v ∘ σ.symm ∈ W := Iff.rfl

/-- `w ∘ σ ∈ permSubmodule σ W` whenever `w ∈ W`. -/
theorem comp_perm_mem_permSubmodule {F : Type} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) {W : Submodule F (Fin n → F)} {w : Fin n → F} (hw : w ∈ W) :
    w ∘ σ ∈ permSubmodule σ W := by
  change (w ∘ σ) ∘ σ.symm ∈ W
  have heq : (w ∘ σ) ∘ σ.symm = w := by funext i; simp
  rw [heq]
  exact hw

/-- Coordinate permutations preserve `IsSym2Isotropic`. -/
theorem isSym2Isotropic_permSubmodule {F : Type} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) {W : Submodule F (Fin n → F)} (hW : IsSym2Isotropic W) :
    IsSym2Isotropic (permSubmodule σ W) := by
  refine ⟨fun u hu => ?_, fun u hu v hv => ?_⟩
  · have h := hW.1 (u ∘ σ.symm) hu
    rwa [sym2Quad_comp_perm] at h
  · have h := hW.2 (u ∘ σ.symm) hu (v ∘ σ.symm) hv
    rwa [sym2Bilin_comp_perm] at h

/-- Formal homogeneous linear substitution of `X_i ↦ ∑ a, M i a * Y_a` into `esym F n 2`. -/
noncomputable def esym2SubstHom {F : Type} [CommRing F] {n m : Nat} (M : Matrix (Fin n) (Fin m) F) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.aeval
    (fun i : Fin n => ∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a)
    (esym F n 2)

/-- Column vector `matCol M a : Fin n → F` of a matrix `M : Matrix (Fin n) (Fin m) F`. -/
def matCol {F : Type} {n m : Nat} (M : Matrix (Fin n) (Fin m) F) (a : Fin m) : Fin n → F :=
  fun i => M i a

/-- Exact degree-2 polynomial expansion of `esym2SubstHom M` in terms of `sym2Quad` and
`sym2Bilin` on the columns of `M`. -/
theorem esym2SubstHom_eq_sum {F : Type} [CommRing F] {n m : Nat} (M : Matrix (Fin n) (Fin m) F) :
    esym2SubstHom M =
      (∑ a : Fin m, MvPolynomial.C (sym2Quad (matCol M a)) *
        (MvPolynomial.X a : MvPolynomial (Fin m) F) ^ 2) +
      (∑ a : Fin m, ∑ b : Fin m,
        if a < b then
          MvPolynomial.C (sym2Bilin (matCol M a) (matCol M b)) *
            (MvPolynomial.X a * MvPolynomial.X b)
        else 0) := by
  unfold esym2SubstHom
  rw [esym_two_eq_sum_lt, map_sum]
  have hterm : ∀ i : Fin n,
      (MvPolynomial.aeval
          (fun k : Fin n => ∑ a : Fin m, MvPolynomial.C (M k a) * MvPolynomial.X a))
        (∑ j : Fin n, if i < j then (MvPolynomial.X i : MvPolynomial (Fin n) F) *
          MvPolynomial.X j else 0) =
      ∑ j : Fin n, if i < j then
        ∑ a : Fin m, ∑ b : Fin m,
          MvPolynomial.C (M i a * M j b) *
            ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
      else 0 := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · simp
  simp_rw [hterm]
  have hreord :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then
          ∑ a : Fin m, ∑ b : Fin m,
            MvPolynomial.C (M i a * M j b) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
        else 0) =
      ∑ a : Fin m, ∑ b : Fin m,
        (MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0)) *
          ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b) := by
    have h1 : ∀ i j : Fin n,
        (if i < j then
            ∑ a : Fin m, ∑ b : Fin m,
              MvPolynomial.C (M i a * M j b) *
                ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else (0 : MvPolynomial (Fin m) F)) =
        ∑ a : Fin m, ∑ b : Fin m,
          if i < j then
            MvPolynomial.C (M i a * M j b) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else 0 := by
      intro i j
      split_ifs <;> simp
    simp_rw [h1]
    trans ∑ i : Fin n, ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin m,
        if i < j then
          MvPolynomial.C (M i a * M j b) *
            ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
        else 0
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ i : Fin n, ∑ b : Fin m, ∑ j : Fin n,
          if i < j then
            MvPolynomial.C (M i a * M j b) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else 0
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
  rw [hreord]
  have hsplit : ∀ a b : Fin m,
      MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0) *
          ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b) =
        (if a = b then
            MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b) else 0) +
        (if a < b then
            MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b) else 0) +
        (if b < a then
            MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b) else 0) := by
    intro a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
  conv_lhs =>
    arg 2; ext a; arg 2; ext b; rw [hsplit a b]
  simp only [Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [sym2Quad, matCol, pow_two]
  · have hswap :
        (∑ a : Fin m, ∑ b : Fin m,
          if b < a then
            MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i a * M j b else 0) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if a < b then
            MvPolynomial.C (∑ i : Fin n, ∑ j : Fin n, if i < j then M i b * M j a else 0) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · ring
      · rfl
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [← add_mul, ← map_add, sym2Bilin_eq_sum_lt]
      congr 2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp [matCol]; ring
      · simp
    · simp

/-- Coefficient of `Y_a ^ 2` in `esym2SubstHom M` is `sym2Quad (matCol M a)`. -/
theorem coeff_sq_esym2SubstHom {F : Type} [CommRing F] {n m : Nat}
    (M : Matrix (Fin n) (Fin m) F) (a : Fin m) :
    (esym2SubstHom M).coeff (Finsupp.single a 2) = sym2Quad (matCol M a) := by
  rw [esym2SubstHom_eq_sum, coeff_add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have h1 :
      (∑ x : Fin m, (MvPolynomial.C (sym2Quad (matCol M x)) *
          (MvPolynomial.X x : MvPolynomial (Fin m) F) ^ 2).coeff (Finsupp.single a 2)) =
        sym2Quad (matCol M a) := by
    rw [Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro x _ hxa
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single x 2 ≠ Finsupp.single a 2 := by
        intro h
        have hv := congrArg (fun f : Fin m →₀ Nat => f x) h
        simp only [Finsupp.single_apply] at hv
        split_ifs at hv with h1 <;> first | exact hxa h1.symm | omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h2 :
      (∑ x : Fin m, (∑ y : Fin m,
        if x < y then
          MvPolynomial.C (sym2Bilin (matCol M x) (matCol M y)) *
            ((MvPolynomial.X x : MvPolynomial (Fin m) F) * MvPolynomial.X y)
        else 0).coeff (Finsupp.single a 2)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hxy
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single x 1 + Finsupp.single y 1 ≠ Finsupp.single a 2 := by
        intro h
        have hv := congrArg (fun f : Fin m →₀ Nat => f x) h
        have hxyne : y ≠ x := ne_of_gt hxy
        simp only [Finsupp.add_apply, Finsupp.single_apply] at hv
        split_ifs at hv with h1 h2 <;> first | exact hxyne h1 | omega
      simp [hne]
    · exact coeff_zero_apply _
  rw [h1, h2, add_zero]

/-- Coefficient of `Y_a * Y_b` (`a < b`) in `esym2SubstHom M` is
`sym2Bilin (matCol M a) (matCol M b)`. -/
theorem coeff_mul_esym2SubstHom {F : Type} [CommRing F] {n m : Nat}
    (M : Matrix (Fin n) (Fin m) F) {a b : Fin m} (hab : a < b) :
    (esym2SubstHom M).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      sym2Bilin (matCol M a) (matCol M b) := by
  rw [esym2SubstHom_eq_sum, coeff_add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have h1 :
      (∑ x : Fin m, (MvPolynomial.C (sym2Quad (matCol M x)) *
          (MvPolynomial.X x : MvPolynomial (Fin m) F) ^ 2).coeff
          (Finsupp.single a 1 + Finsupp.single b 1)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single x 2 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro h
      have hv := congrArg (fun f : Fin m →₀ Nat => f x) h
      have habne : a ≠ b := ne_of_lt hab
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hv
      split_ifs at hv with h1 h2
      · exact habne (h1.trans h2.symm)
      · omega
      · omega
    simp [hne]
  have h2 :
      (∑ x : Fin m, (∑ y : Fin m,
        if x < y then
          MvPolynomial.C (sym2Bilin (matCol M x) (matCol M y)) *
            ((MvPolynomial.X x : MvPolynomial (Fin m) F) * MvPolynomial.X y)
        else 0).coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
      sym2Bilin (matCol M a) (matCol M b) := by
    rw [Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
      · simp only [hab, ↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
      · intro y _ hyb
        split_ifs with hay
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single a 1 + Finsupp.single y 1 ≠
              Finsupp.single a 1 + Finsupp.single b 1 := by
            intro h
            have hv := congrArg (fun f : Fin m →₀ Nat => f y) h
            have hyne : a ≠ y := ne_of_lt hay
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hyne, hyb.symm] at hv
            omega
          simp [hne]
        · exact coeff_zero_apply _
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hxa
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hxy
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single x 1 + Finsupp.single y 1 ≠
            Finsupp.single a 1 + Finsupp.single b 1 := by
          intro h
          by_cases hxb : x = b
          · have hvy := congrArg (fun f : Fin m →₀ Nat => f y) h
            have hya : a ≠ y := ne_of_lt (hab.trans (hxb ▸ hxy))
            have hyb : b ≠ y := ne_of_lt (hxb ▸ hxy)
            have hxyne : x ≠ y := ne_of_lt hxy
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hxyne, hya, hyb] at hvy
            omega
          · have hv := congrArg (fun f : Fin m →₀ Nat => f x) h
            have hxyne : y ≠ x := ne_of_gt hxy
            have hax : a ≠ x := Ne.symm hxa
            have hbx : b ≠ x := Ne.symm hxb
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hxyne, hax, hbx] at hv
            omega
        simp [hne]
      · exact coeff_zero_apply _
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h1, h2, zero_add]

/-- Polynomial vanishing `esym2SubstHom M = 0` holds if and only if `sym2Quad` vanishes on every
column of `M` and `sym2Bilin` vanishes on every strict pair of columns of `M`. -/
theorem esym2SubstHom_eq_zero_iff {F : Type} [CommRing F] {n m : Nat}
    (M : Matrix (Fin n) (Fin m) F) :
    esym2SubstHom M = 0 ↔
      (∀ a : Fin m, sym2Quad (matCol M a) = 0) ∧
      (∀ a b : Fin m, a < b → sym2Bilin (matCol M a) (matCol M b) = 0) := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [← coeff_sq_esym2SubstHom M a, h, coeff_zero_apply]
    · rw [← coeff_mul_esym2SubstHom M hab, h, coeff_zero_apply]
  · rintro ⟨hq, hb⟩
    rw [esym2SubstHom_eq_sum]
    have h1 :
        (∑ a : Fin m, MvPolynomial.C (sym2Quad (matCol M a)) *
            (MvPolynomial.X a : MvPolynomial (Fin m) F) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hq a, map_zero, zero_mul]
    have h2 :
        (∑ a : Fin m, ∑ b : Fin m,
          if a < b then
            MvPolynomial.C (sym2Bilin (matCol M a) (matCol M b)) *
              ((MvPolynomial.X a : MvPolynomial (Fin m) F) * MvPolynomial.X b)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · rw [hb a b hab, map_zero, zero_mul]
      · rfl
    rw [h1, h2, add_zero]

/-- If every column of `M` belongs to an `IsSym2Isotropic` subspace `W`, then
`esym2SubstHom M = 0`. -/
theorem esym2SubstHom_eq_zero_of_isotropic {F : Type} [CommRing F] {n m : Nat}
    {W : Submodule F (Fin n → F)} (hW : IsSym2Isotropic W) (M : Matrix (Fin n) (Fin m) F)
    (hcol : ∀ a : Fin m, matCol M a ∈ W) :
    esym2SubstHom M = 0 :=
  (esym2SubstHom_eq_zero_iff M).mpr
    ⟨fun a => hW.1 _ (hcol a), fun a b _ => hW.2 _ (hcol a) _ (hcol b)⟩

/-- Conversely, if `esym2SubstHom M = 0`, then the column span of `M` is `IsSym2Isotropic`. -/
theorem isSym2Isotropic_span_cols_of_subst_zero {F : Type} [CommRing F] {n m : Nat}
    (M : Matrix (Fin n) (Fin m) F) (h0 : esym2SubstHom M = 0) :
    IsSym2Isotropic (Submodule.span F (Set.range (matCol M))) := by
  obtain ⟨hq, hb⟩ := (esym2SubstHom_eq_zero_iff M).mp h0
  have hball : ∀ a b : Fin m, sym2Bilin (matCol M a) (matCol M b) = 0 := by
    intro a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hb a b hlt
    · rw [sym2Bilin_self, hq a, mul_zero]
    · rw [sym2Bilin_comm, hb b a hgt]
  have hB : ∀ u ∈ Submodule.span F (Set.range (matCol M)),
      ∀ v ∈ Submodule.span F (Set.range (matCol M)), sym2Bilin u v = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, rfl⟩ v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩; exact hball a b
      · simp [sym2Bilin]
      · intro x y _ _ hx hy; rw [sym2Bilin_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [sym2Bilin_smul_right, hx, mul_zero]
    · intro v _; simp [sym2Bilin]
    · intro x y _ _ hx hy v hv; rw [sym2Bilin_add_left, hx v hv, hy v hv, add_zero]
    · intro c x _ hx v hv; rw [sym2Bilin_smul_left, hx v hv, mul_zero]
  refine ⟨fun u hu => ?_, hB⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, rfl⟩; exact hq a
  · exact sym2Quad_zero
  · intro x y hxmem hymem hx hy
    rw [sym2Quad_add, hx, hy, hB x hxmem y hymem, add_zero, add_zero]
  · intro c x _ hx
    rw [sym2Quad_smul, hx, mul_zero]

/-! ## Section 2: Formal `MvPolynomial` Affine Substitution (`Lemma 8`) -/

/-- Homogeneous linear functional `v ↦ ∑ i, L.coeffs i * v i` of an affine `LinearForm`. -/
def linearFormLinPart {F : Type} [CommSemiring F] {n : Nat} (L : LinearForm F n) :
    (Fin n → F) →ₗ[F] F where
  toFun v := ∑ i : Fin n, L.coeffs i * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Pointwise evaluation `L.const + linearFormLinPart L u` of an affine `LinearForm`. -/
def linearFormEvalAt {F : Type} [CommSemiring F] {n : Nat}
    (L : LinearForm F n) (u : Fin n → F) : F :=
  L.const + linearFormLinPart L u

/-- Formal affine polynomial substitution `X_i ↦ u₀ i + ∑ a, M i a * Y_a`. -/
noncomputable def affineSubst {F : Type} [CommSemiring F] {n m : Nat}
    (u₀ : Fin n → F) (M : Matrix (Fin n) (Fin m) F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i : Fin n =>
    MvPolynomial.C (u₀ i) + ∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a

/-- Effect of `affineSubst u₀ M` on a single `LinearForm L`. -/
theorem affineSubst_linearForm {F : Type} [CommSemiring F] {n m : Nat}
    (u₀ : Fin n → F) (M : Matrix (Fin n) (Fin m) F) (L : LinearForm F n) :
    affineSubst u₀ M L.toMvPoly =
      MvPolynomial.C (linearFormEvalAt L u₀) +
        ∑ a : Fin m, MvPolynomial.C (linearFormLinPart L (matCol M a)) * MvPolynomial.X a := by
  unfold affineSubst LinearForm.toMvPoly linearFormEvalAt linearFormLinPart matCol
  simp only [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one, map_sum, map_mul, MvPolynomial.aeval_X,
    LinearMap.coe_mk, AddHom.coe_mk]
  have h1 :
      (∑ i : Fin n, MvPolynomial.C (L.coeffs i) *
        (MvPolynomial.C (u₀ i) + ∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a)) =
      (∑ i : Fin n, MvPolynomial.C (L.coeffs i * u₀ i)) +
      (∑ i : Fin n, ∑ a : Fin m, MvPolynomial.C (L.coeffs i * M i a) * MvPolynomial.X a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, ← map_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← map_mul]
  rw [h1, ← add_assoc, ← map_sum, ← map_add]
  congr 1
  · rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => map_mul MvPolynomial.C _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]

/-- A product gate `G` is formally constant on the affine subspace `u₀ + W` if either every factor
has linear part vanishing on `W` (including empty gates), or some factor vanishes identically on
`u₀ + W`. -/
def GateConstOnAffine {F : Type} [CommSemiring F] {n : Nat}
    (u₀ : Fin n → F) (W : Submodule F (Fin n → F)) (G : Depth3ProdGate F n) : Prop :=
  (∀ L ∈ G.factors, W ≤ LinearMap.ker (linearFormLinPart L)) ∨
  (∃ L ∈ G.factors, W ≤ LinearMap.ker (linearFormLinPart L) ∧ linearFormEvalAt L u₀ = 0)

/-- `GateConstOnAffine` is preserved when passing to any smaller affine subspace
`(u₀', W')` with `W' ≤ W` and `u₀' - u₀ ∈ W`. -/
theorem gateConstOnAffine_mono {F : Type} [CommRing F] {n : Nat}
    {u₀ u₀' : Fin n → F} {W W' : Submodule F (Fin n → F)}
    (hW : W' ≤ W) (hu : u₀' - u₀ ∈ W) {G : Depth3ProdGate F n}
    (hG : GateConstOnAffine u₀ W G) :
    GateConstOnAffine u₀' W' G := by
  rcases hG with hall | ⟨L, hLmem, hLker, hLeval⟩
  · exact Or.inl fun L hL => hW.trans (hall L hL)
  · refine Or.inr ⟨L, hLmem, hW.trans hLker, ?_⟩
    have hdiff : linearFormLinPart L (u₀' - u₀) = 0 := hLker hu
    have heq : u₀' = u₀ + (u₀' - u₀) := by abel
    rw [linearFormEvalAt, heq, map_add, hdiff, add_zero]
    exact hLeval

/-- If `GateConstOnAffine u₀ W G` holds and all columns of `M` lie in `W`, then
`affineSubst u₀ M G.toMvPoly` is a constant polynomial `MvPolynomial.C c`. -/
theorem exists_const_affineSubst_gate {F : Type} [CommRing F] {n m : Nat}
    {u₀ : Fin n → F} {W : Submodule F (Fin n → F)} {G : Depth3ProdGate F n}
    (hG : GateConstOnAffine u₀ W G) (M : Matrix (Fin n) (Fin m) F)
    (hcol : ∀ a : Fin m, matCol M a ∈ W) :
    ∃ c : F, affineSubst u₀ M G.toMvPoly = MvPolynomial.C c := by
  have hfactor : ∀ L : LinearForm F n, W ≤ LinearMap.ker (linearFormLinPart L) →
      affineSubst u₀ M L.toMvPoly = MvPolynomial.C (linearFormEvalAt L u₀) := by
    intro L hker
    rw [affineSubst_linearForm]
    have h0 :
        (∑ a : Fin m, MvPolynomial.C (linearFormLinPart L (matCol M a)) * MvPolynomial.X a) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hv : linearFormLinPart L (matCol M a) = 0 := hker (hcol a)
        rw [hv, map_zero, zero_mul]
    rw [h0, add_zero]
  rcases hG with hall | ⟨L₀, hL₀mem, hL₀ker, hL₀eval⟩
  · refine ⟨G.coeff * (G.factors.map fun L => linearFormEvalAt L u₀).prod, ?_⟩
    unfold Depth3ProdGate.toMvPoly
    have hCeq : affineSubst u₀ M (MvPolynomial.C G.coeff) = MvPolynomial.C G.coeff := by
      unfold affineSubst
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [map_mul, hCeq, map_list_prod, List.map_map, map_mul]
    congr 1
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun L hL => hfactor L (hall L hL)
  · refine ⟨0, ?_⟩
    unfold Depth3ProdGate.toMvPoly
    rw [map_mul, map_list_prod, List.map_map]
    have hzeroMem : (0 : MvPolynomial (Fin m) F) ∈
        G.factors.map (⇑(affineSubst u₀ M) ∘ LinearForm.toMvPoly) := by
      refine List.mem_map.mpr ⟨L₀, hL₀mem, ?_⟩
      change affineSubst u₀ M L₀.toMvPoly = 0
      rw [hfactor L₀ hL₀ker, hL₀eval, map_zero]
    rw [List.prod_eq_zero hzeroMem, mul_zero, map_zero]

/-- Intersecting a finite-dimensional subspace `W` with the kernel of a single linear functional
reduces `Module.finrank` by at most `1`. -/
theorem finrank_le_finrank_inf_ker_add_one {F : Type} [Field F] {n : Nat}
    (W : Submodule F (Fin n → F)) (f : (Fin n → F) →ₗ[F] F) :
    Module.finrank F W ≤ Module.finrank F ↥(W ⊓ LinearMap.ker f) + 1 := by
  let g : W →ₗ[F] F := f.domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hrange : Module.finrank F (LinearMap.range g) ≤ 1 := by
    have h := Submodule.finrank_le (LinearMap.range g)
    simpa [Module.finrank_self] using h
  have hker : Module.finrank F (LinearMap.ker g) = Module.finrank F ↥(W ⊓ LinearMap.ker f) := by
    let e : LinearMap.ker g ≃ₗ[F] ↥(W ⊓ LinearMap.ker f) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [hker] at hrn
  omega

/-- Greedy gate-by-gate affine restriction: for any list of depth-3 product gates `gs`, there is an
affine subspace `(u₀, W)` with `n ≤ finrank F W + gs.length` on which every gate in `gs` satisfies
`GateConstOnAffine`. -/
theorem exists_affine_const_of_gates {F : Type} [Field F] {n : Nat}
    (gs : List (Depth3ProdGate F n)) :
    ∃ (u₀ : Fin n → F) (W : Submodule F (Fin n → F)),
      n ≤ Module.finrank F W + gs.length ∧
      ∀ G ∈ gs, GateConstOnAffine u₀ W G := by
  induction gs with
  | nil =>
      refine ⟨0, ⊤, ?_, fun G hG => absurd hG (List.not_mem_nil)⟩
      have htop : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
        rw [finrank_top, Module.finrank_pi_fintype]
        simp
      omega
  | cons G tl ih =>
      obtain ⟨u₀, W, hdim, htl⟩ := ih
      by_cases hall : ∀ L ∈ G.factors, W ≤ LinearMap.ker (linearFormLinPart L)
      · refine ⟨u₀, W, by simp only [List.length_cons]; omega, fun G' hG' => ?_⟩
        rcases List.mem_cons.mp hG' with rfl | hmem
        · exact Or.inl hall
        · exact htl G' hmem
      · push Not at hall
        obtain ⟨L, hLmem, hLnot⟩ := hall
        have hex : ∃ w₁ ∈ W, linearFormLinPart L w₁ ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hLnot fun w hw => hnone w hw
        obtain ⟨w₁, hw₁W, hw₁ne⟩ := hex
        let c : F := linearFormEvalAt L u₀ / linearFormLinPart L w₁
        let u₀' : Fin n → F := u₀ - c • w₁
        let W' : Submodule F (Fin n → F) := W ⊓ LinearMap.ker (linearFormLinPart L)
        have hW'le : W' ≤ W := inf_le_left
        have huDiff : u₀' - u₀ ∈ W := by
          have heq : u₀' - u₀ = (-c) • w₁ := by
            funext i; simp [u₀', sub_eq_add_neg]
          rw [heq]
          exact W.smul_mem (-c) hw₁W
        have hLeval' : linearFormEvalAt L u₀' = 0 := by
          unfold linearFormEvalAt
          dsimp only [u₀', c]
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₁ne]
          unfold linearFormEvalAt
          ring
        have hcodim : Module.finrank F W ≤ Module.finrank F W' + 1 :=
          finrank_le_finrank_inf_ker_add_one W (linearFormLinPart L)
        refine ⟨u₀', W', by simp only [List.length_cons]; omega, fun G' hG' => ?_⟩
        rcases List.mem_cons.mp hG' with rfl | hmem
        · exact Or.inr ⟨L, hLmem, inf_le_right, hLeval'⟩
        · exact gateConstOnAffine_mono hW'le huDiff (htl G' hmem)

/-- Exact degree decomposition of `affineSubst u₀ M (esym F n 2)`: constant term, linear term,
and homogeneous quadratic term `esym2SubstHom M`. -/
theorem affineSubst_esym_two {F : Type} [CommRing F] {n m : Nat}
    (u₀ : Fin n → F) (M : Matrix (Fin n) (Fin m) F) :
    affineSubst u₀ M (esym F n 2) =
      MvPolynomial.C (sym2Quad u₀) +
      (∑ a : Fin m, MvPolynomial.C (sym2Bilin u₀ (matCol M a)) * MvPolynomial.X a) +
      esym2SubstHom M := by
  unfold affineSubst esym2SubstHom
  rw [esym_two_eq_sum_lt, map_sum, map_sum]
  have hexp : ∀ i j : Fin n,
      (MvPolynomial.C (u₀ i) + ∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) *
      (MvPolynomial.C (u₀ j) + ∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) =
      MvPolynomial.C (u₀ i * u₀ j) +
      (∑ a : Fin m, MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a) +
      (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) *
        (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) := by
    intro i j
    rw [add_mul, mul_add, mul_add, ← map_mul]
    have hlin :
        MvPolynomial.C (u₀ i) * (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) +
        (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) * MvPolynomial.C (u₀ j) =
        ∑ a : Fin m, MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_add, map_mul, map_mul]
      ring
    calc
      MvPolynomial.C (u₀ i * u₀ j) +
          MvPolynomial.C (u₀ i) * (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) +
          ((∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) * MvPolynomial.C (u₀ j) +
            (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) *
              (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a))
          = MvPolynomial.C (u₀ i * u₀ j) +
            (MvPolynomial.C (u₀ i) * (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) +
              (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) * MvPolynomial.C (u₀ j)) +
            (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) *
              (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) := by ring
      _ = _ := by rw [hlin]
  have hL : ∀ i : Fin n,
      (MvPolynomial.aeval fun k : Fin n =>
          MvPolynomial.C (u₀ k) + ∑ a : Fin m, MvPolynomial.C (M k a) * MvPolynomial.X a)
        (∑ j : Fin n, if i < j then (MvPolynomial.X i : MvPolynomial (Fin n) F) *
          MvPolynomial.X j else 0) =
      (∑ j : Fin n, if i < j then MvPolynomial.C (u₀ i * u₀ j) else 0) +
      (∑ j : Fin n, if i < j then
          ∑ a : Fin m, MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a else 0) +
      (∑ j : Fin n, if i < j then
          (∑ a : Fin m, MvPolynomial.C (M i a) * MvPolynomial.X a) *
            (∑ a : Fin m, MvPolynomial.C (M j a) * MvPolynomial.X a) else 0) := by
    intro i
    rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hexp i j]
    · simp
  simp_rw [hL]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · unfold sym2Quad
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · have hcomm :
          (∑ i : Fin n, ∑ j : Fin n, if i < j then
              ∑ a : Fin m, MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a
            else (0 : MvPolynomial (Fin m) F)) =
          ∑ a : Fin m, MvPolynomial.C
            (∑ i : Fin n, ∑ j : Fin n, if i < j then u₀ i * M j a + u₀ j * M i a else 0) *
            MvPolynomial.X a := by
        have hif : ∀ i j : Fin n,
            (if i < j then
                ∑ a : Fin m, MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a
              else (0 : MvPolynomial (Fin m) F)) =
            ∑ a : Fin m, if i < j then
              MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a else 0 := by
          intro i j; split_ifs <;> simp
        simp_rw [hif]
        trans ∑ i : Fin n, ∑ a : Fin m, ∑ j : Fin n,
            if i < j then MvPolynomial.C (u₀ i * M j a + u₀ j * M i a) * MvPolynomial.X a else 0
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      rw [hcomm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sym2Bilin_eq_sum_lt]
      rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    · simp

/-- If `affineSubst u₀ M (esym F n 2)` is a constant polynomial `MvPolynomial.C c`, then
`esym2SubstHom M = 0`. -/
theorem esym2SubstHom_eq_zero_of_affineSubst_const {F : Type} [CommRing F] {n m : Nat}
    (u₀ : Fin n → F) (M : Matrix (Fin n) (Fin m) F) (c : F)
    (hconst : affineSubst u₀ M (esym F n 2) = MvPolynomial.C c) :
    esym2SubstHom M = 0 := by
  rw [affineSubst_esym_two] at hconst
  refine (esym2SubstHom_eq_zero_iff M).mpr ⟨fun a => ?_, fun a b hab => ?_⟩
  · have hcoeff := congrArg (fun p : MvPolynomial (Fin m) F => p.coeff (Finsupp.single a 2)) hconst
    rw [coeff_add_apply, coeff_add_apply, coeff_sq_esym2SubstHom] at hcoeff
    have hane0 : (0 : Fin m →₀ Nat) ≠ Finsupp.single a 2 := by
      intro h; have hv := congrArg (fun f : Fin m →₀ Nat => f a) h; simp at hv
    have hC1 : (MvPolynomial.C (sym2Quad u₀) : MvPolynomial (Fin m) F).coeff
        (Finsupp.single a 2) = 0 := by
      rw [MvPolynomial.coeff_C]; simp [hane0]
    have hC2 : (MvPolynomial.C c : MvPolynomial (Fin m) F).coeff (Finsupp.single a 2) = 0 := by
      rw [MvPolynomial.coeff_C]; simp [hane0]
    have hlin : (∑ x : Fin m, MvPolynomial.C (sym2Bilin u₀ (matCol M x)) *
        (MvPolynomial.X x : MvPolynomial (Fin m) F)).coeff (Finsupp.single a 2) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single x 1 ≠ Finsupp.single a 2 := by
        intro h
        have hv := congrArg (fun f : Fin m →₀ Nat => f x) h
        simp only [Finsupp.single_apply, ↓reduceIte] at hv
        split_ifs at hv
        omega
      simp [hne]
    rw [hC1, hC2, hlin, zero_add, zero_add] at hcoeff
    exact hcoeff
  · let μ : Fin m →₀ Nat := Finsupp.single a 1 + Finsupp.single b 1
    have hcoeff := congrArg (fun p : MvPolynomial (Fin m) F => p.coeff μ) hconst
    rw [coeff_add_apply, coeff_add_apply, coeff_mul_esym2SubstHom M hab] at hcoeff
    have hμne0 : (0 : Fin m →₀ Nat) ≠ μ := by
      intro h
      have hv := congrArg (fun f : Fin m →₀ Nat => f a) h
      have hba : b ≠ a := ne_of_gt hab
      simp only [μ, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply,
        ↓reduceIte, hba] at hv
      omega
    have hC1 : (MvPolynomial.C (sym2Quad u₀) : MvPolynomial (Fin m) F).coeff μ = 0 := by
      rw [MvPolynomial.coeff_C]; simp [hμne0]
    have hC2 : (MvPolynomial.C c : MvPolynomial (Fin m) F).coeff μ = 0 := by
      rw [MvPolynomial.coeff_C]; simp [hμne0]
    have hlin : (∑ x : Fin m, MvPolynomial.C (sym2Bilin u₀ (matCol M x)) *
        (MvPolynomial.X x : MvPolynomial (Fin m) F)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single x 1 ≠ μ := by
        intro h
        have habne : a ≠ b := ne_of_lt hab
        by_cases hxa : x = a
        · have hv := congrArg (fun f : Fin m →₀ Nat => f b) h
          have hxb : x ≠ b := hxa ▸ habne
          simp only [μ, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hxb, habne] at hv
          omega
        · have hv := congrArg (fun f : Fin m →₀ Nat => f a) h
          simp only [μ, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hxa, habne.symm] at hv
          omega
      simp [hne]
    rw [hC1, hC2, hlin, zero_add, zero_add] at hcoeff
    exact hcoeff

/-- **Coordinate-Free `Lemma 8` (`exists_sym2Isotropic_of_sigmaPiSigma`):**
Any unrestricted `SigmaPiSigma F n` circuit computing `esym F n 2` over an arbitrary field `F`
produces an `IsSym2Isotropic` subspace `W ≤ (Fin n → F)` with `n - C.size ≤ Module.finrank F W`. -/
theorem exists_sym2Isotropic_of_sigmaPiSigma {F : Type} [Field F] {n : Nat}
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) :
    ∃ W : Submodule F (Fin n → F), n - C.size ≤ Module.finrank F W ∧ IsSym2Isotropic W := by
  obtain ⟨u₀, W, hdim, hgates⟩ := exists_affine_const_of_gates C.gates
  have hconst_sum : ∀ (m : Nat) (M : Matrix (Fin n) (Fin m) F),
      (∀ a : Fin m, matCol M a ∈ W) →
      ∃ c : F, affineSubst u₀ M C.toMvPoly = MvPolynomial.C c := by
    intro m M hcol
    have hlist : ∀ gs : List (Depth3ProdGate F n),
        (∀ G ∈ gs, GateConstOnAffine u₀ W G) →
        ∃ c : F, affineSubst u₀ M (gs.map Depth3ProdGate.toMvPoly).sum = MvPolynomial.C c := by
      intro gs
      induction gs with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons G tl ih =>
          intro h
          obtain ⟨cG, hcG⟩ := exists_const_affineSubst_gate (h G (by simp)) M hcol
          obtain ⟨ctl, hctl⟩ := ih fun G' hG' => h G' (by simp [hG'])
          refine ⟨cG + ctl, ?_⟩
          simp only [List.map_cons, List.sum_cons, map_add, hcG, hctl]
    exact hlist C.gates hgates
  refine ⟨W, by unfold Depth3SPS.size; omega, fun u hu => ?_, fun u hu v hv => ?_⟩
  · let M : Matrix (Fin n) (Fin 1) F := fun i _ => u i
    have hcol : ∀ a : Fin 1, matCol M a ∈ W := fun _ => hu
    obtain ⟨c, hc⟩ := hconst_sum 1 M hcol
    rw [hC] at hc
    have h0 := esym2SubstHom_eq_zero_of_affineSubst_const u₀ M c hc
    exact ((esym2SubstHom_eq_zero_iff M).mp h0).1 0
  · let M : Matrix (Fin n) (Fin 2) F := fun i a => if a = 0 then u i else v i
    have hcol : ∀ a : Fin 2, matCol M a ∈ W := fun a => by
      fin_cases a
      · exact hu
      · exact hv
    obtain ⟨c, hc⟩ := hconst_sum 2 M hcol
    rw [hC] at hc
    have h0 := esym2SubstHom_eq_zero_of_affineSubst_const u₀ M c hc
    have hB := ((esym2SubstHom_eq_zero_iff M).mp h0).2 0 1 (by decide)
    have h0eq : matCol M 0 = u := by funext i; rfl
    have h1eq : matCol M 1 = v := by funext i; rfl
    rwa [h0eq, h1eq] at hB

/-- Block substitution matrix `blockSubstMat hmr L : Matrix (Fin n) (Fin m) F` whose top `m × m`
block is the identity matrix `I_m` and whose bottom `r × m` block is `L` (encoding
`X_0, ..., X_{m-1}, ℓ_0(X), ..., ℓ_{r-1}(X)` where `m + r = n`). -/
def blockSubstMat {F : Type} [CommSemiring F] {n m r : Nat} (hmr : m + r = n)
    (L : Matrix (Fin r) (Fin m) F) : Matrix (Fin n) (Fin m) F :=
  fun i j =>
    if h : i.val < m then
      if i.val = j.val then 1 else 0
    else
      L ⟨i.val - m, by omega⟩ j

/-- Formal polynomial `S^2_n(X_1, ..., X_m, ℓ_1, ..., ℓ_r)` obtained by substituting the identity
on the first `m` coordinates and the rows of `L : Matrix (Fin r) (Fin m) F` on the last `r`
coordinates into `esym F n 2`. -/
noncomputable def esym2SubstBlock {F : Type} [CommRing F] {n m r : Nat} (hmr : m + r = n)
    (L : Matrix (Fin r) (Fin m) F) : MvPolynomial (Fin m) F :=
  esym2SubstHom (blockSubstMat hmr L)

/-- Auxiliary helper: if a finite family of `m` rows in `F^n` is linearly independent, then there
is an embedding `ι : Fin m ↪ Fin n` whose selected `m × m` column submatrix is invertible. -/
private theorem exists_invertible_col_submatrix {F : Type} [Field F] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) F) (hlin : LinearIndependent F fun i : Fin m => A i) :
    ∃ ι : Fin m ↪ Fin n, IsUnit (Matrix.of fun i j : Fin m => A i (ι j)).det := by
  classical
  let col : Fin n → (Fin m → F) := fun j i => A i j
  have hspan : Submodule.span F (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range col))
    have hUne : U ≠ ⊥ := by
      intro hbot
      rw [hbot] at hU
      have htop : Submodule.span F (Set.range col) = ⊤ := by
        simpa using hU.sup_eq_top
      exact hne htop
    have hUpos : 0 < Module.finrank F U := by
      by_contra h0
      have h0' : Module.finrank F U = 0 := by omega
      exact hUne (Submodule.finrank_eq_zero.mp h0')
    let bU := Module.finBasis F U
    let i₀ : Fin (Module.finrank F U) := ⟨0, hUpos⟩
    let φ : U →ₗ[F] F := bU.coord i₀
    let p : (Fin m → F) →ₗ[F] U := U.projectionOnto (Submodule.span F (Set.range col)) hU.symm
    let ψ : (Fin m → F) →ₗ[F] F := φ.comp p
    let c : Fin m → F := fun i => ψ (Pi.single i 1)
    have hψ_eq : ∀ v : Fin m → F, ψ v = ∑ i : Fin m, c i * v i := by
      intro v
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : F) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hczero : ∀ j : Fin n, (∑ i : Fin m, c i • A i) j = 0 := by
      intro j
      have hmem : col j ∈ Submodule.span F (Set.range col) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hp0 : p (col j) = 0 :=
        Submodule.projectionOnto_apply_right (h := hU.symm) ⟨col j, hmem⟩
      have hψ0 : ψ (col j) = 0 := by simp [ψ, hp0]
      rw [hψ_eq (col j)] at hψ0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] using hψ0
    have hsum0 : ∑ i : Fin m, c i • A i = 0 := funext hczero
    have hc0 : ∀ i : Fin m, c i = 0 :=
      (Fintype.linearIndependent_iff.mp hlin) c hsum0
    have hψu : ψ (bU i₀).val = 0 := by
      rw [hψ_eq]
      exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_mul]
    have hpu : p (bU i₀).val = bU i₀ :=
      Submodule.projectionOnto_apply_left (h := hU.symm) (bU i₀)
    have hφ0 : φ (bU i₀) = 0 := by simpa [ψ, hpu] using hψu
    have hφ1 : φ (bU i₀) = 1 := by simp [φ, Module.Basis.coord_apply]
    rw [hφ1] at hφ0
    exact one_ne_zero hφ0
  obtain ⟨I, hIsub, hIspan, hIli⟩ :=
    exists_linearIndependent F (Set.range col)
  have hIspanTop : Submodule.span F I = ⊤ := hIspan.trans hspan
  have : Fintype I := Set.Finite.fintype (Set.Finite.subset (Set.finite_range col) hIsub)
  let b : Module.Basis I F (Fin m → F) := Module.Basis.mk hIli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hIspanTop])
  have hcardI : Fintype.card I = m := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank F (Fin m → F) = m := by
      rw [Module.finrank_pi_fintype]; simp
    omega
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  have hpick : ∀ k : Fin m, ∃ j : Fin n, col j = (eI k).val := fun k => hIsub (eI k).property
  choose f hf using hpick
  have hfinj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hcolEq : col (f k₁) = col (f k₂) := congrArg col hEq
    rw [hf k₁, hf k₂] at hcolEq
    exact eI.injective (Subtype.ext hcolEq)
  let ι : Fin m ↪ Fin n := ⟨f, hfinj⟩
  let P : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => A i (ι j)
  have hPcol : LinearIndependent F fun j : Fin m => fun i : Fin m => P i j := by
    have hcomp : (fun j : Fin m => fun i : Fin m => P i j) = fun j : Fin m => (eI j).val := by
      funext j i
      exact congrFun (hf j) i
    rw [hcomp]
    exact hIli.comp eI eI.injective
  have hPmul : Function.Injective P.mulVecLin := by
    intro x y hxy
    have h0 : P.mulVec (x - y) = 0 := by
      change P.mulVecLin (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hsum : ∑ j : Fin m, (x j - y j) • (fun i : Fin m => P i j) = 0 := by
      funext i
      have hi := congrFun h0 i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hi
    have hxy0 := Fintype.linearIndependent_iff.mp hPcol (fun j => x j - y j) hsum
    funext j
    exact sub_eq_zero.mp (hxy0 j)
  have hPsurj : Function.Surjective P.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hPmul
  let eP : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective P.mulVecLin ⟨hPmul, hPsurj⟩
  let Q : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' eP.symm.toLinearMap
  have hQP : Q * P = 1 := by
    ext i j
    have hmulVec : (Q * P).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec]
      have h1 : Q.mulVec (P.mulVec (Pi.single j 1)) = eP.symm (eP (Pi.single j 1)) := by
        change (Matrix.toLin' Q) (P.mulVecLin (Pi.single j 1)) = _
        dsimp only [Q]
        rw [Matrix.toLin'_toMatrix']
        rfl
      rw [h1, eP.symm_apply_apply]
    have hi := congrFun hmulVec i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  have hdetMul : Q.det * P.det = 1 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  exact ⟨ι, isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdetMul]; exact one_ne_zero))⟩

/-- **Coordinate-Eliminated `Lemma 8` (`lemma8_exists_homog_subst_zero`):**
For any `C : SigmaPiSigma F n` over a field `F` computing `esym F n 2` with `r = C.size ≤ n`,
there exist an `IsSym2Isotropic` subspace `W`, a coordinate permutation `σ : Equiv.Perm (Fin n)`,
and a matrix `L : Matrix (Fin r) (Fin (n - r)) F` (encoding `r` homogeneous linear forms in
`n - r` free variables) such that `n - C.size ≤ finrank F W`, every column of
`blockSubstMat (Nat.sub_add_cancel hr) L` lies in `permSubmodule σ W`, and
`S^2_n(X_1, ..., X_{n - r}, ℓ_1, ..., ℓ_r) = 0` in `MvPolynomial (Fin (n - r)) F`. -/
theorem lemma8_exists_homog_subst_zero {F : Type} [Field F] {n : Nat}
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) (hr : C.size ≤ n) :
    ∃ (W : Submodule F (Fin n → F)) (σ : Equiv.Perm (Fin n))
      (L : Matrix (Fin C.size) (Fin (n - C.size)) F),
      n - C.size ≤ Module.finrank F W ∧
      IsSym2Isotropic W ∧
      esym2SubstBlock (Nat.sub_add_cancel hr) L = 0 ∧
      ∀ j : Fin (n - C.size),
        matCol (blockSubstMat (Nat.sub_add_cancel hr) L) j ∈ permSubmodule σ W := by
  classical
  obtain ⟨W, hdim, hWiso⟩ := exists_sym2Isotropic_of_sigmaPiSigma C hC
  let m : Nat := n - C.size
  let r : Nat := C.size
  have hmr : m + r = n := Nat.sub_add_cancel hr
  let bW := Module.finBasis F W
  have hmd : m ≤ Module.finrank F W := hdim
  let A : Matrix (Fin m) (Fin n) F := fun i k => (bW ⟨i.val, lt_of_lt_of_le i.isLt hmd⟩).val k
  have hAlin : LinearIndependent F fun i : Fin m => A i := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsumW : (∑ i : Fin m, c i • bW ⟨i.val, lt_of_lt_of_le i.isLt hmd⟩) = 0 := by
      apply Subtype.ext
      funext k
      have hk := congrFun hc k
      simpa [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
        Submodule.coe_smul] using hk
    let g : Fin (Module.finrank F W) → F := fun j =>
      if h : j.val < m then c ⟨j.val, h⟩ else 0
    have hsumFull : ∑ j : Fin (Module.finrank F W), g j • bW j = 0 := by
      rw [← hsumW]
      have hsplit :
          (∑ j : Fin (Module.finrank F W), g j • bW j) =
            ∑ j ∈ (Finset.univ : Finset (Fin (Module.finrank F W))).filter
              (fun j => j.val < m), g j • bW j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjm : j.val < m
        · simp [hjm]
        · simp [g, hjm]
      rw [hsplit]
      symm
      refine Finset.sum_bij
        (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt hmd⟩ : Fin (Module.finrank F W)))
        ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro j hj
        have hjm : j.val < m := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; simp [g]
    have hg0 := Fintype.linearIndependent_iff.mp bW.linearIndependent g hsumFull
    intro i
    have hi := hg0 ⟨i.val, lt_of_lt_of_le i.isLt hmd⟩
    simpa [g, i.isLt] using hi
  obtain ⟨ι, hPunit⟩ := exists_invertible_col_submatrix A hAlin
  let S : Finset (Fin n) := Finset.univ.image ι
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]
  have hScompl : Fintype.card {x : Fin n // x ∉ S} = r := by
    have h1 : Fintype.card {x : Fin n // x ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
      have hsub : Fintype.card {x : Fin n // x ∈ S} = S.card := Fintype.card_coe S
      rw [hsub]
    rw [h1, Finset.card_compl, Fintype.card_fin, hScard]
    omega
  let eRest : Fin r ≃ {x : Fin n // x ∉ S} := (Fintype.equivFinOfCardEq hScompl).symm
  let eSum : Fin m ⊕ Fin r ≃ Fin n :=
    { toFun := Sum.elim ι (fun t => (eRest t).val)
      invFun := fun x =>
        if h : x ∈ S then
          Sum.inl (Classical.choose (Finset.mem_image.mp h))
        else
          Sum.inr (eRest.symm ⟨x, h⟩)
      left_inv := fun s => by
        cases s with
        | inl j =>
            have hmem : ι j ∈ S := Finset.mem_image_of_mem ι (Finset.mem_univ j)
            simp only [Sum.elim_inl, hmem, ↓reduceDIte]
            congr 1
            exact ι.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        | inr t =>
            have hnot : (eRest t).val ∉ S := (eRest t).property
            simp [hnot]
      right_inv := fun x => by
        by_cases h : x ∈ S
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · simp [h] }
  let σ : Equiv.Perm (Fin n) := (finCongr hmr).symm.trans (finSumFinEquiv.symm.trans eSum)
  have hσ_left : ∀ j : Fin m, σ ⟨j.val, by omega⟩ = ι j := by
    intro j
    change eSum (finSumFinEquiv.symm ⟨j.val, by omega⟩) = ι j
    have hcast : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (m + r)) = Sum.inl j := by
      apply finSumFinEquiv.injective
      simp [Fin.ext_iff]
    rw [hcast]
    rfl
  let P : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => A i (ι j)
  let A' : Matrix (Fin m) (Fin n) F := Matrix.of fun i k => A i (σ k)
  let R : Matrix (Fin m) (Fin n) F := P⁻¹ * A'
  let L : Matrix (Fin r) (Fin m) F := fun t j => R j ⟨m + t.val, by omega⟩
  have hR_left : ∀ (j i : Fin m), R j ⟨i.val, by omega⟩ = if i.val = j.val then 1 else 0 := by
    intro j i
    have hmul : (P⁻¹ * P) j i = (1 : Matrix (Fin m) (Fin m) F) j i := by
      rw [Matrix.nonsing_inv_mul P hPunit]
    have hEq : R j ⟨i.val, by omega⟩ = (P⁻¹ * P) j i := by
      change (P⁻¹ * A') j ⟨i.val, by omega⟩ = (P⁻¹ * P) j i
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [A', P, Matrix.of_apply, hσ_left]
    rw [hEq, hmul, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hne1 : i.val ≠ j.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne1]
  have hcolW : ∀ j : Fin m, matCol (blockSubstMat hmr L) j ∈ permSubmodule σ W := by
    intro j
    have heq : matCol (blockSubstMat hmr L) j =
        (∑ a : Fin m, P⁻¹ j a • (bW ⟨a.val, lt_of_lt_of_le a.isLt hmd⟩).val) ∘ σ := by
      funext k
      simp only [matCol, blockSubstMat, Function.comp_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hk : k.val < m
      · simp only [hk, ↓reduceDIte]
        have h1 := hR_left j ⟨k.val, hk⟩
        have hk' : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
        rw [hk'] at h1
        rw [← h1]
        change (P⁻¹ * A') j k = _
        rw [Matrix.mul_apply]
        rfl
      · simp only [hk, ↓reduceDIte]
        dsimp only [L]
        have hklt : k.val < n := k.isLt
        have hk' : (⟨m + (k.val - m), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hk']
        change (P⁻¹ * A') j k = _
        rw [Matrix.mul_apply]
        rfl
    rw [heq]
    refine comp_perm_mem_permSubmodule σ ?_
    exact W.sum_mem fun a _ => W.smul_mem _ (bW ⟨a.val, lt_of_lt_of_le a.isLt hmd⟩).property
  have hzero : esym2SubstBlock hmr L = 0 :=
    esym2SubstHom_eq_zero_of_isotropic (isSym2Isotropic_permSubmodule σ hWiso)
      (blockSubstMat hmr L) hcolW
  exact ⟨W, σ, L, hdim, hWiso, hzero, hcolW⟩

/-- Clean statement of `Lemma 8` Eq `(13)`: if `C : SigmaPiSigma F n` computes `esym F n 2` with
`r = C.size ≤ n`, then there exist `r` homogeneous linear forms (encoded by
`L : Matrix (Fin r) (Fin (n - r)) F`) such that
`S^2_n(X_1, ..., X_{n - r}, ℓ_1, ..., ℓ_r) = 0`. -/
theorem lemma8_exists_subst_matrix {F : Type} [Field F] {n : Nat}
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) (hr : C.size ≤ n) :
    ∃ L : Matrix (Fin C.size) (Fin (n - C.size)) F,
      esym2SubstBlock (Nat.sub_add_cancel hr) L = 0 := by
  obtain ⟨_, _, L, _, _, h0, _⟩ := lemma8_exists_homog_subst_zero C hC hr
  exact ⟨L, h0⟩

/-! ## Section 3: Equations `(15)–(19)` & `n = 5, r = 2` Range-Correction Negative Control -/

/-- Strictly upper-triangular all-ones matrix `U_r` (`(U_r)_{a, b} = 1` iff `a < b`). -/
def upperTriMat (F : Type) [Zero F] [One F] (r : Nat) : Matrix (Fin r) (Fin r) F :=
  fun a b => if a < b then 1 else 0

/-- All-ones `r × r` matrix `J_r`. -/
def allOnesMat (F : Type) [One F] (r : Nat) : Matrix (Fin r) (Fin r) F :=
  fun _ _ => 1

/-- All-ones vector `1_r : Fin r → F`. -/
def allOnesVec (F : Type) [One F] (r : Nat) : Fin r → F :=
  fun _ => 1

/-- Matrix quadratic form `y^T U_r y` equals `sym2Quad y`. -/
theorem dotProduct_upperTriMat_eq_sym2Quad {F : Type} [CommSemiring F] {r : Nat} (y : Fin r → F) :
    dotProduct y ((upperTriMat F r).mulVec y) = sym2Quad y := by
  unfold dotProduct Matrix.mulVec upperTriMat sym2Quad
  refine Finset.sum_congr rfl fun i _ => ?_
  change y i * (∑ j : Fin r, (if i < j then (1 : F) else 0) * y j) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Matrix bilinear form `y_i^T (J_r - I_r) y_j` equals `sym2Bilin y_i y_j`. -/
theorem dotProduct_allOnes_sub_one_eq_sym2Bilin {F : Type} [CommRing F] {r : Nat}
    (x y : Fin r → F) :
    dotProduct x (((allOnesMat F r) - (1 : Matrix (Fin r) (Fin r) F)).mulVec y) =
      sym2Bilin x y := by
  unfold dotProduct Matrix.mulVec sym2Bilin coordSum dotProd
  rw [Finset.sum_mul]
  change (∑ i : Fin r, x i *
      ∑ j : Fin r, ((allOnesMat F r - (1 : Matrix (Fin r) (Fin r) F)) i j) * y j) =
    (∑ i : Fin r, x i * ∑ j : Fin r, y j) - ∑ i : Fin r, x i * y i
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow :
      (∑ j : Fin r, ((allOnesMat F r - (1 : Matrix (Fin r) (Fin r) F)) i j) * y j) =
        (∑ j : Fin r, y j) - y i := by
    have hsub : ∀ j : Fin r,
        ((allOnesMat F r - (1 : Matrix (Fin r) (Fin r) F)) i j) * y j =
          y j - (if i = j then y j else 0) := by
      intro j
      simp only [Matrix.sub_apply, allOnesMat, Matrix.one_apply]
      split_ifs <;> ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    simp
  rw [hrow, mul_sub]

/-- Helper splitting a sum over `Fin n` into `Fin m` and `Fin r` when `m + r = n`. -/
private theorem sum_fin_split {F : Type} [AddCommMonoid F] {n m r : Nat}
    (hmr : m + r = n) (f : Fin n → F) :
    (∑ k : Fin n, f k) =
      (∑ i : Fin m, f ⟨i.val, by omega⟩) + (∑ t : Fin r, f ⟨m + t.val, by omega⟩) := by
  have h1 := Equiv.sum_comp (finCongr hmr) f
  rw [← h1]
  have h2 := Equiv.sum_comp finSumFinEquiv (fun i : Fin (m + r) => f (finCongr hmr i))
  rw [← h2, Fintype.sum_sum_type]
  rfl

/-- Exact `sym2Quad` formula on a column `j : Fin m` of `blockSubstMat hmr L` (Equations `(15)`
and `(17)`): `sym2Quad (col j) = coordSum (matCol L j) + sym2Quad (matCol L j)`. -/
theorem sym2Quad_blockSubstMat_col {F : Type} [CommRing F] {n m r : Nat}
    (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F) (j : Fin m) :
    sym2Quad (matCol (blockSubstMat hmr L) j) =
      coordSum (matCol L j) + sym2Quad (matCol L j) := by
  let v := matCol (blockSubstMat hmr L) j
  let y := matCol L j
  have hv_lt : ∀ i : Fin m, v ⟨i.val, by omega⟩ = if i = j then 1 else 0 := by
    intro i
    change blockSubstMat hmr L ⟨i.val, by omega⟩ j = _
    unfold blockSubstMat
    simp only [i.isLt, ↓reduceDIte]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  have hv_ge : ∀ t : Fin r, v ⟨m + t.val, by omega⟩ = y t := by
    intro t
    change blockSubstMat hmr L ⟨m + t.val, by omega⟩ j = L t j
    unfold blockSubstMat
    have hnot : ¬ m + t.val < m := by omega
    simp only [hnot, ↓reduceDIte]
    have ht : (⟨m + t.val - m, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    rw [ht]
  unfold sym2Quad
  change (∑ a : Fin n, ∑ b : Fin n, if a < b then v a * v b else 0) = _
  rw [sum_fin_split hmr]
  have htop :
      (∑ i : Fin m, ∑ b : Fin n, if (⟨i.val, by omega⟩ : Fin n) < b then
          v ⟨i.val, by omega⟩ * v b else 0) = coordSum y := by
    rw [Finset.sum_eq_single j]
    · rw [sum_fin_split hmr]
      have h1 :
          (∑ i' : Fin m, if (⟨j.val, by omega⟩ : Fin n) < ⟨i'.val, by omega⟩ then
              v ⟨j.val, by omega⟩ * v ⟨i'.val, by omega⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i' _ => ?_
        split_ifs with hlt
        · have hne : i' ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
          rw [hv_lt i']; simp [hne]
        · rfl
      have h2 :
          (∑ t : Fin r, if (⟨j.val, by omega⟩ : Fin n) < ⟨m + t.val, by omega⟩ then
              v ⟨j.val, by omega⟩ * v ⟨m + t.val, by omega⟩ else 0) = coordSum y := by
        unfold coordSum
        refine Finset.sum_congr rfl fun t _ => ?_
        have hlt : (⟨j.val, by omega⟩ : Fin n) < ⟨m + t.val, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        simp only [hlt, ↓reduceIte, hv_lt j, one_mul, hv_ge t]
      rw [h1, h2, zero_add]
    · intro i _ hij
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs
      · rw [hv_lt i]; simp [hij]
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  have hbot :
      (∑ t : Fin r, ∑ b : Fin n, if (⟨m + t.val, by omega⟩ : Fin n) < b then
          v ⟨m + t.val, by omega⟩ * v b else 0) =
        ∑ t : Fin r, ∑ t' : Fin r, if t < t' then y t * y t' else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sum_fin_split hmr]
    have h1 :
        (∑ i : Fin m, if (⟨m + t.val, by omega⟩ : Fin n) < ⟨i.val, by omega⟩ then
            v ⟨m + t.val, by omega⟩ * v ⟨i.val, by omega⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (⟨m + t.val, by omega⟩ : Fin n) < ⟨i.val, by omega⟩ := by
        intro h; have := Fin.mk_lt_mk.mp h; omega
      simp [hnot]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hiff : (⟨m + t.val, by omega⟩ : Fin n) < ⟨m + t'.val, by omega⟩ ↔ t < t' := by
      constructor
      · intro h; exact Fin.mk_lt_mk.mp (by simpa [Fin.mk_lt_mk] using h)
      · intro h; exact Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp h; omega)
    by_cases h : t < t'
    · simp [h, hiff.mpr h, hv_ge t, hv_ge t']
    · simp [h, mt hiff.mp h]
  rw [htop, hbot]

/-- Exact `sym2Bilin` formula on distinct columns `i ≠ j : Fin m` of `blockSubstMat hmr L`
(Equations `(16)` and `(18)`):
`sym2Bilin (col i) (col j) = 1 + coordSum y_i + coordSum y_j + sym2Bilin y_i y_j`. -/
theorem sym2Bilin_blockSubstMat_cols {F : Type} [CommRing F] {n m r : Nat}
    (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F) {i j : Fin m} (hij : i ≠ j) :
    sym2Bilin (matCol (blockSubstMat hmr L) i) (matCol (blockSubstMat hmr L) j) =
      1 + coordSum (matCol L i) + coordSum (matCol L j) +
        sym2Bilin (matCol L i) (matCol L j) := by
  have hv_lt : ∀ (c a : Fin m),
      matCol (blockSubstMat hmr L) c ⟨a.val, by omega⟩ = if a = c then 1 else 0 := by
    intro c a
    change blockSubstMat hmr L ⟨a.val, by omega⟩ c = _
    unfold blockSubstMat
    simp only [a.isLt, ↓reduceDIte]
    by_cases h : a = c
    · subst h; simp
    · have hne : a.val ≠ c.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  have hv_ge : ∀ (c : Fin m) (t : Fin r),
      matCol (blockSubstMat hmr L) c ⟨m + t.val, by omega⟩ = matCol L c t := by
    intro c t
    change blockSubstMat hmr L ⟨m + t.val, by omega⟩ c = L t c
    unfold blockSubstMat
    have hnot : ¬ m + t.val < m := by omega
    simp only [hnot, ↓reduceDIte]
    have ht : (⟨m + t.val - m, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
    rw [ht]
  have hsi : coordSum (matCol (blockSubstMat hmr L) i) = 1 + coordSum (matCol L i) := by
    unfold coordSum
    rw [sum_fin_split hmr]
    have h1 : (∑ a : Fin m, matCol (blockSubstMat hmr L) i ⟨a.val, by omega⟩) = 1 := by
      simp_rw [hv_lt i]
      simp
    have h2 : (∑ t : Fin r, matCol (blockSubstMat hmr L) i ⟨m + t.val, by omega⟩) =
        ∑ t : Fin r, matCol L i t :=
      Finset.sum_congr rfl fun t _ => hv_ge i t
    rw [h1, h2]
  have hsj : coordSum (matCol (blockSubstMat hmr L) j) = 1 + coordSum (matCol L j) := by
    unfold coordSum
    rw [sum_fin_split hmr]
    have h1 : (∑ a : Fin m, matCol (blockSubstMat hmr L) j ⟨a.val, by omega⟩) = 1 := by
      simp_rw [hv_lt j]
      simp
    have h2 : (∑ t : Fin r, matCol (blockSubstMat hmr L) j ⟨m + t.val, by omega⟩) =
        ∑ t : Fin r, matCol L j t :=
      Finset.sum_congr rfl fun t _ => hv_ge j t
    rw [h1, h2]
  have hdot :
      dotProd (matCol (blockSubstMat hmr L) i) (matCol (blockSubstMat hmr L) j) =
        dotProd (matCol L i) (matCol L j) := by
    unfold dotProd
    rw [sum_fin_split hmr]
    have h1 :
        (∑ a : Fin m, matCol (blockSubstMat hmr L) i ⟨a.val, by omega⟩ *
            matCol (blockSubstMat hmr L) j ⟨a.val, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hv_lt i a, hv_lt j a]
      split_ifs with ha1 ha2
      · exfalso; exact hij (ha1.symm.trans ha2)
      · simp
      · simp
      · simp
    have h2 :
        (∑ t : Fin r, matCol (blockSubstMat hmr L) i ⟨m + t.val, by omega⟩ *
            matCol (blockSubstMat hmr L) j ⟨m + t.val, by omega⟩) =
          ∑ t : Fin r, matCol L i t * matCol L j t :=
      Finset.sum_congr rfl fun t _ => by rw [hv_ge i t, hv_ge j t]
    rw [h1, h2, zero_add]
  unfold sym2Bilin
  rw [hsi, hsj, hdot]
  ring

/-- **Repaired Equations `(15)–(18)` Characterization (`esym2SubstBlock_eq_zero_iff`):**
Over every commutative ring `F`, `S^2_n(X_1, ..., X_m, ℓ_1, ..., ℓ_r) = 0` (`m + r = n`,
`m = n - r`) holds if and only if Equations `(15)/(17)` hold across ALL `j : Fin m`
(`1 ≤ j ≤ n - r`, repairing the printed `1 ≤ j ≤ r` typo) and Equations `(16)/(18)` hold across
all `i < j : Fin m`. -/
theorem esym2SubstBlock_eq_zero_iff {F : Type} [CommRing F] {n m r : Nat}
    (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F) :
    esym2SubstBlock hmr L = 0 ↔
      (∀ j : Fin m,
        dotProduct (allOnesVec F r) (matCol L j) +
          dotProduct (matCol L j) ((upperTriMat F r).mulVec (matCol L j)) = 0) ∧
      (∀ i j : Fin m, i < j →
        1 + dotProduct (allOnesVec F r) (matCol L i) +
          dotProduct (allOnesVec F r) (matCol L j) +
          dotProduct (matCol L i)
            (((allOnesMat F r) - (1 : Matrix (Fin r) (Fin r) F)).mulVec (matCol L j)) = 0) := by
  unfold esym2SubstBlock
  rw [esym2SubstHom_eq_zero_iff]
  have hone : ∀ y : Fin r → F, dotProduct (allOnesVec F r) y = coordSum y := by
    intro y; simp [dotProduct, allOnesVec, coordSum]
  constructor
  · rintro ⟨hq, hb⟩
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · rw [hone, dotProduct_upperTriMat_eq_sym2Quad, ← sym2Quad_blockSubstMat_col hmr L j]
      exact hq j
    · rw [hone, hone, dotProduct_allOnes_sub_one_eq_sym2Bilin,
        ← sym2Bilin_blockSubstMat_cols hmr L (ne_of_lt hij)]
      exact hb i j hij
  · rintro ⟨h17, h18⟩
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · rw [sym2Quad_blockSubstMat_col hmr L j, ← hone, ← dotProduct_upperTriMat_eq_sym2Quad]
      exact h17 j
    · rw [sym2Bilin_blockSubstMat_cols hmr L (ne_of_lt hij), ← hone, ← hone,
        ← dotProduct_allOnes_sub_one_eq_sym2Bilin]
      exact h18 i j hij

/-- **Equation `(19)` (Characteristic `≠ 2`):**
When `esym2SubstBlock hmr L = 0`, every column `y_j = matCol L j` (`j : Fin m`, `m = n - r`)
satisfies `2 * 1_r^T y_j + y_j^T (J_r - I_r) y_j = 0`. -/
theorem eq19_of_esym2SubstBlock_eq_zero {F : Type} [CommRing F] {n m r : Nat}
    (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F) (h0 : esym2SubstBlock hmr L = 0)
    (j : Fin m) :
    2 * dotProduct (allOnesVec F r) (matCol L j) +
      dotProduct (matCol L j)
        (((allOnesMat F r) - (1 : Matrix (Fin r) (Fin r) F)).mulVec (matCol L j)) = 0 := by
  have h17 := ((esym2SubstBlock_eq_zero_iff hmr L).mp h0).1 j
  rw [dotProduct_upperTriMat_eq_sym2Quad] at h17
  rw [dotProduct_allOnes_sub_one_eq_sym2Bilin, sym2Bilin_self]
  have h2 := congrArg (fun t : F => 2 * t) h17
  simpa [mul_add] using h2

/-- Explicit `2 × 3` witness matrix over `ℚ` (`n = 5, r = 2, n - r = 3 > r`) for the Equation
`(15)` index-range negative control: columns `0` and `1` (`< r`) satisfy Equation `(15)`, while
column `2` (`< n - r`) violates it. -/
def eq15RangeWitnessMat : Matrix (Fin 2) (Fin 3) ℚ :=
  fun k j =>
    match k, j with
    | 0, 0 => 0
    | 1, 0 => 0
    | 0, 1 => -2
    | 1, 1 => -2
    | 0, 2 => 1
    | 1, 2 => 0

/-- **Negative Control for the Equation `(15)` Printed Range (`n = 5, r = 2`):**
At `n = 5, r = 2` (`n - r = 3 > 2 = r`), `eq15RangeWitnessMat` satisfies Equation `(15)` on every
column index `j < r` (`j ∈ {0, 1}`), yet violates Equation `(15)` at column `j = 2 < n - r` (with
residual `1 ≠ 0`) and yields `esym2SubstBlock (by decide : 3 + 2 = 5) eq15RangeWitnessMat ≠ 0`.
This proves that restricting Equation `(15)` to `1 ≤ j ≤ r` instead of `1 ≤ j ≤ n - r` is
strictly insufficient. -/
theorem eq15_printed_range_refutation_n5_r2 :
    (∀ j : Fin 2,
      dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩) +
        dotProduct (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)
          ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)) = 0) ∧
    (dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat 2) +
      dotProduct (matCol eq15RangeWitnessMat 2)
        ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat 2)) = 1) ∧
    esym2SubstBlock (n := 5) (m := 3) (r := 2) (by decide) eq15RangeWitnessMat ≠ 0 := by
  have h01 : ∀ j : Fin 2,
      dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩) +
        dotProduct (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)
          ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat ⟨j.val, by omega⟩)) = 0 := by
    intro j
    fin_cases j
    · simp [dotProduct, Matrix.mulVec, allOnesVec, upperTriMat, matCol, eq15RangeWitnessMat,
        Fin.sum_univ_two]
    · simp [dotProduct, Matrix.mulVec, allOnesVec, upperTriMat, matCol, eq15RangeWitnessMat,
        Fin.sum_univ_two]
      norm_num
  have h2 :
      dotProduct (allOnesVec ℚ 2) (matCol eq15RangeWitnessMat 2) +
        dotProduct (matCol eq15RangeWitnessMat 2)
          ((upperTriMat ℚ 2).mulVec (matCol eq15RangeWitnessMat 2)) = 1 := by
    simp [dotProduct, Matrix.mulVec, allOnesVec, upperTriMat, matCol, eq15RangeWitnessMat,
      Fin.sum_univ_two]
  refine ⟨h01, h2, fun hzero => ?_⟩
  have h20 := ((esym2SubstBlock_eq_zero_iff (n := 5) (m := 3) (r := 2) (by decide)
    eq15RangeWitnessMat).mp hzero).1 2
  rw [h2] at h20
  exact one_ne_zero h20

/-! ## Section 4: Universal Isotropic Subspace Inclusion `W ≤ (W ∩ ker s)^⊥` -/

/-- Dot-product orthogonal complement `U^⊥ = { v ∈ F^n | ∀ u ∈ U, u · v = 0 }`. -/
def dotOrth {F : Type} [CommSemiring F] {n : Nat} (U : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := { v | ∀ u ∈ U, dotProd u v = 0 }
  add_mem' {x y} hx hy u hu := by rw [dotProd_add_right, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := dotProd_zero_right u
  smul_mem' c {x} hx u hu := by rw [dotProd_smul_right, hx u hu, mul_zero]

/-- Membership characterization for `dotOrth U`. -/
@[simp] theorem mem_dotOrth {F : Type} [CommSemiring F] {n : Nat}
    (U : Submodule F (Fin n → F)) (v : Fin n → F) :
    v ∈ dotOrth U ↔ ∀ u ∈ U, dotProd u v = 0 := Iff.rfl

/-- Restriction map `v ↦ (u ↦ u · v)` from `F^n` to the dual `U →ₗ[F] F`, whose kernel is
`dotOrth U`. -/
def dotRestrict {F : Type} [CommSemiring F] {n : Nat} (U : Submodule F (Fin n → F)) :
    (Fin n → F) →ₗ[F] (U →ₗ[F] F) where
  toFun v :=
    { toFun := fun u => dotProd u.val v
      map_add' := fun x y => dotProd_add_left x.val y.val v
      map_smul' := fun c x => by simp [dotProd_smul_left] }
  map_add' x y := by ext u; exact dotProd_add_right u.val x y
  map_smul' c x := by ext u; simp [dotProd_smul_right]

/-- Kernel of `dotRestrict U` equals `dotOrth U`. -/
theorem ker_dotRestrict {F : Type} [CommSemiring F] {n : Nat} (U : Submodule F (Fin n → F)) :
    LinearMap.ker (dotRestrict U) = dotOrth U := by
  ext v
  simp only [LinearMap.mem_ker, mem_dotOrth]
  constructor
  · intro h u hu
    have hu' := congrArg (fun f : U →ₗ[F] F => f ⟨u, hu⟩) h
    simpa [dotRestrict] using hu'
  · intro h
    ext ⟨u, hu⟩
    exact h u hu

/-- Exact dot-product orthogonality dimension identity `finrank F U + finrank F (dotOrth U) = n`
over EVERY field `F` (characteristic-free). -/
theorem finrank_add_finrank_dotOrth {F : Type} [Field F] {n : Nat}
    (U : Submodule F (Fin n → F)) :
    Module.finrank F U + Module.finrank F (dotOrth U) = n := by
  have hsurj : Function.Surjective (dotRestrict U) := by
    intro φ
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    let P : (Fin n → F) →ₗ[F] U := U.projectionOnto V hUV
    let v : Fin n → F := fun i => φ (P (Pi.single i 1))
    refine ⟨v, ?_⟩
    ext ⟨u, hu⟩
    change dotProd u v = φ ⟨u, hu⟩
    have hu_exp : u = ∑ i : Fin n, u i • Pi.single i (1 : F) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hP : P u = ⟨u, hu⟩ := Submodule.projectionOnto_apply_left (h := hUV) ⟨u, hu⟩
    calc
      dotProd u v = ∑ i : Fin n, u i * φ (P (Pi.single i 1)) := rfl
      _ = φ (P (∑ i : Fin n, u i • Pi.single i (1 : F))) := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul, smul_eq_mul]
      _ = φ ⟨u, hu⟩ := by rw [← hu_exp, hP]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotRestrict U)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ker_dotRestrict] at hrn
  have hdom : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_pi_fintype]; simp
  have hdual : Module.finrank F (U →ₗ[F] F) = Module.finrank F U := by
    let bU := Module.finBasis F U
    have hcard := Module.finrank_eq_card_basis bU.dualBasis
    simp [hcard]
  rw [hdom, hdual] at hrn
  exact hrn

/-- **Universal Isotropic Inclusion (`sym2Isotropic_le_dotOrth_ker`):**
Over EVERY field `F`, every `IsSym2Isotropic` subspace `W ≤ (Fin n → F)` satisfies
`W ≤ (W ∩ ker coordSumLin)^⊥` under the standard dot product. -/
theorem sym2Isotropic_le_dotOrth_ker {F : Type} [CommRing F] {n : Nat}
    {W : Submodule F (Fin n → F)} (hW : IsSym2Isotropic W) :
    W ≤ dotOrth (W ⊓ LinearMap.ker (coordSumLin F n)) := by
  intro w hw u hu
  have hB : sym2Bilin u w = 0 := hW.2 u hu.1 w hw
  have hs : coordSum u = 0 := hu.2
  unfold sym2Bilin at hB
  rw [hs, zero_mul, zero_sub, neg_eq_zero] at hB
  exact hB

/-- Universal dimension inequality `2 * Module.finrank F W ≤ n + 1` for every `IsSym2Isotropic`
subspace `W ≤ (Fin n → F)` over ANY field `F`. -/
theorem two_mul_finrank_le_succ_of_sym2Isotropic {F : Type} [Field F] {n : Nat}
    {W : Submodule F (Fin n → F)} (hW : IsSym2Isotropic W) :
    2 * Module.finrank F W ≤ n + 1 := by
  let W₀ : Submodule F (Fin n → F) := W ⊓ LinearMap.ker (coordSumLin F n)
  have h1 : Module.finrank F W ≤ Module.finrank F W₀ + 1 :=
    finrank_le_finrank_inf_ker_add_one W (coordSumLin F n)
  have h2 : Module.finrank F W ≤ Module.finrank F (dotOrth W₀) :=
    Submodule.finrank_mono (sym2Isotropic_le_dotOrth_ker hW)
  have h3 : Module.finrank F W₀ + Module.finrank F (dotOrth W₀) = n :=
    finrank_add_finrank_dotOrth W₀
  omega

/-! ## Section 5: Ordered Fields Exact Bound (`Theorem 8`: `n - 1`) & Matching Circuit -/

/-- Over any ordered field, `dotProd u u = 0` implies `u = 0`. -/
theorem eq_zero_of_dotProd_self_eq_zero {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : Nat} {u : Fin n → F} (h : dotProd u u = 0) :
    u = 0 := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : F) ≤ u i * u i :=
    fun i _ => mul_self_nonneg (u i)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Over any ordered field, every `IsSym2Isotropic` subspace `W ≤ (Fin n → F)` satisfies
`W ∩ ker coordSumLin = ⊥` and therefore `Module.finrank F W ≤ 1`. -/
theorem finrank_le_one_of_sym2Isotropic_ordered {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : Nat} {W : Submodule F (Fin n → F)} (hW : IsSym2Isotropic W) :
    Module.finrank F W ≤ 1 := by
  let W₀ : Submodule F (Fin n → F) := W ⊓ LinearMap.ker (coordSumLin F n)
  have hbot : W₀ = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    have horth : u ∈ dotOrth W₀ := sym2Isotropic_le_dotOrth_ker hW hu.1
    exact eq_zero_of_dotProd_self_eq_zero (horth u hu)
  have h1 : Module.finrank F W ≤ Module.finrank F W₀ + 1 :=
    finrank_le_finrank_inf_ker_add_one W (coordSumLin F n)
  rw [hbot, finrank_bot] at h1
  omega

/-- **`Theorem 8` (Ordered Fields — Radhakrishnan–Sen–Vishwanathan, FSTTCS 2000):**
Over every ordered field `F` (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`) and for every
`n : ℕ`, any unrestricted (possibly inhomogeneous) `SigmaPiSigma F n` circuit computing
`esym F n 2` requires at least `n - 1` multiplication gates. -/
theorem theorem8_ordered_field_lower_bound {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : Nat} (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) :
    n - 1 ≤ C.size := by
  obtain ⟨W, hdim, hWiso⟩ := exists_sym2Isotropic_of_sigmaPiSigma C hC
  have hle : Module.finrank F W ≤ 1 := finrank_le_one_of_sym2Isotropic_ordered hWiso
  omega

/-- Specialization of `Theorem 8` to `ℝ`: every unrestricted `SigmaPiSigma ℝ n` circuit computing
`esym ℝ n 2` has `n - 1 ≤ C.size`. -/
theorem theorem8_real_lower_bound {n : Nat} (C : SigmaPiSigma ℝ n)
    (hC : C.toMvPoly = esym ℝ n 2) :
    n - 1 ≤ C.size :=
  theorem8_ordered_field_lower_bound C hC

/-- Specialization of `Theorem 8` to `ℚ`: every unrestricted `SigmaPiSigma ℚ n` circuit computing
`esym ℚ n 2` has `n - 1 ≤ C.size`. -/
theorem theorem8_rat_lower_bound {n : Nat} (C : SigmaPiSigma ℚ n)
    (hC : C.toMvPoly = esym ℚ n 2) :
    n - 1 ≤ C.size :=
  theorem8_ordered_field_lower_bound C hC

/-- Explicit matching `(n - 1)`-gate homogeneous degree-2 circuit `starESym2HomogCircuit F n`
computing `esym F n 2 = ∑_{k=0}^{n-2} X_k * (∑_{j > k} X_j)` over EVERY commutative semiring `F`
(using `0` gates for `n ≤ 1`). -/
def starESym2HomogCircuit (F : Type) [CommSemiring F] (n : Nat) : HomogSigmaPiSigma F n 2 where
  gates :=
    (List.finRange (n - 1)).map fun k =>
      { coeff := 1
        factors := fun s =>
          if s = 0 then
            ⟨fun i => if i.val = k.val then 1 else 0⟩
          else
            ⟨fun i => if k.val < i.val then 1 else 0⟩ }

/-- `starESym2HomogCircuit F n` has exact top fan-in `n - 1`. -/
@[simp] theorem starESym2HomogCircuit_size (F : Type) [CommSemiring F] (n : Nat) :
    (starESym2HomogCircuit F n).size = n - 1 := by
  simp [starESym2HomogCircuit, HomogSigmaPiSigma.size]

/-- Correctness of `starESym2HomogCircuit F n`: computes `esym F n 2` over every commutative
semiring `F`. -/
theorem starESym2HomogCircuit_eval (F : Type) [CommSemiring F] (n : Nat) :
    (starESym2HomogCircuit F n).eval = esym F n 2 := by
  rw [esym_two_eq_sum_lt]
  unfold starESym2HomogCircuit HomogSigmaPiSigma.eval
  rw [List.map_map, ← Fin.sum_univ_def]
  have hterm : ∀ k : Fin (n - 1),
      (HomogProdGate.toMvPoly
          { coeff := (1 : F)
            factors := fun s : Fin 2 =>
              if s = 0 then
                ⟨fun i => if i.val = k.val then 1 else 0⟩
              else
                ⟨fun i => if k.val < i.val then 1 else 0⟩ }) =
        ∑ j : Fin n, if (⟨k.val, by omega⟩ : Fin n) < j then
          (MvPolynomial.X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) F) * MvPolynomial.X j else 0 := by
    intro k
    unfold HomogProdGate.toMvPoly HomogLinearForm.toMvPoly
    rw [map_one, one_mul, Fin.prod_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    have hL : (∑ i : Fin n, MvPolynomial.C (if i.val = k.val then (1 : F) else 0) *
        MvPolynomial.X i) = MvPolynomial.X ⟨k.val, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨k.val, by omega⟩ : Fin n)]
      · simp
      · intro i _ hne
        have hnv : i.val ≠ k.val := fun hv => hne (Fin.ext hv)
        simp [hnv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : k.val < j.val ↔ (⟨k.val, by omega⟩ : Fin n) < j := Iff.rfl
    split_ifs with h1 h2 h3
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · simp
  simp only [Function.comp_apply]
  trans ∑ k : Fin (n - 1), ∑ j : Fin n,
      if (⟨k.val, by omega⟩ : Fin n) < j then
        (MvPolynomial.X ⟨k.val, by omega⟩ : MvPolynomial (Fin n) F) * MvPolynomial.X j else 0
  · exact Finset.sum_congr rfl fun k _ => hterm k
  · cases n with
    | zero => simp
    | succ m =>
        have hlast :
            (∑ j : Fin (m + 1), if Fin.last m < j then
                (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) F) *
                  MvPolynomial.X j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ Fin.last m < j := not_lt.mpr (Fin.le_last j)
          simp [hnot]
        rw [Fin.sum_univ_castSucc, hlast, add_zero]
        rfl

/-- **Exact Ordered-Field Characterization (`ordered_field_exact_sym2_size`):**
Over every ordered field `F` and for every `n : ℕ`, the exact minimum number of multiplication
gates needed by an (inhomogeneous or homogeneous) `ΣΠΣ` circuit computing `esym F n 2` is
`n - 1`. -/
theorem ordered_field_exact_sym2_size (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (n : Nat) :
    (∃ C : HomogSigmaPiSigma F n 2,
      C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = n - 1) ∧
    (∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n 2 → n - 1 ≤ C.size) :=
  ⟨⟨starESym2HomogCircuit F n,
      by rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly, starESym2HomogCircuit_eval],
      starESym2HomogCircuit_size F n⟩,
    fun C hC => theorem8_ordered_field_lower_bound C hC⟩

end PNP.SigmaPiSigmaIsotropicCore
