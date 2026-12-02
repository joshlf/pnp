/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KayalShiftedPDDetPermLB
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Iterated Matrix Multiplication `IMM_{n,d}`: Definition, Path Expansion, and ABP Upper Bound

This module sets up the polynomial studied by Hervé Fournier, Nutan Limaye, Guillaume Malod and
Srikanth Srinivasan (*Lower Bounds for Depth-4 Formulas Computing Iterated Matrix
Multiplication*, *SIAM J. Comput.* **44**(5):1173–1201, 2015, `doi:10.1137/140990280`; conf.
*STOC* 2014): the `(0, 0)` entry of the product of `d` generic `n × n` matrices.

1. **Variables (Section 1).** The `d · n²` variables `x^{(p)}_{i,j}` (layer `p < d`, row `i`,
   column `j`) are indexed by `Fin (d * (n * n))` through the injective map `immVar p i j`,
   built from Mathlib's `finProdFinEquiv`.
2. **The polynomial (Section 2).** `genMat F n d p` is the generic matrix of layer `p`, and
   `immPoly F n d` is the `(0, 0)` entry of `genMat 0 * ⋯ * genMat (d - 1)`. The general path
   expansion `list_ofFn_prod_apply` writes any entry of a product of `K` matrices as a sum over
   index paths `π : Fin (K + 1) → Fin n`. For `IMM_{n,d}` every path contributes the multilinear
   monomial `pathExp π` (`immPoly_eq_sum_paths`).
3. **Structure (Section 3).** Distinct `IMM` paths give distinct monomials
   (`pathExp_injective`). So `immPoly` has coefficient `1` on every path monomial and `0`
   elsewhere (`coeff_immPoly_pathExp`, `coeff_immPoly_eq_zero`). It is homogeneous of degree `d`
   (`immPoly_isHomogeneous`), multilinear (`immPoly_multilinear`), set-multilinear with exactly
   one variable per layer (`pathExp_layer_sum`), nonzero, and of total degree exactly `d`
   (`immPoly_totalDegree`). All of this holds over every commutative semiring (nonzero for
   nontrivial ones), in every characteristic.
4. **Upper bounds (Section 4).** Each entry of a product of `K` matrices whose entries have total
   degree `≤ 1` has total degree `≤ K` (`list_ofFn_prod_apply_totalDegree_le`). `LayeredABP`
   is the standard layered algebraic branching program model (edge labels of degree `≤ 1`).
   `immABP` computes `IMM_{n,d}` with `d` layers of width `n` and `d · n²` edges
   (`immABP_eval`, `immABP_size`), which is the polynomial-size (`VP`) upper bound for `IMM`.

The ABP is the only upper-bound model mechanized here. The standard translation of an ABP with
`d · n²` edges into an arithmetic circuit of size `O(d · n³)` (or depth `O(log d)` by repeated
squaring) is not formalized in this module.
-/

namespace PNP.IteratedMatrixMultCore

open scoped BigOperators

/-! ## Section 1: Variable indexing -/

/-- The variable `x^{(p)}_{i,j}`: entry `(i, j)` of the generic matrix of layer `p`, as an index
into `Fin (d * (n * n))`. -/
def immVar {n d : Nat} (p : Fin d) (i j : Fin n) : Fin (d * (n * n)) :=
  finProdFinEquiv (p, finProdFinEquiv (i, j))

/-- `immVar` is injective in all three arguments jointly. -/
theorem immVar_inj {n d : Nat} {p p' : Fin d} {i i' j j' : Fin n} :
    immVar p i j = immVar p' i' j' ↔ p = p' ∧ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h1 := finProdFinEquiv.injective h
    simp only [Prod.mk.injEq] at h1
    have h2 := finProdFinEquiv.injective h1.2
    simp only [Prod.mk.injEq] at h2
    exact ⟨h1.1, h2.1, h2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Every variable index is some `immVar p i j`. -/
theorem exists_immVar {n d : Nat} (v : Fin (d * (n * n))) :
    ∃ p : Fin d, ∃ i j : Fin n, v = immVar p i j := by
  refine ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).2, ?_⟩
  simp only [immVar, Prod.mk.eta, Equiv.apply_symm_apply]

/-! ## Section 2: Generic matrices, `IMM_{n,d}`, and the path expansion -/

/-- The generic `n × n` matrix of layer `p`, with entry `(i, j)` equal to the variable
`x^{(p)}_{i,j}`. -/
noncomputable def genMat (F : Type) [CommSemiring F] (n d : Nat) (p : Fin d) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) F) :=
  fun i j => MvPolynomial.X (immVar p i j)

/-- **Iterated matrix multiplication** `IMM_{n,d}`: the `(0, 0)` entry of the ordered product
`genMat 0 * genMat 1 * ⋯ * genMat (d - 1)` of `d` generic `n × n` matrices. -/
noncomputable def immPoly (F : Type) [CommSemiring F] (n d : Nat) [NeZero n] :
    MvPolynomial (Fin (d * (n * n))) F :=
  (List.ofFn (genMat F n d)).prod 0 0

/-- Auxiliary form of the path expansion with the boundary conditions split into nested `if`s. -/
private theorem sum_ite_and_eq {R : Type*} [AddCommMonoid R] {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (f : α → R) :
    (∑ a, if P a ∧ Q a then f a else 0) = ∑ a, if P a then (if Q a then f a else 0) else 0 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

/-- **Path expansion of a matrix product.** For matrices `M 0, …, M (K - 1)`, the `(i, j)` entry
of `M 0 * ⋯ * M (K - 1)` is the sum, over index paths `π : Fin (K + 1) → Fin n` from `i` to `j`,
of `∏ p, M p (π p) (π (p + 1))`. -/
theorem list_ofFn_prod_apply {R : Type*} [CommSemiring R] {n : Nat} :
    ∀ {K : Nat} (M : Fin K → Matrix (Fin n) (Fin n) R) (i j : Fin n),
      (List.ofFn M).prod i j =
        ∑ π : Fin (K + 1) → Fin n,
          if π 0 = i ∧ π (Fin.last K) = j then
            ∏ p : Fin K, M p (π p.castSucc) (π p.succ) else 0
  | 0, M, i, j => by
      rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
      simp only [Equiv.funUnique_symm_apply, Fin.last_zero, Finset.univ_eq_empty,
        Finset.prod_empty]
      by_cases hij : i = j
      · subst hij
        simp [uniqueElim_const]
      · rw [ite_eq_right hij]
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hij (by simpa [uniqueElim_const] using h1.symm.trans h2)
  | K + 1, M, i, j => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      simp_rw [list_ofFn_prod_apply (fun p : Fin K => M p.succ)]
      rw [← (Fin.consEquiv (fun _ : Fin (K + 2) => Fin n)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
      have hlast : (Fin.last (K + 1)) = (Fin.last K).succ := rfl
      simp only [hlast, Fin.cons_succ, Fin.prod_univ_succ, Fin.castSucc_zero]
      simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_zero]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hL : (∑ k : Fin n, M 0 i k *
          (if π 0 = k ∧ π (Fin.last K) = j then
            ∏ p : Fin K, M p.succ (π p.castSucc) (π p.succ) else 0)) =
          if π (Fin.last K) = j then
            M 0 i (π 0) * ∏ p : Fin K, M p.succ (π p.castSucc) (π p.succ) else 0 := by
        rw [Finset.sum_eq_single (π 0)]
        · by_cases hj : π (Fin.last K) = j <;> simp [hj]
        · intro k _ hk
          simp [Ne.symm hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hR : (∑ a : Fin n, if a = i ∧ π (Fin.last K) = j then
            M 0 a (π 0) * ∏ p : Fin K, M p.succ (π p.castSucc) (π p.succ) else 0) =
          if π (Fin.last K) = j then
            M 0 i (π 0) * ∏ p : Fin K, M p.succ (π p.castSucc) (π p.succ) else 0 := by
        rw [Finset.sum_eq_single i]
        · by_cases hj : π (Fin.last K) = j <;> simp [hj]
        · intro a _ ha
          simp [ha]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hL, hR]

/-- The variable used by an index path `π` at layer `p`: `x^{(p)}_{π p, π (p + 1)}`. -/
def pathVar {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) : Fin (d * (n * n)) :=
  immVar p (π p.castSucc) (π p.succ)

/-- The exponent vector `∑ p, e_{x^{(p)}_{π p, π (p + 1)}}` of the monomial of an index path. -/
noncomputable def pathExp {n d : Nat} (π : Fin (d + 1) → Fin n) : Fin (d * (n * n)) →₀ ℕ :=
  ∑ p : Fin d, Finsupp.single (pathVar π p) 1

/-- `π` is an `IMM` path: it starts and ends at index `0`. -/
abbrev IsIMMPath {n d : Nat} [NeZero n] (π : Fin (d + 1) → Fin n) : Prop :=
  π 0 = 0 ∧ π (Fin.last d) = 0

/-- The product of the variables along a path is the monomial `x^{pathExp π}`. -/
theorem prod_genMat_eq_monomial (F : Type) [CommSemiring F] {n d : Nat}
    (π : Fin (d + 1) → Fin n) :
    (∏ p : Fin d, genMat F n d p (π p.castSucc) (π p.succ)) =
      MvPolynomial.monomial (pathExp π) (1 : F) := by
  rw [pathExp, MvPolynomial.monomial_sum_one]
  rfl

/-- **Path expansion of `IMM_{n,d}`:** `immPoly F n d = ∑_{IMM paths π} x^{pathExp π}`. -/
theorem immPoly_eq_sum_paths (F : Type) [CommSemiring F] (n d : Nat) [NeZero n] :
    immPoly F n d =
      ∑ π : Fin (d + 1) → Fin n,
        if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0 := by
  rw [immPoly, list_ofFn_prod_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [prod_genMat_eq_monomial]

/-! ## Section 3: Coefficients, homogeneity, and multilinearity -/

/-- Coordinates of a path exponent: `pathExp π` has a `1` at `x^{(p)}_{i,j}` exactly when the path
passes from `i` to `j` at layer `p`, and `0` otherwise. -/
theorem pathExp_apply {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) (i j : Fin n) :
    pathExp π (immVar p i j) = if π p.castSucc = i ∧ π p.succ = j then 1 else 0 := by
  classical
  rw [pathExp, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, pathVar, immVar_inj]
  rw [Finset.sum_eq_single p]
  · by_cases h : π p.castSucc = i ∧ π p.succ = j
    · rw [ite_eq_left ⟨rfl, h.1, h.2⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2⟩), ite_eq_right h]
  · intro b _ hb
    rw [ite_eq_right (fun h' => hb h'.1)]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The path variable at layer `p` has exponent exactly `1` in `pathExp π`. -/
theorem pathExp_pathVar {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) :
    pathExp π (pathVar π p) = 1 := by
  rw [pathVar, pathExp_apply, ite_eq_left ⟨rfl, rfl⟩]

/-- Path exponents are multilinear: every coordinate is at most `1`. -/
theorem pathExp_le_one {n d : Nat} (π : Fin (d + 1) → Fin n) (v : Fin (d * (n * n))) :
    pathExp π v ≤ 1 := by
  obtain ⟨p, i, j, rfl⟩ := exists_immVar v
  rw [pathExp_apply]
  split_ifs <;> omega

/-- **Set-multilinearity:** every path monomial uses exactly one variable from each layer. -/
theorem pathExp_layer_sum {n d : Nat} (π : Fin (d + 1) → Fin n) (p : Fin d) :
    (∑ i : Fin n, ∑ j : Fin n, pathExp π (immVar p i j)) = 1 := by
  simp only [pathExp_apply]
  rw [Finset.sum_eq_single (π p.castSucc)]
  · rw [Finset.sum_eq_single (π p.succ)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb h.2.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (fun h => hb h.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every path monomial has total degree exactly `d`. -/
theorem pathExp_degree {n d : Nat} (π : Fin (d + 1) → Fin n) :
    (pathExp π).degree = d := by
  rw [pathExp, map_sum]
  simp [Finsupp.degree_single]

/-- **Injectivity of path monomials:** two paths with the same starting index and the same
monomial are equal. -/
theorem pathExp_injective {n d : Nat} {π π' : Fin (d + 1) → Fin n}
    (h0 : π 0 = π' 0) (h : pathExp π = pathExp π') : π = π' := by
  funext q
  induction q using Fin.cases with
  | zero => exact h0
  | succ p =>
      have h1 := pathExp_pathVar π p
      rw [h, pathVar, pathExp_apply] at h1
      by_cases hc : π' p.castSucc = π p.castSucc ∧ π' p.succ = π p.succ
      · exact hc.2.symm
      · rw [ite_eq_right hc] at h1
        exact absurd h1 zero_ne_one

/-- Coefficient formula: the coefficient of `x^ν` in `IMM_{n,d}` counts the `IMM` paths whose
monomial is `x^ν`. -/
theorem coeff_immPoly (F : Type) [CommSemiring F] (n d : Nat) [NeZero n]
    (ν : Fin (d * (n * n)) →₀ ℕ) :
    (immPoly F n d).coeff ν =
      ∑ π : Fin (d + 1) → Fin n, if IsIMMPath π ∧ pathExp π = ν then (1 : F) else 0 := by
  rw [immPoly_eq_sum_paths, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsIMMPath π
  · rw [ite_eq_left hπ, MvPolynomial.coeff_monomial]
    by_cases he : pathExp π = ν
    · rw [ite_eq_left he, ite_eq_left ⟨hπ, he⟩]
    · rw [ite_eq_right he, ite_eq_right (fun h => he h.2)]
  · rw [ite_eq_right hπ, ite_eq_right (fun h => hπ h.1)]
    rfl

/-- The coefficient of every path monomial of an `IMM` path in `IMM_{n,d}` is exactly `1`. -/
theorem coeff_immPoly_pathExp (F : Type) [CommSemiring F] (n d : Nat) [NeZero n]
    {π : Fin (d + 1) → Fin n} (hπ : IsIMMPath π) :
    (immPoly F n d).coeff (pathExp π) = 1 := by
  rw [coeff_immPoly, Finset.sum_eq_single π]
  · rw [ite_eq_left ⟨hπ, rfl⟩]
  · intro π' _ hne
    rw [ite_eq_right]
    rintro ⟨hπ', he⟩
    exact hne (pathExp_injective (hπ'.1.trans hπ.1.symm) he)
  · intro h
    exact absurd (Finset.mem_univ π) h

/-- Coefficients of `IMM_{n,d}` vanish off the path monomials. -/
theorem coeff_immPoly_eq_zero (F : Type) [CommSemiring F] (n d : Nat) [NeZero n]
    {ν : Fin (d * (n * n)) →₀ ℕ} (hν : ∀ π : Fin (d + 1) → Fin n, IsIMMPath π → pathExp π ≠ ν) :
    (immPoly F n d).coeff ν = 0 := by
  rw [coeff_immPoly]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [ite_eq_right]
  rintro ⟨hπ, he⟩
  exact hν π hπ he

/-- Every monomial of `IMM_{n,d}` is the monomial of some `IMM` path. -/
theorem exists_path_of_mem_support (F : Type) [CommSemiring F] (n d : Nat) [NeZero n]
    {ν : Fin (d * (n * n)) →₀ ℕ} (hν : ν ∈ (immPoly F n d).support) :
    ∃ π : Fin (d + 1) → Fin n, IsIMMPath π ∧ pathExp π = ν := by
  by_contra hne
  push Not at hne
  exact (MvPolynomial.mem_support_iff.mp hν) (coeff_immPoly_eq_zero F n d hne)

/-- **Homogeneity:** `IMM_{n,d}` is homogeneous of degree `d`. -/
theorem immPoly_isHomogeneous (F : Type) [CommSemiring F] (n d : Nat) [NeZero n] :
    (immPoly F n d).IsHomogeneous d := by
  rw [immPoly_eq_sum_paths]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ => ?_
  split_ifs
  · exact MvPolynomial.isHomogeneous_monomial _ (pathExp_degree π)
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- **Multilinearity:** every monomial of `IMM_{n,d}` has all exponents at most `1`. -/
theorem immPoly_multilinear (F : Type) [CommSemiring F] (n d : Nat) [NeZero n]
    {ν : Fin (d * (n * n)) →₀ ℕ} (hν : ν ∈ (immPoly F n d).support) (v : Fin (d * (n * n))) :
    ν v ≤ 1 := by
  obtain ⟨π, _, rfl⟩ := exists_path_of_mem_support F n d hν
  exact pathExp_le_one π v

/-- The constant path at index `0`, an `IMM` path. -/
def zeroPath (n d : Nat) [NeZero n] : Fin (d + 1) → Fin n := fun _ => 0

/-- The constant path at `0` is an `IMM` path. -/
theorem zeroPath_isIMMPath (n d : Nat) [NeZero n] : IsIMMPath (zeroPath n d) :=
  ⟨rfl, rfl⟩

/-- `IMM_{n,d}` is nonzero over every nontrivial commutative semiring. -/
theorem immPoly_ne_zero (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n] :
    immPoly F n d ≠ 0 := by
  intro h
  have h1 := coeff_immPoly_pathExp F n d (zeroPath_isIMMPath n d)
  rw [h, AddMonoidAlgebra.coeff_zero] at h1
  exact zero_ne_one h1

/-- **Exact degree:** `IMM_{n,d}` has total degree exactly `d`. -/
theorem immPoly_totalDegree (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n] :
    (immPoly F n d).totalDegree = d :=
  (immPoly_isHomogeneous F n d).totalDegree (immPoly_ne_zero F n d)

/-! ## Section 4: Degree bounds for matrix products and the layered ABP upper bound -/

/-- Entry degrees add under matrix multiplication. -/
theorem mul_apply_totalDegree_le {F : Type} [CommSemiring F] {N n : Nat}
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) F)} {a b : Nat}
    (hA : ∀ i j, (A i j).totalDegree ≤ a) (hB : ∀ i j, (B i j).totalDegree ≤ b) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i k) (hB k j))

/-- Every entry of a product of `K` matrices whose entries have total degree `≤ 1` has total
degree `≤ K`. -/
theorem list_ofFn_prod_apply_totalDegree_le {F : Type} [CommSemiring F] {N n : Nat} :
    ∀ {K : Nat} (M : Fin K → Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) F)),
      (∀ p i j, (M p i j).totalDegree ≤ 1) → ∀ i j, ((List.ofFn M).prod i j).totalDegree ≤ K
  | 0, M, _, i, j => by
      rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      split_ifs <;> simp
  | K + 1, M, hM, i, j => by
      rw [List.ofFn_succ, List.prod_cons]
      exact (mul_apply_totalDegree_le (hM 0)
        (list_ofFn_prod_apply_totalDegree_le (fun p => M p.succ) (fun p => hM p.succ)) i j).trans
        (by omega)

/-- Generic matrix entries are variables, of total degree `1`. -/
theorem genMat_totalDegree_le (F : Type) [CommSemiring F] (n d : Nat) (p : Fin d) (i j : Fin n) :
    (genMat F n d p i j).totalDegree ≤ 1 := by
  unfold genMat
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- A **layered algebraic branching program** with `L` layers of width `w` over `N` variables:
the edges between consecutive layers form a `w × w` matrix of polynomials of total degree `≤ 1`
(affine linear forms). The program computes the entries of the product of its layer matrices. -/
structure LayeredABP (F : Type) [CommSemiring F] (N w L : Nat) where
  -- The edge-label matrix between layer `p` and layer `p + 1`.
  edge : Fin L → Matrix (Fin w) (Fin w) (MvPolynomial (Fin N) F)
  -- Every edge label has total degree at most `1`.
  linear : ∀ p i j, (edge p i j).totalDegree ≤ 1

/-- Number of edges of a layered ABP: `L · w²`. -/
def LayeredABP.size {F : Type} [CommSemiring F] {N w L : Nat} (_A : LayeredABP F N w L) : Nat :=
  L * (w * w)

/-- The polynomial computed between source `s` and sink `t`: the sum over all source-to-sink
paths of the product of edge labels, that is, entry `(s, t)` of the product of edge matrices. -/
noncomputable def LayeredABP.eval {F : Type} [CommSemiring F] {N w L : Nat}
    (A : LayeredABP F N w L) (s t : Fin w) : MvPolynomial (Fin N) F :=
  (List.ofFn A.edge).prod s t

/-- Every polynomial computed by a layered ABP with `L` layers has total degree `≤ L`. -/
theorem LayeredABP.eval_totalDegree_le {F : Type} [CommSemiring F] {N w L : Nat}
    (A : LayeredABP F N w L) (s t : Fin w) : (A.eval s t).totalDegree ≤ L :=
  list_ofFn_prod_apply_totalDegree_le A.edge A.linear s t

/-- The ABP computing `IMM_{n,d}`: layer `p` carries the generic matrix of layer `p`. -/
noncomputable def immABP (F : Type) [CommSemiring F] (n d : Nat) :
    LayeredABP F (d * (n * n)) n d where
  edge := genMat F n d
  linear := genMat_totalDegree_le F n d

/-- **`IMM_{n,d}` is computed by a layered ABP** with `d` layers of width `n`. -/
theorem immABP_eval (F : Type) [CommSemiring F] (n d : Nat) [NeZero n] :
    (immABP F n d).eval 0 0 = immPoly F n d :=
  rfl

/-- **Polynomial ABP size:** the `IMM_{n,d}` ABP has exactly `d · n²` edges. -/
theorem immABP_size (F : Type) [CommSemiring F] (n d : Nat) :
    (immABP F n d).size = d * (n * n) :=
  rfl

/-- **`VP` membership of `IMM`, in ABP form:** for every `n ≥ 1` and `d`, `IMM_{n,d}` is computed by
a layered ABP of size `d · n²` over its `d · n²` variables, and it has degree exactly `d`. -/
theorem imm_in_vp_abp (F : Type) [CommSemiring F] [Nontrivial F] (n d : Nat) [NeZero n] :
    ∃ A : LayeredABP F (d * (n * n)) n d,
      A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n) ∧ (immPoly F n d).totalDegree = d :=
  ⟨immABP F n d, immABP_eval F n d, immABP_size F n d, immPoly_totalDegree F n d⟩

end PNP.IteratedMatrixMultCore
