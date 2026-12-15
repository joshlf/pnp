/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DY22ExactHyperplaneCoverCore

/-!
# Symmetric Sets, Polynomial Closures, and Hyperplane Closures on `{0, 1}^n` (Venkitesh 2022)

This module formalizes the foundational Boolean-cube `{0, 1}^n` closure and covering infrastructure
for S. Venkitesh, *"Covering Symmetric Sets of the Boolean Cube by Affine Hyperplanes"*,
*The Electronic Journal of Combinatorics* **29**(2):P2.49 (2022)
(`https://doi.org/10.37236/10600`), `arXiv:2107.10385v2`, anchored on
`PNP.DY22ExactHyperplaneCoverCore` over arbitrary `[Field F] [CharZero F]` and `[CommRing R]`.

## Main Components

1. **Symmetric Sets and Hyperplane Products (`Section 1`):**
   - `cubeWeightSet`, `weightLayer`, `symTrunc` (`T_{n, i}`), and the exact equivalence
     `symmetric_iff_exists_weightSet` identifying permutation-invariant subsets of `{0, 1}^n` with
     weight sets `E ⊆ [0, n]`.
   - `hyperplaneToPoly` and `hyperplaneCover_of_hyperplaneProdPoly`: exact bridge from finite
     products of degree-`≤ 1` polynomials to `AffineHyperplane` lists with `normal ≠ 0`.
2. **Inline Combinatorial Nullstellensatz & Alon–Füredi (`Section 2`):**
   - Multilinear reduction `multilinearRed` modulo `X_i^2 - X_i`, inline proof of
     `theorem2_1_combinatorialNullstellensatz` (Theorem 2.1) on `{0, 1}^n`, and
     `theorem1_3_alonFuredi_poly` (Alon–Füredi, Theorems 1.1 / 1.3) over any `[CommRing R]`.
3. **Finite-Degree Closures `Z-cl`, `Z*-cl`, `h-cl`, `h*-cl` (`Section 3`):**
   - `zClosurePts`, `zStarClosure`, `hClosurePts`, `hStarClosure`, closure-operator and degree
     antitonicity laws (`prop2_2_closure_properties`), small-cardinality closure
     (`prop3_2_small_card_closure`), and the Closure Builder Lemma
     (`lemma3_3_closureBuilder`, `lemma4_1a_hClosureBuilder`).
4. **Covering Numbers and Deterministic Vandermonde Witnesses (`Section 4`):**
   - `pcNum`, `ppcNum`, `epcNum`, `hcNum`, `phcNum`, `ehcNum`, deterministic root-avoidance linear
     combination `exists_vandermonde_nonvanishing`, `lemma1_6_polyCover_char`,
     `prop6_1_epc_char`, `obs1_9_hyperplane_closure_bounds`, and the repaired ordering inequality
     `cover_inequalities` (`ppcNum ≤ phcNum`, fixing the reversed inequality in Section 1.1).
-/

set_option autoImplicit false

namespace PNP.Venkitesh22BooleanCubeClosureCore

open scoped BigOperators
open Finset MvPolynomial PNP.DY22ExactHyperplaneCoverCore

/-! ## Section 1: Symmetric Cube Sets, `T_{n, i}`, and Hyperplane Polynomials -/

/-- Maps a Boolean vector `x : Fin n → Bool` to `{0, 1}^n ⊆ R^n`. -/
def boolVec (R : Type*) [CommSemiring R] {n : ℕ} (x : Fin n → Bool) : Fin n → R :=
  fun i => if x i = true then 1 else 0

/-- `boolVec` at a `true` coordinate equals `1`. -/
@[simp] theorem boolVec_true (R : Type*) [CommSemiring R] {n : ℕ} (x : Fin n → Bool) {i : Fin n}
    (hx : x i = true) : boolVec R x i = 1 := by
  simp [boolVec, hx]

/-- `boolVec` at a `false` coordinate equals `0`. -/
@[simp] theorem boolVec_false (R : Type*) [CommSemiring R] {n : ℕ} (x : Fin n → Bool) {i : Fin n}
    (hx : x i = false) : boolVec R x i = 0 := by
  simp [boolVec, hx]

/-- Evaluates a multivariate polynomial `P : MvPolynomial (Fin n) R` on a cube point
`x : Fin n → Bool`. -/
noncomputable def evalBoolPoly {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R)
    (x : Fin n → Bool) : R :=
  MvPolynomial.eval (boolVec R x) P

/-- Evaluation of `X i` on `x` equals `1` if `x i = true` else `0`. -/
@[simp] theorem evalBoolPoly_X {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    evalBoolPoly (X i : MvPolynomial (Fin n) R) x = if x i = true then 1 else 0 := by
  simp [evalBoolPoly, boolVec]

/-- Evaluation of `C a` on `x` equals `a`. -/
@[simp] theorem evalBoolPoly_C {R : Type*} [CommRing R] {n : ℕ} (a : R) (x : Fin n → Bool) :
    evalBoolPoly (C a : MvPolynomial (Fin n) R) x = a := by
  simp [evalBoolPoly]

/-- Evaluation of `∑ i, X i` on `x` equals `(hammingWeight x : R)`. -/
theorem evalBoolPoly_sum_X {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    evalBoolPoly (∑ i : Fin n, X i : MvPolynomial (Fin n) R) x = (hammingWeight x : R) := by
  unfold evalBoolPoly hammingWeight
  rw [map_sum]
  simp only [eval_X, boolVec]
  rw [Finset.sum_boole]

/-- `evalBoolPoly` is additive. -/
@[simp] theorem evalBoolPoly_add {R : Type*} [CommRing R] {n : ℕ}
    (P Q : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (P + Q) x = evalBoolPoly P x + evalBoolPoly Q x :=
  map_add _ P Q

/-- `evalBoolPoly` is subtractive. -/
@[simp] theorem evalBoolPoly_sub {R : Type*} [CommRing R] {n : ℕ}
    (P Q : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (P - Q) x = evalBoolPoly P x - evalBoolPoly Q x :=
  map_sub _ P Q

/-- `evalBoolPoly` is multiplicative. -/
@[simp] theorem evalBoolPoly_mul {R : Type*} [CommRing R] {n : ℕ}
    (P Q : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (P * Q) x = evalBoolPoly P x * evalBoolPoly Q x :=
  map_mul _ P Q

/-- `evalBoolPoly` preserves finset products. -/
@[simp] theorem evalBoolPoly_prod {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (∏ i ∈ s, f i) x = ∏ i ∈ s, evalBoolPoly (f i) x :=
  map_prod _ f s

/-- `evalBoolPoly` preserves list products. -/
@[simp] theorem evalBoolPoly_listProd {R : Type*} [CommRing R] {n : ℕ}
    (L : List (MvPolynomial (Fin n) R)) (x : Fin n → Bool) :
    evalBoolPoly L.prod x = (L.map fun P => evalBoolPoly P x).prod :=
  map_list_prod _ L

/-- Weight-determined subset of `{0, 1}^n` associated with a set of Hamming weights `E ⊆ [0, n]`. -/
def cubeWeightSet (n : ℕ) (E : Finset ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x ∈ E

/-- Membership characterization for `cubeWeightSet`. -/
@[simp] theorem mem_cubeWeightSet {n : ℕ} {E : Finset ℕ} {x : Fin n → Bool} :
    x ∈ cubeWeightSet n E ↔ hammingWeight x ∈ E := by
  simp [cubeWeightSet]

/-- The single weight layer `{x ∈ {0, 1}^n | hammingWeight x = j}`. -/
def weightLayer (n j : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x = j

/-- Membership characterization for `weightLayer`. -/
@[simp] theorem mem_weightLayer {n j : ℕ} {x : Fin n → Bool} :
    x ∈ weightLayer n j ↔ hammingWeight x = j := by
  simp [weightLayer]

/-- The canonical Boolean vector `1^j 0^{n - j}` of weight `j ≤ n`. -/
def prefixWeightVec (n j : ℕ) : Fin n → Bool :=
  fun i => decide (i.1 < j)

/-- Hamming weight of `prefixWeightVec n j` equals `j` whenever `j ≤ n`. -/
theorem hammingWeight_prefixWeightVec {n j : ℕ} (hj : j ≤ n) :
    hammingWeight (prefixWeightVec n j) = j := by
  unfold hammingWeight prefixWeightVec
  have hbij : (Finset.univ.filter fun i : Fin n => decide (i.1 < j) = true).card =
      (Finset.range j).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, lt_of_lt_of_le hk hj⟩, ?_, rfl⟩
      simp [hk]
  simpa using hbij

/-- For every `j ∈ [0, n]`, `weightLayer n j` is nonempty. -/
theorem weightLayer_nonempty {n j : ℕ} (hj : j ≤ n) : (weightLayer n j).Nonempty :=
  ⟨prefixWeightVec n j, mem_weightLayer.mpr (hammingWeight_prefixWeightVec hj)⟩

/-- `cubeWeightSet n E` equals `Finset.univ` iff `Finset.range (n + 1) ⊆ E`. -/
theorem cubeWeightSet_eq_univ_iff {n : ℕ} {E : Finset ℕ} :
    cubeWeightSet n E = Finset.univ ↔ Finset.range (n + 1) ⊆ E := by
  constructor
  · intro h k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    obtain ⟨x, hx⟩ := weightLayer_nonempty hk
    rw [mem_weightLayer] at hx
    have hmem : x ∈ cubeWeightSet n E := by rw [h]; exact Finset.mem_univ x
    rw [mem_cubeWeightSet, hx] at hmem
    exact hmem
  · intro h
    ext x
    simp only [mem_cubeWeightSet, Finset.mem_univ, iff_true]
    exact h (Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x)))

/-- A strict subset `E ⊂ range (n + 1)` yields a proper subset `cubeWeightSet n E ≠ Finset.univ`. -/
theorem cubeWeightSet_ne_univ_of_ssubset {n : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) : cubeWeightSet n E ≠ Finset.univ := by
  intro h
  have hsub := cubeWeightSet_eq_univ_iff.mp h
  exact hE.not_subset hsub

/-- Monotonicity of `cubeWeightSet` in `E`. -/
theorem cubeWeightSet_mono {n : ℕ} {E₁ E₂ : Finset ℕ} (h : E₁ ⊆ E₂) :
    cubeWeightSet n E₁ ⊆ cubeWeightSet n E₂ := fun _ hx =>
  mem_cubeWeightSet.mpr (h (mem_cubeWeightSet.mp hx))

/-- `cubeWeightSet` is injective on subsets of `[0, n]`. -/
theorem cubeWeightSet_inj {n : ℕ} {E₁ E₂ : Finset ℕ}
    (h₁ : E₁ ⊆ Finset.range (n + 1)) (h₂ : E₂ ⊆ Finset.range (n + 1))
    (heq : cubeWeightSet n E₁ = cubeWeightSet n E₂) : E₁ = E₂ := by
  ext k
  constructor
  · intro hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (h₁ hk))
    obtain ⟨x, hx⟩ := weightLayer_nonempty hk'
    rw [mem_weightLayer] at hx
    have hx1 : x ∈ cubeWeightSet n E₁ := mem_cubeWeightSet.mpr (hx ▸ hk)
    rw [heq, mem_cubeWeightSet, hx] at hx1
    exact hx1
  · intro hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (h₂ hk))
    obtain ⟨x, hx⟩ := weightLayer_nonempty hk'
    rw [mem_weightLayer] at hx
    have hx2 : x ∈ cubeWeightSet n E₂ := mem_cubeWeightSet.mpr (hx ▸ hk)
    rw [← heq, mem_cubeWeightSet, hx] at hx2
    exact hx2

/-- Predicate that a subset `S ⊆ {0, 1}^n` is symmetric (closed under coordinate permutations). -/
def IsSymmetricCubeSet {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), (x ∘ σ) ∈ S ↔ x ∈ S

/-- Any two Boolean vectors of equal Hamming weight are related by a coordinate permutation. -/
theorem exists_perm_of_hammingWeight_eq {n : ℕ} {x y : Fin n → Bool}
    (hxy : hammingWeight x = hammingWeight y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  let sx : Finset (Fin n) := suppSet x
  let sy : Finset (Fin n) := suppSet y
  have hcard : Fintype.card sx = Fintype.card sy := by
    simp only [Fintype.card_coe, sx, sy, card_suppSet]
    exact hxy
  have hcard_c : Fintype.card ↥(sxᶜ) = Fintype.card ↥(syᶜ) := by
    simp only [Fintype.card_coe]
    have h1 := Finset.card_add_card_compl sx
    have h2 := Finset.card_add_card_compl sy
    have hcard_set : sx.card = sy.card := by simpa [sx, sy, card_suppSet] using hxy
    omega
  let e1 : sx ≃ sy := Fintype.equivOfCardEq hcard
  let e2 : ↥(sxᶜ) ≃ ↥(syᶜ) := Fintype.equivOfCardEq hcard_c
  let σinv : Fin n → Fin n := fun i =>
    if hi : i ∈ sy then (e1.symm ⟨i, hi⟩).1 else (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
  let σfwd : Fin n → Fin n := fun i =>
    if hi : i ∈ sx then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
  have hleft : Function.LeftInverse σfwd σinv := by
    intro i
    dsimp only [σinv, σfwd]
    by_cases hi : i ∈ sy
    · simp only [hi, ↓reduceDIte]
      have hmem : (e1.symm ⟨i, hi⟩).1 ∈ sx := (e1.symm ⟨i, hi⟩).2
      simp only [hmem, ↓reduceDIte]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨i, hi⟩)
    · simp only [hi, ↓reduceDIte]
      have hmem : (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ sxᶜ :=
        (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).2
      simp only [Finset.mem_compl.mp hmem, ↓reduceDIte]
      exact congrArg Subtype.val (e2.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
  have hright : Function.RightInverse σfwd σinv := by
    intro i
    dsimp only [σinv, σfwd]
    by_cases hi : i ∈ sx
    · simp only [hi, ↓reduceDIte]
      have hmem : (e1 ⟨i, hi⟩).1 ∈ sy := (e1 ⟨i, hi⟩).2
      simp only [hmem, ↓reduceDIte]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, hi⟩)
    · simp only [hi, ↓reduceDIte]
      have hmem : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ syᶜ :=
        (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
      simp only [Finset.mem_compl.mp hmem, ↓reduceDIte]
      exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)
  refine ⟨⟨σinv, σfwd, hleft, hright⟩, ?_⟩
  funext i
  dsimp only [Function.comp_apply, Equiv.coe_fn_mk, σinv]
  by_cases hi : i ∈ sy
  · simp only [hi, ↓reduceDIte]
    have hmem : (e1.symm ⟨i, hi⟩).1 ∈ sx := (e1.symm ⟨i, hi⟩).2
    have hx1 : x (e1.symm ⟨i, hi⟩).1 = true := (Finset.mem_filter.mp hmem).2
    have hy1 : y i = true := (Finset.mem_filter.mp hi).2
    rw [hx1, hy1]
  · simp only [hi, ↓reduceDIte]
    have hmem : (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1 ∈ sxᶜ :=
      (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).2
    have hx0 : x (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1 = false := by
      cases hx : x (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
      · rfl
      · exfalso
        exact Finset.mem_compl.mp hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hy0 : y i = false := by
      cases hy : y i
      · rfl
      · exfalso
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    rw [hx0, hy0]

/-- `cubeWeightSet n E` is always symmetric. -/
theorem isSymmetric_cubeWeightSet (n : ℕ) (E : Finset ℕ) :
    IsSymmetricCubeSet (cubeWeightSet n E) := by
  intro σ x
  have hw : hammingWeight (x ∘ σ) = hammingWeight x := by
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ.symm j, by simp [hj], by simp⟩
  simp [mem_cubeWeightSet, hw]

/-- A subset `S ⊆ {0, 1}^n` is symmetric iff `S = cubeWeightSet n E` for some `E ⊆ [0, n]`. -/
theorem symmetric_iff_exists_weightSet {n : ℕ} (S : Finset (Fin n → Bool)) :
    IsSymmetricCubeSet S ↔ ∃ E ⊆ Finset.range (n + 1), S = cubeWeightSet n E := by
  constructor
  · intro hsym
    refine ⟨S.image hammingWeight, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
    · ext x
      simp only [mem_cubeWeightSet, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq hyx
        rw [← hσ]
        exact (hsym σ y).mpr hy
  · rintro ⟨E, _, rfl⟩
    exact isSymmetric_cubeWeightSet n E

/-- Symmetric truncation set `T_{n, i} = [0, i - 1] ∪ [n - i + 1, n] ⊆ [0, n]`, defined safely
against natural-number truncation at `i = 0`. -/
def symTrunc (n i : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k < i ∨ n < k + i

/-- Membership characterization for `symTrunc n i`. -/
@[simp] theorem mem_symTrunc_iff {n i k : ℕ} :
    k ∈ symTrunc n i ↔ k ≤ n ∧ (k < i ∨ n < k + i) := by
  simp [symTrunc, Finset.mem_range]

/-- `symTrunc n 0 = ∅`. -/
@[simp] theorem symTrunc_zero (n : ℕ) : symTrunc n 0 = ∅ := by
  ext k
  simp only [mem_symTrunc_iff, Finset.notMem_empty, iff_false, not_and]
  intro hk h
  omega

/-- `symTrunc n i` is a subset of `Finset.range (n + 1)`. -/
theorem symTrunc_subset_range (n i : ℕ) : symTrunc n i ⊆ Finset.range (n + 1) :=
  Finset.filter_subset _ _

/-- Monotonicity of `symTrunc n i` in `i`. -/
theorem symTrunc_mono {n i₁ i₂ : ℕ} (h : i₁ ≤ i₂) : symTrunc n i₁ ⊆ symTrunc n i₂ := by
  intro k hk
  rw [mem_symTrunc_iff] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rcases hk.2 with h1 | h2
  · left; omega
  · right; omega

/-- When `2 * i > n`, `symTrunc n i = Finset.range (n + 1)`. -/
theorem symTrunc_eq_range_of_gt {n i : ℕ} (hi : n < 2 * i) :
    symTrunc n i = Finset.range (n + 1) := by
  ext k
  simp only [mem_symTrunc_iff, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · intro h; exact h.1
  · intro hk; refine ⟨hk, ?_⟩; omega

/-- When `2 * i ≤ n`, `k ∈ range (n + 1) \ symTrunc n i ↔ i ≤ k ∧ k ≤ n - i`. -/
theorem notMem_symTrunc_iff {n i k : ℕ} (hk : k ≤ n) :
    k ∉ symTrunc n i ↔ i ≤ k ∧ k + i ≤ n := by
  rw [mem_symTrunc_iff]
  omega

/-- Cardinality of `symTrunc n i` equals `2 * i` whenever `2 * i ≤ n`. -/
theorem card_symTrunc_of_le {n i : ℕ} (hi : 2 * i ≤ n) : (symTrunc n i).card = 2 * i := by
  have heq : symTrunc n i = Finset.range i ∪ (Finset.Icc (n + 1 - i) n) := by
    ext k
    simp only [mem_symTrunc_iff, Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Icc (n + 1 - i) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Icc]
  omega

/-- Total degree of `-p` equals total degree of `p`. -/
theorem totalDegree_neg {R : Type*} [CommRing R] {σ : Type*} (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  simp [totalDegree, support_neg]

/-- Total degree of `a - b` is at most `max a.totalDegree b.totalDegree`. -/
theorem totalDegree_sub {R : Type*} [CommRing R] {σ : Type*} (a b : MvPolynomial σ R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg, ← totalDegree_neg b]
  exact totalDegree_add a (-b)

/-- `X s` has `totalDegree ≤ 1` over any commutative semiring. -/
theorem totalDegree_X_le {R : Type*} [CommSemiring R] {σ : Type*} (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

/-- Converts an `AffineHyperplane R n` into its degree-`≤ 1` multivariate polynomial
`(∑ i, C (normal i) * X i) - C offset`. -/
noncomputable def hyperplaneToPoly {R : Type*} [CommRing R] {n : ℕ} (H : AffineHyperplane R n) :
    MvPolynomial (Fin n) R :=
  (∑ i : Fin n, C (H.normal i) * X i) - C H.offset

/-- Evaluating `hyperplaneToPoly H` on `x : Fin n → Bool` gives `H.evalBool x - H.offset`. -/
theorem evalBoolPoly_hyperplaneToPoly {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) (x : Fin n → Bool) :
    evalBoolPoly (hyperplaneToPoly H) x = H.evalBool x - H.offset := by
  unfold hyperplaneToPoly AffineHyperplane.evalBool evalBoolPoly
  rw [map_sub, map_sum, eval_C]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, eval_C, eval_X, boolVec]
  cases x i <;> simp

/-- `evalBoolPoly (hyperplaneToPoly H) x = 0` iff `H.containsBool x`. -/
theorem evalBoolPoly_hyperplaneToPoly_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) (x : Fin n → Bool) :
    evalBoolPoly (hyperplaneToPoly H) x = 0 ↔ H.containsBool x := by
  rw [evalBoolPoly_hyperplaneToPoly, sub_eq_zero]
  rfl

/-- Every `hyperplaneToPoly H` has `totalDegree ≤ 1`. -/
theorem totalDegree_hyperplaneToPoly_le {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) : (hyperplaneToPoly H).totalDegree ≤ 1 := by
  unfold hyperplaneToPoly
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine totalDegree_finsetSum_le fun i _ => ?_
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le i)

/-- Coefficient of `Finsupp.single i 1` in `hyperplaneToPoly H` equals `H.normal i`. -/
theorem coeff_single_hyperplaneToPoly {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) (i : Fin n) :
    (hyperplaneToPoly H).coeff (Finsupp.single i 1) = H.normal i := by
  classical
  unfold hyperplaneToPoly
  rw [coeff_sub, coeff_C, ite_eq_right (fun h => absurd h (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))),
    sub_zero]
  change (lcoeff R (Finsupp.single i 1)) (∑ j : Fin n, C (H.normal j) * X j) = H.normal i
  rw [map_sum]
  simp only [lcoeff_apply, C_mul_X_eq_monomial, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
      hji ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)
    rw [ite_eq_right (fun h => absurd h hne)]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- If `H.normal ≠ 0`, then `hyperplaneToPoly H` has `totalDegree = 1`. -/
theorem totalDegree_hyperplaneToPoly_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {H : AffineHyperplane R n} (hH : H.normal ≠ 0) :
    (hyperplaneToPoly H).totalDegree = 1 := by
  apply le_antisymm (totalDegree_hyperplaneToPoly_le H)
  have hex : ∃ i : Fin n, H.normal i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (funext h)
  obtain ⟨i, hi⟩ := hex
  have hmem : Finsupp.single i 1 ∈ (hyperplaneToPoly H).support := by
    rw [mem_support_iff, coeff_single_hyperplaneToPoly]
    exact hi
  simpa using le_totalDegree hmem

/-- Constant coefficient `0` of `hyperplaneToPoly H` equals `-H.offset`. -/
theorem coeff_zero_hyperplaneToPoly {R : Type*} [CommRing R] {n : ℕ}
    (H : AffineHyperplane R n) : (hyperplaneToPoly H).coeff 0 = -H.offset := by
  classical
  unfold hyperplaneToPoly
  rw [coeff_sub, coeff_C]
  simp only [↓reduceIte]
  have hz : (∑ i : Fin n, C (H.normal i) * X i).coeff 0 = 0 := by
    change (lcoeff R 0) (∑ i : Fin n, C (H.normal i) * X i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [lcoeff_apply, C_mul_X_eq_monomial, coeff_monomial]
    simp
  rw [hz, zero_sub]

/-- Any exponent vector `s : Fin n →₀ ℕ` of total weight `≤ 1` is either `0` or `Finsupp.single i 1`. -/
theorem finsupp_sum_le_one_cases {n : ℕ} {s : Fin n →₀ ℕ} (hs : s.sum (fun _ e => e) ≤ 1) :
    s = 0 ∨ ∃ i : Fin n, s = Finsupp.single i 1 := by
  classical
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · right
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hsi_pos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsi_le : s i ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hs
    have hsi : s i = 1 := by omega
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [hsi]
    · have hj0 : s j = 0 := by
        by_contra hnz
        have hjmem : j ∈ s.support := Finsupp.mem_support_iff.mpr hnz
        have hsub : ({j, i} : Finset (Fin n)) ⊆ s.support := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Nat.zero_le _) (f := fun k => s k)
        rw [Finset.sum_pair hj] at hsum
        have hj1 : 1 ≤ s j := Nat.pos_of_ne_zero hnz
        have hsum_s : ∑ k ∈ s.support, s k = s.sum (fun _ e => e) := rfl
        omega
      simp [Ne.symm hj, hj0]

/-- Every polynomial `ℓ` with `ℓ.totalDegree ≤ 1` equals `hyperplaneToPoly H` for an explicit
`AffineHyperplane R n`, and `ℓ.totalDegree = 1 ↔ H.normal ≠ 0`. -/
theorem exists_affineHyperplane_of_totalDegree_le_one {R : Type*} [CommRing R] {n : ℕ}
    {ℓ : MvPolynomial (Fin n) R} (hdeg : ℓ.totalDegree ≤ 1) :
    ∃ H : AffineHyperplane R n, ℓ = hyperplaneToPoly H ∧ (ℓ.totalDegree = 1 ↔ H.normal ≠ 0) := by
  classical
  let H : AffineHyperplane R n :=
    ⟨fun i => ℓ.coeff (Finsupp.single i 1), -(ℓ.coeff 0)⟩
  have heq : ℓ = hyperplaneToPoly H := by
    ext s
    by_cases hs : s ∈ ℓ.support
    · have hsum : s.sum (fun _ e => e) ≤ 1 := (le_totalDegree hs).trans hdeg
      rcases finsupp_sum_le_one_cases hsum with rfl | ⟨i, rfl⟩
      · rw [coeff_zero_hyperplaneToPoly]; simp [H]
      · rw [coeff_single_hyperplaneToPoly]
    · have h0 : ℓ.coeff s = 0 := notMem_support_iff.mp hs
      by_cases hsum : s.sum (fun _ e => e) ≤ 1
      · rcases finsupp_sum_le_one_cases hsum with rfl | ⟨i, rfl⟩
        · rw [coeff_zero_hyperplaneToPoly]; simp [H, h0]
        · rw [coeff_single_hyperplaneToPoly]
      · have hgt : ℓ.totalDegree < ∑ i ∈ s.support, s i := by
          have h1 : 1 < s.sum (fun _ e => e) := Nat.lt_of_not_ge hsum
          have hsum_s : ∑ i ∈ s.support, s i = s.sum (fun _ e => e) := rfl
          omega
        have hH0 : (hyperplaneToPoly H).coeff s = 0 :=
          coeff_eq_zero_of_totalDegree_lt ((totalDegree_hyperplaneToPoly_le H).trans_lt (by
            have h1 : 1 < s.sum (fun _ e => e) := Nat.lt_of_not_ge hsum
            exact h1))
        rw [h0, hH0]
  refine ⟨H, heq, ?_⟩
  constructor
  · intro h1 hn
    have heqC : hyperplaneToPoly H = C (-H.offset) := by
      unfold hyperplaneToPoly
      rw [hn]
      simp [sub_eq_add_neg]
    rw [heq, heqC, totalDegree_C] at h1
    omega
  · intro hn
    rw [heq]
    exact totalDegree_hyperplaneToPoly_eq_one hn

/-- Predicate that a polynomial `P` belongs to `H_n` (is a product of affine linear polynomials)
and has total degree at most `d`. -/
def IsHyperplaneProdPoly (n : ℕ) (F : Type*) [CommRing F] (d : ℕ)
    (P : MvPolynomial (Fin n) F) : Prop :=
  ∃ L : List (MvPolynomial (Fin n) F), (∀ ℓ ∈ L, ℓ.totalDegree ≤ 1) ∧ L.prod = P ∧
    P.totalDegree ≤ d

/-- Extracts `P.totalDegree ≤ d` from `IsHyperplaneProdPoly n F d P`. -/
theorem IsHyperplaneProdPoly.totalDegree_le {n d : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} (h : IsHyperplaneProdPoly n F d P) : P.totalDegree ≤ d := by
  rcases h with ⟨_, _, _, hdeg⟩
  exact hdeg

/-- Any finite product of polynomials of degree `≤ 1` satisfies `IsHyperplaneProdPoly`. -/
theorem isHyperplaneProdPoly_finsetProd {n : ℕ} {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, (f i).totalDegree ≤ 1) :
    IsHyperplaneProdPoly n F s.card (∏ i ∈ s, f i) := by
  classical
  have hlist : ∀ s : Finset ι, (∀ i ∈ s, (f i).totalDegree ≤ 1) →
      ∃ L : List (MvPolynomial (Fin n) F),
        (∀ ℓ ∈ L, ℓ.totalDegree ≤ 1) ∧ L.prod = ∏ i ∈ s, f i := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], fun _ h => by simp at h, by simp⟩
    | insert a s'' ha ih =>
      intro hf'
      obtain ⟨L, hL, hLprod⟩ := ih fun i hi => hf' i (Finset.mem_insert_of_mem hi)
      refine ⟨f a :: L, fun ℓ hℓ => ?_, ?_⟩
      · rcases List.mem_cons.mp hℓ with rfl | hℓt
        · exact hf' a (Finset.mem_insert_self a s'')
        · exact hL ℓ hℓt
      · rw [List.prod_cons, hLprod, Finset.prod_insert ha]
  obtain ⟨L, hL, hLprod⟩ := hlist s hf
  refine ⟨L, hL, hLprod, (totalDegree_finsetProd s f).trans ?_⟩
  calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => hf i hi
    _ = s.card := by simp

/-- A hyperplane cover `C : List (AffineHyperplane F n)` induces a polynomial in `H_n` of degree
at most `C.length` with the exact same zero set on `{0, 1}^n`. -/
theorem hyperplaneProdPoly_of_hyperplaneCover {F : Type*} [Field F] {n : ℕ}
    (C : List (AffineHyperplane F n)) :
    IsHyperplaneProdPoly n F C.length (C.map hyperplaneToPoly).prod ∧
    ∀ x : Fin n → Bool, evalBoolPoly (C.map hyperplaneToPoly).prod x = 0 ↔
      ∃ H ∈ C, H.containsBool x := by
  refine ⟨⟨C.map hyperplaneToPoly, ?_, rfl, ?_⟩, fun x => ?_⟩
  · intro ℓ hℓ
    rcases List.mem_map.mp hℓ with ⟨H, _, rfl⟩
    exact totalDegree_hyperplaneToPoly_le H
  · refine (totalDegree_list_prod _).trans ?_
    calc (List.map totalDegree (C.map hyperplaneToPoly)).sum
        ≤ (List.map (fun _ => 1) C).sum := by
          rw [List.map_map]
          induction C with
          | nil => simp
          | cons H t ih =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons]
            exact Nat.add_le_add (totalDegree_hyperplaneToPoly_le H) ih
      _ = C.length := by simp
  · rw [evalBoolPoly_listProd, List.map_map, List.prod_eq_zero_iff]
    simp only [List.mem_map, Function.comp_apply, evalBoolPoly_hyperplaneToPoly_eq_zero_iff]

/-- Converts any nonvanishing `P` satisfying `IsHyperplaneProdPoly n F d P` into a list `C` of
non-degenerate hyperplanes (`normal ≠ 0`) with `C.length ≤ d` and identical cube zero set. -/
theorem hyperplaneCover_of_hyperplaneProdPoly {F : Type*} [Field F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : IsHyperplaneProdPoly n F d P)
    (hnz : ∃ x : Fin n → Bool, evalBoolPoly P x ≠ 0) :
    ∃ C : List (AffineHyperplane F n), C.length ≤ d ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
      ∀ x : Fin n → Bool, (∃ H ∈ C, H.containsBool x) ↔ evalBoolPoly P x = 0 := by
  rcases hP with ⟨L, hLdeg, rfl, hdeg⟩
  rcases hnz with ⟨x0, hx0⟩
  have hPne : L.prod ≠ 0 := by
    intro h
    rw [h] at hx0
    simp [evalBoolPoly] at hx0
  have hLne : ∀ ℓ ∈ L, ℓ ≠ 0 := fun ℓ hℓ h0 => by
    subst h0
    exact hPne (List.prod_eq_zero hℓ)
  clear hPne
  have hLsplit : ∀ L : List (MvPolynomial (Fin n) F),
      (∀ ℓ ∈ L, ℓ.totalDegree ≤ 1) → (∀ ℓ ∈ L, ℓ ≠ 0) →
      ∃ C : List (AffineHyperplane F n),
        C.length = L.prod.totalDegree ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
        ∀ x : Fin n → Bool, (∃ H ∈ C, H.containsBool x) ↔ evalBoolPoly L.prod x = 0 := by
    intro L'
    induction L' with
    | nil =>
      intro _ _
      refine ⟨[], by simp, fun _ h => by simp at h, fun x => ?_⟩
      simp [evalBoolPoly]
    | cons ℓ t ih =>
      intro hdeg' hne'
      have hℓdeg : ℓ.totalDegree ≤ 1 := hdeg' ℓ (by simp)
      have hℓne : ℓ ≠ 0 := hne' ℓ (by simp)
      have htdeg : ∀ m ∈ t, m.totalDegree ≤ 1 := fun m hm => hdeg' m (by simp [hm])
      have htne : ∀ m ∈ t, m ≠ 0 := fun m hm => hne' m (by simp [hm])
      have htprod_ne : t.prod ≠ 0 := List.prod_ne_zero fun h0 => htne 0 h0 rfl
      obtain ⟨C, hClen, hCnz, hCiff⟩ := ih htdeg htne
      obtain ⟨H, hHℓ, hHdeg1⟩ := exists_affineHyperplane_of_totalDegree_le_one hℓdeg
      have hmuldeg : (ℓ * t.prod).totalDegree = ℓ.totalDegree + t.prod.totalDegree :=
        totalDegree_mul_of_isDomain hℓne htprod_ne
      by_cases hn0 : H.normal = 0
      · have hℓ0 : ℓ.totalDegree = 0 := by
          by_contra h
          have h1 : ℓ.totalDegree = 1 := by
            have := hℓdeg
            omega
          exact (hHdeg1.mp h1) hn0
        have hℓC : ℓ = MvPolynomial.C (ℓ.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hℓ0
        have hcne : ℓ.coeff 0 ≠ 0 := by
          intro h
          rw [h, C_0] at hℓC
          exact hℓne hℓC
        refine ⟨C, ?_, hCnz, fun x => ?_⟩
        · rw [List.prod_cons, hmuldeg, hℓ0, zero_add, hClen]
        · rw [List.prod_cons, evalBoolPoly_mul, mul_eq_zero, hCiff]
          have hℓval : evalBoolPoly ℓ x = ℓ.coeff 0 := by
            conv_lhs => rw [hℓC]
            exact evalBoolPoly_C _ x
          simp [hℓval, hcne]
      · have hℓ1 : ℓ.totalDegree = 1 := hHdeg1.mpr hn0
        refine ⟨H :: C, ?_, fun K hK => ?_, fun x => ?_⟩
        · rw [List.length_cons, List.prod_cons, hmuldeg, hℓ1, hClen, add_comm]
        · rcases List.mem_cons.mp hK with rfl | hKt
          · exact hn0
          · exact hCnz K hKt
        · rw [List.prod_cons, evalBoolPoly_mul, mul_eq_zero, ← hCiff x, hHℓ,
            evalBoolPoly_hyperplaneToPoly_eq_zero_iff]
          simp only [List.mem_cons, exists_eq_or_imp]
  obtain ⟨C, hClen, hCnz, hCiff⟩ := hLsplit L hLdeg hLne
  exact ⟨C, hClen.symm ▸ hdeg, hCnz, hCiff⟩

/-! ## Section 2: Inline Multilinear Combinatorial Nullstellensatz (`Thm 2.1`) & Alon–Füredi (`Thm 1.3`) -/

/-- A polynomial `P : MvPolynomial (Fin n) R` is multilinear if every variable has exponent `≤ 1`
in every monomial in its support. -/
def IsMultilinear {R : Type*} [CommSemiring R] {n : ℕ} (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ s ∈ P.support, ∀ i : Fin n, s i ≤ 1

/-- Reduces a monomial exponent vector modulo `X_i^2 - X_i`, clamping positive exponents to `1`. -/
noncomputable def redMon {n : ℕ} (s : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  s.mapRange (fun e => min e 1) (by simp)

/-- Every entry of `redMon s` is at most `1`. -/
theorem redMon_le_one {n : ℕ} (s : Fin n →₀ ℕ) (i : Fin n) : redMon s i ≤ 1 := by
  simp [redMon]

/-- Weight of `redMon s` is at most weight of `s`. -/
theorem redMon_sum_le {n : ℕ} (s : Fin n →₀ ℕ) :
    (redMon s).sum (fun _ e => e) ≤ s.sum (fun _ e => e) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  simp [redMon]

/-- Multilinear reduction of `P : MvPolynomial (Fin n) R` modulo `{X_i^2 - X_i}`. -/
noncomputable def multilinearRed {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  ∑ s ∈ P.support, monomial (redMon s) (P.coeff s)

/-- `multilinearRed P` is always multilinear. -/
theorem isMultilinear_multilinearRed {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) : IsMultilinear (multilinearRed P) := by
  classical
  intro t ht i
  rw [mem_support_iff, multilinearRed] at ht
  change (lcoeff R t) (∑ s ∈ P.support, monomial (redMon s) (P.coeff s)) ≠ 0 at ht
  rw [map_sum] at ht
  have hex : ∃ s ∈ P.support, (monomial (redMon s) (P.coeff s)).coeff t ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (Finset.sum_eq_zero h)
  rcases hex with ⟨s, _, hts⟩
  rw [coeff_monomial] at hts
  split_ifs at hts with hEq
  · rw [← hEq]
    exact redMon_le_one s i
  · exact False.elim (hts rfl)

/-- `multilinearRed P` never increases `totalDegree`. -/
theorem totalDegree_multilinearRed_le {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) : (multilinearRed P).totalDegree ≤ P.totalDegree := by
  classical
  unfold multilinearRed
  refine totalDegree_finsetSum_le fun s hs => ?_
  exact (totalDegree_monomial_le _ _).trans ((redMon_sum_le s).trans (le_totalDegree hs))

/-- On `{0, 1}^n`, `multilinearRed P` evaluates identically to `P`. -/
theorem evalBoolPoly_multilinearRed {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (multilinearRed P) x = evalBoolPoly P x := by
  classical
  unfold evalBoolPoly multilinearRed
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset (redMon s) (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [redMon, Finsupp.mapRange_apply]
  cases hxi : x i
  · simp only [boolVec_false R x hxi]
    cases hsi : s i with
    | zero => simp
    | succ k => simp
  · simp [boolVec_true R x hxi]

/-- **Theorem 2.1 (Combinatorial Nullstellensatz on `{0, 1}^n`):** over any commutative ring `R`,
a multilinear polynomial vanishing on all of `{0, 1}^n` is identically zero. -/
theorem theorem2_1_combinatorialNullstellensatz {R : Type*} [CommRing R] :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) R},
      IsMultilinear P → (∀ x : Fin n → Bool, evalBoolPoly P x = 0) → P = 0 := by
  intro n
  induction n with
  | zero =>
    intro P _ hvan
    have hC : P = C (P.coeff 0) := P.eq_C_of_isEmpty
    have hx : evalBoolPoly P (fun i => Fin.elim0 i) = P.coeff 0 := by
      conv_lhs => rw [hC]
      exact evalBoolPoly_C _ _
    have h0 : P.coeff 0 = 0 := by rw [← hx]; exact hvan _
    rw [hC, h0, C_0]
  | succ n ih =>
    intro P hml hvan
    let q := finSuccEquiv R n P
    have hdegq : q.natDegree ≤ 1 := by
      rw [natDegree_finSuccEquiv, degreeOf_le_iff]
      intro s hs
      exact hml s hs 0
    have hq_split : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hk : 1 < k + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegq hk)]
        simp
    have hml0 : IsMultilinear (q.coeff 0) := fun s hs i => by
      have hs' := mem_support_coeff_finSuccEquiv.mp hs
      simpa using hml (s.cons 0) hs' i.succ
    have hml1 : IsMultilinear (q.coeff 1) := fun s hs i => by
      have hs' := mem_support_coeff_finSuccEquiv.mp hs
      simpa using hml (s.cons 1) hs' i.succ
    have hvan0 : ∀ y : Fin n → Bool, evalBoolPoly (q.coeff 0) y = 0 := fun y => by
      have hv := hvan (Fin.cons false y)
      unfold evalBoolPoly at hv ⊢
      have hvec : boolVec R (Fin.cons false y) = Fin.cons 0 (boolVec R y) := by
        funext i; refine Fin.cases (by simp [boolVec]) (fun j => by simp [boolVec]) i
      rw [hvec, eval_eq_eval_mv_eval'] at hv
      have hqev : Polynomial.eval (0 : R) (Polynomial.map (eval (boolVec R y)) q) =
          eval (boolVec R y) (q.coeff 0) := by
        rw [hq_split]
        simp
      rwa [hqev] at hv
    have hvan1 : ∀ y : Fin n → Bool, evalBoolPoly (q.coeff 1) y = 0 := fun y => by
      have hv := hvan (Fin.cons true y)
      unfold evalBoolPoly at hv ⊢
      have hvec : boolVec R (Fin.cons true y) = Fin.cons 1 (boolVec R y) := by
        funext i; refine Fin.cases (by simp [boolVec]) (fun j => by simp [boolVec]) i
      rw [hvec, eval_eq_eval_mv_eval'] at hv
      have hqev : Polynomial.eval (1 : R) (Polynomial.map (eval (boolVec R y)) q) =
          eval (boolVec R y) (q.coeff 0) + eval (boolVec R y) (q.coeff 1) := by
        rw [hq_split]
        simp
      rw [hqev] at hv
      have h0' : eval (boolVec R y) (q.coeff 0) = 0 := hvan0 y
      rw [h0', zero_add] at hv
      exact hv
    have ha0 : q.coeff 0 = 0 := ih hml0 hvan0
    have ha1 : q.coeff 1 = 0 := ih hml1 hvan1
    have hq0 : q = 0 := by rw [hq_split, ha0, ha1]; simp
    exact (finSuccEquiv R n).injective (by simpa [q] using hq0)

/-- Indicator polynomial `c * ∏_{i} (if a_i then X_i else 1 - X_i)` on `{0, 1}^n`. -/
noncomputable def cubeIndicatorPoly {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (a : Fin n → Bool) : MvPolynomial (Fin n) R :=
  C c * ∏ i : Fin n, if a i = true then X i else 1 - X i

/-- `cubeIndicatorPoly c a` is multilinear. -/
theorem isMultilinear_cubeIndicatorPoly {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (a : Fin n → Bool) : IsMultilinear (cubeIndicatorPoly c a) := by
  classical
  intro s hs i
  suffices h : (cubeIndicatorPoly c a).degreeOf i ≤ 1 from (degreeOf_le_iff.mp h) s hs
  unfold cubeIndicatorPoly
  refine (degreeOf_mul_le i _ _).trans ?_
  rw [degreeOf_C, zero_add]
  have hprod : ∀ S : Finset (Fin n),
      (∏ k ∈ S, (if a k = true then (X k : MvPolynomial (Fin n) R) else 1 - X k)).degreeOf i ≤
        if i ∈ S then 1 else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hjS ih =>
      rw [Finset.prod_insert hjS]
      refine (degreeOf_mul_le i _ _).trans ?_
      have hfactor : (if a j = true then (X j : MvPolynomial (Fin n) R) else 1 - X j).degreeOf i ≤
          if i = j then 1 else 0 := by
        by_cases haj : a j = true
        · simp only [haj, ↓reduceIte]
          by_cases hij : i = j
          · subst hij; simpa using (degreeOf_le_totalDegree (X i : MvPolynomial (Fin n) R) i).trans
              (totalDegree_X_le i)
          · simp [hij, degreeOf_X_of_ne hij]
        · simp only [haj, Bool.false_eq_true, ↓reduceIte]
          refine (degreeOf_sub_le i 1 (X j : MvPolynomial (Fin n) R)).trans ?_
          rw [degreeOf_one]
          by_cases hij : i = j
          · subst hij; simpa using (degreeOf_le_totalDegree (X i : MvPolynomial (Fin n) R) i).trans
              (totalDegree_X_le i)
          · simp [hij, degreeOf_X_of_ne hij]
      refine (Nat.add_le_add hfactor ih).trans ?_
      by_cases hij : i = j
      · subst hij; simp [hjS]
      · simp [hij]
  exact (hprod Finset.univ).trans (by simp)

/-- The top monomial `fun _ => 1` has coefficient `± c` in `cubeIndicatorPoly c a`, so when
`c ≠ 0`, `(cubeIndicatorPoly c a).totalDegree ≥ n`. -/
theorem totalDegree_cubeIndicatorPoly_ge {R : Type*} [CommRing R] {n : ℕ}
    {c : R} (hc : c ≠ 0) (a : Fin n → Bool) : n ≤ (cubeIndicatorPoly c a).totalDegree := by
  classical
  let indMon : Finset (Fin n) → (Fin n →₀ ℕ) := fun S => ∑ i ∈ S, Finsupp.single i 1
  have hdeg0 : ∀ (S : Finset (Fin n)) (j : Fin n), j ∉ S →
      (∏ i ∈ S, (if a i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)).degreeOf j = 0 := by
    intro S j hjS
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S' hkS' ih =>
      have hjk : j ≠ k := fun h => hjS (h ▸ Finset.mem_insert_self k S')
      have hjS' : j ∉ S' := fun h => hjS (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hkS']
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le j _ _).trans ?_)
      have hf : (if a k = true then (X k : MvPolynomial (Fin n) R) else 1 - X k).degreeOf j = 0 := by
        by_cases hak : a k = true
        · simp only [hak, ↓reduceIte]; exact degreeOf_X_of_ne hjk
        · simp only [hak, Bool.false_eq_true, ↓reduceIte]
          refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le j 1 (X k : MvPolynomial (Fin n) R)).trans ?_)
          simp [degreeOf_one, degreeOf_X_of_ne hjk]
      rw [hf, ih hjS']
  have hcoeff_prod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (if a i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)).coeff (indMon S) =
      ∏ i ∈ S, (if a i = true then (1 : R) else -1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [indMon]
    | insert j S' hjS' ih =>
      rw [Finset.prod_insert hjS', Finset.prod_insert hjS']
      have hind_eq : indMon (insert j S') = Finsupp.single j 1 + indMon S' := by
        simp [indMon, Finset.sum_insert hjS']
      by_cases haj : a j = true
      · simp only [haj, ↓reduceIte, one_mul]
        rw [hind_eq, coeff_X_mul, ih]
      · simp only [haj, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul, coeff_sub]
        have h0 : (∏ i ∈ S', (if a i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)).coeff
            (indMon (insert j S')) = 0 := by
          by_contra hnz
          have hmem : indMon (insert j S') ∈
              (∏ i ∈ S', (if a i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)).support :=
            mem_support_iff.mpr hnz
          have hle : (indMon (insert j S')) j ≤
              (∏ i ∈ S', (if a i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)).degreeOf j :=
            degreeOf_le_iff.mp le_rfl (indMon (insert j S')) hmem
          rw [hdeg0 S' j hjS'] at hle
          have hval : (indMon (insert j S')) j = 1 := by
            rw [hind_eq]
            have hS'j : (indMon S') j = 0 := by
              simp only [indMon, Finsupp.finsetSum_apply, Finsupp.single_apply]
              exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => absurd (h ▸ hk) hjS'
            simp [hS'j]
          omega
        rw [h0, zero_sub, hind_eq, coeff_X_mul, ih, neg_one_mul]
  let topMon : Fin n →₀ ℕ := indMon Finset.univ
  have hcoeff_top : (cubeIndicatorPoly c a).coeff topMon =
      c * ∏ i : Fin n, (if a i = true then (1 : R) else -1) := by
    unfold cubeIndicatorPoly
    rw [coeff_C_mul]
    exact congrArg (c * ·) (hcoeff_prod Finset.univ)
  have hsq : (∏ i : Fin n, (if a i = true then (1 : R) else -1)) *
      (∏ i : Fin n, (if a i = true then (1 : R) else -1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    cases a i <;> simp
  have hnz : (cubeIndicatorPoly c a).coeff topMon ≠ 0 := by
    rw [hcoeff_top]
    intro h
    have hmul := congrArg (· * ∏ i : Fin n, (if a i = true then (1 : R) else -1)) h
    rw [mul_assoc, hsq, mul_one, zero_mul] at hmul
    exact hc hmul
  have hmem : topMon ∈ (cubeIndicatorPoly c a).support := mem_support_iff.mpr hnz
  have hsum_top : topMon.sum (fun _ e => e) = n := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hval : ∀ i : Fin n, topMon i = 1 := fun i => by
      simp only [topMon, indMon, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp [hval]
  have hle := le_totalDegree hmem
  rw [hsum_top] at hle
  exact hle

/-- Evaluating `cubeIndicatorPoly c a` at `x` gives `c` if `x = a`, and `0` otherwise. -/
theorem evalBoolPoly_cubeIndicatorPoly {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (a x : Fin n → Bool) :
    evalBoolPoly (cubeIndicatorPoly c a) x = if x = a then c else 0 := by
  unfold cubeIndicatorPoly evalBoolPoly
  rw [map_mul, eval_C, map_prod]
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte]
    have hprod : (∏ i : Fin n, eval (boolVec R x)
        (if x i = true then (X i : MvPolynomial (Fin n) R) else 1 - X i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      cases hxi : x i
      · simp [hxi, boolVec]
      · simp [hxi, boolVec]
    rw [hprod, mul_one]
  · simp only [hxa, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ a i := by
      by_contra h
      push Not at h
      exact hxa (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have h0 : eval (boolVec R x)
        (if a i0 = true then (X i0 : MvPolynomial (Fin n) R) else 1 - X i0) = 0 := by
      cases hx : x i0 <;> cases ha : a i0
      · exact False.elim (hi0 (hx.trans ha.symm))
      · simp [hx, boolVec]
      · simp [hx, boolVec]
      · exact False.elim (hi0 (hx.trans ha.symm))
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) h0, mul_zero]

/-- **Theorem 1.3 (Alon–Füredi on `{0, 1}^n`):** any polynomial over `[CommRing R]` that
vanishes on `{0, 1}^n \ {a}` and is nonzero at `a` has total degree at least `n`. -/
theorem theorem1_3_alonFuredi_poly {R : Type*} [CommRing R] {n : ℕ}
    {P : MvPolynomial (Fin n) R} {a : Fin n → Bool}
    (hvan : ∀ x : Fin n → Bool, x ≠ a → evalBoolPoly P x = 0)
    (ha : evalBoolPoly P a ≠ 0) : n ≤ P.totalDegree := by
  let Q : MvPolynomial (Fin n) R := multilinearRed P
  let ind : MvPolynomial (Fin n) R := cubeIndicatorPoly (evalBoolPoly P a) a
  have hdiff_ml : IsMultilinear (Q - ind) := by
    intro s hs i
    have hsub := support_sub (Fin n) Q ind hs
    rcases Finset.mem_union.mp hsub with hQ | hI
    · exact isMultilinear_multilinearRed P s hQ i
    · exact isMultilinear_cubeIndicatorPoly (evalBoolPoly P a) a s hI i
  have hdiff_van : ∀ x : Fin n → Bool, evalBoolPoly (Q - ind) x = 0 := fun x => by
    rw [evalBoolPoly_sub, evalBoolPoly_multilinearRed, evalBoolPoly_cubeIndicatorPoly]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, hvan x hxa]
  have hQeq : Q = ind := sub_eq_zero.mp (theorem2_1_combinatorialNullstellensatz hdiff_ml hdiff_van)
  have hge := totalDegree_cubeIndicatorPoly_ge ha a
  have hQdeg : n ≤ Q.totalDegree := hQeq ▸ hge
  exact hQdeg.trans (totalDegree_multilinearRed_le P)

/-! ## Section 3: Finite-Degree Closures `Z-cl`, `Z*-cl`, `h-cl`, `h*-cl` -/

/-- The degree-`d` finite-degree Zariski closure `Z-cl_{n, d}(S) ⊆ {0, 1}^n`. -/
noncomputable def zClosurePts (n : ℕ) (F : Type*) [Field F] (d : ℕ)
    (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
      (∀ y ∈ S, evalBoolPoly P y = 0) → evalBoolPoly P x = 0

/-- Membership characterization for `zClosurePts`. -/
@[simp] theorem mem_zClosurePts {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    {S : Finset (Fin n → Bool)} {x : Fin n → Bool} :
    x ∈ zClosurePts n F d S ↔
      ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
        (∀ y ∈ S, evalBoolPoly P y = 0) → evalBoolPoly P x = 0 := by
  simp [zClosurePts]

/-- The degree-`d` weight-determined Zariski closure `Z*-cl_{n, d}(E) ⊆ [0, n]`. -/
noncomputable def zStarClosure (n : ℕ) (F : Type*) [Field F] (d : ℕ) (E : Finset ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun j =>
    weightLayer n j ⊆ zClosurePts n F d (cubeWeightSet n E)

/-- Membership characterization for `zStarClosure`. -/
@[simp] theorem mem_zStarClosure {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    {E : Finset ℕ} {j : ℕ} :
    j ∈ zStarClosure n F d E ↔
      j ≤ n ∧ weightLayer n j ⊆ zClosurePts n F d (cubeWeightSet n E) := by
  simp [zStarClosure, Finset.mem_range]

/-- The degree-`d` hyperplane closure `h-cl_{n, d}(S) ⊆ {0, 1}^n`. -/
noncomputable def hClosurePts (n : ℕ) (F : Type*) [Field F] (d : ℕ)
    (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ P : MvPolynomial (Fin n) F, IsHyperplaneProdPoly n F d P →
      (∀ y ∈ S, evalBoolPoly P y = 0) → evalBoolPoly P x = 0

/-- Membership characterization for `hClosurePts`. -/
@[simp] theorem mem_hClosurePts {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    {S : Finset (Fin n → Bool)} {x : Fin n → Bool} :
    x ∈ hClosurePts n F d S ↔
      ∀ P : MvPolynomial (Fin n) F, IsHyperplaneProdPoly n F d P →
        (∀ y ∈ S, evalBoolPoly P y = 0) → evalBoolPoly P x = 0 := by
  simp [hClosurePts]

/-- The degree-`d` weight-determined hyperplane closure `h*-cl_{n, d}(E) ⊆ [0, n]`. -/
noncomputable def hStarClosure (n : ℕ) (F : Type*) [Field F] (d : ℕ) (E : Finset ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun j =>
    weightLayer n j ⊆ hClosurePts n F d (cubeWeightSet n E)

/-- Membership characterization for `hStarClosure`. -/
@[simp] theorem mem_hStarClosure {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    {E : Finset ℕ} {j : ℕ} :
    j ∈ hStarClosure n F d E ↔
      j ≤ n ∧ weightLayer n j ⊆ hClosurePts n F d (cubeWeightSet n E) := by
  simp [hStarClosure, Finset.mem_range]

/-- `S ⊆ zClosurePts n F d S`. -/
theorem subset_zClosurePts {n : ℕ} {F : Type*} [Field F] {d : ℕ} (S : Finset (Fin n → Bool)) :
    S ⊆ zClosurePts n F d S := fun x hx =>
  mem_zClosurePts.mpr fun _ _ hP => hP x hx

/-- `S ⊆ hClosurePts n F d S`. -/
theorem subset_hClosurePts {n : ℕ} {F : Type*} [Field F] {d : ℕ} (S : Finset (Fin n → Bool)) :
    S ⊆ hClosurePts n F d S := fun x hx =>
  mem_hClosurePts.mpr fun _ _ hP => hP x hx

/-- `zClosurePts n F d S ⊆ hClosurePts n F d S`. -/
theorem zClosurePts_subset_hClosurePts {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (S : Finset (Fin n → Bool)) :
    zClosurePts n F d S ⊆ hClosurePts n F d S := by
  intro x hx
  rw [mem_zClosurePts] at hx
  rw [mem_hClosurePts]
  intro P hP hvan
  exact hx P hP.totalDegree_le hvan

/-- `cubeWeightSet n (zStarClosure n F d E) ⊆ zClosurePts n F d (cubeWeightSet n E)`. -/
theorem cubeWeightSet_zStarClosure_subset {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (E : Finset ℕ) :
    cubeWeightSet n (zStarClosure n F d E) ⊆ zClosurePts n F d (cubeWeightSet n E) := by
  intro x hx
  rw [mem_cubeWeightSet, mem_zStarClosure] at hx
  exact hx.2 (mem_weightLayer.mpr rfl)

/-- `cubeWeightSet n (hStarClosure n F d E) ⊆ hClosurePts n F d (cubeWeightSet n E)`. -/
theorem cubeWeightSet_hStarClosure_subset {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (E : Finset ℕ) :
    cubeWeightSet n (hStarClosure n F d E) ⊆ hClosurePts n F d (cubeWeightSet n E) := by
  intro x hx
  rw [mem_cubeWeightSet, mem_hStarClosure] at hx
  exact hx.2 (mem_weightLayer.mpr rfl)

/-- `zStarClosure n F d E ⊆ hStarClosure n F d E`. -/
theorem zStarClosure_subset_hStarClosure {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (E : Finset ℕ) :
    zStarClosure n F d E ⊆ hStarClosure n F d E := by
  intro j hj
  rw [mem_zStarClosure] at hj
  rw [mem_hStarClosure]
  exact ⟨hj.1, hj.2.trans (zClosurePts_subset_hClosurePts _)⟩

/-- Permuting variables preserves `totalDegree` and `evalBoolPoly`. -/
theorem evalBoolPoly_rename {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) R) (x : Fin n → Bool) :
    evalBoolPoly (rename (σ : Fin n → Fin n) P) x = evalBoolPoly P (x ∘ σ) := by
  unfold evalBoolPoly
  rw [eval_rename]
  rfl

/-- `zClosurePts` of a symmetric set is symmetric, so `cubeWeightSet n (zStarClosure n F d E) =
zClosurePts n F d (cubeWeightSet n E)`. -/
theorem cubeWeightSet_zStarClosure_eq {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (E : Finset ℕ) :
    cubeWeightSet n (zStarClosure n F d E) = zClosurePts n F d (cubeWeightSet n E) := by
  apply Finset.Subset.antisymm (cubeWeightSet_zStarClosure_subset E)
  intro x hx
  rw [mem_cubeWeightSet, mem_zStarClosure]
  refine ⟨hammingWeight_le x, fun y hy => ?_⟩
  rw [mem_weightLayer] at hy
  obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq hy.symm
  rw [mem_zClosurePts] at hx ⊢
  intro P hdeg hvan
  have hP' : (rename (σ : Fin n → Fin n) P).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans hdeg
  have hvan' : ∀ z ∈ cubeWeightSet n E, evalBoolPoly (rename (σ : Fin n → Fin n) P) z = 0 := by
    intro z hz
    rw [evalBoolPoly_rename]
    exact hvan (z ∘ σ) ((isSymmetric_cubeWeightSet n E σ z).mpr hz)
  have hx0 := hx (rename (σ : Fin n → Fin n) P) hP' hvan'
  rwa [evalBoolPoly_rename, hσ] at hx0

/-- `hClosurePts` of a symmetric set is symmetric, so `cubeWeightSet n (hStarClosure n F d E) =
hClosurePts n F d (cubeWeightSet n E)`. -/
theorem cubeWeightSet_hStarClosure_eq {n : ℕ} {F : Type*} [Field F] {d : ℕ}
    (E : Finset ℕ) :
    cubeWeightSet n (hStarClosure n F d E) = hClosurePts n F d (cubeWeightSet n E) := by
  apply Finset.Subset.antisymm (cubeWeightSet_hStarClosure_subset E)
  intro x hx
  rw [mem_cubeWeightSet, mem_hStarClosure]
  refine ⟨hammingWeight_le x, fun y hy => ?_⟩
  rw [mem_weightLayer] at hy
  obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq hy.symm
  rw [mem_hClosurePts] at hx ⊢
  intro P hP hvan
  rcases hP with ⟨L, hLdeg, rfl, hdeg⟩
  let L' := L.map (rename (σ : Fin n → Fin n))
  have heq : L'.prod = rename (σ : Fin n → Fin n) L.prod := by
    simpa [L'] using (map_list_prod (rename (σ : Fin n → Fin n)) L).symm
  have hP' : IsHyperplaneProdPoly n F d L'.prod := by
    refine ⟨L', ?_, rfl, ?_⟩
    · intro ℓ' hℓ'
      rcases List.mem_map.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
      exact (totalDegree_rename_le _ _).trans (hLdeg ℓ hℓ)
    · rw [heq]
      exact (totalDegree_rename_le _ _).trans hdeg
  have hvan' : ∀ z ∈ cubeWeightSet n E, evalBoolPoly L'.prod z = 0 := by
    intro z hz
    rw [heq, evalBoolPoly_rename]
    exact hvan (z ∘ σ) ((isSymmetric_cubeWeightSet n E σ z).mpr hz)
  have hx0 := hx L'.prod hP' hvan'
  rwa [heq, evalBoolPoly_rename, hσ] at hx0

/-- **Proposition 2.2 (Closure-Operator and Degree-Antitonicity Laws):**
for both `Z*-cl` and `h*-cl`, on subsets `E ⊆ [0, n]`:
(a) the closure stays in `[0, n]`,
(b) `E ⊆ cl E`, monotonicity `A ⊆ B → cl A ⊆ cl B`, and idempotence `cl (cl E) = cl E`,
(c) antitonicity `cl_{d+1}(E) ⊆ cl_d(E)`. -/
theorem prop2_2_closure_properties (n : ℕ) (F : Type*) [Field F] :
    (∀ d E, zStarClosure n F d E ⊆ Finset.range (n + 1)) ∧
    (∀ d {E}, E ⊆ Finset.range (n + 1) → E ⊆ zStarClosure n F d E) ∧
    (∀ d {A B}, A ⊆ B → zStarClosure n F d A ⊆ zStarClosure n F d B) ∧
    (∀ d E, zStarClosure n F d (zStarClosure n F d E) = zStarClosure n F d E) ∧
    (∀ d E, zStarClosure n F (d + 1) E ⊆ zStarClosure n F d E) ∧
    (∀ d E, hStarClosure n F d E ⊆ Finset.range (n + 1)) ∧
    (∀ d {E}, E ⊆ Finset.range (n + 1) → E ⊆ hStarClosure n F d E) ∧
    (∀ d {A B}, A ⊆ B → hStarClosure n F d A ⊆ hStarClosure n F d B) ∧
    (∀ d E, hStarClosure n F d (hStarClosure n F d E) = hStarClosure n F d E) ∧
    (∀ d E, hStarClosure n F (d + 1) E ⊆ hStarClosure n F d E) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d E j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_zStarClosure.mp hj).1)
  · intro d E hE j hj
    rw [mem_zStarClosure]
    refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hj)), fun x hx => ?_⟩
    exact subset_zClosurePts _ (mem_cubeWeightSet.mpr (by rw [mem_weightLayer.mp hx]; exact hj))
  · intro d A B hAB j hj
    rw [mem_zStarClosure] at hj ⊢
    refine ⟨hj.1, fun x hx => ?_⟩
    have hxA := mem_zClosurePts.mp (hj.2 hx)
    rw [mem_zClosurePts]
    intro P hdeg hvan
    exact hxA P hdeg fun y hy => hvan y (cubeWeightSet_mono hAB hy)
  · intro d E
    apply Finset.Subset.antisymm
    · intro j hj
      rw [mem_zStarClosure] at hj ⊢
      refine ⟨hj.1, fun x hx => ?_⟩
      have hx1 := mem_zClosurePts.mp (hj.2 hx)
      rw [mem_zClosurePts]
      intro P hdeg hvan
      refine hx1 P hdeg fun y hy => ?_
      rw [cubeWeightSet_zStarClosure_eq] at hy
      exact mem_zClosurePts.mp hy P hdeg hvan
    · intro j hj
      rw [mem_zStarClosure] at hj ⊢
      refine ⟨hj.1, fun x hx => ?_⟩
      exact subset_zClosurePts _ (mem_cubeWeightSet.mpr (by
        rw [mem_weightLayer.mp hx]
        exact mem_zStarClosure.mpr hj))
  · intro d E j hj
    rw [mem_zStarClosure] at hj ⊢
    refine ⟨hj.1, fun x hx => ?_⟩
    have hx1 := mem_zClosurePts.mp (hj.2 hx)
    rw [mem_zClosurePts]
    intro P hdeg hvan
    exact hx1 P (hdeg.trans (Nat.le_succ d)) hvan
  · intro d E j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_hStarClosure.mp hj).1)
  · intro d E hE j hj
    rw [mem_hStarClosure]
    refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE hj)), fun x hx => ?_⟩
    exact subset_hClosurePts _ (mem_cubeWeightSet.mpr (by rw [mem_weightLayer.mp hx]; exact hj))
  · intro d A B hAB j hj
    rw [mem_hStarClosure] at hj ⊢
    refine ⟨hj.1, fun x hx => ?_⟩
    have hxA := mem_hClosurePts.mp (hj.2 hx)
    rw [mem_hClosurePts]
    intro P hP hvan
    exact hxA P hP fun y hy => hvan y (cubeWeightSet_mono hAB hy)
  · intro d E
    apply Finset.Subset.antisymm
    · intro j hj
      rw [mem_hStarClosure] at hj ⊢
      refine ⟨hj.1, fun x hx => ?_⟩
      have hx1 := mem_hClosurePts.mp (hj.2 hx)
      rw [mem_hClosurePts]
      intro P hP hvan
      refine hx1 P hP fun y hy => ?_
      rw [cubeWeightSet_hStarClosure_eq] at hy
      exact mem_hClosurePts.mp hy P hP hvan
    · intro j hj
      rw [mem_hStarClosure] at hj ⊢
      refine ⟨hj.1, fun x hx => ?_⟩
      exact subset_hClosurePts _ (mem_cubeWeightSet.mpr (by
        rw [mem_weightLayer.mp hx]
        exact mem_hStarClosure.mpr hj))
  · intro d E j hj
    rw [mem_hStarClosure] at hj ⊢
    refine ⟨hj.1, fun x hx => ?_⟩
    have hx1 := mem_hClosurePts.mp (hj.2 hx)
    rw [mem_hClosurePts]
    intro P hP hvan
    rcases hP with ⟨L, hLdeg, rfl, hdeg⟩
    exact hx1 L.prod ⟨L, hLdeg, rfl, hdeg.trans (Nat.le_succ d)⟩ hvan

/-- Slice hyperplane `∑_{i} X_i - t` in `AffineHyperplane R n`. -/
def sliceHyperplane (R : Type*) [CommRing R] (n t : ℕ) : AffineHyperplane R n where
  normal := fun _ => 1
  offset := (t : R)

/-- `sliceHyperplane` evaluates to `hammingWeight x - t`, so `containsBool ↔ hammingWeight x = t`
over `[CharZero R]`. -/
theorem sliceHyperplane_containsBool_iff {R : Type*} [CommRing R] [CharZero R] {n t : ℕ}
    (x : Fin n → Bool) : (sliceHyperplane R n t).containsBool x ↔ hammingWeight x = t := by
  unfold AffineHyperplane.containsBool AffineHyperplane.evalBool sliceHyperplane hammingWeight
  rw [Finset.sum_boole]
  change (((Finset.univ.filter fun i : Fin n => x i = true).card : ℕ) : R) = (t : R) ↔
    (Finset.univ.filter fun i : Fin n => x i = true).card = t
  exact Nat.cast_inj

/-- For `n ≥ 1`, `sliceHyperplane R n t` has `normal ≠ 0` over `[Nontrivial R]`. -/
theorem sliceHyperplane_normal_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {n t : ℕ} (hn : 1 ≤ n) : (sliceHyperplane R n t).normal ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp [sliceHyperplane] at this

/-- Product of slice hyperplanes `∏_{t ∈ E} (∑_i X_i - t)`. -/
noncomputable def sliceProdPoly (F : Type*) [CommRing F] (n : ℕ) (E : Finset ℕ) :
    MvPolynomial (Fin n) F :=
  ∏ t ∈ E, hyperplaneToPoly (sliceHyperplane F n t)

/-- `sliceProdPoly` lies in `H_n` of degree `≤ E.card`. -/
theorem isHyperplaneProdPoly_sliceProdPoly (F : Type*) [CommRing F] (n : ℕ) (E : Finset ℕ) :
    IsHyperplaneProdPoly n F E.card (sliceProdPoly F n E) :=
  isHyperplaneProdPoly_finsetProd E _ fun _ _ => totalDegree_hyperplaneToPoly_le _

/-- Over `[Field F] [CharZero F]`, `sliceProdPoly F n E` vanishes on `x` iff `hammingWeight x ∈ E`. -/
theorem evalBoolPoly_sliceProdPoly_eq_zero_iff {F : Type*} [Field F] [CharZero F]
    {n : ℕ} {E : Finset ℕ} (x : Fin n → Bool) :
    evalBoolPoly (sliceProdPoly F n E) x = 0 ↔ hammingWeight x ∈ E := by
  unfold sliceProdPoly
  rw [evalBoolPoly_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨t, ht, h0⟩
    rw [evalBoolPoly_hyperplaneToPoly_eq_zero_iff, sliceHyperplane_containsBool_iff] at h0
    exact h0 ▸ ht
  · intro hx
    exact ⟨hammingWeight x, hx,
      (evalBoolPoly_hyperplaneToPoly_eq_zero_iff _ _).mpr ((sliceHyperplane_containsBool_iff x).mpr rfl)⟩

/-- **Proposition 3.2:** if `E ⊆ [0, n]` and `E.card ≤ d`, then all four finite-degree closures
(`Z*-cl`, `Z-cl`, `h*-cl`, `h-cl`) coincide with `E`. -/
theorem prop3_2_small_card_closure {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) (hcard : E.card ≤ d) :
    hStarClosure n F d E = E ∧
    zStarClosure n F d E = E ∧
    hClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E ∧
    zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E := by
  have hhStar : hStarClosure n F d E = E := by
    apply Finset.Subset.antisymm
    · intro j hj
      rw [mem_hStarClosure] at hj
      obtain ⟨x, hx⟩ := weightLayer_nonempty hj.1
      have hxc := mem_hClosurePts.mp (hj.2 hx)
      have hP := isHyperplaneProdPoly_sliceProdPoly F n E
      rcases hP with ⟨L, hL, hLprod, hLdeg⟩
      have hP' : IsHyperplaneProdPoly n F d (sliceProdPoly F n E) :=
        ⟨L, hL, hLprod, hLdeg.trans hcard⟩
      have hvan : ∀ y ∈ cubeWeightSet n E, evalBoolPoly (sliceProdPoly F n E) y = 0 := by
        intro y hy
        exact (evalBoolPoly_sliceProdPoly_eq_zero_iff y).mpr (mem_cubeWeightSet.mp hy)
      have h0 := hxc (sliceProdPoly F n E) hP' hvan
      rw [evalBoolPoly_sliceProdPoly_eq_zero_iff, mem_weightLayer.mp hx] at h0
      exact h0
    · exact (prop2_2_closure_properties n F).2.2.2.2.2.2.1 d hE
  have hzStar : zStarClosure n F d E = E := by
    apply Finset.Subset.antisymm
    · exact (zStarClosure_subset_hStarClosure E).trans hhStar.le
    · exact (prop2_2_closure_properties n F).2.1 d hE
  refine ⟨hhStar, hzStar, ?_, ?_⟩
  · rw [← cubeWeightSet_hStarClosure_eq, hhStar]
  · rw [← cubeWeightSet_zStarClosure_eq, hzStar]

/-- **Lemma 3.3 (Closure Builder Lemma):** if `E ⊆ [0, n]` and `d + 1 ≤ E.card`, then
`[0, min E] ∪ [max E, n] ⊆ Z*-cl_{n, d}(E)`. -/
theorem lemma3_3_closureBuilder {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) (hcard : d + 1 ≤ E.card) :
    let hne : E.Nonempty := Finset.card_pos.mp (by omega)
    ∀ j ≤ n, (j ≤ E.min' hne ∨ E.max' hne ≤ j) → j ∈ zStarClosure n F d E := by
  intro hne j hj hrel
  by_cases hjm : j = E.min' hne
  · subst hjm
    exact (prop2_2_closure_properties n F).2.1 d hE (E.min'_mem hne)
  by_cases hjM : j = E.max' hne
  · subst hjM
    exact (prop2_2_closure_properties n F).2.1 d hE (E.max'_mem hne)
  rcases hrel with hlt | hgt
  · have hjlt : j < E.min' hne := Nat.lt_of_le_of_ne hlt hjm
    have hn_pos : 1 ≤ n := by
      have hm_le : E.min' hne ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE (E.min'_mem hne)))
      omega
    by_contra hnot
    rw [mem_zStarClosure] at hnot
    push Not at hnot
    have hnot_sub := hnot hj
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨a, ha_layer, ha_not⟩ := hnot_sub
    rw [mem_weightLayer] at ha_layer
    rw [mem_zClosurePts] at ha_not
    push Not at ha_not
    obtain ⟨P, hPdeg, hPvan, hPa⟩ := ha_not
    let S_tail : Finset ℕ := (Finset.Icc (j + 1) n) \ E
    let monoA : MvPolynomial (Fin n) F := ∏ i ∈ suppSet a, X i
    let Q : MvPolynomial (Fin n) F := P * monoA * sliceProdPoly F n S_tail
    have hE_sub_Icc : E ⊆ Finset.Icc (j + 1) n := by
      intro t ht
      rw [Finset.mem_Icc]
      have htm : E.min' hne ≤ t := Finset.min'_le E t ht
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE ht))
      omega
    have hStail_card : S_tail.card = (n - j) - E.card := by
      dsimp only [S_tail]
      rw [Finset.card_sdiff_of_subset hE_sub_Icc, Nat.card_Icc]
      omega
    have hmonoA_deg : monoA.totalDegree ≤ j := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ suppSet a, (X i : MvPolynomial (Fin n) F).totalDegree
          ≤ ∑ _i ∈ suppSet a, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le i
        _ = (suppSet a).card := by simp
        _ = j := by rw [card_suppSet, ha_layer]
    have hQ_deg : Q.totalDegree ≤ n - 1 := by
      refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add (totalDegree_mul _ _)
        (isHyperplaneProdPoly_sliceProdPoly F n S_tail).totalDegree_le).trans ?_
      rw [hStail_card]
      have hE_le : E.card ≤ n - j := by
        simpa [Nat.card_Icc] using Finset.card_le_card hE_sub_Icc
      have h1 : P.totalDegree + monoA.totalDegree ≤ d + j := Nat.add_le_add hPdeg hmonoA_deg
      omega
    have hQ_van : ∀ x : Fin n → Bool, x ≠ a → evalBoolPoly Q x = 0 := by
      intro x hxa
      dsimp only [Q]
      rw [evalBoolPoly_mul, evalBoolPoly_mul]
      by_cases hsub : suppSet a ⊆ suppSet x
      · have hle : j ≤ hammingWeight x := by
          rw [← ha_layer, ← card_suppSet a, ← card_suppSet x]
          exact Finset.card_le_card hsub
        have hgt_j : j < hammingWeight x := by
          by_contra hle_j
          have heq_w : hammingWeight x = j := by omega
          have heq_s : suppSet a = suppSet x :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_suppSet, card_suppSet, ha_layer, heq_w])
          have heq_vec : x = a := (suppEquiv n).injective (by simpa [suppEquiv] using heq_s.symm)
          exact hxa heq_vec
        by_cases hxE : hammingWeight x ∈ E
        · have hPx : evalBoolPoly P x = 0 := hPvan x (mem_cubeWeightSet.mpr hxE)
          simp [hPx]
        · have hxS : hammingWeight x ∈ S_tail := by
            rw [Finset.mem_sdiff, Finset.mem_Icc]
            exact ⟨⟨by omega, hammingWeight_le x⟩, hxE⟩
          have hSx : evalBoolPoly (sliceProdPoly F n S_tail) x = 0 :=
            (evalBoolPoly_sliceProdPoly_eq_zero_iff x).mpr hxS
          simp [hSx]
      · rw [Finset.not_subset] at hsub
        obtain ⟨i0, hi0a, hi0x⟩ := hsub
        have hxi0 : x i0 = false := by
          simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi0x
          cases hx : x i0
          · rfl
          · exact False.elim (hi0x hx)
        have hmono0 : evalBoolPoly monoA x = 0 := by
          dsimp only [monoA]
          rw [evalBoolPoly_prod]
          exact Finset.prod_eq_zero hi0a (by simp [hxi0])
        simp [hmono0]
    have hQa : evalBoolPoly Q a ≠ 0 := by
      dsimp only [Q]
      rw [evalBoolPoly_mul, evalBoolPoly_mul]
      have hma : evalBoolPoly monoA a = 1 := by
        dsimp only [monoA]
        rw [evalBoolPoly_prod]
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      have hSa : evalBoolPoly (sliceProdPoly F n S_tail) a ≠ 0 := by
        rw [ne_eq, evalBoolPoly_sliceProdPoly_eq_zero_iff, ha_layer]
        intro hmem
        have := (Finset.mem_sdiff.mp hmem).1
        rw [Finset.mem_Icc] at this
        omega
      rw [hma, mul_one]
      exact mul_ne_zero hPa hSa
    have hAF := theorem1_3_alonFuredi_poly hQ_van hQa
    omega
  · have hjgt : E.max' hne < j := Nat.lt_of_le_of_ne hgt (Ne.symm hjM)
    have hn_pos : 1 ≤ n := by omega
    by_contra hnot
    rw [mem_zStarClosure] at hnot
    push Not at hnot
    have hnot_sub := hnot hj
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨a, ha_layer, ha_not⟩ := hnot_sub
    rw [mem_weightLayer] at ha_layer
    rw [mem_zClosurePts] at ha_not
    push Not at ha_not
    obtain ⟨P, hPdeg, hPvan, hPa⟩ := ha_not
    let S_head : Finset ℕ := (Finset.range j) \ E
    let monoC : MvPolynomial (Fin n) F := ∏ i ∈ (suppSet a)ᶜ, (1 - X i)
    let Q : MvPolynomial (Fin n) F := P * monoC * sliceProdPoly F n S_head
    have hE_sub_range : E ⊆ Finset.range j := by
      intro t ht
      rw [Finset.mem_range]
      have htM : t ≤ E.max' hne := Finset.le_max' E t ht
      omega
    have hShead_card : S_head.card = j - E.card := by
      dsimp only [S_head]
      rw [Finset.card_sdiff_of_subset hE_sub_range, Finset.card_range]
    have hmonoC_deg : monoC.totalDegree ≤ n - j := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have h1 : ∀ i : Fin n, (1 - X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 := fun i =>
        (totalDegree_sub 1 (X i)).trans (max_le (by simp) (totalDegree_X_le i))
      calc ∑ i ∈ (suppSet a)ᶜ, (1 - X i : MvPolynomial (Fin n) F).totalDegree
          ≤ ∑ _i ∈ (suppSet a)ᶜ, 1 := Finset.sum_le_sum fun i _ => h1 i
        _ = (suppSet a)ᶜ.card := by simp
        _ = n - j := by
          have := Finset.card_add_card_compl (suppSet a)
          rw [card_suppSet, ha_layer, Fintype.card_fin] at this
          omega
    have hQ_deg : Q.totalDegree ≤ n - 1 := by
      refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add (totalDegree_mul _ _)
        (isHyperplaneProdPoly_sliceProdPoly F n S_head).totalDegree_le).trans ?_
      rw [hShead_card]
      have hE_le : E.card ≤ j := by
        simpa [Finset.card_range] using Finset.card_le_card hE_sub_range
      have h1 : P.totalDegree + monoC.totalDegree ≤ d + (n - j) := Nat.add_le_add hPdeg hmonoC_deg
      omega
    have hQ_van : ∀ x : Fin n → Bool, x ≠ a → evalBoolPoly Q x = 0 := by
      intro x hxa
      dsimp only [Q]
      rw [evalBoolPoly_mul, evalBoolPoly_mul]
      by_cases hsub : (suppSet a)ᶜ ⊆ (suppSet x)ᶜ
      · have hsub' : suppSet x ⊆ suppSet a := Finset.compl_subset_compl.mp hsub
        have hlt_j : hammingWeight x < j := by
          by_contra hge_j
          have hle_w : hammingWeight x ≤ j := by
            rw [← ha_layer, ← card_suppSet a, ← card_suppSet x]
            exact Finset.card_le_card hsub'
          have heq_w : hammingWeight x = j := by omega
          have heq_s : suppSet x = suppSet a :=
            Finset.eq_of_subset_of_card_le hsub' (by rw [card_suppSet, card_suppSet, ha_layer, heq_w])
          have heq_vec : x = a := (suppEquiv n).injective (by simpa [suppEquiv] using heq_s)
          exact hxa heq_vec
        by_cases hxE : hammingWeight x ∈ E
        · have hPx : evalBoolPoly P x = 0 := hPvan x (mem_cubeWeightSet.mpr hxE)
          simp [hPx]
        · have hxS : hammingWeight x ∈ S_head := by
            rw [Finset.mem_sdiff, Finset.mem_range]
            exact ⟨hlt_j, hxE⟩
          have hSx : evalBoolPoly (sliceProdPoly F n S_head) x = 0 :=
            (evalBoolPoly_sliceProdPoly_eq_zero_iff x).mpr hxS
          simp [hSx]
      · rw [Finset.not_subset] at hsub
        obtain ⟨i0, hi0a, hi0x⟩ := hsub
        have hxi0 : x i0 = true := by
          simp only [Finset.mem_compl, suppSet, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hi0x
          exact hi0x
        have hmono0 : evalBoolPoly monoC x = 0 := by
          dsimp only [monoC]
          rw [evalBoolPoly_prod]
          refine Finset.prod_eq_zero hi0a ?_
          change evalBoolPoly (C (1 : F) - X i0) x = 0
          rw [evalBoolPoly_sub, evalBoolPoly_C, evalBoolPoly_X]
          simp [hxi0]
        simp [hmono0]
    have hQa : evalBoolPoly Q a ≠ 0 := by
      dsimp only [Q]
      rw [evalBoolPoly_mul, evalBoolPoly_mul]
      have hma : evalBoolPoly monoC a = 1 := by
        dsimp only [monoC]
        rw [evalBoolPoly_prod]
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_compl, suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hai : a i = false := by
          cases h : a i
          · rfl
          · exact False.elim (hi h)
        change evalBoolPoly (C (1 : F) - X i) a = 1
        rw [evalBoolPoly_sub, evalBoolPoly_C, evalBoolPoly_X]
        simp [hai]
      have hSa : evalBoolPoly (sliceProdPoly F n S_head) a ≠ 0 := by
        rw [ne_eq, evalBoolPoly_sliceProdPoly_eq_zero_iff, ha_layer]
        intro hmem
        have := (Finset.mem_sdiff.mp hmem).1
        rw [Finset.mem_range] at this
        omega
      rw [hma, mul_one]
      exact mul_ne_zero hPa hSa
    have hAF := theorem1_3_alonFuredi_poly hQ_van hQa
    omega

/-- **Lemma 4.1(a) (Hyperplane Closure Builder):** `[0, min E] ∪ [max E, n] ⊆ h*-cl_{n, d}(E)`. -/
theorem lemma4_1a_hClosureBuilder {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {E : Finset ℕ} (hE : E ⊆ Finset.range (n + 1)) (hcard : d + 1 ≤ E.card) :
    let hne : E.Nonempty := Finset.card_pos.mp (by omega)
    ∀ j ≤ n, (j ≤ E.min' hne ∨ E.max' hne ≤ j) → j ∈ hStarClosure n F d E := by
  intro hne j hj hrel
  exact zStarClosure_subset_hStarClosure E (lemma3_3_closureBuilder hE hcard j hj hrel)

/-! ## Section 4: Covering Numbers and Deterministic Vandermonde Witnesses (`Lem 1.6`, `Prop 6.1`) -/

/-- A degree-`≤ d` polynomial `P` is a **nontrivial polynomial cover** of `E ⊂ [0, n]` if `P`
vanishes on `cubeWeightSet n E` and fails to vanish somewhere on `{0, 1}^n`. -/
def IsNontrivialPolyCoverDeg (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
    (∀ x ∈ cubeWeightSet n E, evalBoolPoly P x = 0) ∧
    ∃ x : Fin n → Bool, evalBoolPoly P x ≠ 0

/-- A degree-`≤ d` polynomial `P` is a **proper polynomial cover** of `E ⊂ [0, n]` if `P`
vanishes on `cubeWeightSet n E` and misses at least one point in every layer `j ∈ [0, n] \ E`. -/
def IsProperPolyCoverDeg (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
    (∀ x ∈ cubeWeightSet n E, evalBoolPoly P x = 0) ∧
    ∀ j ∈ Finset.range (n + 1), j ∉ E → ∃ x ∈ weightLayer n j, evalBoolPoly P x ≠ 0

/-- A degree-`≤ d` polynomial `P` is an **exact polynomial cover** of `E ⊂ [0, n]` if its zero set
on `{0, 1}^n` is precisely `cubeWeightSet n E`. -/
def IsExactPolyCoverDeg (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
    ∀ x : Fin n → Bool, evalBoolPoly P x = 0 ↔ x ∈ cubeWeightSet n E

/-- Nontrivial polynomial cover number `PC_n(E)`. -/
noncomputable def pcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | IsNontrivialPolyCoverDeg n F E d}

/-- Proper polynomial cover number `PPC_n(E)`. -/
noncomputable def ppcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | IsProperPolyCoverDeg n F E d}

/-- Exact polynomial cover number `EPC_n(E)`. -/
noncomputable def epcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | IsExactPolyCoverDeg n F E d}

/-- Non-degenerate **nontrivial hyperplane cover** of `E ⊆ [0, n]`: every hyperplane has
nonzero normal vector, the union covers `cubeWeightSet n E`, and does not cover all of `{0, 1}^n`. -/
def IsNontrivialHyperplaneCover {n : ℕ} {F : Type*} [Field F] (E : Finset ℕ)
    (C : List (AffineHyperplane F n)) : Prop :=
  (∀ H ∈ C, H.normal ≠ 0) ∧
  (∀ x ∈ cubeWeightSet n E, ∃ H ∈ C, H.containsBool x) ∧
  ∃ x : Fin n → Bool, ¬ ∃ H ∈ C, H.containsBool x

/-- Non-degenerate **proper hyperplane cover** of `E ⊆ [0, n]`: every hyperplane has nonzero normal
vector, the union covers `cubeWeightSet n E`, and misses at least one point in each layer `j ∉ E`. -/
def IsProperHyperplaneCover {n : ℕ} {F : Type*} [Field F] (E : Finset ℕ)
    (C : List (AffineHyperplane F n)) : Prop :=
  (∀ H ∈ C, H.normal ≠ 0) ∧
  (∀ x ∈ cubeWeightSet n E, ∃ H ∈ C, H.containsBool x) ∧
  ∀ j ∈ Finset.range (n + 1), j ∉ E → ∃ x ∈ weightLayer n j, ¬ ∃ H ∈ C, H.containsBool x

/-- Non-degenerate **exact hyperplane cover** of `E ⊆ [0, n]`, pairing `∀ H ∈ C, H.normal ≠ 0`
with `DY22ExactHyperplaneCoverCore.IsExactHyperplaneCover`. -/
def IsExactBoolHyperplaneCover {n : ℕ} {F : Type*} [Field F] (E : Finset ℕ)
    (C : List (AffineHyperplane F n)) : Prop :=
  (∀ H ∈ C, H.normal ≠ 0) ∧ IsExactHyperplaneCover C (cubeWeightSet n E)

/-- Nontrivial hyperplane cover number `HC_n(E)`. -/
noncomputable def hcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | ∃ C : List (AffineHyperplane F n), C.length ≤ d ∧ IsNontrivialHyperplaneCover E C}

/-- Proper hyperplane cover number `PHC_n(E)`. -/
noncomputable def phcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | ∃ C : List (AffineHyperplane F n), C.length ≤ d ∧ IsProperHyperplaneCover E C}

/-- Exact hyperplane cover number `EHC_n(E)`. -/
noncomputable def ehcNum (n : ℕ) (F : Type*) [Field F] (E : Finset ℕ) : ℕ :=
  sInf {d : ℕ | ∃ C : List (AffineHyperplane F n), C.length ≤ d ∧ IsExactBoolHyperplaneCover E C}

/-- Slice hyperplane cover `(E.toList.map (sliceHyperplane F n))` gives an explicit exact
hyperplane cover of size `E.card ≤ n` whenever `E ⊂ [0, n]`. -/
theorem exists_sliceExactCover {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) :
    ∃ C : List (AffineHyperplane F n), C.length = E.card ∧ IsExactBoolHyperplaneCover E C := by
  by_cases hn : n = 0
  · subst hn
    have hE0 : E = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      have hx1 := hE.subset hx
      rw [Finset.mem_range] at hx1
      have hx0 : x = 0 := by omega
      subst hx0
      have heq : E = Finset.range 1 := by
        ext y; simp only [Finset.mem_range, Nat.lt_one_iff]
        constructor
        · intro hy; have := hE.subset hy; rw [Finset.mem_range] at this; omega
        · rintro rfl; exact hx
      exact hE.ne heq
    subst hE0
    refine ⟨[], rfl, fun _ h => by simp at h, fun x => ?_⟩
    simp [cubeWeightSet]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let C := E.toList.map (sliceHyperplane F n)
    refine ⟨C, by simp [C], fun H hH => ?_, fun x => ?_⟩
    · rcases List.mem_map.mp hH with ⟨t, _, rfl⟩
      exact sliceHyperplane_normal_ne_zero hn1
    · simp only [C, mem_cubeWeightSet, List.mem_map, exists_exists_and_eq_and,
        sliceHyperplane_containsBool_iff, Finset.mem_toList]
      exact ⟨fun hx => ⟨hammingWeight x, hx, rfl⟩, fun ⟨t, ht, htx⟩ => htx ▸ ht⟩

/-- Slice polynomial `sliceProdPoly F n E` gives an exact polynomial cover of degree `≤ E.card`. -/
theorem isExactPolyCoverDeg_slice {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (E : Finset ℕ) : IsExactPolyCoverDeg n F E E.card :=
  ⟨sliceProdPoly F n E, (isHyperplaneProdPoly_sliceProdPoly F n E).totalDegree_le, fun x => by
    rw [evalBoolPoly_sliceProdPoly_eq_zero_iff, mem_cubeWeightSet]⟩

/-- Any exact cover implies proper cover, and any proper cover of `E ⊂ [0, n]` implies
nontrivial cover (for both polynomials and hyperplanes). -/
theorem cover_implications {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) :
    (∀ d, IsExactPolyCoverDeg n F E d → IsProperPolyCoverDeg n F E d) ∧
    (∀ d, IsProperPolyCoverDeg n F E d → IsNontrivialPolyCoverDeg n F E d) ∧
    (∀ C : List (AffineHyperplane F n),
      IsExactBoolHyperplaneCover E C → IsProperHyperplaneCover E C) ∧
    (∀ C : List (AffineHyperplane F n),
      IsProperHyperplaneCover E C → IsNontrivialHyperplaneCover E C) := by
  have hex_not : ∃ j ∈ Finset.range (n + 1), j ∉ E := by
    by_contra h
    push Not at h
    exact hE.not_subset fun k hk => h k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro d ⟨P, hdeg, hiff⟩
    refine ⟨P, hdeg, fun x hx => (hiff x).mpr hx, fun j hj hjE => ?_⟩
    obtain ⟨x, hx⟩ := weightLayer_nonempty (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    refine ⟨x, hx, fun h0 => ?_⟩
    have hxE := mem_cubeWeightSet.mp ((hiff x).mp h0)
    rw [mem_weightLayer.mp hx] at hxE
    exact hjE hxE
  · rintro d ⟨P, hdeg, hvan, hmiss⟩
    rcases hex_not with ⟨j, hj, hjE⟩
    obtain ⟨x, _, hx⟩ := hmiss j hj hjE
    exact ⟨P, hdeg, hvan, x, hx⟩
  · rintro C ⟨hCnz, hCex⟩
    refine ⟨hCnz, fun x hx => (hCex x).mp hx, fun j hj hjE => ?_⟩
    obtain ⟨x, hx⟩ := weightLayer_nonempty (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    refine ⟨x, hx, fun hcov => ?_⟩
    have hxE := mem_cubeWeightSet.mp ((hCex x).mpr hcov)
    rw [mem_weightLayer.mp hx] at hxE
    exact hjE hxE
  · rintro C ⟨hCnz, hCcov, hmiss⟩
    rcases hex_not with ⟨j, hj, hjE⟩
    obtain ⟨x, _, hx⟩ := hmiss j hj hjE
    exact ⟨hCnz, hCcov, x, hx⟩

/-- Every hyperplane cover induces a polynomial cover via `hyperplaneProdPoly_of_hyperplaneCover`. -/
theorem poly_of_hyperplane_covers {F : Type*} [Field F] {n : ℕ} {E : Finset ℕ}
    {C : List (AffineHyperplane F n)} :
    (IsNontrivialHyperplaneCover E C → IsNontrivialPolyCoverDeg n F E C.length) ∧
    (IsProperHyperplaneCover E C → IsProperPolyCoverDeg n F E C.length) ∧
    (IsExactBoolHyperplaneCover E C → IsExactPolyCoverDeg n F E C.length) := by
  have hprod := hyperplaneProdPoly_of_hyperplaneCover C
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, hcov, x, hx⟩
    refine ⟨(C.map hyperplaneToPoly).prod, hprod.1.totalDegree_le, ?_, x, ?_⟩
    · intro y hy; exact (hprod.2 y).mpr (hcov y hy)
    · intro h0; exact hx ((hprod.2 x).mp h0)
  · rintro ⟨_, hcov, hmiss⟩
    refine ⟨(C.map hyperplaneToPoly).prod, hprod.1.totalDegree_le, ?_, fun j hj hjE => ?_⟩
    · intro y hy; exact (hprod.2 y).mpr (hcov y hy)
    · obtain ⟨x, hx, hnx⟩ := hmiss j hj hjE
      exact ⟨x, hx, fun h0 => hnx ((hprod.2 x).mp h0)⟩
  · rintro ⟨_, hex⟩
    refine ⟨(C.map hyperplaneToPoly).prod, hprod.1.totalDegree_le, fun x => ?_⟩
    rw [hprod.2 x, hex x]

/-- Basic ordering inequalities between cover numbers for `E ⊂ [0, n]`, including the repaired
inequality `ppcNum ≤ phcNum` (correcting the reversed inequality `PPC ≥ PHC` in Section 1.1). -/
theorem cover_inequalities {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) :
    pcNum n F E ≤ hcNum n F E ∧
    pcNum n F E ≤ ppcNum n F E ∧
    hcNum n F E ≤ phcNum n F E ∧
    ppcNum n F E ≤ phcNum n F E ∧
    ppcNum n F E ≤ epcNum n F E ∧
    phcNum n F E ≤ ehcNum n F E ∧
    epcNum n F E ≤ ehcNum n F E := by
  obtain ⟨C0, _, hC0⟩ := exists_sliceExactCover (F := F) hE
  have himp := cover_implications (F := F) hE
  have hC0p := himp.2.2.1 C0 hC0
  have hC0n := himp.2.2.2 C0 hC0p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0n⟩ ?_
    rintro d ⟨C, hClen, hCcov⟩
    rcases poly_of_hyperplane_covers.1 hCcov with ⟨P, hPdeg, hPvan, hPnz⟩
    exact Nat.sInf_le ⟨P, hPdeg.trans hClen, hPvan, hPnz⟩
  · refine le_csInf ⟨C0.length, poly_of_hyperplane_covers.2.1 hC0p⟩ ?_
    rintro d hd
    exact Nat.sInf_le (himp.2.1 d hd)
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0p⟩ ?_
    rintro d ⟨C, hClen, hCcov⟩
    exact Nat.sInf_le ⟨C, hClen, himp.2.2.2 C hCcov⟩
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0p⟩ ?_
    rintro d ⟨C, hClen, hCcov⟩
    rcases poly_of_hyperplane_covers.2.1 hCcov with ⟨P, hPdeg, hPvan, hPmiss⟩
    exact Nat.sInf_le ⟨P, hPdeg.trans hClen, hPvan, hPmiss⟩
  · refine le_csInf ⟨E.card, isExactPolyCoverDeg_slice E⟩ ?_
    rintro d hd
    exact Nat.sInf_le (himp.1 d hd)
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0⟩ ?_
    rintro d ⟨C, hClen, hCcov⟩
    exact Nat.sInf_le ⟨C, hClen, himp.2.2.1 C hCcov⟩
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0⟩ ?_
    rintro d ⟨C, hClen, hCcov⟩
    rcases poly_of_hyperplane_covers.2.2 hCcov with ⟨P, hPdeg, hPiff⟩
    exact Nat.sInf_le ⟨P, hPdeg.trans hClen, hPiff⟩

/-- **Deterministic Vandermonde Root-Avoidance Combiner (`Lem 1.6` / `Prop 6.1`):**
given finitely many polynomials `P_0, ..., P_{k-1}` of degree `≤ d` vanishing on `S` with
`P_j(a_j) ≠ 0`, returns an integer-parameter linear combination `∑_j t^j P_j` of degree `≤ d`
vanishing on `S` and simultaneously nonzero at every `a_j`. -/
theorem exists_vandermonde_nonvanishing {F : Type*} [Field F] [CharZero F] {n d k : ℕ}
    {S : Finset (Fin n → Bool)} (P : Fin k → MvPolynomial (Fin n) F) (a : Fin k → Fin n → Bool)
    (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hvan : ∀ j, ∀ x ∈ S, evalBoolPoly (P j) x = 0)
    (hnz : ∀ j, evalBoolPoly (P j) (a j) ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) F, Q.totalDegree ≤ d ∧
      (∀ x ∈ S, evalBoolPoly Q x = 0) ∧
      ∀ j : Fin k, evalBoolPoly Q (a j) ≠ 0 := by
  classical
  let comb : F → MvPolynomial (Fin n) F := fun c => ∑ i : Fin k, C (c ^ i.1) * P i
  let f : Fin k → Polynomial F := fun j =>
    ∑ i : Fin k, Polynomial.C (evalBoolPoly (P i) (a j)) * Polynomial.X ^ i.1
  have hfev : ∀ (c : F) (j : Fin k), Polynomial.eval c (f j) = evalBoolPoly (comb c) (a j) := by
    intro c j
    dsimp only [f, comb]
    rw [Polynomial.eval_finsetSum]
    unfold evalBoolPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_comm, map_mul, eval_C]
  have hfne : ∀ j : Fin k, f j ≠ 0 := by
    intro j h0
    have hcoeff : (f j).coeff j.1 = evalBoolPoly (P j) (a j) := by
      dsimp only [f]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => absurd h hne)]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hnz j hcoeff.symm
  let bad : Finset F := Finset.univ.biUnion fun j : Fin k => (f j).roots.toFinset
  let cands : Finset F := (Finset.range (bad.card + 1)).image (fun t : ℕ => (t : F))
  have hcands_card : bad.card < cands.card := by
    dsimp only [cands]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨c, _, hc_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcands_card
  refine ⟨comb c, ?_, ?_, fun j => ?_⟩
  · dsimp only [comb]
    refine totalDegree_finsetSum_le fun i _ => ?_
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdeg i)
  · intro x hx
    dsimp only [comb]
    unfold evalBoolPoly
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [map_mul, eval_C]
    rw [show eval (boolVec F x) (P i) = evalBoolPoly (P i) x from rfl, hvan i x hx, mul_zero]
  · rw [← hfev c j]
    intro hroot
    have hmem : c ∈ bad := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hfne j)).mpr hroot)⟩
    exact hc_nmem hmem

/-- **Lemma 1.6 (Boolean-Cube Polynomial Cover Characterization via `Z*-cl`):**
for any `E ⊂ [0, n]` over `[Field F] [CharZero F]`:
(a) `PC_n(E) = min {d : Z*-cl_{n, d}(E) ≠ [0, n]}`,
(b) `PPC_n(E) = min {d : Z*-cl_{n, d}(E) = E}`. -/
theorem lemma1_6_polyCover_char {F : Type*} [Field F] [CharZero F] {n : ℕ} {E : Finset ℕ}
    (hE : E ⊂ Finset.range (n + 1)) :
    pcNum n F E = sInf {d : ℕ | zStarClosure n F d E ≠ Finset.range (n + 1)} ∧
    ppcNum n F E = sInf {d : ℕ | zStarClosure n F d E = E} := by
  have hEsub : E ⊆ Finset.range (n + 1) := hE.subset
  have hiff_pc : ∀ d : ℕ, IsNontrivialPolyCoverDeg n F E d ↔
      zStarClosure n F d E ≠ Finset.range (n + 1) := fun d => by
    constructor
    · rintro ⟨P, hdeg, hvan, x, hx⟩ hfull
      have hmem : hammingWeight x ∈ zStarClosure n F d E := by
        rw [hfull]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
      have hx0 := mem_zClosurePts.mp ((mem_zStarClosure.mp hmem).2 (mem_weightLayer.mpr rfl))
        P hdeg hvan
      exact hx hx0
    · intro hne
      have hsub : zStarClosure n F d E ⊆ Finset.range (n + 1) :=
        (prop2_2_closure_properties n F).1 d E
      have hex : ∃ j ∈ Finset.range (n + 1), j ∉ zStarClosure n F d E := by
        by_contra h
        push Not at h
        exact hne (Finset.Subset.antisymm hsub h)
      rcases hex with ⟨j, hj, hjnot⟩
      rw [mem_zStarClosure] at hjnot
      push Not at hjnot
      have hnot_sub := hjnot (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨x, _, hxnot⟩ := hnot_sub
      rw [mem_zClosurePts] at hxnot
      push Not at hxnot
      obtain ⟨P, hdeg, hvan, hx⟩ := hxnot
      exact ⟨P, hdeg, hvan, x, hx⟩
  have hiff_ppc : ∀ d : ℕ, IsProperPolyCoverDeg n F E d ↔ zStarClosure n F d E = E := fun d => by
    constructor
    · rintro ⟨P, hdeg, hvan, hmiss⟩
      apply Finset.Subset.antisymm
      · intro j hj
        rw [mem_zStarClosure] at hj
        by_contra hjE
        obtain ⟨x, hxl, hx⟩ := hmiss j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1)) hjE
        exact hx (mem_zClosurePts.mp (hj.2 hxl) P hdeg hvan)
      · exact (prop2_2_closure_properties n F).2.1 d hEsub
    · intro heq
      let outs : Finset ℕ := (Finset.range (n + 1)) \ E
      let k := outs.card
      let enum : Fin k ≃ outs := (Finset.equivFin outs).symm
      have hex : ∀ i : Fin k, ∃ P : MvPolynomial (Fin n) F, ∃ a : Fin n → Bool,
          P.totalDegree ≤ d ∧ (∀ y ∈ cubeWeightSet n E, evalBoolPoly P y = 0) ∧
          a ∈ weightLayer n (enum i).1 ∧ evalBoolPoly P a ≠ 0 := by
        intro i
        have hi_mem := (enum i).2
        rw [Finset.mem_sdiff, Finset.mem_range] at hi_mem
        have hnotZ : (enum i).1 ∉ zStarClosure n F d E := by rw [heq]; exact hi_mem.2
        rw [mem_zStarClosure] at hnotZ
        push Not at hnotZ
        have hnot_sub := hnotZ (Nat.lt_succ_iff.mp hi_mem.1)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨a, ha_l, ha_not⟩ := hnot_sub
        rw [mem_zClosurePts] at ha_not
        push Not at ha_not
        obtain ⟨P, hdeg, hvan, hPa⟩ := ha_not
        exact ⟨P, a, hdeg, hvan, ha_l, hPa⟩
      choose P a hdeg hvan ha_l hPa using hex
      obtain ⟨Q, hQdeg, hQvan, hQnz⟩ :=
        exists_vandermonde_nonvanishing P a hdeg hvan hPa
      refine ⟨Q, hQdeg, hQvan, fun j hj hjE => ?_⟩
      have hj_outs : j ∈ outs := Finset.mem_sdiff.mpr ⟨hj, hjE⟩
      let i := enum.symm ⟨j, hj_outs⟩
      have hij : (enum i).1 = j := congrArg Subtype.val (enum.apply_symm_apply ⟨j, hj_outs⟩)
      exact ⟨a i, hij ▸ ha_l i, hQnz i⟩
  constructor
  · rw [pcNum]
    congr 1
    ext d
    exact hiff_pc d
  · rw [ppcNum]
    congr 1
    ext d
    exact hiff_ppc d

/-- **Proposition 6.1 (Boolean-Cube Exact Polynomial Cover Characterization via `Z-cl`):**
`EPC_n(E) = min {d : Z-cl_{n, d}(E) = E}`. -/
theorem prop6_1_epc_char {F : Type*} [Field F] [CharZero F] {n : ℕ} (E : Finset ℕ) :
    epcNum n F E = sInf {d : ℕ | zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E} := by
  have hiff : ∀ d : ℕ, IsExactPolyCoverDeg n F E d ↔
      zClosurePts n F d (cubeWeightSet n E) = cubeWeightSet n E := fun d => by
    constructor
    · rintro ⟨P, hdeg, hiffP⟩
      apply Finset.Subset.antisymm _ (subset_zClosurePts _)
      intro x hx
      rw [mem_zClosurePts] at hx
      exact (hiffP x).mp (hx P hdeg fun y hy => (hiffP y).mpr hy)
    · intro heq
      let outs : Finset (Fin n → Bool) := Finset.univ \ cubeWeightSet n E
      let k := outs.card
      let enum : Fin k ≃ outs := (Finset.equivFin outs).symm
      have hex : ∀ i : Fin k, ∃ P : MvPolynomial (Fin n) F,
          P.totalDegree ≤ d ∧ (∀ y ∈ cubeWeightSet n E, evalBoolPoly P y = 0) ∧
          evalBoolPoly P (enum i).1 ≠ 0 := by
        intro i
        have hi_mem := (enum i).2
        rw [Finset.mem_sdiff] at hi_mem
        have hnotZ : (enum i).1 ∉ zClosurePts n F d (cubeWeightSet n E) := by
          rw [heq]; exact hi_mem.2
        rw [mem_zClosurePts] at hnotZ
        push Not at hnotZ
        exact hnotZ
      choose P hdeg hvan hPa using hex
      obtain ⟨Q, hQdeg, hQvan, hQnz⟩ :=
        exists_vandermonde_nonvanishing P (fun i => (enum i).1) hdeg hvan hPa
      refine ⟨Q, hQdeg, fun x => ?_⟩
      constructor
      · intro hQ0
        by_contra hxE
        have hx_outs : x ∈ outs := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxE⟩
        let i := enum.symm ⟨x, hx_outs⟩
        have hix : (enum i).1 = x := congrArg Subtype.val (enum.apply_symm_apply ⟨x, hx_outs⟩)
        exact hQnz i (hix.symm ▸ hQ0)
      · exact hQvan x
  rw [epcNum]
  congr 1
  ext d
  exact hiff d

/-- **Observation 1.9 (Hyperplane Cover Bounds via `h*-cl`):**
(a) `HC_n(E) = min {d : h*-cl_{n, d}(E) ≠ [0, n]}`,
(b) `min {d : h*-cl_{n, d}(E) = E} ≤ PHC_n(E)`. -/
theorem obs1_9_hyperplane_closure_bounds {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    hcNum n F E = sInf {d : ℕ | hStarClosure n F d E ≠ Finset.range (n + 1)} ∧
    sInf {d : ℕ | hStarClosure n F d E = E} ≤ phcNum n F E := by
  have hEsub : E ⊆ Finset.range (n + 1) := hE.subset
  obtain ⟨C0, _, hC0⟩ := exists_sliceExactCover (F := F) hE
  have hC0p := (cover_implications hE).2.2.1 C0 hC0
  have hiff_hc : ∀ d : ℕ,
      (∃ C : List (AffineHyperplane F n), C.length ≤ d ∧ IsNontrivialHyperplaneCover E C) ↔
      hStarClosure n F d E ≠ Finset.range (n + 1) := fun d => by
    constructor
    · rintro ⟨C, hClen, _, hcov, x, hx⟩ hfull
      have hmem : hammingWeight x ∈ hStarClosure n F d E := by
        rw [hfull]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
      have hprod := hyperplaneProdPoly_of_hyperplaneCover C
      rcases hprod.1 with ⟨L, hL, hLprod, hLdeg⟩
      have hP : IsHyperplaneProdPoly n F d (C.map hyperplaneToPoly).prod :=
        ⟨L, hL, hLprod, hLdeg.trans hClen⟩
      have hvan : ∀ y ∈ cubeWeightSet n E, evalBoolPoly (C.map hyperplaneToPoly).prod y = 0 :=
        fun y hy => (hprod.2 y).mpr (hcov y hy)
      have hx0 := mem_hClosurePts.mp ((mem_hStarClosure.mp hmem).2 (mem_weightLayer.mpr rfl))
        _ hP hvan
      exact hx ((hprod.2 x).mp hx0)
    · intro hne
      have hsub := (prop2_2_closure_properties n F).2.2.2.2.2.1 d E
      have hex : ∃ j ∈ Finset.range (n + 1), j ∉ hStarClosure n F d E := by
        by_contra h
        push Not at h
        exact hne (Finset.Subset.antisymm hsub h)
      rcases hex with ⟨j, hj, hjnot⟩
      rw [mem_hStarClosure] at hjnot
      push Not at hjnot
      have hnot_sub := hjnot (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨x, _, hxnot⟩ := hnot_sub
      rw [mem_hClosurePts] at hxnot
      push Not at hxnot
      obtain ⟨P, hP, hvan, hx⟩ := hxnot
      obtain ⟨C, hClen, hCnz, hCiff⟩ := hyperplaneCover_of_hyperplaneProdPoly hP ⟨x, hx⟩
      refine ⟨C, hClen, hCnz, fun y hy => (hCiff y).mpr (hvan y hy), x, fun hcov => ?_⟩
      exact hx ((hCiff x).mp hcov)
  constructor
  · rw [hcNum]
    congr 1
    ext d
    exact hiff_hc d
  · refine le_csInf ⟨C0.length, C0, le_rfl, hC0p⟩ ?_
    rintro d ⟨C, hClen, _, hcov, hmiss⟩
    refine Nat.sInf_le ?_
    apply Finset.Subset.antisymm
    · intro j hj
      rw [mem_hStarClosure] at hj
      by_contra hjE
      obtain ⟨x, hxl, hnx⟩ := hmiss j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1)) hjE
      have hprod := hyperplaneProdPoly_of_hyperplaneCover C
      rcases hprod.1 with ⟨L, hL, hLprod, hLdeg⟩
      have hP : IsHyperplaneProdPoly n F d (C.map hyperplaneToPoly).prod :=
        ⟨L, hL, hLprod, hLdeg.trans hClen⟩
      have hvan : ∀ y ∈ cubeWeightSet n E, evalBoolPoly (C.map hyperplaneToPoly).prod y = 0 :=
        fun y hy => (hprod.2 y).mpr (hcov y hy)
      have hx0 := mem_hClosurePts.mp (hj.2 hxl) _ hP hvan
      exact hnx ((hprod.2 x).mp hx0)
    · exact (prop2_2_closure_properties n F).2.2.2.2.2.2.1 d hEsub

end PNP.Venkitesh22BooleanCubeClosureCore
