/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smolensky's Universal Hilbert-Function & Function-Space Dimension Core (Smolensky 1993)

This module formalizes the universal linear-algebra and Hilbert-function dimension framework
introduced by Roman Smolensky (*On representations by low-degree polynomials*, *Proceedings of
the 34th Annual IEEE Symposium on Foundations of Computer Science (FOCS '93)*, pp. 130–138, 1993,
`doi:10.1109/sfcs.1993.366874`), working uniformly over an arbitrary field `F` of arbitrary
characteristic (`0` or any prime `p`):

1. **Boolean-Cube Function Space & Multilinear Polynomials (`Section 1`):**
   - Defines `Cube n := Fin n → Bool`, `FuncSpace F n := Cube n → F`, multilinear monomials
     `monomialFun F T`, and the degree-`≤ d` subspace `PolyLe F n d`.
   - Proves linear independence of all `2^n` multilinear monomials over every field `F`
     (`monomialFun_linearIndependent`), exact degree-additive multiplication closure
     (`polyLe_mul_mem`), and ring-homomorphism invariance (`polyLe_comp_ringHom`).
2. **Exact Binomial-Sum Hilbert Dimensions & Tail Bounds (`Section 2`):**
   - Proves `finrank_funcSpace` (`dim_F(FuncSpace F n) = 2^n`) and `finrank_polyLe`
     (`dim_F(PolyLe F n d) = ∑_{j=0}^d C(n, j) = binomSum n d`).
   - Proves exact binomial complement symmetry (`binomSum_symm_add`), central-binomial lower and
     upper bounds (`central_binom_lower_bound`: `2^n ≤ (n + 1) * C(n, ⌊n/2⌋)`, and
     `central_binom_sq_upper_bound`: `C(n, ⌊n/2⌋)^2 * (n + 1) ≤ (2^n)^2`), and elementary
     quantitative error-fraction bounds (`pow_sub_binomSum_ge_fraction`).
3. **Restriction Map & Smolensky's Fundamental Hilbert-Function Error Lemma (`Section 3`):**
   - Defines the linear restriction map `resMap F S : FuncSpace F n →ₗ[F] (S → F)` to any subset
     `S ⊆ Cube n`, proving surjectivity and exact kernel dimension `dim_F(ker resMap F S) = |Sᶜ|`.
   - Proves Smolensky's universal Hilbert-function error lemma (`smol93_hilbert_error_lemma`):
     whenever `P` agrees with `f` on `S`, `P · V ⊆ U`, and `W ⊆ U`,
     `dim_F(f · V + W) - dim_F(U) ≤ |Sᶜ|`, together with the surjective-restriction corollary
     `smol93_polyLe_surjective_res_bound`.
-/

namespace PNP.Smol93HilbertDimensionCore

open scoped BigOperators

/-! ## Section 1: Boolean-Cube Function Space & Multilinear Polynomial Subspaces -/

/-- The `n`-dimensional Boolean cube `{0, 1}^n` represented as functions `Fin n → Bool`. -/
abbrev Cube (n : Nat) := Fin n → Bool

/-- The `2^n`-dimensional `F`-vector space of all `F`-valued functions on `{0, 1}^n`. -/
abbrev FuncSpace (F : Type*) (n : Nat) := Cube n → F

/-- Canonical embedding of `Bool` into `{0, 1}` inside any semiring `F`. -/
def boolToField (F : Type*) [Semiring F] (b : Bool) : F :=
  if b then 1 else 0

/-- Evaluating `boolToField` at `false` gives `0`. -/
@[simp] theorem boolToField_false (F : Type*) [Semiring F] :
    boolToField F false = 0 := rfl

/-- Evaluating `boolToField` at `true` gives `1`. -/
@[simp] theorem boolToField_true (F : Type*) [Semiring F] :
    boolToField F true = 1 := rfl

/-- Every `{0, 1}` Boolean value is idempotent in any semiring `F`. -/
theorem boolToField_mul_self (F : Type*) [Semiring F] (b : Bool) :
    boolToField F b * boolToField F b = boolToField F b := by
  cases b <;> simp

/-- `boolToField` is preserved by any ring homomorphism. -/
theorem map_boolToField {F K : Type*} [Semiring F] [Semiring K] (φ : F →+* K) (b : Bool) :
    φ (boolToField F b) = boolToField K b := by
  cases b <;> simp

/-- In any ring `F`, `boolToField F (!b) = 1 - boolToField F b`. -/
theorem boolToField_not (F : Type*) [Ring F] (b : Bool) :
    boolToField F (!b) = 1 - boolToField F b := by
  cases b <;> simp

/-- Multilinear monomial `x_T(x) = ∏_{i ∈ T} x_i` on the Boolean cube over `F`. -/
def monomialFun (F : Type*) [CommSemiring F] {n : Nat} (T : Finset (Fin n)) : FuncSpace F n :=
  fun x => ∏ i ∈ T, boolToField F (x i)

/-- A multilinear monomial evaluates to `1` iff every coordinate in `T` is `true`, else `0`. -/
theorem monomialFun_eq_ite (F : Type*) [CommSemiring F] {n : Nat}
    (T : Finset (Fin n)) (x : Cube n) :
    monomialFun F T x = if ∀ i ∈ T, x i = true then 1 else 0 := by
  dsimp only [monomialFun]
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by rw [h i hi, boolToField_true]
  · push Not at h
    rcases h with ⟨i, hi, hne⟩
    have hf : x i = false := by cases hx : x i <;> simp_all
    exact Finset.prod_eq_zero hi (by rw [hf, boolToField_false])

/-- The empty monomial is the constant-`1` function. -/
theorem monomialFun_empty (F : Type*) [CommSemiring F] (n : Nat) :
    monomialFun F (∅ : Finset (Fin n)) = (1 : FuncSpace F n) := by
  funext x
  simp [monomialFun]

/-- Product of two multilinear monomials on `{0, 1}^n` collapses via `x_i^2 = x_i` to union. -/
theorem monomialFun_mul (F : Type*) [CommSemiring F] {n : Nat}
    (S T : Finset (Fin n)) :
    monomialFun F S * monomialFun F T = monomialFun F (S ∪ T) := by
  funext x
  change (∏ i ∈ S, boolToField F (x i)) * (∏ i ∈ T, boolToField F (x i)) =
    ∏ i ∈ S ∪ T, boolToField F (x i)
  by_cases h : ∀ i ∈ S ∪ T, x i = true
  · rw [Finset.prod_eq_one fun i hi => by rw [h i (Finset.mem_union_left T hi), boolToField_true],
      Finset.prod_eq_one fun i hi => by rw [h i (Finset.mem_union_right S hi), boolToField_true],
      Finset.prod_eq_one fun i hi => by rw [h i hi, boolToField_true], mul_one]
  · push Not at h
    rcases h with ⟨i, hi, hne⟩
    have hf : x i = false := by cases hx : x i <;> simp_all
    rw [Finset.prod_eq_zero hi (by rw [hf, boolToField_false])]
    rcases Finset.mem_union.mp hi with hiS | hiT
    · rw [Finset.prod_eq_zero hiS (by rw [hf, boolToField_false]), zero_mul]
    · rw [Finset.prod_eq_zero hiT (by rw [hf, boolToField_false]), mul_zero]

/-- Applying a ring homomorphism pointwise preserves multilinear monomials. -/
theorem map_monomialFun {F K : Type*} [CommSemiring F] [CommSemiring K] {n : Nat}
    (φ : F →+* K) (T : Finset (Fin n)) (x : Cube n) :
    φ (monomialFun F T x) = monomialFun K T x := by
  simp only [monomialFun, map_prod, map_boolToField]

/-- Characteristic Boolean vector `1_T ∈ {0, 1}^n` of a subset `T : Finset (Fin n)`. -/
def indicatorVec {n : Nat} (T : Finset (Fin n)) : Cube n :=
  fun i => decide (i ∈ T)

/-- Evaluating `monomialFun F U` on the indicator vector of `T` yields `1` iff `U ⊆ T`. -/
theorem monomialFun_indicatorVec (F : Type*) [CommSemiring F] {n : Nat}
    (U T : Finset (Fin n)) :
    monomialFun F U (indicatorVec T) = if U ⊆ T then 1 else 0 := by
  rw [monomialFun_eq_ite]
  have hiff : (∀ i ∈ U, indicatorVec T i = true) ↔ U ⊆ T := by
    simp [indicatorVec, Finset.subset_iff]
  simp [hiff]

/-- Every `F`-linear combination of multilinear monomials that vanishes on `{x : |x| ≤ k}`
has zero coefficients on all subsets of cardinality `≤ k`. -/
theorem monomial_coeffs_zero_of_vanish_on_le (F : Type*) [Field F] {n k : Nat}
    (c : Finset (Fin n) → F)
    (hvan : ∀ T : Finset (Fin n), T.card ≤ k →
      (∑ U : Finset (Fin n), c U • monomialFun F U) (indicatorVec T) = 0) :
    ∀ T : Finset (Fin n), T.card ≤ k → c T = 0 := by
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    intro hTk
    have hsum := hvan T (hcard ▸ hTk)
    rw [Finset.sum_apply] at hsum
    have hterm : ∀ U : Finset (Fin n), U ≠ T →
        (c U • monomialFun F U) (indicatorVec T) = 0 := by
      intro U hne
      simp only [Pi.smul_apply, smul_eq_mul, monomialFun_indicatorVec]
      by_cases hsub : U ⊆ T
      · have hlt : U.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hUk : U.card ≤ k := le_trans (le_of_lt hlt) hTk
        rw [ih U.card hlt U rfl hUk, zero_mul]
      · simp [hsub]
    rw [Finset.sum_eq_single T (fun U _ hne => hterm U hne) (by simp)] at hsum
    simpa [Pi.smul_apply, smul_eq_mul, monomialFun_indicatorVec] using hsum

/-- The `2^n` multilinear monomials `monomialFun F T` are linearly independent over any field `F`. -/
theorem monomialFun_linearIndependent (F : Type*) [Field F] (n : Nat) :
    LinearIndependent F (fun T : Finset (Fin n) => monomialFun F T) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc T
  exact monomial_coeffs_zero_of_vanish_on_le F (k := n) c
    (fun U _ => by rw [hc]; rfl) T (by simpa using Finset.card_le_univ T)

/-- Subspace `PolyLe F n d` of multilinear polynomials over `F` of total degree at most `d`. -/
def PolyLe (F : Type*) [Field F] (n d : Nat) : Submodule F (FuncSpace F n) :=
  Submodule.span F (Set.range (fun T : {T : Finset (Fin n) // T.card ≤ d} => monomialFun F T.1))

/-- Every multilinear monomial of cardinality `≤ d` belongs to `PolyLe F n d`. -/
theorem monomialFun_mem_polyLe (F : Type*) [Field F] {n d : Nat}
    {T : Finset (Fin n)} (hT : T.card ≤ d) :
    monomialFun F T ∈ PolyLe F n d :=
  Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩

/-- The constant-`1` function lies in `PolyLe F n d` for every degree bound `d`. -/
theorem one_mem_polyLe (F : Type*) [Field F] (n d : Nat) :
    (1 : FuncSpace F n) ∈ PolyLe F n d := by
  rw [← monomialFun_empty F n]
  exact monomialFun_mem_polyLe F (by simp)

/-- Every constant function lies in `PolyLe F n d`. -/
theorem const_mem_polyLe (F : Type*) [Field F] (n d : Nat) (c : F) :
    (fun _ : Cube n => c) ∈ PolyLe F n d := by
  have h : (fun _ : Cube n => c) = c • (1 : FuncSpace F n) := by
    funext x; simp
  rw [h]
  exact Submodule.smul_mem _ c (one_mem_polyLe F n d)

/-- `PolyLe F n d` is monotone in the degree bound `d`. -/
theorem polyLe_mono (F : Type*) [Field F] {n d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    PolyLe F n d₁ ≤ PolyLe F n d₂ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨T, hT⟩, rfl⟩
  exact monomialFun_mem_polyLe F (le_trans hT hd)

/-- Product of a degree-`≤ d₁` polynomial and a degree-`≤ d₂` polynomial has degree `≤ d₁ + d₂`. -/
theorem polyLe_mul_mem (F : Type*) [Field F] {n d₁ d₂ : Nat}
    {P Q : FuncSpace F n} (hP : P ∈ PolyLe F n d₁) (hQ : Q ∈ PolyLe F n d₂) :
    P * Q ∈ PolyLe F n (d₁ + d₂) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨S, hS⟩, rfl⟩
    induction hQ using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨T, hT⟩, rfl⟩
      rw [monomialFun_mul]
      exact monomialFun_mem_polyLe F
        (le_trans (Finset.card_union_le S T) (Nat.add_le_add hS hT))
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul a y _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a x _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a ih

/-- Raising a degree-`≤ d` polynomial to the `k`-th power gives a polynomial of degree `≤ k * d`. -/
theorem polyLe_pow_mem (F : Type*) [Field F] {n d : Nat}
    {P : FuncSpace F n} (hP : P ∈ PolyLe F n d) (k : Nat) :
    P ^ k ∈ PolyLe F n (k * d) := by
  induction k with
  | zero =>
    simpa using one_mem_polyLe F n 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact polyLe_mul_mem F ih hP

/-- A finite product of polynomials of degrees `≤ d i` has degree `≤ ∑ i ∈ s, d i`. -/
theorem polyLe_prod_mem (F : Type*) [Field F] {ι : Type*} [DecidableEq ι] {n : Nat}
    (s : Finset ι) (f : ι → FuncSpace F n) (deg : ι → Nat)
    (hf : ∀ i ∈ s, f i ∈ PolyLe F n (deg i)) :
    (∏ i ∈ s, f i) ∈ PolyLe F n (∑ i ∈ s, deg i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using one_mem_polyLe F n 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polyLe_mul_mem F
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Each Boolean coordinate function `x ↦ x_i` lies in `PolyLe F n 1`. -/
theorem coord_mem_polyLe (F : Type*) [Field F] {n : Nat} (i : Fin n) :
    (fun x : Cube n => boolToField F (x i)) ∈ PolyLe F n 1 := by
  have h : (fun x : Cube n => boolToField F (x i)) = monomialFun F {i} := by
    funext x; simp [monomialFun]
  rw [h]
  exact monomialFun_mem_polyLe F (by simp)

/-- Every affine function `x ↦ a + b * x_i` of a single Boolean coordinate lies in `PolyLe F n 1`. -/
theorem affine_coord_mem_polyLe (F : Type*) [Field F] {n : Nat} (a b : F) (i : Fin n) :
    (fun x : Cube n => a + b * boolToField F (x i)) ∈ PolyLe F n 1 := by
  have h : (fun x : Cube n => a + b * boolToField F (x i)) =
      (fun _ => a) + b • (fun x => boolToField F (x i)) := by
    funext x; simp
  rw [h]
  exact Submodule.add_mem _ (const_mem_polyLe F n 1 a)
    (Submodule.smul_mem _ b (coord_mem_polyLe F i))

/-- Applying a field homomorphism pointwise preserves `PolyLe` degree bounds. -/
theorem polyLe_comp_ringHom {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    {n d : Nat} {P : FuncSpace F n} (hP : P ∈ PolyLe F n d) :
    (fun x : Cube n => φ (P x)) ∈ PolyLe K n d := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨T, hT⟩, rfl⟩
    have hEq : (fun y : Cube n => φ (monomialFun F T y)) = monomialFun K T := by
      funext y; exact map_monomialFun φ T y
    rw [hEq]
    exact monomialFun_mem_polyLe K hT
  | zero =>
    have hEq : (fun x : Cube n => φ ((0 : FuncSpace F n) x)) = (0 : FuncSpace K n) := by
      funext _; simp
    rw [hEq]
    exact Submodule.zero_mem (PolyLe K n d)
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have hEq : (fun y : Cube n => φ ((x₁ + x₂) y)) =
        (fun y => φ (x₁ y)) + (fun y => φ (x₂ y)) := by
      funext y; simp
    rw [hEq]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul a x _ ih =>
    have hEq : (fun y : Cube n => φ ((a • x) y)) = φ a • (fun y => φ (x y)) := by
      funext y; simp
    rw [hEq]
    exact Submodule.smul_mem _ (φ a) ih

/-! ## Section 2: Exact Binomial-Sum Hilbert Dimensions & Tail Bounds -/

/-- Partial binomial sum `binomSum n d = ∑_{j = 0}^d C(n, j)`. -/
def binomSum (n d : Nat) : Nat :=
  ∑ j ∈ Finset.range (d + 1), Nat.choose n j

/-- The number of subsets of `Fin n` of size at most `d` equals `binomSum n d`. -/
theorem card_finset_card_le (n d : Nat) :
    (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d)).card = binomSum n d := by
  have hEq : Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d) =
      (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle
      exact ⟨T.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Nat.lt_succ_iff.mp hj
  rw [hEq, Finset.card_biUnion]
  · simp [binomSum, Finset.card_powersetCard]
  · intro i _ j _ hij
    change Disjoint (Finset.powersetCard i Finset.univ) (Finset.powersetCard j Finset.univ)
    rw [Finset.disjoint_left]
    intro T hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- The Boolean-cube function space `FuncSpace F n` has `F`-dimension `2^n`. -/
theorem finrank_funcSpace (F : Type*) [Field F] (n : Nat) :
    Module.finrank F (FuncSpace F n) = 2 ^ n := by
  rw [Module.finrank_pi_fintype]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- The degree-`≤ d` polynomial space `PolyLe F n d` has exact `F`-dimension `binomSum n d`. -/
theorem finrank_polyLe (F : Type*) [Field F] (n d : Nat) :
    Module.finrank F (PolyLe F n d) = binomSum n d := by
  have hli : LinearIndependent F
      (fun T : {T : Finset (Fin n) // T.card ≤ d} => monomialFun F T.1) :=
    (monomialFun_linearIndependent F n).comp Subtype.val Subtype.val_injective
  rw [PolyLe, finrank_span_eq_card hli]
  rw [Fintype.card_subtype]
  exact card_finset_card_le n d

/-- Every function on `{0, 1}^n` is represented by a multilinear polynomial of degree `≤ n`. -/
theorem polyLe_eq_top_of_ge (F : Type*) [Field F] {n d : Nat} (hd : n ≤ d) :
    PolyLe F n d = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_polyLe, finrank_funcSpace]
  have hsub : Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d) = Finset.univ := by
    ext T
    have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
    simp [le_trans hcard hd]
  rw [← card_finset_card_le, hsub, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- `binomSum n d` is monotone in `d`. -/
theorem binomSum_mono {n d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    binomSum n d₁ ≤ binomSum n d₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hd))

/-- For `d ≥ n`, `binomSum n d = 2^n`. -/
theorem binomSum_eq_pow_two {n d : Nat} (hd : n ≤ d) :
    binomSum n d = 2 ^ n := by
  have hsub : Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d) = Finset.univ := by
    ext T
    have hcard : T.card ≤ n := by simpa using Finset.card_le_univ T
    simp [le_trans hcard hd]
  rw [← card_finset_card_le, hsub, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- For `d < n`, `binomSum n d < 2^n` strictly (missing at least the full monomial `x_1 ··· x_n`). -/
theorem binomSum_lt_pow_two {n d : Nat} (hd : d < n) :
    binomSum n d < 2 ^ n := by
  rw [← binomSum_eq_pow_two (le_refl n)]
  have hle : binomSum n d + Nat.choose n n ≤ binomSum n n := by
    have hsplit : Finset.range (n + 1) = Finset.range n ∪ {n} := by
      rw [Finset.range_add_one, Finset.union_comm, Finset.singleton_union]
    have hdisj : Disjoint (Finset.range n) {n} := by
      simp
    have h1 : binomSum n d ≤ ∑ j ∈ Finset.range n, Nat.choose n j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hd)
    calc binomSum n d + Nat.choose n n
        ≤ (∑ j ∈ Finset.range n, Nat.choose n j) + Nat.choose n n := Nat.add_le_add_right h1 _
      _ = ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hpos : 0 < Nat.choose n n := by simp
  omega

/-- Exact complement symmetry of partial binomial sums: for `k < n`,
`binomSum n k + binomSum n (n - 1 - k) = 2^n`. -/
theorem binomSum_symm_add {n k : Nat} (hk : k < n) :
    binomSum n k + binomSum n (n - 1 - k) = 2 ^ n := by
  have h1 : Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k) ∪
      Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k) = Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em _⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k))
      (Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k)) := by
    rw [Finset.disjoint_left]
    intro T hA hB
    exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
  have hcard_all : (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card +
      (Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k)).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, h1, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hcompl : (Finset.univ.filter (fun T : Finset (Fin n) => ¬ T.card ≤ k)).card =
      (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ n - 1 - k)).card := by
    apply Finset.card_bij (fun T _ => Tᶜ)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hT ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · intro T₁ _ T₂ _ hEq
      exact compl_injective hEq
    · intro T hT
      refine ⟨Tᶜ, ?_, compl_compl T⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hT ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      have hTle : T.card ≤ n := by simpa using Finset.card_le_univ T
      omega
  rw [← card_finset_card_le n k, ← card_finset_card_le n (n - 1 - k), ← hcompl]
  exact hcard_all

/-- Exact complement formula `2^n - binomSum n k = binomSum n (n - 1 - k)` for `k < n`. -/
theorem pow_two_sub_binomSum {n k : Nat} (hk : k < n) :
    2 ^ n - binomSum n k = binomSum n (n - 1 - k) := by
  have h := binomSum_symm_add hk
  omega

/-- For odd `n`, the lower-half binomial sum is exactly `2^(n - 1)`. -/
theorem binomSum_half_odd {n : Nat} (hodd : Odd n) :
    binomSum n (n / 2) = 2 ^ (n - 1) := by
  rcases hodd with ⟨m, rfl⟩
  have hk : (2 * m + 1) / 2 < 2 * m + 1 := by omega
  have hsym := binomSum_symm_add hk
  have heq : 2 * m + 1 - 1 - (2 * m + 1) / 2 = (2 * m + 1) / 2 := by omega
  rw [heq] at hsym
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
  omega

/-- For every `n : Nat`, `2 * binomSum n (n / 2) ≤ 2^n + C(n, ⌊n/2⌋)`. -/
theorem two_mul_binomSum_half_le (n : Nat) :
    2 * binomSum n (n / 2) ≤ 2 ^ n + Nat.choose n (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [binomSum]
  · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    have hsym := binomSum_symm_add hlt
    by_cases heven : n % 2 = 0
    · have hidx : n - 1 - n / 2 + 1 = n / 2 := by omega
      have hstep : binomSum n (n / 2) = binomSum n (n - 1 - n / 2) + Nat.choose n (n / 2) := by
        dsimp only [binomSum]
        rw [Finset.sum_range_succ, hidx]
      omega
    · have hidx : n - 1 - n / 2 = n / 2 := by omega
      rw [hidx] at hsym
      omega

/-- Stepping `b` terms past `a` adds at most `b * C(n, ⌊n/2⌋)` to `binomSum n a`. -/
theorem binomSum_add_le (n a b : Nat) :
    binomSum n (a + b) ≤ binomSum n a + b * Nat.choose n (n / 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : binomSum n (a + (b + 1)) = binomSum n (a + b) + Nat.choose n (a + b + 1) := by
      dsimp only [binomSum]
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Finset.sum_range_succ]
    have hmid : Nat.choose n (a + b + 1) ≤ Nat.choose n (n / 2) :=
      Nat.choose_le_middle (a + b + 1) n
    rw [hstep, Nat.succ_mul]
    omega

/-- Exact linear-in-`d` central-binomial gap for `2^n - binomSum n (n / 2 + d)`. -/
theorem two_mul_pow_sub_binomSum_ge (n d : Nat) :
    2 ^ n ≤ 2 * (2 ^ n - binomSum n (n / 2 + d)) + (2 * d + 1) * Nat.choose n (n / 2) := by
  have h1 := two_mul_binomSum_half_le n
  have h2 := binomSum_add_le n (n / 2) d
  have hle : binomSum n (n / 2 + d) ≤ 2 ^ n := by
    calc binomSum n (n / 2 + d) ≤ binomSum n (max n (n / 2 + d)) :=
            binomSum_mono (le_max_right _ _)
      _ = 2 ^ n := binomSum_eq_pow_two (le_max_left _ _)
  have hdist : (2 * d + 1) * Nat.choose n (n / 2) =
      2 * (d * Nat.choose n (n / 2)) + Nat.choose n (n / 2) := by ring
  omega

/-- Exact central-binomial gap for `2^n - binomSum n ((n + d) / 2)`. -/
theorem two_mul_pow_sub_binomSum_half_add_ge (n d : Nat) :
    2 ^ n ≤ 2 * (2 ^ n - binomSum n ((n + d) / 2)) + (d + 2) * Nat.choose n (n / 2) := by
  have hdeg : (n + d) / 2 ≤ n / 2 + (d + 1) / 2 := by omega
  have hmono : binomSum n ((n + d) / 2) ≤ binomSum n (n / 2 + (d + 1) / 2) :=
    binomSum_mono hdeg
  have hgap := two_mul_pow_sub_binomSum_ge n ((d + 1) / 2)
  have hcoef : 2 * ((d + 1) / 2) + 1 ≤ d + 2 := by omega
  have hmul : (2 * ((d + 1) / 2) + 1) * Nat.choose n (n / 2) ≤
      (d + 2) * Nat.choose n (n / 2) := Nat.mul_le_mul_right _ hcoef
  omega

/-- Elementary central-binomial lower bound: `2^n ≤ (n + 1) * C(n, ⌊n/2⌋)`. -/
theorem central_binom_lower_bound (n : Nat) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  rw [← binomSum_eq_pow_two (le_refl n)]
  dsimp only [binomSum]
  calc ∑ j ∈ Finset.range (n + 1), Nat.choose n j
      ≤ ∑ _j ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
        Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
    _ = (n + 1) * Nat.choose n (n / 2) := by simp

/-- Even-index Wallis squaring inequality: `C(2m, m)^2 * (2m + 1) ≤ (2^(2m))^2`. -/
theorem central_binom_even_sq_upper_bound (m : Nat) :
    (Nat.choose (2 * m) m) ^ 2 * (2 * m + 1) ≤ (2 ^ (2 * m)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        rw [Nat.choose_succ_succ]
        rw [show Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m from by
          have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this]
        ring
      have h2 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this
        have hright := Nat.choose_succ_right_eq (2 * m) m
        have hsub : 2 * m - m = m := by omega
        rw [hsub] at hright
        have hpas : Nat.choose (2 * m + 1) (m + 1) =
            Nat.choose (2 * m) m + Nat.choose (2 * m) (m + 1) := Nat.choose_succ_succ (2 * m) m
        rw [← hsym, hpas]
        linarith
      calc (m + 1) * Nat.choose (2 * (m + 1)) (m + 1)
          = (m + 1) * (2 * Nat.choose (2 * m + 1) m) := by rw [show 2 * (m + 1) = 2 * m + 2 by omega, h1]
        _ = 2 * ((m + 1) * Nat.choose (2 * m + 1) m) := by ring
        _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by rw [h2]; ring
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have hmul : ((m + 1) ^ 2) * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        ((m + 1) ^ 2) * (2 ^ (2 * (m + 1))) ^ 2 := by
      have hstep : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      have hsq : ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
          4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
        rw [hrec]; ring
      calc ((m + 1) ^ 2) * ((Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = 4 * (2 * m + 1) * (2 * m + 3) * ((Nat.choose (2 * m) m) ^ 2 * (2 * m + 1)) := by
            rw [hsq]; ring
        _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * (2 ^ (2 * m)) ^ 2 :=
            Nat.mul_le_mul_left _ ih
        _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (2 ^ (2 * m)) ^ 2 := by ring
        _ ≤ 4 * (4 * (m + 1) ^ 2) * (2 ^ (2 * m)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hstep)
        _ = ((m + 1) ^ 2) * (2 ^ (2 * (m + 1))) ^ 2 := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Elementary central-binomial upper bound for all `n : Nat`:
`C(n, ⌊n/2⌋)^2 * (n + 1) ≤ (2^n)^2`, i.e. `C(n, ⌊n/2⌋) ≤ 2^n / √(n + 1)`. -/
theorem central_binom_sq_upper_bound (n : Nat) :
    (Nat.choose n (n / 2)) ^ 2 * (n + 1) ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by omega
    rw [h2, show 2 * m / 2 = m by omega]
    exact central_binom_even_sq_upper_bound m
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hdouble : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        simpa [show 2 * m + 1 - m = m + 1 by omega] using this
      rw [hsym]; ring
    have heven := central_binom_even_sq_upper_bound (m + 1)
    have hpow : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring
    have h4 : 4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1 + 1)) ≤
        4 * (2 ^ (2 * m + 1)) ^ 2 := by
      calc 4 * ((Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 1 + 1))
          = (2 * Nat.choose (2 * m + 1) m) ^ 2 * (2 * m + 2) := by ring
        _ ≤ (2 * Nat.choose (2 * m + 1) m) ^ 2 * (2 * (m + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by rw [hdouble]
        _ ≤ (2 ^ (2 * (m + 1))) ^ 2 := heven
        _ = 4 * (2 ^ (2 * m + 1)) ^ 2 := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- If `k^2 ≤ n + 1`, then `k * C(n, ⌊n/2⌋) ≤ 2^n`. -/
theorem mul_central_binom_le_pow_two {n k : Nat} (hk : k ^ 2 ≤ n + 1) :
    k * Nat.choose n (n / 2) ≤ 2 ^ n := by
  have hsq : (k * Nat.choose n (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
    calc (k * Nat.choose n (n / 2)) ^ 2
        = (Nat.choose n (n / 2)) ^ 2 * k ^ 2 := by ring
      _ ≤ (Nat.choose n (n / 2)) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ hk
      _ ≤ (2 ^ n) ^ 2 := central_binom_sq_upper_bound n
  by_contra hlt
  push Not at hlt
  have hlt2 : (2 ^ n) ^ 2 < (k * Nat.choose n (n / 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

/-- Quantitative tail fraction bound: whenever `c^2 * (2d + 1)^2 ≤ n + 1`,
`2^n - binomSum n (n / 2 + d)` is at least `(c - 1) / (2c)` of `2^n` (i.e., `1/2 - 1/(2c)`). -/
theorem pow_sub_binomSum_ge_fraction {n d c : Nat} (h : c ^ 2 * (2 * d + 1) ^ 2 ≤ n + 1) :
    (c - 1) * 2 ^ n ≤ 2 * c * (2 ^ n - binomSum n (n / 2 + d)) := by
  have hmul : (c * (2 * d + 1)) * Nat.choose n (n / 2) ≤ 2 ^ n := by
    apply mul_central_binom_le_pow_two
    calc (c * (2 * d + 1)) ^ 2 = c ^ 2 * (2 * d + 1) ^ 2 := by ring
      _ ≤ n + 1 := h
  have hgap := two_mul_pow_sub_binomSum_ge n d
  have hscale : c * 2 ^ n ≤
      c * (2 * (2 ^ n - binomSum n (n / 2 + d)) + (2 * d + 1) * Nat.choose n (n / 2)) :=
    Nat.mul_le_mul_left c hgap
  have hbound : c * ((2 * d + 1) * Nat.choose n (n / 2)) ≤ 2 ^ n := by
    simpa [Nat.mul_assoc] using hmul
  rcases c with _ | c
  · simp
  · simp only [Nat.add_sub_cancel]
    have hdist : (c + 1) * (2 * (2 ^ n - binomSum n (n / 2 + d)) +
        (2 * d + 1) * Nat.choose n (n / 2)) =
        2 * (c + 1) * (2 ^ n - binomSum n (n / 2 + d)) +
        (c + 1) * ((2 * d + 1) * Nat.choose n (n / 2)) := by ring
    rw [hdist] at hscale
    have hsucc : (c + 1) * 2 ^ n = c * 2 ^ n + 2 ^ n := by ring
    omega

/-- Quantitative tail fraction bound for `(n + d) / 2`: whenever `c^2 * (d + 2)^2 ≤ n + 1`,
`2^n - binomSum n ((n + d) / 2)` is at least `(c - 1) / (2c)` of `2^n`. -/
theorem pow_sub_binomSum_half_add_ge_fraction {n d c : Nat} (h : c ^ 2 * (d + 2) ^ 2 ≤ n + 1) :
    (c - 1) * 2 ^ n ≤ 2 * c * (2 ^ n - binomSum n ((n + d) / 2)) := by
  have hmul : (c * (d + 2)) * Nat.choose n (n / 2) ≤ 2 ^ n := by
    apply mul_central_binom_le_pow_two
    calc (c * (d + 2)) ^ 2 = c ^ 2 * (d + 2) ^ 2 := by ring
      _ ≤ n + 1 := h
  have hgap := two_mul_pow_sub_binomSum_half_add_ge n d
  have hscale : c * 2 ^ n ≤
      c * (2 * (2 ^ n - binomSum n ((n + d) / 2)) + (d + 2) * Nat.choose n (n / 2)) :=
    Nat.mul_le_mul_left c hgap
  have hbound : c * ((d + 2) * Nat.choose n (n / 2)) ≤ 2 ^ n := by
    simpa [Nat.mul_assoc] using hmul
  rcases c with _ | c
  · simp
  · simp only [Nat.add_sub_cancel]
    have hdist : (c + 1) * (2 * (2 ^ n - binomSum n ((n + d) / 2)) +
        (d + 2) * Nat.choose n (n / 2)) =
        2 * (c + 1) * (2 ^ n - binomSum n ((n + d) / 2)) +
        (c + 1) * ((d + 2) * Nat.choose n (n / 2)) := by ring
    rw [hdist] at hscale
    have hsucc : (c + 1) * 2 ^ n = c * 2 ^ n + 2 ^ n := by ring
    omega

/-! ## Section 3: Restriction Map & Smolensky's Fundamental Hilbert-Function Error Lemma -/

/-- The `F`-linear restriction map `resMap F S : FuncSpace F n →ₗ[F] (S → F)` sending `f` to its
restriction to a subset `S : Finset (Cube n)`. -/
def resMap (F : Type*) [CommSemiring F] {n : Nat} (S : Finset (Cube n)) :
    FuncSpace F n →ₗ[F] (S → F) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction map `resMap F S` is surjective (extend any function on `S` by `0` outside `S`). -/
theorem resMap_surjective (F : Type*) [CommSemiring F] {n : Nat} (S : Finset (Cube n)) :
    Function.Surjective (resMap F S) := by
  intro g
  refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0, ?_⟩
  funext ⟨x, hx⟩
  simp [resMap, hx]

/-- The codomain `S → F` of `resMap F S` has `F`-dimension `S.card`. -/
theorem finrank_resTarget (F : Type*) [Field F] {n : Nat} (S : Finset (Cube n)) :
    Module.finrank F (S → F) = S.card := by
  rw [Module.finrank_pi_fintype]
  simp

/-- Exact kernel dimension of the restriction map: `dim_F(ker (resMap F S)) = |Sᶜ|`. -/
theorem finrank_resMap_ker (F : Type*) [Field F] {n : Nat} (S : Finset (Cube n)) :
    Module.finrank F (LinearMap.ker (resMap F S)) = Sᶜ.card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (resMap F S)
  have hrange : LinearMap.range (resMap F S) = ⊤ :=
    LinearMap.range_eq_top.mpr (resMap_surjective F S)
  rw [hrange, finrank_top, finrank_resTarget, finrank_funcSpace] at hrn
  have hcompl : S.card + Sᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Rank-nullity restriction inequality for any subspace `M ⊆ FuncSpace F n`:
`dim_F(M) ≤ dim_F(res_S(M)) + |Sᶜ|`. -/
theorem finrank_le_finrank_map_resMap_add (F : Type*) [Field F] {n : Nat}
    (S : Finset (Cube n)) (M : Submodule F (FuncSpace F n)) :
    Module.finrank F M ≤ Module.finrank F (M.map (resMap F S)) + Sᶜ.card := by
  let φ : M →ₗ[F] (S → F) := (resMap F S).domRestrict M
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = M.map (resMap F S) := by
    ext y
    simp [φ, Submodule.mem_map]
  have hker_le : Module.finrank F (LinearMap.ker φ) ≤
      Module.finrank F (LinearMap.ker (resMap F S)) := by
    let ι : LinearMap.ker φ →ₗ[F] LinearMap.ker (resMap F S) :=
      { toFun := fun v => ⟨v.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ι := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker (resMap F S) => z.1) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rw [hrange] at hrn
  rw [finrank_resMap_ker] at hker_le
  omega

/-- The agreement set `{x ∈ Cube n | P x = f x}` of two `F`-valued functions on `{0, 1}^n`. -/
def agreeSet {F : Type*} [DecidableEq F] {n : Nat} (P f : FuncSpace F n) : Finset (Cube n) :=
  Finset.univ.filter (fun x => P x = f x)

/-- The error (disagreement) set `{x ∈ Cube n | P x ≠ f x}` of two `F`-valued functions. -/
def errSet {F : Type*} [DecidableEq F] {n : Nat} (P f : FuncSpace F n) : Finset (Cube n) :=
  Finset.univ.filter (fun x => P x ≠ f x)

/-- The error set is the exact complement of the agreement set in `Cube n`. -/
theorem errSet_eq_compl_agreeSet {F : Type*} [DecidableEq F] {n : Nat} (P f : FuncSpace F n) :
    errSet P f = (agreeSet P f)ᶜ := by
  ext x
  simp [errSet, agreeSet]

/-- The subspace `f · V = {f * v | v ∈ V}` obtained by pointwise multiplication by `f`. -/
def mulSubspace (F : Type*) [Field F] {n : Nat}
    (f : FuncSpace F n) (V : Submodule F (FuncSpace F n)) : Submodule F (FuncSpace F n) :=
  V.map (LinearMap.mulLeft F f)

/-- **Smolensky's Fundamental Hilbert-Function Error Lemma (Smolensky 1993):**
Over any field `F` of arbitrary characteristic, if `P` agrees with `f` on `S ⊆ {0, 1}^n`,
`P · V ⊆ U`, and `W ⊆ U`, then `dim_F(f · V + W) ≤ dim_F(U) + |Sᶜ|`. -/
theorem smol93_hilbert_error_lemma (F : Type*) [Field F] {n : Nat}
    (f P : FuncSpace F n) (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = f x)
    (V W U : Submodule F (FuncSpace F n))
    (hPV : mulSubspace F P V ≤ U) (hW : W ≤ U) :
    Module.finrank F ↥(mulSubspace F f V ⊔ W) ≤ Module.finrank F U + Sᶜ.card := by
  have hmap_le : (mulSubspace F f V ⊔ W).map (resMap F S) ≤ U.map (resMap F S) := by
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨h, hh, rfl⟩
    rcases Submodule.mem_sup.mp hh with ⟨fv, hfv, w, hw, rfl⟩
    rcases Submodule.mem_map.mp hfv with ⟨v, hv, rfl⟩
    have hPv : P * v ∈ U := hPV (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    refine Submodule.mem_map.mpr ⟨P * v + w, Submodule.add_mem _ hPv (hW hw), ?_⟩
    funext ⟨x, hx⟩
    simp [resMap, hagree x hx]
  have h1 := finrank_le_finrank_map_resMap_add F S (mulSubspace F f V ⊔ W)
  have h2 : Module.finrank F ((mulSubspace F f V ⊔ W).map (resMap F S)) ≤
      Module.finrank F (U.map (resMap F S)) := Submodule.finrank_mono hmap_le
  have h3 : Module.finrank F (U.map (resMap F S)) ≤ Module.finrank F U := by
    let φ : U →ₗ[F] (S → F) := (resMap F S).domRestrict U
    have hrange : LinearMap.range φ = U.map (resMap F S) := by
      ext y; simp [φ, Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_le φ
  omega

/-- Subtraction form of Smolensky's fundamental Hilbert-function error lemma:
`dim_F(f · V + W) - dim_F(U) ≤ |Sᶜ|`. -/
theorem smol93_hilbert_error_sub_le (F : Type*) [Field F] {n : Nat}
    (f P : FuncSpace F n) (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = f x)
    (V W U : Submodule F (FuncSpace F n))
    (hPV : mulSubspace F P V ≤ U) (hW : W ≤ U) :
    Module.finrank F ↥(mulSubspace F f V ⊔ W) - Module.finrank F U ≤ Sᶜ.card := by
  have h := smol93_hilbert_error_lemma F f P S hagree V W U hPV hW
  omega

/-- Degree-bounded polynomial specialization of Smolensky's Hilbert-function error lemma:
if `P ∈ PolyLe F n d` agrees with `f` on `S` and `V ≤ PolyLe F n dV`, then
`dim_F(f · V + W) - dim_F(PolyLe F n (d + dV) ⊔ W) ≤ |Sᶜ|`. -/
theorem smol93_hilbert_poly_error_lemma (F : Type*) [Field F] {n d dV : Nat}
    (f P : FuncSpace F n) (hP : P ∈ PolyLe F n d)
    (S : Finset (Cube n)) (hagree : ∀ x ∈ S, P x = f x)
    (V W : Submodule F (FuncSpace F n)) (hV : V ≤ PolyLe F n dV) :
    Module.finrank F ↥(mulSubspace F f V ⊔ W) -
      Module.finrank F ↥(PolyLe F n (d + dV) ⊔ W) ≤ Sᶜ.card := by
  apply smol93_hilbert_error_sub_le F f P S hagree V W (PolyLe F n (d + dV) ⊔ W)
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.mem_sup_left (polyLe_mul_mem F hP (hV hv))
  · exact le_sup_right

/-- **Surjective-Restriction Dimension Bound:**
If every function `g : FuncSpace F n` agrees on `S` with some element of a subspace `U`, then
`|S| ≤ dim_F(U)` and `2^n - dim_F(U) ≤ |Sᶜ|`. -/
theorem smol93_surjective_res_card_le (F : Type*) [Field F] {n : Nat}
    (S : Finset (Cube n)) (U : Submodule F (FuncSpace F n))
    (hsurj : ∀ g : FuncSpace F n, ∃ u ∈ U, ∀ x ∈ S, u x = g x) :
    S.card ≤ Module.finrank F U ∧ 2 ^ n - Module.finrank F U ≤ Sᶜ.card := by
  let φ : U →ₗ[F] (S → F) := (resMap F S).domRestrict U
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨g, hg⟩ := resMap_surjective F S y
    obtain ⟨u, huU, huS⟩ := hsurj g
    refine ⟨⟨u, huU⟩, ?_⟩
    funext ⟨x, hx⟩
    have hgx : g x = y ⟨x, hx⟩ := congrFun hg ⟨x, hx⟩
    simpa [φ, resMap, hgx] using huS x hx
  have hcard : S.card ≤ Module.finrank F U := by
    rw [← finrank_resTarget F S]
    exact LinearMap.finrank_le_finrank_of_surjective hφ_surj
  have hcompl : S.card + Sᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact ⟨hcard, by omega⟩

/-- **Polynomial Surjective-Restriction Dimension Bound:**
If every function `g : FuncSpace F n` agrees on `S` with some degree-`≤ k` polynomial in
`PolyLe F n k`, then `|S| ≤ binomSum n k` and `2^n - binomSum n k ≤ |Sᶜ|`. -/
theorem smol93_polyLe_surjective_res_bound (F : Type*) [Field F] {n k : Nat}
    (S : Finset (Cube n))
    (hsurj : ∀ g : FuncSpace F n, ∃ u ∈ PolyLe F n k, ∀ x ∈ S, u x = g x) :
    S.card ≤ binomSum n k ∧ 2 ^ n - binomSum n k ≤ Sᶜ.card := by
  simpa [finrank_polyLe] using smol93_surjective_res_card_le F S (PolyLe F n k) hsurj

end PNP.Smol93HilbertDimensionCore
