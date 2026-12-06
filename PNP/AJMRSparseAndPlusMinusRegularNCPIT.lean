/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.RazShpilkaDeterministicNCPIT

/-!
# Deterministic Sparse and `±`-Regular Non-Commutative PIT (Arvind–Joglekar–Mukhopadhyay–Raja)

This module formalizes the non-commutative polynomial identity testing (`NC-PIT`) results of
Arvind, Joglekar, Mukhopadhyay, and Raja (*Theory of Computing* 15(7):1–36, 2019,
`doi:10.4086/toc.2019.v015a007`; preliminary version *STOC 2017*,
`doi:10.1145/3055399.3055442`), together with the Amitsur–Levitzki small-matrix obstruction to
low-dimensional matrix-algebra PIT:

1. **Matrix Algebra Evaluation & the Amitsur–Levitzki `S_4` Small-Matrix PIT Trap (`Section 1`):**
   - Defines `ncEvalMatrix A : NCPoly F n →ₐ[F] Matrix (Fin d) (Fin d) F` evaluating free
     non-commutative polynomials on tuples of `d × d` matrices.
   - Defines the standard alternating polynomial `stdPoly F m` (`∑_{σ ∈ S_m} sgn(σ) x_{σ(0)} ⋯ x_{σ(m-1)}`).
   - Proves over **every** commutative ring `R` (including `ZMod 2`) that `stdPoly R 4` is
     nonzero (`stdPoly_ne_zero`), vanishes identically on **all** `2 × 2` matrices
     (`stdPoly_four_evalMatrix_two_eq_zero`), and is separated from zero by explicit `3 × 3`
     staircase matrix units (`stdPoly_four_evalMatrix_three_ne_zero`).

2. **Automaton Prime-Modulus Hashing & Deterministic Black-Box Sparse `NC-PIT` (`Section 2`):**
   - Formalizes single-word DFA matrix evaluation (`wordAutomatonMats`) and injective Horner
     base-`(n + 1)` word coding (`wordCode`, `wordCode_injective`, `wordCode_lt`).
   - Proves an elementary, real-analysis-free prime-counting lower bound (`card_primes_le_gt`:
     strictly more than `k` primes lie in `[2, 16 (k + 1)^2]`) via central binomial coefficients.
   - Constructs explicit `(D + 1) * p`-dimensional `{0, 1}` modular-hash automaton transition
     matrices (`modHashAutomatonMats`) and proves **`ajmr_sparse_nc_pit_deterministic_hitting_set`**:
     over **every** field `F` (including `ZMod 2`), a `t`-sparse degree-`≤ D` non-commutative
     polynomial `f` vanishes iff it vanishes on all modular-hash automaton tuples for primes
     `p ≤ 16 (D t (⌊log₂(n + 1)⌋ + 1) + 2)^2`, giving a deterministic polynomial-size matrix
     hitting set of dimension `O(D^3 t^2 log^2(n + 1))`.

3. **`±`-Regular Non-Commutative Circuits & Polynomial-Time White-Box `NC-PIT` (`Section 3`):**
   - Formalizes layered alternating `×`/`+` (`±`-regular) non-commutative circuits
     `PlusMinusRegularCircuit F n Δ w` of `Δ` doubling rounds and layer width `w`, computing
     homogeneous polynomials of exponential degree `2^Δ`.
   - Proves the non-commutative same-degree linear independence tensor lemma
     (`homog_linIndep_mul_prod`): pairwise products of linearly independent degree-`d`
     homogeneous polynomials are linearly independent in degree `2d`.
   - Implements the computable deterministic white-box zero test `ajmrRegularPIT` using
     incremental pivot-echelon basis compression (`PNP.RazShpilkaDeterministicNCPIT.PivotBasis`),
     proves exact soundness and completeness (`ajmrRegularPIT_iff_eval_eq_zero`) over arbitrary
     `[Field F] [DecidableEq F]`, establishes a polynomial field-operation bound
     (`ajmrRegularPIT_opCount_bound`, independent of `2^Δ` and `2^{2^Δ}`), demonstrates strict
     degree/sparsity separation beyond polynomial-size `NCABP` via `repeatedSquareCircuit`,
     and verifies concrete `decide` witnesses over `ZMod 2`.

## Credits and prior formalizations

We gratefully acknowledge prior Lean 4 formalizations of Amitsur–Levitzki, non-commutative rank,
and non-commutative hitting sets:
- `https://github.com/google-deepmind/formal-papers` (`AmitsurLevitzki*.lean`, `NoncommRank.lean`)
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/NoncommABP.lean`, `GeneralABP.lean`)

## References

- Vikraman Arvind, Pushkar S. Joglekar, Partha Mukhopadhyay, and S. Raja (2019),
  *Randomized Polynomial-Time Identity Testing for Noncommutative Circuits*,
  Theory of Computing 15(7):1–36 (`doi:10.4086/toc.2019.v015a007`;
  preliminary version *STOC 2017*, `doi:10.1145/3055399.3055442`).
-/

set_option autoImplicit false

namespace PNP.AJMRSparseAndPlusMinusRegularNCPIT

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT

/-! ## Section 1: Matrix Algebra Evaluation & the Amitsur–Levitzki `S_4` Small-Matrix PIT Trap -/

/-- Evaluate a non-commutative polynomial `f : NCPoly F n` on an `n`-tuple of `d × d` matrices
`A : Fin n → Matrix (Fin d) (Fin d) F` via the universal algebra homomorphism from the free
associative algebra `F⟨x_0, …, x_{n-1}⟩` into `M_d(F)`. -/
noncomputable def ncEvalMatrix {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) :
    NCPoly F n →ₐ[F] Matrix (Fin d) (Fin d) F :=
  MonoidAlgebra.lift F (Matrix (Fin d) (Fin d) F) (FreeMonoid (Fin n)) (FreeMonoid.lift A)

/-- Evaluating a single variable `ncVar F i` on matrix tuple `A` returns `A i`. -/
@[simp] theorem ncEvalMatrix_ncVar {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) (i : Fin n) :
    ncEvalMatrix A (ncVar F i) = A i := by
  unfold ncEvalMatrix ncVar ncMonomial
  change MonoidAlgebra.lift F (Matrix (Fin d) (Fin d) F) (FreeMonoid (Fin n)) (FreeMonoid.lift A)
      (MonoidAlgebra.single (FreeMonoid.of i) (1 : F)) = A i
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of]

/-- Evaluating a scalar constant `ncConst c` on matrix tuple `A` returns `c • 1`. -/
@[simp] theorem ncEvalMatrix_ncConst {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) (c : F) :
    ncEvalMatrix A (ncConst c) = c • (1 : Matrix (Fin d) (Fin d) F) := by
  unfold ncEvalMatrix ncConst ncMonomial
  change MonoidAlgebra.lift F (Matrix (Fin d) (Fin d) F) (FreeMonoid (Fin n)) (FreeMonoid.lift A)
      (MonoidAlgebra.single (1 : FreeMonoid (Fin n)) c) = c • 1
  rw [MonoidAlgebra.lift_single, map_one]

/-- Evaluating `FreeMonoid.lift A` on `FreeMonoid.ofList w` equals `(w.map A).prod`. -/
theorem freeMonoid_lift_ofList {M : Type*} [Monoid M] {α : Type*}
    (f : α → M) (w : List α) :
    FreeMonoid.lift f (FreeMonoid.ofList w) = (w.map f).prod := by
  induction w with
  | nil =>
      change FreeMonoid.lift f 1 = 1
      exact map_one _
  | cons a t ih =>
      have hcons : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
      rw [hcons, map_mul, FreeMonoid.lift_eval_of, ih, List.map_cons, List.prod_cons]

/-- Evaluating a monomial `ncMonomial w c` on `A` gives `c • (w.map A).prod`. -/
@[simp] theorem ncEvalMatrix_ncMonomial {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) (w : List (Fin n)) (c : F) :
    ncEvalMatrix A (ncMonomial w c) = c • (w.map A).prod := by
  unfold ncEvalMatrix ncMonomial
  rw [MonoidAlgebra.lift_single, freeMonoid_lift_ofList]

/-- Support expansion of `ncEvalMatrix A f` as a finite sum over `f.coeff.support`. -/
theorem ncEvalMatrix_eq_sum {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) (f : NCPoly F n) :
    ncEvalMatrix A f =
      ∑ m ∈ f.coeff.support, f.coeff m • ((FreeMonoid.toList m).map A).prod := by
  have hf : f = ∑ m ∈ f.coeff.support, ncMonomial (FreeMonoid.toList m) (f.coeff m) := by
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_sum]
    by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
    · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
      · rw [ncCoeff_ncMonomial]
        simp [ncCoeff]
      · intro m _ hm
        rw [ncCoeff_ncMonomial]
        have hne : FreeMonoid.toList m ≠ w := by
          intro h; apply hm; rw [← h]; rfl
        simp [hne]
      · intro h; exact absurd hmem h
    · have h0 : f.coeff (FreeMonoid.ofList w) = 0 := Finsupp.notMem_support_iff.mp hmem
      have hcoeff0 : ncCoeff w f = 0 := h0
      rw [hcoeff0]
      symm
      apply Finset.sum_eq_zero
      intro m hm
      rw [ncCoeff_ncMonomial]
      have hne : FreeMonoid.toList m ≠ w := by
        intro h; apply hmem
        have : m = FreeMonoid.ofList w := by rw [← h]; rfl
        exact this ▸ hm
      simp [hne]
  conv_lhs => rw [hf]
  rw [map_sum]
  congr 1; funext m
  rw [ncEvalMatrix_ncMonomial]

/-- The standard alternating polynomial `S_m(x_0, …, x_{m-1}) = ∑_{σ ∈ S_m} sgn(σ) x_{σ(0)} ⋯ x_{σ(m-1)}`
in `NCPoly F m`. -/
noncomputable def stdPoly (F : Type*) [CommRing F] (m : Nat) : NCPoly F m :=
  ∑ σ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign σ : ℤ) : F) • ncMonomial (List.ofFn σ) 1

/-- The coefficient of the identity word `[0, 1, …, m - 1]` in `stdPoly F m` is `1`. -/
theorem ncCoeff_stdPoly_id (F : Type*) [CommRing F] (m : Nat) :
    ncCoeff (List.ofFn (id : Fin m → Fin m)) (stdPoly F m) = 1 := by
  unfold stdPoly
  rw [ncCoeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · rw [ncCoeff_smul, ncCoeff_ncMonomial]
    simp
  · intro σ _ hσ
    rw [ncCoeff_smul, ncCoeff_ncMonomial]
    have hne : List.ofFn σ ≠ List.ofFn (id : Fin m → Fin m) := by
      intro heq
      apply hσ
      ext i
      have hget := congrArg (fun l => l[i.val]?) heq
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
      exact congrArg Fin.val hget
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `stdPoly F m` is nonzero in `NCPoly F m` over every nontrivial commutative ring `F`. -/
theorem stdPoly_ne_zero (F : Type*) [CommRing F] [Nontrivial F] (m : Nat) :
    stdPoly F m ≠ 0 := by
  intro h0
  have hc := congrArg (ncCoeff (List.ofFn (id : Fin m → Fin m))) h0
  rw [ncCoeff_stdPoly_id, ncCoeff_zero] at hc
  exact one_ne_zero hc

/-- Direct expansion of `ncEvalMatrix A (stdPoly R 4)` as the signed `S_4` sum of 4-fold products. -/
theorem ncEvalMatrix_stdPoly_four {R : Type*} [CommRing R] {d : Nat}
    (A : Fin 4 → Matrix (Fin d) (Fin d) R) :
    ncEvalMatrix A (stdPoly R 4) =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : R) •
          (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)) := by
  unfold stdPoly
  rw [map_sum]
  congr 1; funext σ
  rw [map_smul, ncEvalMatrix_ncMonomial, one_smul]
  congr 1
  simp [List.ofFn_succ, mul_assoc]

/-- Evaluating `stdPoly R 4` on a tuple with a repeated matrix vanishes identically over **every**
commutative ring `R` (including characteristic `2`), by pairing even and odd permutations via the
transposition swapping the repeated indices. -/
theorem ncEvalMatrix_stdPoly_four_eq_zero_of_rep {R : Type*} [CommRing R] {d : Nat}
    (A : Fin 4 → Matrix (Fin d) (Fin d) R) {i j : Fin 4} (hij : i ≠ j) (hA : A i = A j) :
    ncEvalMatrix A (stdPoly R 4) = 0 := by
  rw [ncEvalMatrix_stdPoly_four]
  let τ : Equiv.Perm (Fin 4) := Equiv.swap i j
  have hτ_fix : ∀ k : Fin 4, A (τ k) = A k := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [τ, hA]
    · by_cases hkj : k = j
      · subst hkj; simp [τ, hA]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  let E : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let O : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hunion : E ∪ O = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, E, O]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  rw [← hunion, Finset.sum_union hdisj]
  have hE : (∑ σ ∈ E, ((Equiv.Perm.sign σ : ℤ) : R) • (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3))) =
      ∑ σ ∈ E, (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
    simp [hs]
  have hO : (∑ σ ∈ O, ((Equiv.Perm.sign σ : ℤ) : R) • (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3))) =
      ∑ σ ∈ O, -(A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    have hs : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hσ).2
    simp [hs]
  rw [hE, hO, Finset.sum_neg_distrib]
  have hbij : (∑ σ ∈ E, A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)) =
      ∑ σ ∈ O, A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3) := by
    refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, Equiv.Perm.sign_swap hij, hs, mul_one]
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      have hs : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, Equiv.Perm.sign_swap hij, hs]; decide
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro σ _
      simp only [Equiv.Perm.mul_apply, hτ_fix]
  rw [hbij, add_neg_cancel]

/-- Permuting the 4 matrix arguments of `stdPoly R 4` scales the evaluation by `sgn(π)`. -/
theorem ncEvalMatrix_stdPoly_four_comp_perm {R : Type*} [CommRing R] {d : Nat}
    (B : Fin 4 → Matrix (Fin d) (Fin d) R) (π : Equiv.Perm (Fin 4)) :
    ncEvalMatrix (fun k => B (π k)) (stdPoly R 4) =
      ((Equiv.Perm.sign π : ℤ) : R) • ncEvalMatrix B (stdPoly R 4) := by
  rw [ncEvalMatrix_stdPoly_four, ncEvalMatrix_stdPoly_four, Finset.smul_sum]
  refine Finset.sum_bij (fun σ _ => π * σ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro σ _; exact ⟨π⁻¹ * σ, Finset.mem_univ _, by simp⟩
  · intro σ _
    simp only [Equiv.Perm.mul_apply, map_mul, Units.val_mul, Int.cast_mul, smul_smul]
    congr 1
    have hsq : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]

/-- The 4 standard matrix units `E_{00}, E_{01}, E_{10}, E_{11}` forming an `R`-basis of `M_2(R)`. -/
def mat2Unit (R : Type*) [Zero R] [One R] (e : Fin 4) : Matrix (Fin 2) (Fin 2) R :=
  match e with
  | ⟨0, _⟩ => Matrix.of ![![1, 0], ![0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![0, 1], ![0, 0]]
  | ⟨2, _⟩ => Matrix.of ![![0, 0], ![1, 0]]
  | ⟨3, _⟩ => Matrix.of ![![0, 0], ![0, 1]]

/-- Coordinate extraction of a `2 × 2` matrix in the standard matrix-unit basis `mat2Unit R`. -/
def mat2Coord {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) (e : Fin 4) : R :=
  match e with
  | ⟨0, _⟩ => M 0 0
  | ⟨1, _⟩ => M 0 1
  | ⟨2, _⟩ => M 1 0
  | ⟨3, _⟩ => M 1 1

/-- Every `2 × 2` matrix expands as a linear combination of the 4 standard matrix units. -/
theorem mat2_eq_sum_units {R : Type*} [Semiring R] (M : Matrix (Fin 2) (Fin 2) R) :
    M = ∑ e : Fin 4, mat2Coord M e • mat2Unit R e := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [mat2Coord, mat2Unit]

/-- Direct evaluation of `stdPoly ℤ 4` on the 4 standard `2 × 2` matrix units over `ℤ` vanishes
identically (computed over the 24 permutations in `S_4`). -/
theorem ncEvalMatrix_stdPoly_four_mat2Unit_int :
    ncEvalMatrix (mat2Unit ℤ) (stdPoly ℤ 4) = 0 := by
  rw [ncEvalMatrix_stdPoly_four]
  decide

/-- Transfer of `ncEvalMatrix_stdPoly_four_mat2Unit_int` to every commutative ring `R` via the
canonical ring homomorphism `ℤ →+* R`. -/
theorem ncEvalMatrix_stdPoly_four_mat2Unit (R : Type*) [CommRing R] :
    ncEvalMatrix (mat2Unit R) (stdPoly R 4) = 0 := by
  have hcast : ∀ e : Fin 4, (mat2Unit ℤ e).map (Int.castRingHom R) = mat2Unit R e := by
    intro e
    fin_cases e <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2Unit]
  have h0 := congrArg (Matrix.map · (Int.castRingHom R)) ncEvalMatrix_stdPoly_four_mat2Unit_int
  rw [ncEvalMatrix_stdPoly_four] at h0 ⊢
  have hmz : (0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom R) = 0 := by ext i j; simp
  rw [hmz] at h0
  rw [← h0]
  have hmap_sum : ∀ (s : Finset (Equiv.Perm (Fin 4)))
      (f : Equiv.Perm (Fin 4) → Matrix (Fin 2) (Fin 2) ℤ),
      (∑ σ ∈ s, f σ).map (Int.castRingHom R) = ∑ σ ∈ s, (f σ).map (Int.castRingHom R) := by
    intro s f
    ext i j
    simp [Matrix.sum_apply]
  rw [hmap_sum]
  congr 1; funext σ
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul,
    map_mul, eq_intCast]
  congr 1
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      ((X * Y).map (Int.castRingHom R)) = X.map (Int.castRingHom R) * Y.map (Int.castRingHom R) :=
    fun _ _ => Matrix.map_mul
  have he := congrFun (congrFun (by
    rw [hmul, hmul, hmul, hcast, hcast, hcast, hcast] :
      ((mat2Unit ℤ (σ 0) * mat2Unit ℤ (σ 1) * mat2Unit ℤ (σ 2) * mat2Unit ℤ (σ 3)).map
        (Int.castRingHom R)) =
      mat2Unit R (σ 0) * mat2Unit R (σ 1) * mat2Unit R (σ 2) * mat2Unit R (σ 3)) i) j
  exact he.symm

/-- **Amitsur–Levitzki `S_4` Vanishing on All `2 × 2` Matrices (`stdPoly_four_evalMatrix_two_eq_zero`):**
Over **every** commutative ring `R` (including `ZMod 2` and all finite fields), the nonzero
non-commutative polynomial `stdPoly R 4` vanishes identically on every quadruple of `2 × 2`
matrices over `R`. -/
theorem stdPoly_four_evalMatrix_two_eq_zero {R : Type*} [CommRing R]
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    ncEvalMatrix A (stdPoly R 4) = 0 := by
  have hexp : ncEvalMatrix A (stdPoly R 4) =
      ∑ f : Fin 4 → Fin 4,
        (mat2Coord (A 0) (f 0) * mat2Coord (A 1) (f 1) *
          mat2Coord (A 2) (f 2) * mat2Coord (A 3) (f 3)) •
        ncEvalMatrix (fun k => mat2Unit R (f k)) (stdPoly R 4) := by
    rw [ncEvalMatrix_stdPoly_four]
    have hA0 := mat2_eq_sum_units (A 0)
    have hA1 := mat2_eq_sum_units (A 1)
    have hA2 := mat2_eq_sum_units (A 2)
    have hA3 := mat2_eq_sum_units (A 3)
    have hterm : ∀ σ : Equiv.Perm (Fin 4),
        A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3) =
          ∑ f : Fin 4 → Fin 4,
            (mat2Coord (A 0) (f 0) * mat2Coord (A 1) (f 1) *
              mat2Coord (A 2) (f 2) * mat2Coord (A 3) (f 3)) •
            (mat2Unit R (f (σ 0)) * mat2Unit R (f (σ 1)) *
              mat2Unit R (f (σ 2)) * mat2Unit R (f (σ 3))) := by
      intro σ
      have hprod : A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3) =
          ∑ e0 : Fin 4, ∑ e1 : Fin 4, ∑ e2 : Fin 4, ∑ e3 : Fin 4,
            (mat2Coord (A (σ 0)) e0 * mat2Coord (A (σ 1)) e1 *
              mat2Coord (A (σ 2)) e2 * mat2Coord (A (σ 3)) e3) •
            (mat2Unit R e0 * mat2Unit R e1 * mat2Unit R e2 * mat2Unit R e3) := by
        conv_lhs => rw [mat2_eq_sum_units (A (σ 0))]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1; funext e0
        conv_lhs => rw [mat2_eq_sum_units (A (σ 1))]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        congr 1; funext e1
        conv_lhs => rw [mat2_eq_sum_units (A (σ 2))]
        rw [Finset.mul_sum, Finset.sum_mul]
        congr 1; funext e2
        conv_lhs => rw [mat2_eq_sum_units (A (σ 3))]
        rw [Finset.mul_sum]
        congr 1; funext e3
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact congrArg (· • _) (by ring)
      rw [hprod]
      let eFun : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
        { toFun := fun f => (f (σ 0), f (σ 1), f (σ 2), f (σ 3))
          invFun := fun q k =>
            match (σ⁻¹ k).val with
            | 0 => q.1
            | 1 => q.2.1
            | 2 => q.2.2.1
            | _ => q.2.2.2
          left_inv := by
            intro f; funext k
            have hinv : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
            have hlt : (σ⁻¹ k).val < 4 := (σ⁻¹ k).isLt
            dsimp only
            cases h : (σ⁻¹ k).val with
            | zero =>
                have h0 : σ⁻¹ k = 0 := Fin.ext h
                exact congrArg f (by rw [← h0, hinv])
            | succ v1 =>
                cases v1 with
                | zero =>
                    have h1 : σ⁻¹ k = 1 := Fin.ext h
                    exact congrArg f (by rw [← h1, hinv])
                | succ v2 =>
                    cases v2 with
                    | zero =>
                        have h2 : σ⁻¹ k = 2 := Fin.ext h
                        exact congrArg f (by rw [← h2, hinv])
                    | succ v3 =>
                        have h3 : σ⁻¹ k = 3 := Fin.ext (by omega)
                        exact congrArg f (by rw [← h3, hinv])
          right_inv := by
            rintro ⟨e0, e1, e2, e3⟩
            simp }
      have hquad : (∑ e0 : Fin 4, ∑ e1 : Fin 4, ∑ e2 : Fin 4, ∑ e3 : Fin 4,
            (mat2Coord (A (σ 0)) e0 * mat2Coord (A (σ 1)) e1 *
              mat2Coord (A (σ 2)) e2 * mat2Coord (A (σ 3)) e3) •
            (mat2Unit R e0 * mat2Unit R e1 * mat2Unit R e2 * mat2Unit R e3)) =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (mat2Coord (A (σ 0)) q.1 * mat2Coord (A (σ 1)) q.2.1 *
              mat2Coord (A (σ 2)) q.2.2.1 * mat2Coord (A (σ 3)) q.2.2.2) •
            (mat2Unit R q.1 * mat2Unit R q.2.1 * mat2Unit R q.2.2.1 * mat2Unit R q.2.2.2) := by
        simp [Fintype.sum_prod_type]
      rw [hquad]
      symm
      refine Fintype.sum_equiv eFun _ _ ?_
      intro f
      dsimp only [eFun, Equiv.coe_fn_mk]
      congr 1
      have hperm_prod : (∏ k : Fin 4, mat2Coord (A (σ k)) (f (σ k))) =
          ∏ k : Fin 4, mat2Coord (A k) (f k) :=
        Fintype.prod_equiv σ _ _ (fun _ => rfl)
      simp only [Fin.prod_univ_four] at hperm_prod
      exact hperm_prod.symm
    simp_rw [hterm, Finset.smul_sum]
    rw [Finset.sum_comm]
    congr 1; funext f
    rw [ncEvalMatrix_stdPoly_four, Finset.smul_sum]
    congr 1; funext σ
    rw [smul_smul, smul_smul, mul_comm]
  rw [hexp]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hinj : Function.Injective f
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hfeq : (fun k => mat2Unit R (f k)) = fun k => mat2Unit R (π k) := rfl
    rw [hfeq, ncEvalMatrix_stdPoly_four_comp_perm, ncEvalMatrix_stdPoly_four_mat2Unit,
      smul_zero, smul_zero]
  · unfold Function.Injective at hinj
    push Not at hinj
    rcases hinj with ⟨i, j, hfij, hij⟩
    rw [ncEvalMatrix_stdPoly_four_eq_zero_of_rep (fun k => mat2Unit R (f k)) hij
      (congrArg (mat2Unit R) hfij), smul_zero]

/-- Explicit `3 × 3` staircase matrix units `E_{00}, E_{01}, E_{11}, E_{12}` separating
`stdPoly R 4` from zero over every nontrivial commutative ring `R`. -/
def staircaseMats3 (R : Type*) [Zero R] [One R] (k : Fin 4) : Matrix (Fin 3) (Fin 3) R :=
  match k with
  | ⟨0, _⟩ => Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | ⟨1, _⟩ => Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  | ⟨2, _⟩ => Matrix.of ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | ⟨3, _⟩ => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Over `ℤ`, the `(0, 2)` entry of `ncEvalMatrix (staircaseMats3 ℤ) (stdPoly ℤ 4)` equals `1`. -/
theorem ncEvalMatrix_stdPoly_four_staircase3_int :
    ncEvalMatrix (staircaseMats3 ℤ) (stdPoly ℤ 4) 0 2 = 1 := by
  rw [ncEvalMatrix_stdPoly_four]
  decide

/-- **Amitsur–Levitzki `3 × 3` Separation (`stdPoly_four_evalMatrix_three_ne_zero`):**
Over every nontrivial commutative ring `R` (including `ZMod 2`), the explicit `3 × 3` staircase
tuple `staircaseMats3 R` evaluates `stdPoly R 4` to a matrix whose `(0, 2)` entry is `1 ≠ 0`. -/
theorem stdPoly_four_evalMatrix_three_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ncEvalMatrix (staircaseMats3 R) (stdPoly R 4) ≠ 0 := by
  have hcast : ∀ k : Fin 4, (staircaseMats3 ℤ k).map (Int.castRingHom R) = staircaseMats3 R k := by
    intro k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [staircaseMats3]
  have h1 : ncEvalMatrix (staircaseMats3 R) (stdPoly R 4) 0 2 = 1 := by
    have hmap_eq : (ncEvalMatrix (staircaseMats3 ℤ) (stdPoly ℤ 4)).map (Int.castRingHom R) =
        ncEvalMatrix (staircaseMats3 R) (stdPoly R 4) := by
      rw [ncEvalMatrix_stdPoly_four, ncEvalMatrix_stdPoly_four]
      have hmap_sum : ∀ (s : Finset (Equiv.Perm (Fin 4)))
          (f : Equiv.Perm (Fin 4) → Matrix (Fin 3) (Fin 3) ℤ),
          (∑ σ ∈ s, f σ).map (Int.castRingHom R) = ∑ σ ∈ s, (f σ).map (Int.castRingHom R) := by
        intro s f; ext i j; simp [Matrix.sum_apply]
      rw [hmap_sum]
      congr 1; funext σ
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul,
        map_mul, eq_intCast]
      congr 1
      have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) ℤ,
          ((X * Y).map (Int.castRingHom R)) =
            X.map (Int.castRingHom R) * Y.map (Int.castRingHom R) :=
        fun _ _ => Matrix.map_mul
      exact congrFun (congrFun (by
        rw [hmul, hmul, hmul, hcast, hcast, hcast, hcast] :
          ((staircaseMats3 ℤ (σ 0) * staircaseMats3 ℤ (σ 1) *
            staircaseMats3 ℤ (σ 2) * staircaseMats3 ℤ (σ 3)).map (Int.castRingHom R)) =
          staircaseMats3 R (σ 0) * staircaseMats3 R (σ 1) *
            staircaseMats3 R (σ 2) * staircaseMats3 R (σ 3)) i) j
    have h0 := congrFun (congrFun hmap_eq 0) 2
    rw [Matrix.map_apply, ncEvalMatrix_stdPoly_four_staircase3_int, map_one] at h0
    exact h0.symm
  intro hzero
  have hz : ncEvalMatrix (staircaseMats3 R) (stdPoly R 4) 0 2 = 0 := by rw [hzero]; rfl
  rw [h1] at hz
  exact one_ne_zero hz

/-- **Amitsur–Levitzki Small-Matrix PIT Trap (`amitsur_levitzki_small_matrix_pit_trap`):**
Packages the sharp `2 × 2` vs `3 × 3` matrix-dimension threshold for `stdPoly R 4` over every
nontrivial commutative ring `R` (including `ZMod 2`): `stdPoly R 4` is nonzero, vanishes on every
quadruple of `2 × 2` matrices, and is detected by an explicit quadruple of `3 × 3` matrices. -/
theorem amitsur_levitzki_small_matrix_pit_trap (R : Type*) [CommRing R] [Nontrivial R] :
    stdPoly R 4 ≠ 0 ∧
      (∀ A : Fin 4 → Matrix (Fin 2) (Fin 2) R, ncEvalMatrix A (stdPoly R 4) = 0) ∧
      ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) R, ncEvalMatrix B (stdPoly R 4) ≠ 0 :=
  ⟨stdPoly_ne_zero R 4, stdPoly_four_evalMatrix_two_eq_zero,
    ⟨staircaseMats3 R, stdPoly_four_evalMatrix_three_ne_zero R⟩⟩

/-! ## Section 2: Automaton Prime-Modulus Hashing & Deterministic Black-Box Sparse `NC-PIT` -/

/-- A non-commutative polynomial `f : NCPoly F n` is `t`-sparse if at most `t` words have nonzero
coefficient in `f`. -/
def IsNCSparse {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) (t : Nat) : Prop :=
  f.coeff.support.card ≤ t

/-- A non-commutative polynomial `f : NCPoly F n` has total degree at most `D` if every word in
its support has length at most `D`. -/
def IsNCDegLe {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) (D : Nat) : Prop :=
  ∀ m ∈ f.coeff.support, (FreeMonoid.toList m).length ≤ D

/-- Single-word `(w.length + 1) × (w.length + 1)` DFA transition matrices recognizing the exact
word `w : List (Fin n)`. -/
def wordAutomatonMats (F : Type*) [Semiring F] {n : Nat} (w : List (Fin n)) :
    Fin n → Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) F :=
  fun a => Matrix.of fun i j =>
    if j.val = i.val + 1 ∧ w[i.val]? = some a then 1 else 0

/-- Path-product lemma for `wordAutomatonMats`: reading a word `u` from state `i` reaches state `j`
with weight `1` iff `j = i + u.length` and `u` matches the slice of `w` starting at `i`. -/
theorem wordAutomatonMats_prod_entry {F : Type*} [Semiring F] {n : Nat}
    (w u : List (Fin n)) (i j : Fin (w.length + 1)) :
    (u.map (wordAutomatonMats F w)).prod i j =
      if j.val = i.val + u.length ∧ (w.drop i.val).take u.length = u then 1 else 0 := by
  induction u generalizing i with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero, List.take_zero,
        and_true, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [hij, hne]
  | cons a t ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hstep : i.val + 1 < w.length + 1 ∧ w[i.val]? = some a
      · rcases hstep with ⟨hi1, hwa⟩
        let i' : Fin (w.length + 1) := ⟨i.val + 1, hi1⟩
        rw [Finset.sum_eq_single i']
        · have hleft : wordAutomatonMats F w a i i' = 1 := by
            simp [wordAutomatonMats, i', hwa]
          rw [hleft, one_mul, ih i']
          have hcond : (j.val = i'.val + t.length ∧ (w.drop i'.val).take t.length = t) ↔
              (j.val = i.val + (a :: t).length ∧ (w.drop i.val).take (a :: t).length = a :: t) := by
            have hdrop : w.drop i.val = a :: w.drop (i.val + 1) := by
              have hlt : i.val < w.length := by omega
              have hget : w[i.val] = a := by
                have := List.getElem?_eq_getElem hlt
                rw [this] at hwa
                exact Option.some.inj hwa
              rw [← hget]
              exact List.drop_eq_getElem_cons hlt
            simp only [i', List.length_cons, hdrop, List.take_succ_cons, List.cons.injEq,
              true_and]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
          by_cases hc : j.val = i'.val + t.length ∧ (w.drop i'.val).take t.length = t
          · rw [ite_eq_left_iff.mpr fun hn => absurd hc hn,
              ite_eq_left_iff.mpr fun hn => absurd (hcond.mp hc) hn]
          · have hc' : ¬ (j.val = i.val + (a :: t).length ∧
                (w.drop i.val).take (a :: t).length = a :: t) := fun h => hc (hcond.mpr h)
            rw [ite_eq_right_iff.mpr fun h => absurd h hc,
              ite_eq_right_iff.mpr fun h => absurd h hc']
        · intro k _ hki'
          have hzero : wordAutomatonMats F w a i k = 0 := by
            have hne : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
            simp [wordAutomatonMats, hne]
          rw [hzero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsum0 : (∑ k : Fin (w.length + 1),
            wordAutomatonMats F w a i k * (t.map (wordAutomatonMats F w)).prod k j) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hzero : wordAutomatonMats F w a i k = 0 := by
            by_cases hk : k.val = i.val + 1 ∧ w[i.val]? = some a
            · exfalso; exact hstep ⟨hk.1 ▸ k.isLt, hk.2⟩
            · simp [wordAutomatonMats, hk]
          rw [hzero, zero_mul]
        rw [hsum0]
        have hfalse : ¬ (j.val = i.val + (a :: t).length ∧
            (w.drop i.val).take (a :: t).length = a :: t) := by
          rintro ⟨hj, htake⟩
          have hlt : i.val < w.length := by
            have := j.isLt; simp only [List.length_cons] at hj; omega
          have hdrop : w.drop i.val = w[i.val] :: w.drop (i.val + 1) :=
            List.drop_eq_getElem_cons hlt
          rw [hdrop, List.length_cons, List.take_succ_cons] at htake
          have hget : w[i.val] = a := (List.cons.inj htake).1
          exact hstep ⟨by omega, by rw [List.getElem?_eq_getElem hlt, hget]⟩
        simp only [hfalse, ↓reduceIte]

/-- Exact single-word coefficient extraction via `wordAutomatonMats`:
the `(0, w.length)` entry of `ncEvalMatrix (wordAutomatonMats F w) f` equals `ncCoeff w f`. -/
theorem ncEvalMatrix_wordAutomaton_entry {F : Type*} [CommSemiring F] {n : Nat}
    (w : List (Fin n)) (f : NCPoly F n) :
    ncEvalMatrix (wordAutomatonMats F w) f ⟨0, Nat.succ_pos _⟩ ⟨w.length, Nat.lt_succ_self _⟩ =
      ncCoeff w f := by
  rw [ncEvalMatrix_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ m : FreeMonoid (Fin n),
      f.coeff m * ((FreeMonoid.toList m).map (wordAutomatonMats F w)).prod
        ⟨0, Nat.succ_pos _⟩ ⟨w.length, Nat.lt_succ_self _⟩ =
      if FreeMonoid.toList m = w then f.coeff m else 0 := by
    intro m
    rw [wordAutomatonMats_prod_entry]
    simp only [Nat.zero_add, List.drop_zero]
    by_cases hmw : FreeMonoid.toList m = w
    · rw [hmw, List.take_length]; simp
    · have hnot : ¬ (w.length = (FreeMonoid.toList m).length ∧
          w.take (FreeMonoid.toList m).length = FreeMonoid.toList m) := by
        rintro ⟨hlen, htake⟩
        rw [← hlen, List.take_length] at htake
        exact hmw htake.symm
      simp [hnot, hmw]
  simp_rw [hterm]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · simp [ncCoeff]
    · intro m _ hm
      have hne : FreeMonoid.toList m ≠ w := by
        intro h; apply hm; rw [← h]; rfl
      simp [hne]
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (FreeMonoid.ofList w) = 0 := Finsupp.notMem_support_iff.mp hmem
    have hcoeff0 : ncCoeff w f = 0 := h0
    rw [hcoeff0]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : FreeMonoid.toList m ≠ w := by
      intro h; apply hmem
      have : m = FreeMonoid.ofList w := by rw [← h]; rfl
      exact this ▸ hm
    simp [hne]

/-- Horner-order base-`(n + 1)` word-encoding accumulator: digits lie in `{1, …, n}` so leading
letters are never lost. -/
def wordCodeAux (n : Nat) (acc : Nat) : List (Fin n) → Nat
  | [] => acc
  | a :: t => wordCodeAux n (acc * (n + 1) + (a.val + 1)) t

/-- Injective base-`(n + 1)` encoding of words `w : List (Fin n)` into `ℕ`. -/
def wordCode (n : Nat) (w : List (Fin n)) : Nat :=
  wordCodeAux n 0 w

/-- Append composition law for `wordCodeAux`. -/
theorem wordCodeAux_append (n : Nat) (acc : Nat) (u v : List (Fin n)) :
    wordCodeAux n acc (u ++ v) = wordCodeAux n (wordCodeAux n acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons a t ih => exact ih (acc * (n + 1) + (a.val + 1))

/-- Right-extension formula for `wordCode`: `wordCode n (u ++ [a]) = wordCode n u * (n + 1) + (a + 1)`. -/
theorem wordCode_append_singleton (n : Nat) (u : List (Fin n)) (a : Fin n) :
    wordCode n (u ++ [a]) = wordCode n u * (n + 1) + (a.val + 1) := by
  unfold wordCode
  rw [wordCodeAux_append]
  rfl

/-- `wordCode n` is strictly injective on `List (Fin n)` (even across different word lengths). -/
theorem wordCode_injective (n : Nat) : Function.Injective (wordCode n) := by
  intro w₁
  induction w₁ using List.reverseRecOn with
  | nil =>
      intro w₂ h
      cases w₂ using List.reverseRecOn with
      | nil => rfl
      | append_singleton u a =>
          rw [wordCode_append_singleton] at h
          change 0 = wordCode n u * (n + 1) + (a.val + 1) at h
          omega
  | append_singleton u₁ a₁ ih =>
      intro w₂ h
      cases w₂ using List.reverseRecOn with
      | nil =>
          rw [wordCode_append_singleton] at h
          change wordCode n u₁ * (n + 1) + (a₁.val + 1) = 0 at h
          omega
      | append_singleton u₂ a₂ =>
          rw [wordCode_append_singleton, wordCode_append_singleton] at h
          have ha1 : a₁.val < n := a₁.isLt
          have ha2 : a₂.val < n := a₂.isLt
          have hmod := congrArg (· % (n + 1)) h
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          have haeq : a₁ = a₂ := Fin.ext (by omega)
          have hueq : wordCode n u₁ = wordCode n u₂ := by
            have hdiv := congrArg (· / (n + 1)) h
            have hpos : 0 < n + 1 := Nat.succ_pos n
            rw [Nat.mul_comm (wordCode n u₁), Nat.mul_comm (wordCode n u₂),
              Nat.mul_add_div hpos, Nat.mul_add_div hpos,
              Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
              Nat.add_zero, Nat.add_zero] at hdiv
            exact hdiv
          rw [ih hueq, haeq]

/-- Tight exponential upper bound `wordCode n w < (n + 1) ^ w.length`. -/
theorem wordCode_lt (n : Nat) (w : List (Fin n)) :
    wordCode n w < (n + 1) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [wordCode, wordCodeAux]
  | append_singleton u a ih =>
      rw [wordCode_append_singleton, List.length_append, List.length_singleton, pow_succ]
      have ha : a.val + 1 ≤ n := a.isLt
      have h1 : wordCode n u + 1 ≤ (n + 1) ^ u.length := ih
      have h2 : (wordCode n u + 1) * (n + 1) ≤ (n + 1) ^ u.length * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) h1
      calc
        wordCode n u * (n + 1) + (a.val + 1)
            < wordCode n u * (n + 1) + (n + 1) := by omega
        _ = (wordCode n u + 1) * (n + 1) := by ring
        _ ≤ (n + 1) ^ u.length * (n + 1) := h2

/-- Elementary arithmetic bound `16 * r^2 + 1 < 2 ^ (16 * r)` for all `1 ≤ r`, used in the
real-analysis-free prime-counting lower bound `card_primes_le_gt`. -/
theorem quad_lt_two_pow_sixteen_mul (r : Nat) (hr : 1 ≤ r) :
    16 * r ^ 2 + 1 < 2 ^ (16 * r) := by
  induction r with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have ih' := ih (by omega)
        have hstep : 16 * (k + 1) ^ 2 + 1 ≤ 4 * (16 * k ^ 2 + 1) := by
          have hk1 : 1 ≤ k := by omega
          nlinarith
        have hpow : 4 * 2 ^ (16 * k) ≤ 2 ^ (16 * (k + 1)) := by
          rw [Nat.mul_add, pow_add]
          have h16 : 4 ≤ 2 ^ (16 * 1) := by decide
          calc
            4 * 2 ^ (16 * k) = 2 ^ (16 * k) * 4 := Nat.mul_comm _ _
            _ ≤ 2 ^ (16 * k) * 2 ^ (16 * 1) := Nat.mul_le_mul_left _ h16
        calc
          16 * (k + 1) ^ 2 + 1 ≤ 4 * (16 * k ^ 2 + 1) := hstep
          _ < 4 * 2 ^ (16 * k) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
          _ ≤ 2 ^ (16 * (k + 1)) := hpow

/-- Elementary lower bound `4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m` for every `m : ℕ`. -/
private theorem four_pow_le_mul_centralBinom (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := by
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hpow4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← pow_mul]
  rw [hpow4, ← hsum]
  calc
    ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i
        ≤ ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
          apply Finset.sum_le_sum
          intro i _
          simpa [show 2 * m / 2 = m by omega] using Nat.choose_le_middle i (2 * m)
    _ = (2 * m + 1) * Nat.centralBinom m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.centralBinom_eq_two_mul_choose]

/-- Elementary upper bound `Nat.centralBinom m ≤ (2 * m) ^ π(2 * m)` for every `1 ≤ m`. -/
private theorem centralBinom_le_pow_card_primes (m : Nat) (hm : 1 ≤ m) :
    Nat.centralBinom m ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by
  let P : Finset Nat := (Finset.range (2 * m + 1)).filter Nat.Prime
  rw [← Nat.prod_pow_factorization_centralBinom m]
  have hprod_eq : (∏ p ∈ Finset.range (2 * m + 1), p ^ (Nat.centralBinom m).factorization p) =
      ∏ p ∈ P, p ^ (Nat.centralBinom m).factorization p := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hnotP
    have hnp : ¬ p.Prime := by
      intro hpr; exact hnotP (Finset.mem_filter.mpr ⟨hp, hpr⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
  rw [hprod_eq]
  calc
    ∏ p ∈ P, p ^ (Nat.centralBinom m).factorization p
        ≤ ∏ _p ∈ P, (2 * m) :=
          Finset.prod_le_prod fun p _ => by
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * m) ^ P.card := by rw [Finset.prod_const]

/-- **Elementary Chebyshev-Type Prime-Counting Lower Bound (`card_primes_le_gt`):**
For every `k : ℕ`, there are strictly more than `k` primes at most `16 * (k + 1) ^ 2`. Proved
purely via `Nat.centralBinom` and `Nat.pow_factorization_choose_le` without real analysis. -/
theorem card_primes_le_gt (k : Nat) :
    k < ((Finset.range (16 * (k + 1) ^ 2 + 1)).filter Nat.Prime).card := by
  set r : Nat := k + 1
  set m : Nat := 8 * r ^ 2
  have hr : 1 ≤ r := Nat.succ_pos k
  have hm : 1 ≤ m := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr
    omega
  have h2m : 2 * m = 16 * r ^ 2 := by dsimp only [m]; ring
  have h4_le : 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := four_pow_le_mul_centralBinom m
  let P : Finset Nat := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ P.card := centralBinom_le_pow_card_primes m hm
  by_contra hle
  have hcard_le : P.card ≤ k := by
    have : P = (Finset.range (16 * (k + 1) ^ 2 + 1)).filter Nat.Prime := by
      dsimp only [P]; rw [h2m]
    rw [← this] at hle
    omega
  have hpow_le : (2 * m + 1) * (2 * m) ^ P.card ≤ (2 * m + 1) ^ r := by
    have h1 : (2 * m) ^ P.card ≤ (2 * m + 1) ^ k :=
      le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
        (Nat.pow_le_pow_right (by omega) hcard_le)
    calc
      (2 * m + 1) * (2 * m) ^ P.card ≤ (2 * m + 1) * (2 * m + 1) ^ k :=
        Nat.mul_le_mul_left _ h1
      _ = (2 * m + 1) ^ (k + 1) := by rw [pow_succ']
  have hlt : (2 * m + 1) ^ r < 4 ^ m := by
    have hbase : 2 * m + 1 < 2 ^ (16 * r) := by
      rw [h2m]; exact quad_lt_two_pow_sixteen_mul r hr
    calc
      (2 * m + 1) ^ r < (2 ^ (16 * r)) ^ r := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (16 * r * r) := by rw [← pow_mul]
      _ = 4 ^ m := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← pow_mul]
            congr 1; dsimp only [m]; ring
  have hcontra : 4 ^ m ≤ (2 * m + 1) ^ r :=
    le_trans h4_le (le_trans (Nat.mul_le_mul_left _ hcb_le) hpow_le)
  omega

/-- Every positive integer `N < 2 ^ k` avoids some prime `p ≤ 16 * (k + 1) ^ 2`. -/
theorem exists_prime_not_dvd_of_lt_pow {N k : Nat} (hN : 0 < N) (hlt : N < 2 ^ k) :
    ∃ p ∈ (Finset.range (16 * (k + 1) ^ 2 + 1)).filter Nat.Prime, ¬ p ∣ N := by
  have hpf_lt : N.primeFactors.card < k := by
    have hpow : 2 ^ N.primeFactors.card ≤ N := by
      calc
        2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ N.primeFactors, p :=
              Finset.prod_le_prod fun p hp =>
                (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
    by_contra hge
    have hle : k ≤ N.primeFactors.card := by omega
    have h2 : 2 ^ k ≤ 2 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) hle
    omega
  have hcard : N.primeFactors.card < ((Finset.range (16 * (k + 1) ^ 2 + 1)).filter Nat.Prime).card :=
    lt_trans hpf_lt (card_primes_le_gt k)
  obtain ⟨p, hpP, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨p, hpP, ?_⟩
  intro hdvd
  exact hp_not (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hdvd,
    Nat.pos_iff_ne_zero.mp hN⟩)

/-- Modular-hash DFA transition matrices of dimension `(D + 1) * p` (indexed via
`finProdFinEquiv : Fin (D + 1) × Fin p ≃ Fin ((D + 1) * p)`): reading letter `a : Fin n`
transitions state `(L, r)` (`L < D`) deterministically to
`(L + 1, (r * (n + 1) + (a + 1)) % p)`. -/
def modHashAutomatonMats (F : Type*) [Semiring F] (n D p : Nat) (_hp : 0 < p) :
    Fin n → Matrix (Fin ((D + 1) * p)) (Fin ((D + 1) * p)) F :=
  fun a => Matrix.of fun i j =>
    let si := finProdFinEquiv.symm i
    let sj := finProdFinEquiv.symm j
    if sj.1.val = si.1.val + 1 ∧
        sj.2.val = (si.2.val * (n + 1) + (a.val + 1)) % p then 1 else 0

/-- Exact path-product lemma for `modHashAutomatonMats`: reading a word `w` from state `(L, r)`
transitions deterministically to `(L + w.length, wordCodeAux n r w % p)` whenever
`L + w.length ≤ D`, and vanishes otherwise. -/
theorem modHashAutomatonMats_prod_entry {F : Type*} [Semiring F] (n D p : Nat) (hp : 0 < p)
    (w : List (Fin n)) (L L' : Fin (D + 1)) (r r' : Fin p) :
    (w.map (modHashAutomatonMats F n D p hp)).prod
        (finProdFinEquiv (L, r)) (finProdFinEquiv (L', r')) =
      if L'.val = L.val + w.length ∧ r'.val = wordCodeAux n r.val w % p then 1 else 0 := by
  induction w generalizing L r with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.add_zero, wordCodeAux,
        Nat.mod_eq_of_lt r.isLt, Matrix.one_apply]
      by_cases hEq : (L, r) = (L', r')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
      · have hne_idx : finProdFinEquiv (L, r) ≠ finProdFinEquiv (L', r') :=
          fun h => hEq (finProdFinEquiv.injective h)
        have hne_val : ¬ (L'.val = L.val ∧ r'.val = r.val) := by
          rintro ⟨h1, h2⟩
          exact hEq (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        simp only [hne_idx, hne_val, ↓reduceIte]
  | cons a t ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hL : L.val + 1 < D + 1
      · let L₁ : Fin (D + 1) := ⟨L.val + 1, hL⟩
        let r₁ : Fin p := ⟨(r.val * (n + 1) + (a.val + 1)) % p, Nat.mod_lt _ hp⟩
        let mid : Fin ((D + 1) * p) := finProdFinEquiv (L₁, r₁)
        rw [Finset.sum_eq_single mid]
        · have hleft : modHashAutomatonMats F n D p hp a
              (finProdFinEquiv (L, r)) mid = 1 := by
            simp only [modHashAutomatonMats, Matrix.of_apply, mid, Equiv.symm_apply_apply,
              L₁, r₁, and_self, ↓reduceIte]
          rw [hleft, one_mul, ih L₁ r₁]
          have hmod_aux : ∀ (acc₁ acc₂ : Nat) (u : List (Fin n)),
              acc₁ % p = acc₂ % p →
              wordCodeAux n acc₁ u % p = wordCodeAux n acc₂ u % p := by
            intro acc₁ acc₂ u
            induction u generalizing acc₁ acc₂ with
            | nil => intro h; exact h
            | cons b rest ihr =>
                intro h
                apply ihr
                rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]
          have hcode_eq : wordCodeAux n r₁.val t % p =
              wordCodeAux n (r.val * (n + 1) + (a.val + 1)) t % p :=
            hmod_aux _ _ t (Nat.mod_mod _ _)
          have hadd : L.val + 1 + t.length = L.val + (t.length + 1) := by omega
          simp only [L₁, List.length_cons, wordCodeAux, hcode_eq, hadd]
          rfl
        · intro k _ hk_ne
          have hzero : modHashAutomatonMats F n D p hp a (finProdFinEquiv (L, r)) k = 0 := by
            simp only [modHashAutomatonMats, Matrix.of_apply, Equiv.symm_apply_apply]
            have hnot : ¬ ((finProdFinEquiv.symm k).1.val = L.val + 1 ∧
                (finProdFinEquiv.symm k).2.val = (r.val * (n + 1) + (a.val + 1)) % p) := by
              rintro ⟨h1, h2⟩
              apply hk_ne
              have hpair : finProdFinEquiv.symm k = (L₁, r₁) :=
                Prod.ext (Fin.ext h1) (Fin.ext h2)
              calc
                k = finProdFinEquiv (finProdFinEquiv.symm k) :=
                  (finProdFinEquiv.apply_symm_apply k).symm
                _ = mid := congrArg finProdFinEquiv hpair
            simp only [hnot, ↓reduceIte]
          rw [hzero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsum0 : (∑ k : Fin ((D + 1) * p),
            modHashAutomatonMats F n D p hp a (finProdFinEquiv (L, r)) k *
              (t.map (modHashAutomatonMats F n D p hp)).prod k (finProdFinEquiv (L', r'))) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hzero : modHashAutomatonMats F n D p hp a (finProdFinEquiv (L, r)) k = 0 := by
            simp only [modHashAutomatonMats, Matrix.of_apply, Equiv.symm_apply_apply]
            have hnot : ¬ ((finProdFinEquiv.symm k).1.val = L.val + 1 ∧
                (finProdFinEquiv.symm k).2.val = (r.val * (n + 1) + (a.val + 1)) % p) := by
              rintro ⟨h1, _⟩
              have := (finProdFinEquiv.symm k).1.isLt
              omega
            simp only [hnot, ↓reduceIte]
          rw [hzero, zero_mul]
        rw [hsum0]
        have hfalse : ¬ (L'.val = L.val + (a :: t).length ∧
            r'.val = wordCodeAux n r.val (a :: t) % p) := by
          rintro ⟨h1, _⟩
          have := L'.isLt; simp only [List.length_cons] at h1; omega
        simp only [hfalse, ↓reduceIte]

/-- Exact bucket-sum formula for `modHashAutomatonMats`: the `((0, 0), (L, r))` entry of
`ncEvalMatrix (modHashAutomatonMats F n D p hp) f` sums `f.coeff m` over all words of length `L`
whose Horner code `wordCode n w` is congruent to `r` modulo `p`. -/
theorem ncEvalMatrix_modHashAutomaton_entry {F : Type*} [CommSemiring F] (n D p : Nat) (hp : 0 < p)
    (f : NCPoly F n) (L : Fin (D + 1)) (r : Fin p) :
    ncEvalMatrix (modHashAutomatonMats F n D p hp) f
        (finProdFinEquiv (⟨0, Nat.succ_pos D⟩, ⟨0, hp⟩)) (finProdFinEquiv (L, r)) =
      ∑ m ∈ f.coeff.support.filter (fun m =>
          (FreeMonoid.toList m).length = L.val ∧ wordCode n (FreeMonoid.toList m) % p = r.val),
        f.coeff m := by
  rw [ncEvalMatrix_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_filter]
  congr 1; funext m
  rw [modHashAutomatonMats_prod_entry]
  simp only [Nat.zero_add]
  change f.coeff m * (if L.val = (FreeMonoid.toList m).length ∧
      r.val = wordCode n (FreeMonoid.toList m) % p then 1 else 0) =
    if (FreeMonoid.toList m).length = L.val ∧ wordCode n (FreeMonoid.toList m) % p = r.val then
      f.coeff m else 0
  by_cases hc : (FreeMonoid.toList m).length = L.val ∧ wordCode n (FreeMonoid.toList m) % p = r.val
  · have hcs : L.val = (FreeMonoid.toList m).length ∧
        r.val = wordCode n (FreeMonoid.toList m) % p := ⟨hc.1.symm, hc.2.symm⟩
    rw [ite_eq_left_iff.mpr fun hn => absurd hcs hn,
      ite_eq_left_iff.mpr fun hn => absurd hc hn, mul_one]
  · have hc' : ¬ (L.val = (FreeMonoid.toList m).length ∧
        r.val = wordCode n (FreeMonoid.toList m) % p) := by
      rintro ⟨h1, h2⟩; exact hc ⟨h1.symm, h2.symm⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h hc',
      ite_eq_right_iff.mpr fun h => absurd h hc, mul_zero]

/-- Absolute difference `|a - b|` on natural numbers. -/
private def natDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Explicit polynomial prime upper bound for deterministic black-box sparse `NC-PIT`:
`16 * (D * t * (⌊log₂(n + 1)⌋ + 1) + 2) ^ 2`. -/
def ajmrSparsePrimeBound (n D t : Nat) : Nat :=
  16 * (D * t * (Nat.log 2 (n + 1) + 1) + 2) ^ 2

/-- **Deterministic Black-Box Sparse `NC-PIT` Hitting Set (`ajmr_sparse_nc_pit_deterministic_hitting_set`,
`AJMR '19`):** Over **every** field `F` (including `ZMod 2` and arbitrary prime characteristic),
a `t`-sparse degree-`≤ D` non-commutative polynomial `f : NCPoly F n` is identically zero iff it
vanishes on the deterministic polynomial-size family of `{0, 1}` modular-hash automaton matrices
`modHashAutomatonMats F n D p` over all primes `p ≤ ajmrSparsePrimeBound n D t` (each of matrix
dimension `(D + 1) * p ≤ (D + 1) * ajmrSparsePrimeBound n D t = O(D^3 t^2 log^2(n + 1))`). -/
theorem ajmr_sparse_nc_pit_deterministic_hitting_set {F : Type*} [Field F] {n D t : Nat}
    {f : NCPoly F n} (hsparse : IsNCSparse f t) (hdeg : IsNCDegLe f D) :
    f = 0 ↔
      ∀ p (hp : p ∈ (Finset.range (ajmrSparsePrimeBound n D t + 1)).filter Nat.Prime),
        ncEvalMatrix (modHashAutomatonMats F n D p (Finset.mem_filter.mp hp).2.pos) f = 0 := by
  constructor
  · intro hf p hp
    rw [hf, map_zero]
  · intro hall
    by_contra hf_ne
    have hsupp_ne : f.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hf_ne
      apply ncCoeff_ext
      intro w
      rw [ncCoeff_zero]
      have hnot : FreeMonoid.ofList w ∉ f.coeff.support := by rw [hemp]; simp
      exact Finsupp.notMem_support_iff.mp hnot
    obtain ⟨m₀, hm₀⟩ := hsupp_ne
    let w₀ : List (Fin n) := FreeMonoid.toList m₀
    have hw₀_len : w₀.length ≤ D := hdeg m₀ hm₀
    let rest : Finset (FreeMonoid (Fin n)) := f.coeff.support.erase m₀
    let N : Nat := ∏ m ∈ rest, natDiff (wordCode n (FreeMonoid.toList m)) (wordCode n w₀)
    have hN_pos : 0 < N := by
      apply Finset.prod_pos
      intro m hm
      have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
      have hne_w : FreeMonoid.toList m ≠ w₀ := by
        intro heq; apply hne
        exact FreeMonoid.toList.injective heq
      have hne_c : wordCode n (FreeMonoid.toList m) ≠ wordCode n w₀ :=
        fun heq => hne_w (wordCode_injective n heq)
      unfold natDiff; split_ifs <;> omega
    let k : Nat := D * t * (Nat.log 2 (n + 1) + 1) + 1
    have hN_lt : N < 2 ^ k := by
      have hbase_lt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (n + 1)
      have hfac_lt : ∀ m ∈ rest,
          natDiff (wordCode n (FreeMonoid.toList m)) (wordCode n w₀) < (n + 1) ^ D := by
        intro m hm
        have hm_supp : m ∈ f.coeff.support := (Finset.mem_erase.mp hm).2
        have hlen_m : (FreeMonoid.toList m).length ≤ D := hdeg m hm_supp
        have hc_m : wordCode n (FreeMonoid.toList m) < (n + 1) ^ D :=
          lt_of_lt_of_le (wordCode_lt n _) (Nat.pow_le_pow_right (Nat.succ_pos n) hlen_m)
        have hc_0 : wordCode n w₀ < (n + 1) ^ D :=
          lt_of_lt_of_le (wordCode_lt n _) (Nat.pow_le_pow_right (Nat.succ_pos n) hw₀_len)
        unfold natDiff
        split_ifs <;> omega
      have hN_le_pow : N ≤ ((n + 1) ^ D) ^ rest.card := by
        calc
          N ≤ ∏ _m ∈ rest, (n + 1) ^ D :=
                Finset.prod_le_prod fun m hm =>
                  le_of_lt (hfac_lt m hm)
          _ = ((n + 1) ^ D) ^ rest.card := by rw [Finset.prod_const]
      have hrest_le : rest.card ≤ t :=
        le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hsparse
      calc
        N ≤ ((n + 1) ^ D) ^ rest.card := hN_le_pow
        _ ≤ ((n + 1) ^ D) ^ t := Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos n)) hrest_le
        _ = (n + 1) ^ (D * t) := by rw [← pow_mul]
        _ ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (D * t) :=
              Nat.pow_le_pow_left (le_of_lt hbase_lt) _
        _ = 2 ^ ((Nat.log 2 (n + 1) + 1) * (D * t)) := by rw [← pow_mul]
        _ < 2 ^ k := by
              apply Nat.pow_lt_pow_right (by omega)
              dsimp only [k]
              have hcomm : (Nat.log 2 (n + 1) + 1) * (D * t) =
                  D * t * (Nat.log 2 (n + 1) + 1) := Nat.mul_comm _ _
              omega
    have hk_bound : 16 * (k + 1) ^ 2 = ajmrSparsePrimeBound n D t := rfl
    obtain ⟨p, hp_mem, hp_ndvd⟩ := exists_prime_not_dvd_of_lt_pow hN_pos hN_lt
    have hp_mem' : p ∈ (Finset.range (ajmrSparsePrimeBound n D t + 1)).filter Nat.Prime := by
      rwa [← hk_bound]
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem').2
    have hp_pos : 0 < p := hp_prime.pos
    have hmat0 := hall p hp_mem'
    let L₀ : Fin (D + 1) := ⟨w₀.length, Nat.lt_succ_of_le hw₀_len⟩
    let r₀ : Fin p := ⟨wordCode n w₀ % p, Nat.mod_lt _ hp_pos⟩
    have hentry := ncEvalMatrix_modHashAutomaton_entry (F := F) n D p hp_pos f L₀ r₀
    rw [hmat0] at hentry
    have hzero_sum :
        (∑ m ∈ f.coeff.support.filter (fun m =>
            (FreeMonoid.toList m).length = L₀.val ∧
              wordCode n (FreeMonoid.toList m) % p = r₀.val),
          f.coeff m) = 0 := hentry.symm
    have hsingleton : f.coeff.support.filter (fun m =>
        (FreeMonoid.toList m).length = L₀.val ∧
          wordCode n (FreeMonoid.toList m) % p = r₀.val) = {m₀} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hm_supp, _, hmod⟩
        by_contra hne
        have hm_rest : m ∈ rest := Finset.mem_erase.mpr ⟨hne, hm_supp⟩
        have hdvd_fac : p ∣ natDiff (wordCode n (FreeMonoid.toList m)) (wordCode n w₀) := by
          have hmeq : wordCode n (FreeMonoid.toList m) % p = wordCode n w₀ % p := hmod
          unfold natDiff
          split_ifs with hle
          · exact (Nat.modEq_iff_dvd' hle).mp hmeq
          · exact (Nat.modEq_iff_dvd' (by omega)).mp hmeq.symm
        exact hp_ndvd (dvd_trans hdvd_fac (Finset.dvd_prod_of_mem _ hm_rest))
      · rintro rfl
        exact ⟨hm₀, rfl, rfl⟩
    rw [hsingleton, Finset.sum_singleton] at hzero_sum
    exact (Finsupp.mem_support_iff.mp hm₀) hzero_sum

/-! ## Section 3: `±`-Regular Non-Commutative Circuits & Polynomial-Time White-Box `NC-PIT` -/

/-- **Non-Commutative Homogeneous Tensor Independence Lemma (`homog_linIndep_mul_prod`):**
If `b : Fin r → NCPoly F n` is an `F`-linearly independent family of homogeneous polynomials all
having the same degree `d`, then the `r^2` pairwise products `(a, c) ↦ b a * b c` are
`F`-linearly independent (and homogeneous of degree `2 * d`) over **every** field `F`. -/
theorem homog_linIndep_mul_prod {F : Type*} [Field F] {n d r : Nat}
    {b : Fin r → NCPoly F n} (hdeg : ∀ i : Fin r, IsHomogNCPoly d (b i))
    (hli : LinearIndependent F b) :
    LinearIndependent F (fun p : Fin r × Fin r => b p.1 * b p.2) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hrow : ∀ (v : List (Fin n)) (_hv : v.length = d) (i : Fin r),
      (∑ j : Fin r, c (i, j) * ncCoeff v (b j)) = 0 := by
    intro v hv
    apply hli (fun i => ∑ j : Fin r, c (i, j) * ncCoeff v (b j))
    apply ncCoeff_ext
    intro u
    rw [ncCoeff_zero, ncCoeff_sum]
    by_cases hu : u.length = d
    · have hcomb := congrArg (ncCoeff (u ++ v)) hc
      rw [ncCoeff_zero, ncCoeff_sum, Fintype.sum_prod_type] at hcomb
      have hlhs : (∑ i : Fin r, ncCoeff u ((∑ j : Fin r, c (i, j) * ncCoeff v (b j)) • b i)) =
          ∑ i : Fin r, ∑ j : Fin r, ncCoeff (u ++ v) (c (i, j) • (b i * b j)) := by
        congr 1; funext i
        rw [ncCoeff_smul, Finset.sum_mul]
        congr 1; funext j
        rw [ncCoeff_smul, ncCoeff_mul_of_isHomog (hdeg i) (hdeg j) (by rw [List.length_append, hu, hv])]
        have htake : (u ++ v).take d = u := by rw [← hu]; exact List.take_left
        have hdrop : (u ++ v).drop d = v := by rw [← hu]; exact List.drop_left
        rw [htake, hdrop]
        ring
      rw [hlhs, hcomb]
    · apply Finset.sum_eq_zero
      intro i _
      have h0 : ncCoeff u (b i) = 0 := by
        by_contra hne
        exact hu (hdeg i u hne)
      rw [ncCoeff_smul, h0, mul_zero]
  intro ⟨i, j⟩
  have hcol : (∑ j' : Fin r, c (i, j') • b j') = 0 := by
    apply ncCoeff_ext
    intro v
    rw [ncCoeff_zero, ncCoeff_sum]
    by_cases hv : v.length = d
    · simpa [ncCoeff_smul] using hrow v hv i
    · apply Finset.sum_eq_zero
      intro j' _
      have h0 : ncCoeff v (b j') = 0 := by
        by_contra hne
        exact hv (hdeg j' v hne)
      rw [ncCoeff_smul, h0, mul_zero]
  exact hli (fun j' => c (i, j')) hcol j

/-- A layered alternating `±`-regular non-commutative circuit (`AJMR '19`) over `n` variables with
`Δ` doubling rounds and layer width `w`:
- layer `0` consists of `w` homogeneous linear forms (`init : Fin w → Fin n → F`);
- each round `r < Δ` forms all pairwise products of gates from layer `r` and takes `w` linear
  combinations (`layerW r : Fin w → Fin w → Fin w → F`), doubling homogeneity degree from `2^r`
  to `2^{r+1}`;
- output gate `out : Fin w` at layer `Δ` computes a homogeneous polynomial of degree `2^Δ`. -/
structure PlusMinusRegularCircuit (F : Type*) (n Δ w : Nat) : Type _ where
  -- Linear-form coefficients at layer `0`: `init i v` is the coefficient of `x_v` in gate `i`.
  init : Fin w → Fin n → F
  -- Round-`r` bilinear transition weights: `layerW r k i j` weights `g_i * g_j` in layer-`(r+1)` gate `k`.
  layerW : Fin Δ → Fin w → Fin w → Fin w → F
  -- Designated output gate index at layer `Δ`.
  out : Fin w

/-- Evaluate gate `k : Fin w` at layer `r` (`hr : r ≤ Δ`) of a `PlusMinusRegularCircuit`. -/
noncomputable def PlusMinusRegularCircuit.evalLayer {F : Type*} [Semiring F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    (r : Nat) → r ≤ Δ → Fin w → NCPoly F n
  | 0, _, k => ∑ v : Fin n, C.init k v • ncVar F v
  | r + 1, hr, k =>
      let prev := C.evalLayer r (Nat.le_of_succ_le hr)
      ∑ i : Fin w, ∑ j : Fin w, C.layerW ⟨r, hr⟩ k i j • (prev i * prev j)

/-- Output polynomial computed by a `PlusMinusRegularCircuit F n Δ w`. -/
noncomputable def PlusMinusRegularCircuit.eval {F : Type*} [Semiring F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) : NCPoly F n :=
  C.evalLayer Δ (le_refl Δ) C.out

/-- Scalar multiplication preserves homogeneity of non-commutative polynomials. -/
private theorem isHomogNCPoly_smul {F : Type*} [Semiring F] {n d : Nat}
    (c : F) {f : NCPoly F n} (hf : IsHomogNCPoly d f) : IsHomogNCPoly d (c • f) := by
  intro w hw
  rw [ncCoeff_smul] at hw
  exact hf w (fun h0 => hw (by rw [h0, mul_zero]))

/-- Every gate at layer `r` of a `PlusMinusRegularCircuit` is homogeneous of degree `2 ^ r`. -/
theorem PlusMinusRegularCircuit.evalLayer_isHomog {F : Type*} [Semiring F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    ∀ (r : Nat) (hr : r ≤ Δ) (k : Fin w), IsHomogNCPoly (2 ^ r) (C.evalLayer r hr k)
  | 0, _, k => by
      simp only [evalLayer, pow_zero]
      apply isHomogNCPoly_sum
      intro v _
      apply isHomogNCPoly_smul
      exact isHomogNCPoly_ncMonomial [v] 1
  | r + 1, hr, k => by
      simp only [evalLayer]
      have hprev := C.evalLayer_isHomog r (Nat.le_of_succ_le hr)
      apply isHomogNCPoly_sum
      intro i _
      apply isHomogNCPoly_sum
      intro j _
      apply isHomogNCPoly_smul
      have hmul := isHomogNCPoly_mul (hprev i) (hprev j)
      have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by ring
      rwa [hpow] at hmul

/-- The output polynomial of a `PlusMinusRegularCircuit F n Δ w` is homogeneous of degree `2 ^ Δ`. -/
theorem PlusMinusRegularCircuit.eval_isHomog {F : Type*} [Semiring F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    IsHomogNCPoly (2 ^ Δ) C.eval :=
  C.evalLayer_isHomog Δ (le_refl Δ) C.out

/-- Build a `PivotBasis F m` spanning an indexed family `vecs : Fin w → (Fin m → F)` by folding
`insertVec` from `RazShpilkaDeterministicNCPIT`. -/
def ajmrBuildBasis {F : Type*} [Field F] [DecidableEq F] {w m : Nat}
    (vecs : Fin w → Fin m → F) : PivotBasis F m :=
  ((List.finRange w).map vecs).foldl insertVec []

/-- `ajmrBuildBasis vecs` is always a valid echelon `PivotBasis`. -/
theorem validBasis_ajmrBuildBasis {F : Type*} [Field F] [DecidableEq F] {w m : Nat}
    (vecs : Fin w → Fin m → F) :
    ValidBasis (ajmrBuildBasis vecs) :=
  validBasis_foldl_insertVec _ validBasis_nil

/-- Inserting a single vector into a `PivotBasis` increases its length by at most `1`. -/
lemma insertPivotRow_length {F : Type*} {m : Nat} (row : PivotRow F m) (B : PivotBasis F m) :
    (insertPivotRow row B).length = B.length + 1 := by
  induction B with
  | nil => simp [insertPivotRow]
  | cons r bs ih =>
      rcases r with ⟨q, b'⟩
      simp only [insertPivotRow]
      split_ifs <;> simp [ih]

/-- `insertVec` increases the length of a `PivotBasis` by at most `1`. -/
lemma insertVec_length_le {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (B : PivotBasis F m) (v : Fin m → F) :
    (insertVec B v).length ≤ B.length + 1 := by
  unfold insertVec
  dsimp only
  generalize findPivot? (reduceVec B v) = o
  cases o with
  | none => simp
  | some p => simp [insertPivotRow_length]

/-- Folding `insertVec` over a list `cands` yields length at most `B₀.length + cands.length`. -/
lemma foldl_insertVec_length_le {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (cands : List (Fin m → F)) (B₀ : PivotBasis F m) :
    (cands.foldl insertVec B₀).length ≤ B₀.length + cands.length := by
  induction cands generalizing B₀ with
  | nil => simp
  | cons v rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (insertVec B₀ v)
      have h2 := insertVec_length_le B₀ v
      omega

/-- The basis built from `w` vectors always has length at most `w`. -/
theorem ajmrBuildBasis_length_le {F : Type*} [Field F] [DecidableEq F] {w m : Nat}
    (vecs : Fin w → Fin m → F) :
    (ajmrBuildBasis vecs).length ≤ w := by
  unfold ajmrBuildBasis
  have h := foldl_insertVec_length_le ((List.finRange w).map vecs) ([] : PivotBasis F m)
  simpa using h

/-- Every input vector `vecs k` lies in `InVecSpan (basisVecs (ajmrBuildBasis vecs))`. -/
theorem ajmrBuildBasis_spans {F : Type*} [Field F] [DecidableEq F] {w m : Nat}
    (vecs : Fin w → Fin m → F) (k : Fin w) :
    InVecSpan (basisVecs (ajmrBuildBasis vecs)) (vecs k) := by
  unfold ajmrBuildBasis
  rw [inVecSpan_foldl_insertVec_iff _ validBasis_nil]
  apply inVecSpan_mem
  simp only [basisVecs, List.map_nil, List.append_nil, List.mem_map]
  exact ⟨k, List.mem_finRange k, rfl⟩

/-- Extract exact basis coordinates of a vector `v : Fin m → F` with respect to `B : PivotBasis F m`. -/
def ajmrCoords {F : Type*} [Field F] {m : Nat}
    (B : PivotBasis F m) (v : Fin m → F) : Fin B.length → F :=
  fun a => (reduceCoeffs B v)[a.val]'(by rw [reduceCoeffs_length]; exact a.isLt)

/-- Coordinate reconstruction for `vecLinComb (zipCoeffs cs B)`: equals the `Fin B.length` sum. -/
lemma vecLinComb_zipCoeffs_eq_sum {F : Type*} [Semiring F] {m : Nat}
    (B : PivotBasis F m) (cs : List F) (hlen : cs.length = B.length) (x : Fin m) :
    vecLinComb (zipCoeffs cs B) x =
      ∑ a : Fin B.length, (cs[a.val]'(by rw [hlen]; exact a.isLt)) * (B[a.val]).2 x := by
  induction B generalizing cs with
  | nil =>
      cases cs with
      | nil => simp [zipCoeffs]
      | cons _ _ => simp at hlen
  | cons r bs ih =>
      rcases r with ⟨p, b⟩
      cases cs with
      | nil => simp at hlen
      | cons c rest =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [zipCoeffs, vecLinComb_cons, vecAdd_apply, vecScale_apply, List.length_cons]
          rw [Fin.sum_univ_succ]
          congr 1
          exact ih rest hlen

/-- Exact vector reconstruction from `ajmrCoords`: every `vecs k` equals the `F`-linear
combination of the basis rows of `ajmrBuildBasis vecs` weighted by `ajmrCoords`. -/
theorem ajmrCoords_reconstruct {F : Type*} [Field F] [DecidableEq F] {w m : Nat}
    (vecs : Fin w → Fin m → F) (k : Fin w) (x : Fin m) :
    vecs k x = ∑ a : Fin (ajmrBuildBasis vecs).length,
      ajmrCoords (ajmrBuildBasis vecs) (vecs k) a * ((ajmrBuildBasis vecs)[a.val]).2 x := by
  let B := ajmrBuildBasis vecs
  have hB : ValidBasis B := validBasis_ajmrBuildBasis vecs
  have hspan : InVecSpan (basisVecs B) (vecs k) := ajmrBuildBasis_spans vecs k
  have hred0 : reduceVec B (vecs k) = vecZero :=
    (reduceVec_eq_zero_iff_inVecSpan hB (vecs k)).mpr hspan
  have hrec := congrFun (vecAdd_linComb_reduceCoeffs B (vecs k)) x
  rw [hred0, vecAdd_vecZero] at hrec
  rw [← hrec, vecLinComb_zipCoeffs_eq_sum B (reduceCoeffs B (vecs k)) (reduceCoeffs_length B _)]
  rfl

/-- Computable layer compression state for `ajmrRegularPIT`: active basis rank `rk` together with
each gate's coordinate vector `coords : Fin w → Fin rk → F`. -/
structure AJMRLayerState (F : Type*) (w : Nat) : Type _ where
  -- Number of linearly independent basis polynomials maintained at the current layer (`rk ≤ w`).
  rk : Nat
  -- Coordinate representation `coords i : Fin rk → F` of gate `i` in the layer basis.
  coords : Fin w → Fin rk → F

/-- Initial layer-`0` compression state built from the linear-form matrix `C.init`. -/
def ajmrInitState {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) : AJMRLayerState F w :=
  let B := ajmrBuildBasis C.init
  ⟨B.length, fun k => ajmrCoords B (C.init k)⟩

/-- Compute the tensor coordinate vector `Fin (rk * rk) → F` of gate `k` at round `r`, factoring
the inner sum `tmp i b = ∑ j, W k i j * coords j b` to achieve `O(w^4)` field operations per round. -/
def ajmrRoundTensorVecs {F : Type*} [Semiring F] {w rk : Nat}
    (W : Fin w → Fin w → Fin w → F) (coords : Fin w → Fin rk → F) :
    Fin w → Fin (rk * rk) → F :=
  fun k =>
    let tmp : Fin w → Fin rk → F := fun i b => ∑ j : Fin w, W k i j * coords j b
    fun p =>
      let ab := finProdFinEquiv.symm p
      ∑ i : Fin w, tmp i ab.2 * coords i ab.1

/-- One round of `ajmrRegularPIT` basis compression from layer `r` to layer `r + 1`. -/
def ajmrStepState {F : Type*} [Field F] [DecidableEq F] {w : Nat}
    (W : Fin w → Fin w → Fin w → F) (st : AJMRLayerState F w) : AJMRLayerState F w :=
  let vecs := ajmrRoundTensorVecs W st.coords
  let B := ajmrBuildBasis vecs
  ⟨B.length, fun k => ajmrCoords B (vecs k)⟩

/-- Run `ajmrStepState` through the first `r` rounds (`hr : r ≤ Δ`) of `C`. -/
def ajmrRun {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) : (r : Nat) → r ≤ Δ → AJMRLayerState F w
  | 0, _ => ajmrInitState C
  | r + 1, hr => ajmrStepState (C.layerW ⟨r, hr⟩) (ajmrRun C r (Nat.le_of_succ_le hr))

/-- **Deterministic Polynomial-Time White-Box `±`-Regular `NC-PIT` Algorithm (`ajmrRegularPIT`,
`AJMR '19`):** Returns `true` iff the output gate's coordinate vector in the final compressed
linearly independent basis is identically zero. -/
def ajmrRegularPIT {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) : Bool :=
  let st := ajmrRun C Δ (le_refl Δ)
  decide (∀ a : Fin st.rk, st.coords C.out a = 0)

/-- Lifting an `F`-linearly independent family of coordinate vectors `u : Fin k → Fin m → F`
against an `F`-linearly independent family of polynomials `e : Fin m → NCPoly F n` produces an
`F`-linearly independent family of polynomials. -/
theorem linearIndependent_linComb_poly {F : Type*} [Field F] {n k m : Nat}
    {u : Fin k → Fin m → F} {e : Fin m → NCPoly F n}
    (hu : LinearIndependent F u) (he : LinearIndependent F e) :
    LinearIndependent F (fun i : Fin k => ∑ x : Fin m, u i x • e x) := by
  rw [Fintype.linearIndependent_iff] at hu he ⊢
  intro c hc
  have hreorg : (∑ x : Fin m, (∑ i : Fin k, c i * u i x) • e x) = 0 := by
    rw [← hc]
    simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hcoeff0 : ∀ x : Fin m, ∑ i : Fin k, c i * u i x = 0 := he _ hreorg
  apply hu c
  ext x
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeff0 x

/-- The `n` non-commuting variables `ncVar F : Fin n → NCPoly F n` are `F`-linearly independent. -/
theorem linearIndependent_ncVar (F : Type*) [Field F] (n : Nat) :
    LinearIndependent F (fun v : Fin n => ncVar F v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have h := congrArg (ncCoeff [v]) hc
  rw [ncCoeff_zero, ncCoeff_sum] at h
  rw [Finset.sum_eq_single v] at h
  · simpa [ncVar, ncCoeff_smul, ncCoeff_ncMonomial] using h
  · intro u _ huv
    rw [ncCoeff_smul, ncVar, ncCoeff_ncMonomial]
    have hne : [u] ≠ [v] := fun heq => huv (List.cons.inj heq).1
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Layer Compression Invariant (`ajmrRun_invariant`):**
At every layer `r ≤ Δ`, the computable state `st = ajmrRun C r hr` has active rank `st.rk ≤ w`,
and there exists an `F`-linearly independent family `poly : Fin st.rk → NCPoly F n` of homogeneous
degree-`2^r` polynomials that represents every gate `evalLayer C r hr k` via `st.coords k`. -/
theorem ajmrRun_invariant {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    ∀ (r : Nat) (hr : r ≤ Δ),
      (ajmrRun C r hr).rk ≤ w ∧
      ∃ poly : Fin (ajmrRun C r hr).rk → NCPoly F n,
        (∀ a, IsHomogNCPoly (2 ^ r) (poly a)) ∧
        LinearIndependent F poly ∧
        ∀ k : Fin w, C.evalLayer r hr k =
          ∑ a : Fin (ajmrRun C r hr).rk, (ajmrRun C r hr).coords k a • poly a
  | 0, _ => by
      dsimp only [ajmrRun, ajmrInitState]
      refine ⟨ajmrBuildBasis_length_le C.init, ?_⟩
      let B := ajmrBuildBasis C.init
      let poly : Fin B.length → NCPoly F n :=
        fun a => ∑ v : Fin n, (B[a.val]).2 v • ncVar F v
      refine ⟨poly, ?_, ?_, ?_⟩
      · intro a
        rw [pow_zero]
        apply isHomogNCPoly_sum
        intro v _
        apply isHomogNCPoly_smul
        exact isHomogNCPoly_ncMonomial [v] 1
      · exact linearIndependent_linComb_poly
          (validBasis_ajmrBuildBasis C.init).linearIndependent
          (linearIndependent_ncVar F n)
      · intro k
        dsimp only [PlusMinusRegularCircuit.evalLayer, poly]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        congr 1; funext v
        rw [← Finset.sum_smul]
        change C.init k v • ncVar F v =
          (∑ a : Fin B.length, ajmrCoords B (C.init k) a * (B[a.val]).2 v) • ncVar F v
        rw [← ajmrCoords_reconstruct C.init k v]
  | r + 1, hr => by
      obtain ⟨_hrk_prev, poly_prev, hdeg_prev, hli_prev, hrep_prev⟩ :=
        ajmrRun_invariant C r (Nat.le_of_succ_le hr)
      let st := ajmrRun C r (Nat.le_of_succ_le hr)
      let W := C.layerW ⟨r, hr⟩
      let vecs := ajmrRoundTensorVecs W st.coords
      let B := ajmrBuildBasis vecs
      dsimp only [ajmrRun, ajmrStepState]
      refine ⟨ajmrBuildBasis_length_le vecs, ?_⟩
      let eProd : Fin (st.rk * st.rk) → NCPoly F n :=
        fun p => poly_prev (finProdFinEquiv.symm p).1 * poly_prev (finProdFinEquiv.symm p).2
      have heProd_deg : ∀ p, IsHomogNCPoly (2 ^ (r + 1)) (eProd p) := by
        intro p
        have hm := isHomogNCPoly_mul (hdeg_prev (finProdFinEquiv.symm p).1)
          (hdeg_prev (finProdFinEquiv.symm p).2)
        have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by ring
        rwa [hpow] at hm
      have heProd_li : LinearIndependent F eProd := by
        have hprod_li := homog_linIndep_mul_prod hdeg_prev hli_prev
        exact hprod_li.comp finProdFinEquiv.symm finProdFinEquiv.symm.injective
      let poly : Fin B.length → NCPoly F n :=
        fun t => ∑ p : Fin (st.rk * st.rk), (B[t.val]).2 p • eProd p
      refine ⟨poly, ?_, ?_, ?_⟩
      · intro t
        apply isHomogNCPoly_sum
        intro p _
        exact isHomogNCPoly_smul _ (heProd_deg p)
      · exact linearIndependent_linComb_poly
          (validBasis_ajmrBuildBasis vecs).linearIndependent heProd_li
      · intro k
        dsimp only [PlusMinusRegularCircuit.evalLayer, poly]
        simp_rw [hrep_prev]
        have hlhs :
            (∑ i : Fin w, ∑ j : Fin w, W k i j •
              ((∑ a : Fin st.rk, st.coords i a • poly_prev a) *
                (∑ b : Fin st.rk, st.coords j b • poly_prev b))) =
            ∑ p : Fin (st.rk * st.rk), vecs k p • eProd p := by
          have hstep1 :
              (∑ i : Fin w, ∑ j : Fin w, W k i j •
                ((∑ a : Fin st.rk, st.coords i a • poly_prev a) *
                  (∑ b : Fin st.rk, st.coords j b • poly_prev b))) =
              ∑ a : Fin st.rk, ∑ b : Fin st.rk,
                (∑ i : Fin w, (∑ j : Fin w, W k i j * st.coords j b) * st.coords i a) •
                  (poly_prev a * poly_prev b) := by
            have hinner : ∀ i j : Fin w,
                W k i j • ((∑ a : Fin st.rk, st.coords i a • poly_prev a) *
                  (∑ b : Fin st.rk, st.coords j b • poly_prev b)) =
                ∑ a : Fin st.rk, ∑ b : Fin st.rk,
                  (W k i j * st.coords j b * st.coords i a) • (poly_prev a * poly_prev b) := by
              intro i j
              rw [Finset.sum_mul, Finset.smul_sum]
              congr 1; funext a
              rw [Finset.mul_sum, Finset.smul_sum]
              congr 1; funext b
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
              congr 1; ring
            simp_rw [hinner]
            trans ∑ a : Fin st.rk, ∑ i : Fin w, ∑ j : Fin w, ∑ b : Fin st.rk,
                (W k i j * st.coords j b * st.coords i a) • (poly_prev a * poly_prev b)
            · conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            · congr 1; funext a
              trans ∑ b : Fin st.rk, ∑ i : Fin w, ∑ j : Fin w,
                  (W k i j * st.coords j b * st.coords i a) • (poly_prev a * poly_prev b)
              · conv_lhs =>
                  arg 2; ext i
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
              · congr 1; funext b
                simp_rw [Finset.sum_mul, Finset.sum_smul]
          rw [hstep1]
          rw [← Fintype.sum_prod_type']
          symm
          refine Fintype.sum_equiv finProdFinEquiv.symm _ _ ?_
          intro p
          rfl
        rw [hlhs]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        congr 1; funext p
        rw [← Finset.sum_smul]
        change vecs k p • eProd p =
          (∑ t : Fin B.length, ajmrCoords B (vecs k) t * (B[t.val]).2 p) • eProd p
        rw [← ajmrCoords_reconstruct vecs k p]

/-- **Soundness and Completeness of `ajmrRegularPIT` (`ajmrRegularPIT_iff_eval_eq_zero`, `AJMR '19`):**
Over **every** field `F` with decidable equality (including `ZMod 2` and `ℚ`), the deterministic
polynomial-time algorithm `ajmrRegularPIT C` returns `true` iff `C.eval = 0` in `NCPoly F n`. -/
theorem ajmrRegularPIT_iff_eval_eq_zero {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    ajmrRegularPIT C = true ↔ C.eval = 0 := by
  obtain ⟨_, poly, _, hli, hrep⟩ := ajmrRun_invariant C Δ (le_refl Δ)
  unfold ajmrRegularPIT PlusMinusRegularCircuit.eval
  rw [hrep C.out, decide_eq_true_eq]
  rw [Fintype.linearIndependent_iff] at hli
  constructor
  · intro hall
    apply Finset.sum_eq_zero
    intro a _
    rw [hall a, zero_smul]
  · intro hsum
    exact hli _ hsum

/-- Exact field-operation upper bound function for `ajmrRegularPIT`:
- layer `0`: `w` basis insertions + `w` coordinate reductions in `F^n`, at most `6 * w^2 * n`;
- each of `Δ` rounds: forming `tmp` (`2 * w^3 * rk`), forming `vecs` (`2 * w^2 * rk^2`),
  plus `w` insertions and `w` reductions of dimension `rk^2` against rank `≤ w`, at most
  `10 * w^4` operations per round. -/
def ajmrRoundOpCount (w rk : Nat) : Nat :=
  2 * w * w * rk + 2 * w * rk * rk + 6 * w * w * rk * rk

/-- Total field-operation count of `ajmrRegularPIT` on a circuit with parameters `(n, Δ, w)`
tracked explicitly across the computed layer ranks `rk_0, …, rk_Δ`. -/
def ajmrTotalOpCount {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) : (r : Nat) → r ≤ Δ → Nat
  | 0, _ => 6 * w * w * n
  | r + 1, hr =>
      let prev := ajmrRun C r (Nat.le_of_succ_le hr)
      ajmrTotalOpCount C r (Nat.le_of_succ_le hr) + ajmrRoundOpCount w prev.rk

/-- **Polynomial Runtime Bound (`ajmrRegularPIT_opCount_bound`):**
The total field-operation count of `ajmrRegularPIT` on any `PlusMinusRegularCircuit F n Δ w` is
bounded by `6 * w^2 * n + Δ * (4 * w^3 + 6 * w^4)` — strictly polynomial in `(n, Δ, w)` and
completely independent of the exponential degree `2^Δ` and double-exponential sparsity `2^{2^Δ}`. -/
theorem ajmrRegularPIT_opCount_bound {F : Type*} [Field F] [DecidableEq F] {n Δ w : Nat}
    (C : PlusMinusRegularCircuit F n Δ w) :
    ∀ (r : Nat) (hr : r ≤ Δ),
      ajmrTotalOpCount C r hr ≤ 6 * w ^ 2 * n + r * (4 * w ^ 3 + 6 * w ^ 4)
  | 0, _ => by
      simp only [ajmrTotalOpCount, Nat.zero_mul, Nat.add_zero]
      have : 6 * w * w * n = 6 * w ^ 2 * n := by ring
      omega
  | r + 1, hr => by
      simp only [ajmrTotalOpCount]
      have ih := ajmrRegularPIT_opCount_bound C r (Nat.le_of_succ_le hr)
      have hrk : (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ w :=
        (ajmrRun_invariant C r (Nat.le_of_succ_le hr)).1
      have hround : ajmrRoundOpCount w (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤
          4 * w ^ 3 + 6 * w ^ 4 := by
        unfold ajmrRoundOpCount
        have h1 : 2 * w * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ 2 * w ^ 3 := by
          calc
            2 * w * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk
                ≤ 2 * w * w * w := Nat.mul_le_mul_left _ hrk
            _ = 2 * w ^ 3 := by ring
        have h2 : 2 * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
            (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ 2 * w ^ 3 := by
          have hrk2 : (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
              (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ w * w := Nat.mul_le_mul hrk hrk
          calc
            2 * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
                (ajmrRun C r (Nat.le_of_succ_le hr)).rk
                = 2 * w * ((ajmrRun C r (Nat.le_of_succ_le hr)).rk *
                    (ajmrRun C r (Nat.le_of_succ_le hr)).rk) := by ring
            _ ≤ 2 * w * (w * w) := Nat.mul_le_mul_left _ hrk2
            _ = 2 * w ^ 3 := by ring
        have h3 : 6 * w * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
            (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ 6 * w ^ 4 := by
          have hrk2 : (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
              (ajmrRun C r (Nat.le_of_succ_le hr)).rk ≤ w * w := Nat.mul_le_mul hrk hrk
          calc
            6 * w * w * (ajmrRun C r (Nat.le_of_succ_le hr)).rk *
                (ajmrRun C r (Nat.le_of_succ_le hr)).rk
                = 6 * w * w * ((ajmrRun C r (Nat.le_of_succ_le hr)).rk *
                    (ajmrRun C r (Nat.le_of_succ_le hr)).rk) := by ring
            _ ≤ 6 * w * w * (w * w) := Nat.mul_le_mul_left _ hrk2
            _ = 6 * w ^ 4 := by ring
        omega
      calc
        ajmrTotalOpCount C r (Nat.le_of_succ_le hr) +
            ajmrRoundOpCount w (ajmrRun C r (Nat.le_of_succ_le hr)).rk
            ≤ (6 * w ^ 2 * n + r * (4 * w ^ 3 + 6 * w ^ 4)) + (4 * w ^ 3 + 6 * w ^ 4) :=
              Nat.add_le_add ih hround
        _ = 6 * w ^ 2 * n + (r + 1) * (4 * w ^ 3 + 6 * w ^ 4) := by ring

/-- **Strict Expressiveness Beyond `NCABP` (`repeatedSquareCircuit`):**
Width-`1`, depth-`Δ` `±`-regular circuit computing `(x_0 + x_1)^(2^Δ)` — degree `2^Δ` and
double-exponential sparsity `2^(2^Δ)`, whereas any layered `NCABP` computing a nonzero
degree-`2^Δ` homogeneous polynomial requires `2^Δ + 1` layers (exponentially many gates). -/
def repeatedSquareCircuit (F : Type*) [One F] (Δ : Nat) :
    PlusMinusRegularCircuit F 2 Δ 1 where
  init := fun _ _ => 1
  layerW := fun _ _ _ _ => 1
  out := 0

/-- Exact evaluation of `repeatedSquareCircuit F Δ`: `(ncVar F 0 + ncVar F 1) ^ (2 ^ Δ)`. -/
theorem repeatedSquareCircuit_eval (F : Type*) [Semiring F] (Δ : Nat) :
    (repeatedSquareCircuit F Δ).eval = (ncVar F 0 + ncVar F 1 : NCPoly F 2) ^ (2 ^ Δ) := by
  have hlayer : ∀ (r : Nat) (hr : r ≤ Δ),
      (repeatedSquareCircuit F Δ).evalLayer r hr 0 =
        (ncVar F 0 + ncVar F 1 : NCPoly F 2) ^ (2 ^ r) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp [PlusMinusRegularCircuit.evalLayer, repeatedSquareCircuit, Fin.sum_univ_two]
    | succ k ih =>
        intro hk
        simp only [PlusMinusRegularCircuit.evalLayer, Fin.sum_univ_one]
        rw [ih (Nat.le_of_succ_le hk)]
        simp only [repeatedSquareCircuit, one_smul, ← pow_add]
        congr 1; ring
  exact hlayer Δ (le_refl Δ)

/-- Every word `w : List (Fin 2)` of length `m` has coefficient `1` in `(x_0 + x_1)^m`. -/
theorem ncCoeff_var01_pow_two (F : Type*) [Semiring F] (m : Nat) (w : List (Fin 2)) :
    ncCoeff w ((ncVar F 0 + ncVar F 1 : NCPoly F 2) ^ m) = if w.length = m then 1 else 0 := by
  induction m generalizing w with
  | zero =>
      rw [pow_zero]
      change ncCoeff w (ncMonomial [] (1 : F)) = _
      rw [ncCoeff_ncMonomial]
      cases w <;> simp
  | succ k ih =>
      rw [pow_succ', add_mul, ncCoeff_add]
      have hvar_mul : ∀ (a : Fin 2) (g : NCPoly F 2),
          ncCoeff w (ncVar F a * g) =
            match w with
            | [] => 0
            | b :: t => if a = b then ncCoeff t g else 0 := by
        intro a g
        rw [ncVar, ncCoeff_mul]
        cases w with
        | nil =>
            simp [List.length_nil, ncCoeff_ncMonomial]
        | cons b t =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.length_cons]
            have h0 : ncCoeff ((b :: t).take 0) (ncMonomial [a] (1 : F)) = 0 := by
              rw [ncCoeff_ncMonomial]; simp
            rw [h0, zero_mul, zero_add]
            rw [Fin.sum_univ_succ]
            have htail : (∑ i : Fin t.length,
                ncCoeff ((b :: t).take i.succ.succ.val) (ncMonomial [a] (1 : F)) *
                  ncCoeff ((b :: t).drop i.succ.succ.val) g) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              rw [ncCoeff_ncMonomial]
              have hne : [a] ≠ (b :: t).take i.succ.succ.val := by
                intro heq
                have hlen := congrArg List.length heq
                simp only [List.length_take, List.length_cons, Fin.val_succ] at hlen
                have hi := i.isLt
                change 1 = min (i.val + 1 + 1) (t.length + 1) at hlen
                omega
              rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
            rw [htail, add_zero]
            simp only [Fin.val_succ, Fin.val_zero, List.take_succ_cons, List.take_zero,
              List.drop_succ_cons, List.drop_zero, ncCoeff_ncMonomial, List.cons.injEq, and_true]
            by_cases hab : a = b <;> simp [hab]
      rw [hvar_mul 0, hvar_mul 1]
      cases w with
      | nil => simp
      | cons b t =>
          fin_cases b <;> simp [ih t]

/-- **Double-Exponential Sparsity Witness (`repeatedSquareCircuit_support_card`):**
Over every nontrivial field `F`, `repeatedSquareCircuit F Δ` has width `1`, depth `Δ`, and
computes a polynomial with `2 ^ (2 ^ Δ)` nonzero monomials in its support — yet `ajmrRegularPIT`
decides its nonzeroness in `O(Δ)` field operations! -/
theorem repeatedSquareCircuit_support_card (F : Type*) [Field F] (Δ : Nat) :
    (repeatedSquareCircuit F Δ).eval.coeff.support.card = 2 ^ (2 ^ Δ) := by
  rw [repeatedSquareCircuit_eval]
  let S : Finset (FreeMonoid (Fin 2)) :=
    (Finset.univ : Finset (Fin (2 ^ Δ) → Fin 2)).image (fun f => FreeMonoid.ofList (List.ofFn f))
  have hsupp : ((ncVar F 0 + ncVar F 1 : NCPoly F 2) ^ (2 ^ Δ)).coeff.support = S := by
    ext m
    rw [Finsupp.mem_support_iff]
    change ncCoeff (FreeMonoid.toList m) ((ncVar F 0 + ncVar F 1 : NCPoly F 2) ^ (2 ^ Δ)) ≠ 0 ↔
      m ∈ S
    rw [ncCoeff_var01_pow_two]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hlen : (FreeMonoid.toList m).length = 2 ^ Δ := by
        by_contra h
        exact hne (by simp [h])
      refine ⟨fun i => (FreeMonoid.toList m)[i.val]'(by omega), ?_⟩
      apply FreeMonoid.toList.injective
      change List.ofFn (fun i : Fin (2 ^ Δ) => (FreeMonoid.toList m)[i.val]'(by omega)) =
        FreeMonoid.toList m
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2; simp
    · rintro ⟨f, rfl⟩
      have hlen : (List.ofFn f).length = 2 ^ Δ := List.length_ofFn
      change (if (List.ofFn f).length = 2 ^ Δ then (1 : F) else 0) ≠ 0
      simp only [hlen, ↓reduceIte]
      exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective]
  · simp
  · intro f g heq
    have hlist : List.ofFn f = List.ofFn g := congrArg FreeMonoid.toList heq
    funext i
    have hget := congrArg (fun l => l[i.val]?) hlist
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget

/-- **Strict Separation Beyond `NCABP` (`repeatedSquareCircuit_beats_ncabp`):**
Any `NCABP F 2 (2 ^ Δ)` computing `(repeatedSquareCircuit F Δ).eval` must have total size
at least `2 ^ Δ + 1` (exponential in the depth `Δ` of the width-`1` `±`-regular circuit). -/
theorem repeatedSquareCircuit_beats_ncabp (F : Type*) [Field F] (Δ : Nat)
    (B : NCABP F 2 (2 ^ Δ)) (hB : B.evalPoly = (repeatedSquareCircuit F Δ).eval) :
    2 ^ Δ + 1 ≤ B.totalSize := by
  have hne : B.evalPoly ≠ 0 := by
    rw [hB, repeatedSquareCircuit_eval]
    intro h0
    have hc := congrArg (ncCoeff (List.replicate (2 ^ Δ) (0 : Fin 2))) h0
    simp only [ncCoeff_var01_pow_two, List.length_replicate, ↓reduceIte, ncCoeff_zero] at hc
    exact one_ne_zero hc
  have hpos : ∀ k : Fin (2 ^ Δ + 1), 1 ≤ B.width k := by
    intro k
    by_contra h0
    have hwk : B.width k = 0 := by omega
    apply hne
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_zero]
    by_cases hlen : w.length = 2 ^ Δ
    · have hmat := congrFun (congrFun
        (nisanMat_evalPoly_eq_mul B k.val (Nat.le_of_lt_succ k.isLt))
        (fun i : Fin k.val => w[i.val]'(by omega)))
        (fun j : Fin (2 ^ Δ - k.val) => w[k.val + j.val]'(by omega))
      have hw_split : List.ofFn (fun i : Fin k.val => w[i.val]'(by omega)) ++
          List.ofFn (fun j : Fin (2 ^ Δ - k.val) => w[k.val + j.val]'(by omega)) = w := by
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro idx hi1 hi2
          rw [List.getElem_append]
          split_ifs with hlt
          · simp
          · simp only [List.length_ofFn] at hlt
            simp only [List.getElem_ofFn, List.length_ofFn]
            congr 1; omega
      have hnis : nisanMat B.evalPoly (2 ^ Δ) k.val
          (fun i : Fin k.val => w[i.val]'(by omega))
          (fun j : Fin (2 ^ Δ - k.val) => w[k.val + j.val]'(by omega)) = ncCoeff w B.evalPoly := by
        simp [nisanMat, hw_split]
      rw [hnis] at hmat
      rw [hmat, Matrix.mul_apply]
      have hemp : IsEmpty (Fin (B.width k)) := by rw [hwk]; exact Fin.isEmpty
      exact Finset.sum_eq_zero fun x _ => hemp.elim x
    · by_contra hc; exact hlen (B.evalPoly_isHomog w hc)
  unfold NCABP.totalSize
  calc
    2 ^ Δ + 1 = ∑ _k : Fin (2 ^ Δ + 1), 1 := by simp
    _ ≤ ∑ k : Fin (2 ^ Δ + 1), B.width k := Finset.sum_le_sum fun k _ => hpos k

/-- Concrete `±`-regular witness circuit over `ZMod 2` computing the nonzero degree-`2`
commutator-style polynomial `x_0 * x_1 + x_1 * x_0` (`Δ = 1, w = 2`). -/
def commutatorWitnessZMod2 : PlusMinusRegularCircuit (ZMod 2) 2 1 2 where
  init := fun i v => if i = v then 1 else 0
  layerW := fun _ _ i j => if i ≠ j then 1 else 0
  out := 0

/-- Concrete `±`-regular witness circuit over `ZMod 2` computing the identically zero degree-`2`
identity `(x_0 + x_1)^2 + (x_0^2 + x_0 x_1 + x_1 x_0 + x_1^2) = 0` (`Δ = 1, w = 3`). -/
def zeroIdentityWitnessZMod2 : PlusMinusRegularCircuit (ZMod 2) 2 1 3 where
  init := fun i v =>
    match i with
    | ⟨0, _⟩ => if v = 0 then 1 else 0
    | ⟨1, _⟩ => if v = 1 then 1 else 0
    | ⟨2, _⟩ => 1
  layerW := fun _ _ i j =>
    if (i = 2 ∧ j = 2) ∨ (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
        (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  out := 0

/-- Concrete `ZMod 2` witnesses verifying `ajmrRegularPIT`:
1. `(x_0 + x_1)^8` (`repeatedSquareCircuit (ZMod 2) 3`) is detected nonzero (`false`, by `decide`);
2. `x_0 x_1 + x_1 x_0` (`commutatorWitnessZMod2`) is detected nonzero (`false`);
3. `(x_0 + x_1)^2 + (x_0^2 + x_0 x_1 + x_1 x_0 + x_1^2)` (`zeroIdentityWitnessZMod2`) is detected
   identically zero (`true`). -/
theorem ajmrRegularPIT_concrete_witnesses_zmod2 :
    ajmrRegularPIT (repeatedSquareCircuit (ZMod 2) 3) = false ∧
      ajmrRegularPIT commutatorWitnessZMod2 = false ∧
      ajmrRegularPIT zeroIdentityWitnessZMod2 = true := by
  refine ⟨by decide, ?_, ?_⟩
  · cases h : ajmrRegularPIT commutatorWitnessZMod2
    · rfl
    · exfalso
      have heval : commutatorWitnessZMod2.eval = 0 :=
        (ajmrRegularPIT_iff_eval_eq_zero commutatorWitnessZMod2).mp h
      have hc := congrArg (ncCoeff [(0 : Fin 2), 1]) heval
      rw [ncCoeff_zero] at hc
      have hval : commutatorWitnessZMod2.eval =
          ncVar (ZMod 2) 0 * ncVar (ZMod 2) 1 + ncVar (ZMod 2) 1 * ncVar (ZMod 2) 0 := by
        simp [PlusMinusRegularCircuit.eval, PlusMinusRegularCircuit.evalLayer,
          commutatorWitnessZMod2, Fin.sum_univ_two]
      rw [hval, ncCoeff_add, ncVar, ncVar, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
        one_mul, ncCoeff_ncMonomial, ncCoeff_ncMonomial] at hc
      simp at hc
  · rw [ajmrRegularPIT_iff_eval_eq_zero]
    have hval : zeroIdentityWitnessZMod2.eval =
        (ncVar (ZMod 2) 0 + ncVar (ZMod 2) 1) * (ncVar (ZMod 2) 0 + ncVar (ZMod 2) 1) +
        (ncVar (ZMod 2) 0 * ncVar (ZMod 2) 0 + ncVar (ZMod 2) 0 * ncVar (ZMod 2) 1 +
         ncVar (ZMod 2) 1 * ncVar (ZMod 2) 0 + ncVar (ZMod 2) 1 * ncVar (ZMod 2) 1) := by
      simp only [PlusMinusRegularCircuit.eval, PlusMinusRegularCircuit.evalLayer,
        zeroIdentityWitnessZMod2, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [add_assoc, add_comm]
    rw [hval]
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_zero]
    simp only [mul_add, add_mul, ncCoeff_add]
    have hpair : ∀ x y z t : ZMod 2,
        (x + z + (y + t)) + (x + y + z + t) = 0 := by decide
    exact hpair _ _ _ _

end PNP.AJMRSparseAndPlusMinusRegularNCPIT
