/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.NonCommABPNisan91Atlas
import PNP.AJMRSparseAndPlusMinusRegularNCPIT
import PNP.BerkowitzNC2DeterminantCore
import PNP.HrubesWigdersonMatrixInvFormulaLB

/-!
# Chien–Sinclair Exponential Determinant Lower Bounds over PI-Algebras

This module formalizes the PI-algebra determinant lower-bound theory of Steve Chien and
Alistair Sinclair (*Algebras with Polynomial Identities and Computing the Determinant*,
*SIAM J. Comput.* 37(1):252–266, 2007, `doi:10.1137/S0097539705447359`; preliminary version
in *FOCS '04*, `doi:10.1109/FOCS.2004.9`), establishing exponential `2^{Ω(n)}` non-commutative
ABP and formula lower bounds for the determinant `ncDet` over matrix algebras `M_k(F)` (`k ≥ 2`),
quaternion algebras, Clifford algebras, and non-abelian finite-group algebras, contrasted sharply
with both the `k = 1` commutative collapse (`M_1(F) ≅ F`, where `Det_n ∈ VNC² ⊆ VP`) and the
`2 × 2` upper-triangular solvable boundary `UT_2(F)`:

1. **PI-Algebra Evaluation and Infinite-Field Lifting (`Section 1`):**
   - Defines `ncEvalAlg`, polynomial identities `IsPIOf`, and PI-equivalence `ModPIEquiv` /
     `ModMatPointwise`.
   - Proves `modMatPointwise_implies_modPIEquiv_of_infinite` via `MvPolynomial.funext`: over any
     infinite field `[Infinite F]`, agreeing with `ncDet` on `M_k(F)` lifts to all scalar
     extensions `M_k(R)` (`R` any commutative `F`-algebra).
2. **Commutative `k = 1` Boundary and Solvable `UT_2` Non-Commutative Contrast (`Section 2`):**
   - Proves `mat1_satisfies_stdPoly2` (`x₀ x₁ - x₁ x₀ = 0` on `M_1(R)`) and `mat1_ncDet_in_vnc2`
     connecting `ncDet` over `M_1(R)` to `genericVarMatrix` and
     `BerkowitzNC2Determinant.det_in_log2_depth_vp` (`DET ∈ VNC² ⊆ VP`).
   - Formalizes the `2 × 2` upper-triangular matrix subalgebra `UT2Elem R`: proves it is
     non-commutative (`ut2_not_commutative`), satisfies `[x₀, x₁] [x₂, x₃] = 0`
     (`ut2_commutator_prod_zero`), and reduces the `(0, 1)` entry of `ncDet` on `UT_2` to a sum
     of `n` commutative determinants (`ncDet_ut2_topRight_eq_sum_comm_det`).
3. **Chien–Sinclair `2^n` Lower Bound for `Det_n` over `M_k(F)`, `k ≥ 2` (`Section 3`):**
   - Embeds the cut-witness family `{E_{00}, E_{01}, E_{11}}` into `M_k(MvPolynomial (Fin n) F)`
     and proves that for every `1 ≤ m ≤ n`, any `NCABP` computing `ncDet` modulo `Id(M_k)` has
     layer-`m` width at least `Nat.choose n m`, forcing `2 ^ n ≤ B.totalSize` and
     `2 ^ n ≤ (n + 1) * (φ.size + 1)` over **every** field `F` (`chienSinclair_mk_abp_lb`,
     `chienSinclair_mk_formula_lb`), as well as `Infinite F` point-evaluation counterparts.
4. **Quaternions, Clifford Algebras, and Finite-Group Algebras (`Section 4`):**
   - Proves surjective `M_k`-transfer (`chienSinclair_surjective_transfer`), establishes `S_4 = 0`
     and `2^n` determinant lower bounds for split and Hamilton quaternion algebras
     (`quaternion_satisfies_stdPoly4`, `quaternion_chienSinclair_det_lb`),
     2-dimensional Clifford algebras (`clifford2_satisfies_stdPoly4`, `clifford2_chienSinclair_det_lb`),
     and finite-group algebras `F[G]` via the regular representation and explicit
     `F[S_3] →ₐ M_2(F)` surjection whenever `IsUnit (3 : F)` (`s3_groupAlg_chienSinclair_det_lb`).
5. **Concrete `decide` Witnesses (`Section 5`):**
   - Verifies exact `k = 1` vs `k ≥ 2` Amitsur–Levitzki and `ncDet 2` order-reversal separations
     over `ZMod 2`, `ZMod 3`, and `ℤ`, together with `UT_2` and `S_3` witnesses.

## Credits and prior formalizations

We gratefully acknowledge prior Lean 4 formalizations of Amitsur–Levitzki and non-commutative
arithmetic circuits in:
- `https://github.com/google-deepmind/formal-papers` (`AmitsurLevitzki.lean`)
- `https://github.com/cslib-community/cslib-frontier` (`IntervalDecomposition.lean`,
  `HittingSet/NoncommABP.lean`)
-/

set_option autoImplicit false

namespace PNP.ChienSinclairPIAlgebraDetLBCore

open scoped BigOperators Matrix Quaternion
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.AJMRSparseAndPlusMinusRegularNCPIT

/-! ## Section 1: PI-Algebra Evaluation, Identities, and Infinite-Field Lifting -/

/-- Evaluate a non-commutative polynomial `f : NCPoly F n` inside any associative `F`-algebra
`A` at a variable tuple `a : Fin n → A`. -/
noncomputable def ncEvalAlg {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {n : Nat} (a : Fin n → A) : NCPoly F n →ₐ[F] A :=
  MonoidAlgebra.lift F A (FreeMonoid (Fin n)) (FreeMonoid.lift a)

/-- `ncEvalAlg` on a word monomial `ncMonomial w c` equals `c • (w.map a).prod`. -/
@[simp]
theorem ncEvalAlg_ncMonomial {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {n : Nat} (a : Fin n → A) (w : List (Fin n)) (c : F) :
    ncEvalAlg a (ncMonomial w c) = c • (w.map a).prod := by
  unfold ncEvalAlg ncMonomial
  rw [MonoidAlgebra.lift_single, freeMonoid_lift_ofList]

/-- `ncEvalAlg` on `ncVar F i` equals `a i`. -/
@[simp]
theorem ncEvalAlg_ncVar {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {n : Nat} (a : Fin n → A) (i : Fin n) :
    ncEvalAlg a (ncVar F i) = a i := by
  unfold ncVar
  rw [ncEvalAlg_ncMonomial, one_smul]
  simp

/-- `ncEvalAlg` commutes with any `F`-algebra homomorphism `φ : A →ₐ[F] B`. -/
theorem ncEvalAlg_map {F A B : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    [Semiring B] [Algebra F B] {n : Nat} (φ : A →ₐ[F] B) (a : Fin n → A)
    (f : NCPoly F n) :
    φ (ncEvalAlg a f) = ncEvalAlg (fun i => φ (a i)) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add g h ihg ihh => simp [ihg, ihh]
  | single m c =>
      change φ (ncEvalAlg a (ncMonomial (FreeMonoid.toList m) c)) =
        ncEvalAlg (fun i => φ (a i)) (ncMonomial (FreeMonoid.toList m) c)
      simp only [ncEvalAlg_ncMonomial, map_smul]
      congr 1
      induction (FreeMonoid.toList m) with
      | nil => simp
      | cons i ws ih => simp [ih]

/-- Over matrices `Matrix (Fin d) (Fin d) F`, `ncEvalAlg` coincides definitionally with
`ncEvalMatrix`. -/
theorem ncEvalAlg_matrix_eq_ncEvalMatrix {F : Type*} [CommSemiring F] {n d : Nat}
    (A : Fin n → Matrix (Fin d) (Fin d) F) (f : NCPoly F n) :
    ncEvalAlg A f = ncEvalMatrix A f := rfl

private theorem ncPoly_eq_sum_monomials {R : Type*} [Semiring R] {n : Nat}
    (f : NCPoly R n) :
    f = ∑ m ∈ f.coeff.support, ncMonomial (FreeMonoid.toList m) (f.coeff m) := by
  classical
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_sum]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · change ncCoeff w f = ncCoeff w (ncMonomial w (f.coeff (FreeMonoid.ofList w)))
      rw [ncCoeff_ncMonomial]
      simp [ncCoeff]
    · intro m _ hm
      rw [ncCoeff_ncMonomial]
      have hne : FreeMonoid.toList m ≠ w := fun h => hm (by rw [← h]; rfl)
      simp [hne]
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (FreeMonoid.ofList w) = 0 := Finsupp.notMem_support_iff.mp hmem
    change f.coeff (FreeMonoid.ofList w) = _ at h0
    rw [ncCoeff, h0]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    rw [ncCoeff_ncMonomial]
    have hne : FreeMonoid.toList m ≠ w := fun h => hmem (by
      have : m = FreeMonoid.ofList w := by rw [← h]; rfl
      exact this ▸ hm)
    simp [hne]

/-- Map every coefficient of `f : NCPoly R n` along a ring homomorphism `ψ : R →+* S`. -/
noncomputable def ncMapCoeffs {R S : Type*} [Semiring R] [Semiring S] (ψ : R →+* S)
    {n : Nat} (f : NCPoly R n) : NCPoly S n :=
  MonoidAlgebra.ofCoeff (f.coeff.mapRange ψ (map_zero ψ))

/-- Word coefficient of `ncMapCoeffs ψ f`. -/
@[simp] theorem ncCoeff_ncMapCoeffs {R S : Type*} [Semiring R] [Semiring S] (ψ : R →+* S)
    {n : Nat} (f : NCPoly R n) (w : List (Fin n)) :
    ncCoeff w (ncMapCoeffs ψ f) = ψ (ncCoeff w f) := by
  simp [ncCoeff, ncMapCoeffs, Finsupp.mapRange_apply]

/-- `ncMapCoeffs ψ` preserves single monomials. -/
theorem ncMapCoeffs_ncMonomial {R S : Type*} [Semiring R] [Semiring S] (ψ : R →+* S)
    {n : Nat} (w : List (Fin n)) (c : R) :
    ncMapCoeffs ψ (ncMonomial w c : NCPoly R n) = ncMonomial w (ψ c) := by
  apply ncCoeff_ext
  intro u
  simp only [ncCoeff_ncMapCoeffs, ncCoeff_ncMonomial]
  split_ifs <;> simp

/-- `ncMapCoeffs ψ` commutes with finite sums. -/
theorem ncMapCoeffs_sum {R S ι : Type*} [Semiring R] [Semiring S] (ψ : R →+* S)
    {n : Nat} (s : Finset ι) (g : ι → NCPoly R n) :
    ncMapCoeffs ψ (∑ i ∈ s, g i) = ∑ i ∈ s, ncMapCoeffs ψ (g i) := by
  apply ncCoeff_ext
  intro w
  simp [ncCoeff_sum, map_sum]

/-- Composing `ncMapCoeffs` along two ring homomorphisms. -/
theorem ncMapCoeffs_comp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (ψ₁ : R →+* S) (ψ₂ : S →+* T) {n : Nat} (f : NCPoly R n) :
    ncMapCoeffs ψ₂ (ncMapCoeffs ψ₁ f) = ncMapCoeffs (ψ₂.comp ψ₁) f := by
  apply ncCoeff_ext
  intro w
  simp

/-- Scalar extension of `f : NCPoly F n` along `algebraMap F R` evaluates identically in any
`R`-algebra `A` that is compatibly an `F`-algebra (`IsScalarTower F R A`). -/
theorem ncEvalAlg_ncMapCoeffs_eq {F R A : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
    [Semiring A] [Algebra F A] [Algebra R A] [IsScalarTower F R A] {n : Nat}
    (a : Fin n → A) (f : NCPoly F n) :
    ncEvalAlg (F := R) a (ncMapCoeffs (algebraMap F R) f) = ncEvalAlg (F := F) a f := by
  have hf := ncPoly_eq_sum_monomials f
  conv_lhs => rw [hf, ncMapCoeffs_sum, map_sum]
  conv_rhs => rw [hf, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ncMapCoeffs_ncMonomial, ncEvalAlg_ncMonomial, ncEvalAlg_ncMonomial, algebraMap_smul]

/-- Predicate expressing that an `F`-algebra `A` satisfies the non-commutative polynomial identity
`P : NCPoly F m` (`ncEvalAlg a P = 0` for every tuple `a : Fin m → A`). -/
def IsPIOf (F A : Type*) [CommSemiring F] [Semiring A] [Algebra F A] {m : Nat}
    (P : NCPoly F m) : Prop :=
  ∀ a : Fin m → A, ncEvalAlg a P = 0

/-- Functorial `F`-algebra family parameterized by commutative `F`-algebras `R`, carrying ring
and `R`-algebra instances explicitly. -/
structure FAlgFamily (F : Type) [CommRing F] : Type 1 where
  -- Algebra carrier for each commutative `F`-algebra `R`.
  obj : (R : Type) → [CommRing R] → [Algebra F R] → Type
  -- Ring instance on `obj R`.
  instRing : ∀ (R : Type) [CommRing R] [Algebra F R], Ring (obj R)
  -- `R`-algebra instance on `obj R`.
  instAlg : ∀ (R : Type) [CommRing R] [Algebra F R], Algebra R (obj R)

/-- Functorial `k × k` matrix algebra family `R ↦ M_k(R)`. -/
def matFAlgFamily (F : Type) [CommRing F] (k : Nat) : FAlgFamily F where
  obj R _ _ := Matrix (Fin k) (Fin k) R
  instRing _ _ _ := inferInstance
  instAlg _ _ _ := inferInstance

/-- Congruence modulo the polynomial identities of an `F`-algebra family `Alg`, requiring `f`
and `g` to agree on every tuple in `Alg.obj R` across all commutative `F`-algebras `R`. -/
def ModPIEquiv {F : Type} [CommRing F] (Alg : FAlgFamily F) {n : Nat}
    (f g : NCPoly F n) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra F R],
    letI := Alg.instRing R
    letI := Alg.instAlg R
    ∀ (A : Fin n → Alg.obj R),
      ncEvalAlg (F := R) A (ncMapCoeffs (algebraMap F R) f) =
        ncEvalAlg (F := R) A (ncMapCoeffs (algebraMap F R) g)

/-- Congruence modulo the polynomial identities of `M_k`: `f` and `g` evaluate identically on
all `k × k` matrix tuples over every commutative `F`-algebra `R`. -/
def ModMatPIEquiv (F : Type) [CommRing F] (k : Nat) {n : Nat}
    (f g : NCPoly F n) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra F R] (A : Fin n → Matrix (Fin k) (Fin k) R),
    ncEvalAlg (F := R) A (ncMapCoeffs (algebraMap F R) f) =
      ncEvalAlg (F := R) A (ncMapCoeffs (algebraMap F R) g)

/-- `ModMatPIEquiv` agrees with `ModPIEquiv (matFAlgFamily F k)`. -/
theorem modMatPIEquiv_iff_modPIEquiv {F : Type} [CommRing F] (k : Nat) {n : Nat}
    (f g : NCPoly F n) :
    ModMatPIEquiv F k f g ↔ ModPIEquiv (matFAlgFamily F k) f g := by
  constructor
  · intro h R _ _ A; exact h R A
  · intro h R _ _ A; exact h R A

/-- Pointwise matrix equivalence over `M_k(F)`: `f` and `g` evaluate identically on all
`k × k` matrix tuples over `F`. -/
def ModMatPointwise (F : Type*) [CommSemiring F] (k : Nat) {n : Nat}
    (f g : NCPoly F n) : Prop :=
  ∀ A : Fin n → Matrix (Fin k) (Fin k) F, ncEvalMatrix A f = ncEvalMatrix A g

/-- Transfer of `ncEvalMatrix` along a commutative ring homomorphism `ψ : R →+* S`. -/
theorem ncEvalMatrix_mapRingHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (ψ : R →+* S) {n k : Nat} (A : Fin n → Matrix (Fin k) (Fin k) R) (f : NCPoly R n) :
    ncEvalMatrix (fun i => (A i).map ψ) (ncMapCoeffs ψ f) =
      (ncEvalMatrix A f).map ψ := by
  have hf := ncPoly_eq_sum_monomials f
  have hlist_prod : ∀ (L : List (Matrix (Fin k) (Fin k) R)),
      (L.map (fun M => M.map ψ)).prod = L.prod.map ψ := by
    intro L
    induction L with
    | nil => ext i j; simp [Matrix.one_apply]
    | cons M Ms ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  conv_lhs => rw [hf, ncMapCoeffs_sum, map_sum]
  conv_rhs => rw [hf, map_sum]
  have hmat_map_sum : ∀ (s : Finset (FreeMonoid (Fin n)))
      (g : FreeMonoid (Fin n) → Matrix (Fin k) (Fin k) R),
      (∑ m ∈ s, g m).map ψ = ∑ m ∈ s, (g m).map ψ := by
    intro s g; ext i j; simp [Matrix.sum_apply, map_sum]
  rw [hmat_map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ncMapCoeffs_ncMonomial, ncEvalMatrix_ncMonomial, ncEvalMatrix_ncMonomial]
  rw [show (List.map (fun i => (A i).map ψ) (FreeMonoid.toList m)) =
      (List.map A (FreeMonoid.toList m)).map (fun M => M.map ψ) by simp [List.map_map]]
  rw [hlist_prod]
  ext i j; simp [Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Entry `(r, c)` of `ncEvalMatrix A f` as a commutative `MvPolynomial` over `F` in the
`n * k * k` matrix-entry indeterminates `(i, p, q)`. -/
noncomputable def ncMatrixEntryPoly (F : Type*) [CommRing F] (n k : Nat)
    (f : NCPoly F n) (r c : Fin k) : MvPolynomial (Fin n × Fin k × Fin k) F :=
  (ncEvalMatrix (fun i => Matrix.of fun p q =>
    (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F))
    (ncMapCoeffs MvPolynomial.C f)) r c

/-- Evaluating `ncMatrixEntryPoly F n k f r c` at the flattened entry vector of `A` equals
`(ncEvalMatrix A f) r c`. -/
theorem eval_ncMatrixEntryPoly {F : Type*} [CommRing F] {n k : Nat}
    (A : Fin n → Matrix (Fin k) (Fin k) F) (f : NCPoly F n) (r c : Fin k) :
    MvPolynomial.eval (fun p => A p.1 p.2.1 p.2.2) (ncMatrixEntryPoly F n k f r c) =
      (ncEvalMatrix A f) r c := by
  let ev : MvPolynomial (Fin n × Fin k × Fin k) F →+* F :=
    MvPolynomial.eval (fun p => A p.1 p.2.1 p.2.2)
  have hmap := ncEvalMatrix_mapRingHom ev
    (fun i => Matrix.of fun p q => (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F))
    (ncMapCoeffs MvPolynomial.C f)
  have hA : (fun i : Fin n =>
      (Matrix.of fun p q => (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F)).map ev) =
      A := by
    funext i; ext p q; simp [ev]
  have hf : ncMapCoeffs ev (ncMapCoeffs (MvPolynomial.C (R := F)) f) = f := by
    apply ncCoeff_ext
    intro w
    simp [ev]
  have hres := congrFun (congrFun hmap r) c
  rw [hA, hf] at hres
  exact hres.symm

/-- **Infinite-Field Lifting Theorem (`modMatPointwise_implies_modPIEquiv_of_infinite`):**
Over any infinite field `[Field F] [Infinite F]`, if two non-commutative polynomials `f, g`
agree on every `k × k` matrix tuple over `F`, then they agree on every `k × k` matrix tuple over
**every** commutative `F`-algebra `R` (in particular `R = MvPolynomial (Fin n) F`). -/
theorem modMatPointwise_implies_modPIEquiv_of_infinite {F : Type} [Field F] [Infinite F]
    (k : Nat) {n : Nat} {f g : NCPoly F n} (hpt : ModMatPointwise F k f g) :
    ModMatPIEquiv F k f g := by
  intro R _ _ A
  have hpoly : ∀ r c : Fin k, ncMatrixEntryPoly F n k f r c = ncMatrixEntryPoly F n k g r c := by
    intro r c
    apply MvPolynomial.funext
    intro x
    let B : Fin n → Matrix (Fin k) (Fin k) F := fun i => Matrix.of fun p q => x (i, p, q)
    have hx : x = (fun p => B p.1 p.2.1 p.2.2) := by
      funext ⟨i, p, q⟩; rfl
    rw [hx, eval_ncMatrixEntryPoly, eval_ncMatrixEntryPoly]
    exact congrFun (congrFun (hpt B) r) c
  let evR : MvPolynomial (Fin n × Fin k × Fin k) F →+* R :=
    MvPolynomial.eval₂Hom (algebraMap F R) (fun p => A p.1 p.2.1 p.2.2)
  have hmapf := ncEvalMatrix_mapRingHom evR
    (fun i => Matrix.of fun p q => (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F))
    (ncMapCoeffs MvPolynomial.C f)
  have hmapg := ncEvalMatrix_mapRingHom evR
    (fun i => Matrix.of fun p q => (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F))
    (ncMapCoeffs MvPolynomial.C g)
  have hA : (fun i : Fin n =>
      (Matrix.of fun p q => (MvPolynomial.X (i, p, q) : MvPolynomial (Fin n × Fin k × Fin k) F)).map evR) =
      A := by
    funext i; ext p q; simp [evR]
  have hff : ncMapCoeffs evR (ncMapCoeffs (MvPolynomial.C (R := F)) f) =
      ncMapCoeffs (algebraMap F R) f := by
    apply ncCoeff_ext; intro w; simp [evR]
  have hfg : ncMapCoeffs evR (ncMapCoeffs (MvPolynomial.C (R := F)) g) =
      ncMapCoeffs (algebraMap F R) g := by
    apply ncCoeff_ext; intro w; simp [evR]
  rw [hA, hff] at hmapf
  rw [hA, hfg] at hmapg
  rw [ncEvalAlg_matrix_eq_ncEvalMatrix, ncEvalAlg_matrix_eq_ncEvalMatrix, hmapf, hmapg]
  ext r c
  simp only [Matrix.map_apply]
  exact congrArg evR (hpoly r c)

/-! ## Section 2: `k = 1` Commutative Collapse and `UT_2` Solvable Boundary -/

/-- `M_1(R)` satisfies the standard commutator polynomial identity `stdPoly R 2 = x₀ x₁ - x₁ x₀`
over every commutative ring `R`. -/
theorem mat1_satisfies_stdPoly2 (R : Type*) [CommRing R] :
    IsPIOf R (Matrix (Fin 1) (Fin 1) R) (stdPoly R 2) := by
  intro A
  rw [ncEvalAlg_matrix_eq_ncEvalMatrix]
  unfold stdPoly
  rw [map_sum]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.zero_apply, Matrix.sum_apply, map_smul, ncEvalMatrix_ncMonomial,
    Matrix.smul_apply, smul_eq_mul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Equiv.Perm.coe_one, id_eq,
    Fin.isValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.mul_apply, Fin.sum_univ_one]
  ring

/-- On `1 × 1` matrices `fun i => Matrix.of fun _ _ => x i`, evaluating `f : NCPoly R n` equals
evaluating its commutative abelianization `ncToMvPoly f` in `MvPolynomial (Fin n) R`. -/
theorem ncEvalMatrix_mat1_eq_ncToMvPoly {R : Type*} [CommRing R] {n : Nat}
    (x : Fin n → R) (f : NCPoly R n) :
    (ncEvalMatrix (fun i => Matrix.of (fun _ _ : Fin 1 => x i)) f) 0 0 =
      MvPolynomial.eval x (ncToMvPoly f) := by
  have hf := ncPoly_eq_sum_monomials f
  conv_lhs => rw [hf, map_sum]
  conv_rhs => rw [hf, map_sum, map_sum]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ncEvalMatrix_ncMonomial, ncToMvPoly_ncMonomial]
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C]
  congr 1
  induction (FreeMonoid.toList m) with
  | nil => simp
  | cons i ws ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X]
      have hmul : ((Matrix.of fun _ _ : Fin 1 => x i) *
          (ws.map (fun j => Matrix.of fun _ _ : Fin 1 => x j)).prod) 0 0 =
          x i * (ws.map (fun j => Matrix.of fun _ _ : Fin 1 => x j)).prod 0 0 := by
        simp [Matrix.mul_apply]
      rw [hmul, ih]

/-- **`k = 1` Commutative Collapse (`mat1_ncDet_in_vnc2`):**
Over `M_1(R) = R`, `ncDet R n` projects to `Matrix.det` of the generic matrix, which lies in
`InVNC2 R` (size `≤ 18 * (n + 2)^5`, depth `≤ 10 * (Nat.log2 (n + 2) + 1)^2`) and `InVP R`
by Samuelson–Berkowitz (`BerkowitzNC2Determinant.det_in_log2_depth_vp`). -/
theorem mat1_ncDet_in_vnc2 (R : Type) [CommRing R] :
    (∀ n : Nat, ncToMvPoly (ncDet R n) =
      (PNP.NonCommABPNisan91Atlas.genericVarMatrix R n).det) ∧
    (∀ (n : Nat) (x : Fin (n * n) → R),
      (ncEvalMatrix (fun i => Matrix.of (fun _ _ : Fin 1 => x i)) (ncDet R n)) 0 0 =
        (Matrix.of fun r c : Fin n => x (matVarIdx n r c)).det) ∧
    (PNP.BerkowitzNC2Determinant.InVNC2 R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R) ∧
      PNP.IdealProofSystem.InVP R (PNP.MultilinearCircuitVsFormulaAtlas.detFamily R)) := by
  refine ⟨fun n => PNP.NonCommABPNisan91Atlas.ncToMvPoly_ncDet_eq_matrix_det R n, fun n x => ?_,
    PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp R⟩
  rw [ncEvalMatrix_mat1_eq_ncToMvPoly,
    PNP.NonCommABPNisan91Atlas.ncToMvPoly_ncDet_eq_matrix_det R n,
    RingHom.map_det]
  congr 1
  ext r c
  simp [PNP.NonCommABPNisan91Atlas.genericVarMatrix]

/-- Upper-triangular `2 × 2` matrices over a commutative ring `R`, represented by diagonal
entries `(d0, d1)` and superdiagonal entry `u`. -/
structure UT2Elem (R : Type*) where
  -- Top-left `(0, 0)` diagonal entry.
  d0 : R
  -- Top-right `(0, 1)` superdiagonal entry.
  u : R
  -- Bottom-right `(1, 1)` diagonal entry.
  d1 : R
  deriving DecidableEq, Repr

/-- Embed `UT2Elem R` into `Matrix (Fin 2) (Fin 2) R`. -/
def UT2Elem.toMat {R : Type*} [Zero R] (x : UT2Elem R) : Matrix (Fin 2) (Fin 2) R :=
  !![x.d0, x.u; 0, x.d1]

/-- Product in `UT2Elem R` matching matrix multiplication in `M_2(R)`. -/
def UT2Elem.mul {R : Type*} [Mul R] [Add R] (x y : UT2Elem R) : UT2Elem R where
  d0 := x.d0 * y.d0
  u := x.d0 * y.u + x.u * y.d1
  d1 := x.d1 * y.d1

/-- Zero element of `UT2Elem R`. -/
def UT2Elem.zero {R : Type*} [Zero R] : UT2Elem R := ⟨0, 0, 0⟩

/-- Additive sum in `UT2Elem R`. -/
def UT2Elem.add {R : Type*} [Add R] (x y : UT2Elem R) : UT2Elem R :=
  ⟨x.d0 + y.d0, x.u + y.u, x.d1 + y.d1⟩

/-- Negation in `UT2Elem R`. -/
def UT2Elem.neg {R : Type*} [Neg R] (x : UT2Elem R) : UT2Elem R :=
  ⟨-x.d0, -x.u, -x.d1⟩

/-- Subtraction in `UT2Elem R`. -/
def UT2Elem.sub {R : Type*} [Sub R] (x y : UT2Elem R) : UT2Elem R :=
  ⟨x.d0 - y.d0, x.u - y.u, x.d1 - y.d1⟩

/-- `UT2Elem.toMat` sends `UT2Elem.mul` to matrix multiplication. -/
theorem UT2Elem.toMat_mul {R : Type*} [CommRing R] (x y : UT2Elem R) :
    (x.mul y).toMat = x.toMat * y.toMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UT2Elem.mul, UT2Elem.toMat, Matrix.mul_apply]

/-- `UT2Elem` is non-commutative over every nontrivial ring `R` (`[E_{00}, E_{01}] = E_{01} ≠ 0`). -/
theorem ut2_not_commutative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x y : UT2Elem R, (x.mul y).sub (y.mul x) ≠ UT2Elem.zero := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
  intro h
  have := congrArg UT2Elem.u h
  simp [UT2Elem.mul, UT2Elem.sub, UT2Elem.zero] at this

/-- **`UT_2` Solvable Commutator-Square-Zero Identity (`ut2_commutator_prod_zero`):**
Every product of two commutators in `UT_2(R)` vanishes identically (`[A, B] * [C, D] = 0`). -/
theorem ut2_commutator_prod_zero {R : Type*} [CommRing R] (A B C D : UT2Elem R) :
    ((A.mul B).sub (B.mul A)).mul ((C.mul D).sub (D.mul C)) = UT2Elem.zero := by
  have hdiag : ∀ X Y : UT2Elem R, ((X.mul Y).sub (Y.mul X)).d0 = 0 ∧
      ((X.mul Y).sub (Y.mul X)).d1 = 0 := by
    intro X Y
    simp [UT2Elem.mul, UT2Elem.sub, mul_comm, sub_self]
  obtain ⟨ha0, ha1⟩ := hdiag A B
  obtain ⟨hc0, hc1⟩ := hdiag C D
  cases hab : (A.mul B).sub (B.mul A) with
  | mk a0 au a1 =>
      cases hcd : (C.mul D).sub (D.mul C) with
      | mk c0 cu c1 =>
          rw [hab] at ha0 ha1
          rw [hcd] at hc0 hc1
          dsimp only at ha0 ha1 hc0 hc1
          subst ha0 ha1 hc0 hc1
          simp [UT2Elem.mul, UT2Elem.zero]

/-- List product of `UT2Elem` matrices decomposes its `(0, 1)` entry into a single sum over the
pivot position `r` where the superdiagonal entry is taken. -/
theorem ut2_list_prod_topRight {R : Type*} [CommRing R] (xs : List (UT2Elem R)) :
    (xs.map UT2Elem.toMat).prod 0 1 =
      ∑ r : Fin xs.length,
        (∏ i : Fin xs.length, if i < r then (xs[i.val]).d0
          else if i = r then (xs[i.val]).u else (xs[i.val]).d1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h11 : ∀ (L : List (UT2Elem R)), (L.map UT2Elem.toMat).prod 1 1 =
          ∏ i : Fin L.length, (L[i.val]).d1 := by
        intro L
        induction L with
        | nil => simp
        | cons y ys ihy =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
            have hrow : ∀ M : Matrix (Fin 2) (Fin 2) R,
                (y.toMat * M) 1 1 = y.d1 * M 1 1 := by
              intro M; simp [UT2Elem.toMat, Matrix.mul_apply]
            rw [hrow, ihy]; rfl
      have hstep : (x.toMat * (xs.map UT2Elem.toMat).prod) 0 1 =
          x.d0 * (xs.map UT2Elem.toMat).prod 0 1 + x.u * (xs.map UT2Elem.toMat).prod 1 1 := by
        simp [UT2Elem.toMat, Matrix.mul_apply]
      rw [hstep, ih, h11, Fin.sum_univ_succ]
      rw [add_comm (x.d0 * _)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Fin.prod_univ_succ]
        simp only [lt_self_iff_false, ↓reduceIte, Fin.val_zero, List.getElem_cons_zero]
        refine congrArg (x.u * ·) (Finset.prod_congr rfl fun j _ => ?_)
        have hlt : ¬ (j.succ < (0 : Fin (xs.length + 1))) := Fin.not_lt_zero _
        have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp [hlt, hne]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.prod_univ_succ]
        have hpos : (0 : Fin (xs.length + 1)) < r.succ := Fin.succ_pos r
        simp only [hpos, ↓reduceIte, Fin.val_zero, List.getElem_cons_zero]
        refine congrArg (x.d0 * ·) (Finset.prod_congr rfl fun j _ => ?_)
        have h1 : (j.succ < r.succ) = (j < r) := propext Fin.succ_lt_succ_iff
        have h2 : (j.succ = r.succ) = (j = r) := propext Fin.succ_inj
        simp [h1, h2]

/-- Specialized `ut2_list_prod_topRight` for `List.ofFn f`, avoiding length-cast coercions. -/
theorem ut2_ofFn_prod_topRight {R : Type*} [CommRing R] {n : Nat} (f : Fin n → UT2Elem R) :
    ((List.ofFn f).map UT2Elem.toMat).prod 0 1 =
      ∑ r : Fin n,
        (∏ i : Fin n, if i < r then (f i).d0 else if i = r then (f i).u else (f i).d1) := by
  rw [ut2_list_prod_topRight]
  let eLen : Fin (List.ofFn f).length ≃ Fin n := (Fin.castOrderIso List.length_ofFn).toEquiv
  refine Fintype.sum_equiv eLen _ _ fun r => ?_
  refine Fintype.prod_equiv eLen _ _ fun i => ?_
  have hlt : (i < r) ↔ (eLen i < eLen r) := ((Fin.castOrderIso List.length_ofFn).lt_iff_lt).symm
  have heq : (i = r) ↔ (eLen i = eLen r) := eLen.apply_eq_iff_eq.symm
  let ys := List.ofFn f
  have hget : ys[i.val] = f (eLen i) := List.getElem_ofFn _
  change (if i < r then ys[i.val].d0 else if i = r then ys[i.val].u else ys[i.val].d1) = _
  simp_rw [hlt, heq, hget]

/-- **`UT_2` `ncDet` Collapse to `n` Commutative Determinants (`ncDet_ut2_topRight_eq_sum_comm_det`):**
Over `UT_2(R)`, the `(0, 1)` entry of `ncDet R n` equals the sum of `n` commutative
determinants of matrices obtained by placing `u` in row `r`, `d0` above row `r`, and `d1` below
row `r` (hence in `VNC² ⊆ VP`). -/
theorem ncDet_ut2_topRight_eq_sum_comm_det {R : Type*} [CommRing R] (n : Nat)
    (A : Fin (n * n) → UT2Elem R) :
    (ncEvalMatrix (fun v => (A v).toMat) (ncDet R n)) 0 1 =
      ∑ r : Fin n,
        (Matrix.of fun i j : Fin n =>
          if i < r then (A (matVarIdx n i j)).d0
          else if i = r then (A (matVarIdx n i j)).u
          else (A (matVarIdx n i j)).d1).det := by
  rw [← ncWeightPerm_neg_one, ncWeightPerm, map_sum]
  simp only [Matrix.sum_apply, ncEvalMatrix_ncMonomial, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      invWeight (-1 : R) σ *
        ((List.ofFn (permWord n σ)).map (fun v => (A v).toMat)).prod 0 1 =
      ∑ r : Fin n, ((Equiv.Perm.sign σ : ℤ) : R) *
        (∏ i : Fin n,
          if i < r then (A (matVarIdx n i (σ i))).d0
          else if i = r then (A (matVarIdx n i (σ i))).u
          else (A (matVarIdx n i (σ i))).d1) := by
    intro σ
    rw [invWeight_neg_one]
    have hmap : (List.ofFn (permWord n σ)).map (fun v => (A v).toMat) =
        (List.ofFn (fun i : Fin n => A (permWord n σ i))).map UT2Elem.toMat := by
      simp [List.map_ofFn, Function.comp_def]
    rw [hmap, ut2_ofFn_prod_topRight, Finset.mul_sum]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp

/-! ## Section 3: Chien–Sinclair `2^n` Lower Bound for `Det_n` over `M_k(F)`, `k ≥ 2` -/

/-- Cut-witness `k × k` matrix unit for row `r` with threshold `m` (`1 ≤ m ≤ n`, `k ≥ 2`). -/
def csMatK (F : Type*) [Zero F] [One F] (k m r : Nat) (_hk : 2 ≤ k) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun p q =>
    if r + 1 < m then if p.val = 0 ∧ q.val = 0 then 1 else 0
    else if r + 1 = m then if p.val = 0 ∧ q.val = 1 then 1 else 0
    else if p.val = 1 ∧ q.val = 1 then 1 else 0

/-- Every `csMatK` product of a nonempty list has zeros outside the top-left `2 × 2` corner. -/
theorem csMatK_list_prod_zero_ge_two {F : Type*} [Semiring F] {k m : Nat} (hk : 2 ≤ k)
    (rs : List Nat) (p q : Fin k) (hpq : 2 ≤ p.val ∨ 2 ≤ q.val) (hne : rs ≠ []) :
    (rs.map fun r => csMatK F k m r hk).prod p q = 0 := by
  induction rs generalizing p q with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons]
      cases rs with
      | nil =>
          simp only [List.map_nil, List.prod_nil, Matrix.mul_one, csMatK, Matrix.of_apply]
          rcases hpq with hp | hq <;> split_ifs <;> first | simp | omega
      | cons r2 rs2 =>
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro t _
          rcases hpq with hp | hq
          · have h0 : csMatK F k m r hk p t = 0 := by
              simp only [csMatK, Matrix.of_apply]; split_ifs <;> first | simp | omega
            rw [h0, zero_mul]
          · rw [ih t q (Or.inr hq) (List.cons_ne_nil _ _), mul_zero]

private lemma csMatK_apply_eq_zero {F : Type*} [Zero F] [One F] {k m r : Nat} (hk : 2 ≤ k)
    {p q : Fin k} (h1 : r + 1 < m → ¬ (p.val = 0 ∧ q.val = 0))
    (h2 : r + 1 = m → ¬ (p.val = 0 ∧ q.val = 1))
    (h3 : m < r + 1 → ¬ (p.val = 1 ∧ q.val = 1)) :
    csMatK F k m r hk p q = 0 := by
  simp only [csMatK, Matrix.of_apply]
  by_cases hr1 : r + 1 < m
  · simp [hr1, h1 hr1]
  · by_cases hr2 : r + 1 = m
    · simp [hr2, h2 hr2]
    · have hr3 : m < r + 1 := by omega
      simp [hr1, hr2, h3 hr3]

private lemma csMatK_list_prod_10_zero {F : Type*} [Semiring F] {k m : Nat} (hk : 2 ≤ k)
    (rs : List Nat) (t : Fin k) (ht : 1 ≤ t.val) (hne : rs ≠ []) :
    (rs.map fun r => csMatK F k m r hk).prod t ⟨0, by omega⟩ = 0 := by
  induction rs generalizing t with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons]
      cases rs with
      | nil =>
          simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
          exact csMatK_apply_eq_zero hk (fun _ ⟨h, _⟩ => by omega)
            (fun _ ⟨h, _⟩ => by omega) (fun _ ⟨_, h⟩ => by simp at h)
      | cons r2 rs2 =>
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro u _
          by_cases hu : 1 ≤ u.val
          · rw [ih u hu (List.cons_ne_nil _ _), mul_zero]
          · have h0 : csMatK F k m r hk t u = 0 :=
              csMatK_apply_eq_zero hk (fun _ ⟨h, _⟩ => by omega)
                (fun _ ⟨h, _⟩ => by omega) (fun _ ⟨_, h⟩ => by omega)
            rw [h0, zero_mul]

/-- If `rs` contains a row `r` with `m ≤ r + 1`, then its `csMatK` product has column `0` zero. -/
theorem csMatK_list_prod_col0_zero {F : Type*} [Semiring F] {k m : Nat} (hk : 2 ≤ k)
    {rs : List Nat} (hex : ∃ r ∈ rs, m ≤ r + 1) (p : Fin k) :
    (rs.map fun r => csMatK F k m r hk).prod p ⟨0, by omega⟩ = 0 := by
  induction rs generalizing p with
  | nil => rcases hex with ⟨_, h, _⟩; exact absurd h List.not_mem_nil
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hr : m ≤ r + 1
      · apply Finset.sum_eq_zero
        intro t _
        have hcur : ∀ s : Fin k, csMatK F k m r hk p s = 0 ∨ s.val = 1 := by
          intro s
          simp only [csMatK, Matrix.of_apply, show ¬ (r + 1 < m) by omega, ↓reduceIte]
          split_ifs with _ h2 h3
          · exact Or.inr h2.2
          · exact Or.inl rfl
          · exact Or.inr h3.2
          · exact Or.inl rfl
        rcases hcur t with h0 | ht1
        · rw [h0, zero_mul]
        · have ht_ne0 : t ≠ ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          cases rs with
          | nil => simp [ht_ne0]
          | cons r2 rs2 =>
              rw [csMatK_list_prod_10_zero hk (r2 :: rs2) t (by omega) (List.cons_ne_nil _ _),
                mul_zero]
      · rcases hex with ⟨r₀, hr₀, hm₀⟩
        rcases List.mem_cons.mp hr₀ with rfl | hmem
        · exact absurd hm₀ hr
        · apply Finset.sum_eq_zero
          intro t _
          rw [ih ⟨r₀, hmem, hm₀⟩ t, mul_zero]

/-- If `rs` contains a row `r` with `r < m`, then its `csMatK` product has row `1` zero. -/
theorem csMatK_list_prod_row1_zero {F : Type*} [Semiring F] {k m : Nat} (hk : 2 ≤ k)
    {rs : List Nat} (hex : ∃ r ∈ rs, r < m) (q : Fin k) :
    (rs.map fun r => csMatK F k m r hk).prod ⟨1, by omega⟩ q = 0 := by
  induction rs generalizing q with
  | nil => rcases hex with ⟨_, h, _⟩; exact absurd h List.not_mem_nil
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      by_cases hr : r < m
      · apply Finset.sum_eq_zero
        intro t _
        have h0 : csMatK F k m r hk ⟨1, by omega⟩ t = 0 :=
          csMatK_apply_eq_zero hk (fun _ ⟨h, _⟩ => by simp at h)
            (fun _ ⟨h, _⟩ => by simp at h) (fun h3 _ => by omega)
        rw [h0, zero_mul]
      · rcases hex with ⟨r₀, hr₀, hm₀⟩
        rcases List.mem_cons.mp hr₀ with rfl | hmem
        · exact absurd hm₀ hr
        · apply Finset.sum_eq_zero
          intro t _
          by_cases ht1 : t.val = 1
          · have ht_eq : t = ⟨1, by omega⟩ := Fin.ext ht1
            rw [ht_eq, ih ⟨r₀, hmem, hm₀⟩ q, mul_zero]
          · have h0 : csMatK F k m r hk ⟨1, by omega⟩ t = 0 :=
              csMatK_apply_eq_zero hk (fun h1 _ => by omega)
                (fun h2 _ => by omega) (fun _ ⟨_, h⟩ => ht1 h)
            rw [h0, zero_mul]

/-- Canonical ascending word `List.range n` evaluates under `csMatK` at `(0, 1)` to `1`. -/
theorem csMatK_range_prod_01 {F : Type*} [CommSemiring F] {k m n : Nat} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((List.range n).map fun r => csMatK F k m r hk).prod ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  have hdiag00 : ∀ a : Nat, a < m →
      ((List.range a).map fun r => csMatK F k m r hk).prod =
        Matrix.of fun p q : Fin k => if p.val = q.val ∧ (a = 0 ∨ p.val = 0) then 1 else 0 := by
    intro a ha
    induction a with
    | zero => ext p q; simp [Matrix.one_apply, Fin.ext_iff]
    | succ a ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
        ext p q
        rw [Matrix.mul_apply]
        by_cases hp : p.val = 0 <;> by_cases hq : q.val = 0
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [csMatK, ha, hp, hq]
          · intro t _ ht
            have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
            simp [csMatK, ha, ht0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hf : ¬ (p.val = q.val ∧ (a + 1 = 0 ∨ p.val = 0)) := fun ⟨h, _⟩ => hq (by omega)
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          rw [csMatK_apply_eq_zero hk (fun _ ⟨_, h⟩ => hq h)
            (fun h2 _ => by omega) (fun h3 _ => by omega), mul_zero]
        · have hf : ¬ (p.val = q.val ∧ (a + 1 = 0 ∨ p.val = 0)) := fun ⟨_, h⟩ => by
            rcases h with h | h <;> omega
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht0 : t.val = 0
          · have hf1 : ¬ (p.val = t.val ∧ (a = 0 ∨ p.val = 0)) := fun ⟨h, _⟩ => hp (by omega)
            simp [hf1]
          · rw [csMatK_apply_eq_zero hk (fun _ ⟨h, _⟩ => ht0 h)
              (fun h2 _ => by omega) (fun h3 _ => by omega), mul_zero]
        · have hf : ¬ (p.val = q.val ∧ (a + 1 = 0 ∨ p.val = 0)) := fun ⟨_, h⟩ => by
            rcases h with h | h <;> omega
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          rw [csMatK_apply_eq_zero hk (fun _ ⟨_, h⟩ => hq h)
            (fun h2 _ => by omega) (fun h3 _ => by omega), mul_zero]
  have hdiag11 : ∀ a b : Nat, m ≤ a →
      (((List.range b).map (fun j => a + j)).map fun r => csMatK F k m r hk).prod =
        Matrix.of fun p q : Fin k => if p.val = q.val ∧ (b = 0 ∨ p.val = 1) then 1 else 0 := by
    intro a b ha
    induction b generalizing a with
    | zero => ext p q; simp [Matrix.one_apply, Fin.ext_iff]
    | succ b ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.prod_cons, add_zero]
        have hshift : (List.map (fun x => a + x) (List.map Nat.succ (List.range b))) =
            (List.range b).map (fun j => (a + 1) + j) := by
          simp only [List.map_map]; congr 1; funext j; dsimp; omega
        rw [hshift, ih (a + 1) (by omega)]
        ext p q
        rw [Matrix.mul_apply]
        have hna1 : ¬ (a + 1 < m) := by omega
        have hna2 : ¬ (a + 1 = m) := by omega
        by_cases hp : p.val = 1 <;> by_cases hq : q.val = 1
        · rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · simp [csMatK, hna1, hna2, hp, hq]
          · intro t _ ht
            have ht1 : t.val ≠ 1 := fun h => ht (Fin.ext h)
            simp [csMatK, hna1, hna2, ht1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hf : ¬ (p.val = q.val ∧ (b + 1 = 0 ∨ p.val = 1)) := fun ⟨h, _⟩ => hq (by omega)
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          by_cases ht1 : t.val = 1
          · have hf2 : ¬ (t.val = q.val ∧ (b = 0 ∨ t.val = 1)) := fun ⟨h, _⟩ => hq (by omega)
            simp [hf2]
          · rw [csMatK_apply_eq_zero hk (fun h1 _ => by omega)
              (fun h2 _ => by omega) (fun _ ⟨_, h⟩ => ht1 h), zero_mul]
        · have hf : ¬ (p.val = q.val ∧ (b + 1 = 0 ∨ p.val = 1)) := fun ⟨_, h⟩ => by
            rcases h with h | h <;> omega
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          rw [csMatK_apply_eq_zero hk (fun h1 _ => by omega)
            (fun h2 _ => by omega) (fun _ ⟨h, _⟩ => hp h), zero_mul]
        · have hf : ¬ (p.val = q.val ∧ (b + 1 = 0 ∨ p.val = 1)) := fun ⟨_, h⟩ => by
            rcases h with h | h <;> omega
          simp only [Matrix.of_apply, hf, ↓reduceIte]
          apply Finset.sum_eq_zero; intro t _
          rw [csMatK_apply_eq_zero hk (fun h1 _ => by omega)
            (fun h2 _ => by omega) (fun _ ⟨h, _⟩ => hp h), zero_mul]
  have hsplit : List.range n =
      List.range (m - 1) ++ [m - 1] ++ (List.range (n - m)).map (fun j => m + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      simp only [List.getElem_append, List.length_append, List.length_range,
        List.length_singleton, List.length_map] at hi₁ hi₂ ⊢
      simp only [List.getElem_range]
      split_ifs with h1 h2
      · simp
      · have : i = m - 1 := by omega
        simp [this]
      · simp only [List.getElem_map, List.getElem_range]; omega
  rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append]
  rw [hdiag00 (m - 1) (by omega), hdiag11 m (n - m) (le_refl m)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨1, by omega⟩]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · have hm_eq : (m - 1) + 1 = m := by omega
      simp [csMatK, hm_eq]
    · intro t _ ht
      have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
      rw [Matrix.of_apply]
      split_ifs with h
      · exact absurd h.1.symm ht0
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t _ ht
    have ht1 : t.val ≠ 1 := fun h => ht (Fin.ext h)
    have hf : ¬ (t.val = (⟨1, by omega⟩ : Fin k).val ∧ (n - m = 0 ∨ t.val = 1)) := fun ⟨h, _⟩ =>
      ht1 h
    simp [Matrix.of_apply, hf]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scalar multiplier assigned by `csSpec` to entry `v : Fin (n * n)`. -/
noncomputable def csSpecScalar (F : Type*) [CommRing F] {n m : Nat} (hm : m ≤ n)
    (S T : SubsetCard n m) (v : Fin (n * n)) : MvPolynomial (Fin n) F :=
  if (if hr : v.val / n < m then
        decide ((⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
          absurd v.isLt (by simp [h0]))⟩ : Fin n) =
          S.1.orderEmbOfFin S.2 ⟨v.val / n, hr⟩)
      else
        decide ((⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
          absurd v.isLt (by simp [h0]))⟩ : Fin n) =
          T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T) ⟨v.val / n - m, by
            have := Nat.div_lt_of_lt_mul v.isLt; omega⟩))
  then (MvPolynomial.X ⟨v.val / n, Nat.div_lt_of_lt_mul v.isLt⟩ : MvPolynomial (Fin n) F)
  else 0

/-- Row-wise `t`-monomial specialization `csSpec F hk hm S T` in
`Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F)` pairing `S : SubsetCard n m` on rows `< m`
with `Tᶜ` on rows `≥ m`. -/
noncomputable def csSpec (F : Type*) [CommRing F] {k n m : Nat} (hk : 2 ≤ k) (hm : m ≤ n)
    (S T : SubsetCard n m) :
    Fin (n * n) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F) :=
  fun v => csSpecScalar F hm S T v • csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk

/-- Every word `w : List (Fin (n * n))` evaluated under `csSpec` splits into a scalar
`MvPolynomial` times the `csMatK` matrix product of row indices. -/
theorem csSpec_word_prod {F : Type*} [CommRing F] {k n m : Nat} (hk : 2 ≤ k) (hm : m ≤ n)
    (S T : SubsetCard n m) (w : List (Fin (n * n))) :
    (w.map (csSpec F hk hm S T)).prod =
      (w.map (csSpecScalar F hm S T)).prod •
      (w.map fun v => csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk).prod := by
  induction w with
  | nil => simp
  | cons v w ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      unfold csSpec
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- Indicator exponent vector on `Fin n` taking value `1` on predicate `P` and `0` elsewhere. -/
noncomputable def maskExp {n : Nat} (P : Fin n → Bool) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun r => if P r then 1 else 0

/-- Entry evaluation of `maskExp`. -/
@[simp] theorem maskExp_apply {n : Nat} (P : Fin n → Bool) (r : Fin n) :
    maskExp P r = if P r then 1 else 0 := by
  simp [maskExp]

/-- Monomial exponent vector of a list of row indices `Fin n`. -/
noncomputable def rowListExp {n : Nat} (rs : List (Fin n)) : Fin n →₀ Nat :=
  (rs.map fun r => Finsupp.single r 1).sum

/-- Product of `MvPolynomial.X r` along `rs` equals `MvPolynomial.monomial (rowListExp rs) 1`. -/
theorem prod_X_eq_monomial {F : Type*} [CommRing F] {n : Nat} (rs : List (Fin n)) :
    (rs.map fun r => (MvPolynomial.X r : MvPolynomial (Fin n) F)).prod =
      MvPolynomial.monomial (rowListExp rs) 1 := by
  induction rs with
  | nil => simp [rowListExp, MvPolynomial.monomial_zero']
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      unfold rowListExp
      rw [List.map_cons, List.sum_cons, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]

/-- Value of `(rowListExp rs) r` equals `rs.count r`. -/
theorem rowListExp_apply {n : Nat} (rs : List (Fin n)) (r : Fin n) :
    rowListExp rs r = rs.count r := by
  induction rs with
  | nil => simp [rowListExp]
  | cons a rs ih =>
      simp only [rowListExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
        Finsupp.single_apply, List.count_cons, beq_iff_eq]
      change (if a = r then 1 else 0) + rowListExp rs r = _
      rw [ih]
      split_ifs <;> omega

/-- If `rowListExp rs = maskExp P`, then every `r` with `P r = true` appears in `rs` and every
element of `rs` satisfies `P r = true`. -/
theorem mem_of_rowListExp_eq_maskExp {n : Nat} {rs : List (Fin n)} {P : Fin n → Bool}
    (h : rowListExp rs = maskExp P) :
    (∀ r : Fin n, P r = true → r ∈ rs) ∧ (∀ r ∈ rs, P r = true) := by
  have hcnt : ∀ r : Fin n, rs.count r = if P r = true then 1 else 0 := by
    intro r
    have := congrArg (fun f : Fin n →₀ Nat => f r) h
    simpa [rowListExp_apply, maskExp_apply] using this
  constructor
  · intro r hr
    have := hcnt r
    simp only [hr, ↓reduceIte] at this
    exact List.count_pos_iff.mp (by omega)
  · intro r hr
    have hpos : 0 < rs.count r := List.count_pos_iff.mpr hr
    have := hcnt r
    by_contra hfalse
    simp only [hfalse, ↓reduceIte] at this
    omega

/-- Splitting `maskExp (fun _ => true)` into `r < m` and `m ≤ r`. -/
theorem leftMask_add_rightMask (n m : Nat) :
    maskExp (fun r : Fin n => decide (r.val < m)) +
      maskExp (fun r : Fin n => decide (m ≤ r.val)) =
    maskExp (fun _ : Fin n => true) := by
  ext r
  simp only [Finsupp.add_apply, maskExp_apply]
  by_cases hr : r.val < m <;> simp [hr, show ¬ (m ≤ r.val) ↔ r.val < m by omega]

private lemma isHomogNCPoly_smul {F : Type*} [Semiring F] {n d : Nat}
    (c : F) {f : NCPoly F n} (hf : IsHomogNCPoly d f) : IsHomogNCPoly d (c • f) := by
  intro w hw
  rw [ncCoeff_smul] at hw
  exact hf w (fun h0 => hw (by rw [h0, mul_zero]))

private lemma isHomogNCPoly_mul {F : Type*} [Semiring F] {n d₁ d₂ : Nat}
    {f g : NCPoly F n} (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) :
    IsHomogNCPoly (d₁ + d₂) (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h1 : ncCoeff (w.take k.val) f ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have h2 : ncCoeff (w.drop k.val) g ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have hl1 := hf (w.take k.val) h1
  have hl2 := hg (w.drop k.val) h2
  have hk' : k.val ≤ w.length := Nat.lt_succ_iff.mp k.isLt
  rw [List.length_take, Nat.min_eq_left hk'] at hl1
  rw [List.length_drop] at hl2
  omega

/-- Any `NCABP F n d` decomposes at layer `m ≤ d` into `B.width m` bilinear terms
`prefixPoly * suffixPoly`, each homogeneous of degree `m` and `d - m`. -/
theorem ncabp_split_poly {F : Type*} [CommRing F] {n d : Nat} (B : NCABP F n d)
    (m : Nat) (hm : m ≤ d) :
    B.evalPoly =
      ∑ q : Fin (B.width ⟨m, Nat.lt_succ_of_le hm⟩),
        (∑ u : Fin m → Fin n, B.prefixVec m hm u q • ncMonomial (List.ofFn u) (1 : F)) *
        (∑ v : Fin (d - m) → Fin n, B.suffixVec m hm v q • ncMonomial (List.ofFn v) (1 : F)) := by
  apply eq_of_isHomog_of_ncCoeff_ofFn B.evalPoly_isHomog
  · apply isHomogNCPoly_sum
    intro q _
    have hadd : m + (d - m) = d := Nat.add_sub_of_le hm
    suffices h : IsHomogNCPoly (m + (d - m))
        ((∑ u : Fin m → Fin n, B.prefixVec m hm u q • ncMonomial (List.ofFn u) (1 : F)) *
          (∑ v : Fin (d - m) → Fin n, B.suffixVec m hm v q • ncMonomial (List.ofFn v) (1 : F))) by
      rwa [hadd] at h
    apply isHomogNCPoly_mul (d₁ := m) (d₂ := d - m)
    · apply isHomogNCPoly_sum; intro u _
      have := isHomogNCPoly_ncMonomial (List.ofFn u) (1 : F)
      exact isHomogNCPoly_smul (B.prefixVec m hm u q) (by simpa using this)
    · apply isHomogNCPoly_sum; intro v _
      have := isHomogNCPoly_ncMonomial (List.ofFn v) (1 : F)
      exact isHomogNCPoly_smul (B.suffixVec m hm v q) (by simpa using this)
  · intro w
    have hlen : m + (d - m) = d := Nat.add_sub_of_le hm
    let u : Fin m → Fin n := fun i => w ⟨i.val, by omega⟩
    let v : Fin (d - m) → Fin n := fun j => w ⟨m + j.val, by omega⟩
    have hw_eq : List.ofFn w = List.ofFn u ++ List.ofFn v := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, u, v]
        split_ifs with hi
        · rfl
        · congr 1; apply Fin.ext; dsimp; omega
    rw [hw_eq, B.ncCoeff_evalPoly_append m hm u v, ncCoeff_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [ncCoeff_sum, Finset.sum_eq_single u]
    · rw [ncCoeff_sum, Finset.sum_eq_single v]
      · simp [NCABP.prefixVec, NCABP.suffixVec, ncMonomial_mul_ncMonomial, mul_comm]
      · intro v' _ hv'
        have hne : List.ofFn u ++ List.ofFn v' ≠ List.ofFn u ++ List.ofFn v := by
          intro heq
          apply hv'
          funext j
          have := congrArg (fun l => l[m + j.val]?) heq
          simp only [List.getElem?_append_right (by simp : (List.ofFn u).length ≤ m + j.val),
            List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, j.isLt,
            ↓reduceDIte, Option.some.injEq] at this
          exact this
        simp [ncMonomial_mul_ncMonomial, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hu'
      rw [ncCoeff_sum]
      apply Finset.sum_eq_zero
      intro v' _
      have hne : List.ofFn u' ++ List.ofFn v' ≠ List.ofFn u ++ List.ofFn v := by
        intro heq
        apply hu'
        funext i
        have := congrArg (fun l => l[i.val]?) heq
        simp only [List.getElem?_append_left (by simp : i.val < (List.ofFn u').length),
          List.getElem?_append_left (by simp : i.val < (List.ofFn u).length),
          List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at this
        exact this
      simp [ncMonomial_mul_ncMonomial, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma permWord_div_n {n : Nat} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (permWord n σ r).val / n = r.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => absurd r.isLt (by simp [h0])
  simp only [permWord, matVarIdx]
  rw [mul_comm r.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt (σ r).isLt, add_zero]

private lemma permWord_mod_n {n : Nat} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (permWord n σ r).val % n = (σ r).val := by
  simp [permWord, matVarIdx, Nat.add_mod, Nat.mod_eq_of_lt (σ r).isLt]

private lemma csSpecScalar_permWord {F : Type*} [CommRing F] {n m : Nat} (hm : m ≤ n)
    (S T : SubsetCard n m) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    csSpecScalar F hm S T (permWord n σ r) =
      if (if hr : r.val < m then decide (σ r = S.1.orderEmbOfFin S.2 ⟨r.val, hr⟩)
          else decide (σ r = T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T) ⟨r.val - m, by omega⟩))
      then MvPolynomial.X r else 0 := by
  unfold csSpecScalar
  have hr_eq : (⟨(permWord n σ r).val / n,
      Nat.div_lt_of_lt_mul (permWord n σ r).isLt⟩ : Fin n) = r :=
    Fin.ext (permWord_div_n σ r)
  have hc_eq : (⟨(permWord n σ r).val % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => absurd r.isLt (by simp [h0]))⟩ : Fin n) =
      σ r :=
    Fin.ext (permWord_mod_n σ r)
  have hdiv : (permWord n σ r).val / n = r.val := permWord_div_n σ r
  congr 1
  · by_cases hr : r.val < m
    · have hr' : (permWord n σ r).val / n < m := hdiv ▸ hr
      simp only [hr, hr', ↓reduceDIte, hc_eq]
      have hfin : (⟨(permWord n σ r).val / n, hr'⟩ : Fin m) = ⟨r.val, hr⟩ := Fin.ext hdiv
      rw [hfin]
    · have hr' : ¬ ((permWord n σ r).val / n < m) := hdiv ▸ hr
      simp only [hr, hr', ↓reduceDIte, hc_eq]
      have hfin : (⟨(permWord n σ r).val / n - m, by
            have := Nat.div_lt_of_lt_mul (permWord n σ r).isLt; omega⟩ : Fin (n - m)) =
          ⟨r.val - m, by omega⟩ := Fin.ext (by dsimp; rw [hdiv])
      rw [hfin]
  · exact congrArg MvPolynomial.X hr_eq

/-- On `ncDet F n`, evaluating under `csSpec` and extracting the all-ones multilinear coefficient
at `(0, 1)` yields the diagonal invertible `±1` matrix `S = T`. -/
theorem cs_ncDet_coeff_allOne {F : Type} [CommRing F] {k n m : Nat} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (S T : SubsetCard n m) :
    ((ncEvalAlg (csSpec F hk hmn S T) (ncDet F n)) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
        (maskExp fun _ : Fin n => true) =
      if S = T then invWeight (-1 : F) (subsetCanonPerm hmn S) else 0 := by
  rw [← ncWeightPerm_neg_one, ncWeightPerm, map_sum]
  simp only [Matrix.sum_apply, ncEvalAlg_ncMonomial, Matrix.smul_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (invWeight (-1 : F) σ •
        ((List.ofFn (permWord n σ)).map (csSpec F hk hmn S T)).prod ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
          (maskExp fun _ : Fin n => true) =
      if σ = subsetCanonPerm hmn S ∧ S = T then invWeight (-1 : F) σ else 0 := by
    intro σ
    rw [csSpec_word_prod hk hmn S T (List.ofFn (permWord n σ))]
    have hprod_mat : ((List.ofFn (permWord n σ)).map fun v => csMatK F k m (v.val / n) hk).prod
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      have hmapp : (List.ofFn (permWord n σ)).map (fun v => csMatK F k m (v.val / n) hk) =
          (List.range n).map (fun r => csMatK F k m r hk) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
          have hi : i < n := by simpa using h2
          have hdiv : (permWord n σ ⟨i, hi⟩).val / n = i := permWord_div_n σ ⟨i, hi⟩
          rw [hdiv]
      rw [hmapp]
      exact csMatK_range_prod_01 hk hm1 hmn
    have hprod_mat_mv : ((List.ofFn (permWord n σ)).map
        fun v => csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk).prod
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      have hmapp : (List.ofFn (permWord n σ)).map
            (fun v => csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk) =
          (List.range n).map (fun r => csMatK (MvPolynomial (Fin n) F) k m r hk) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
          have hi : i < n := by simpa using h2
          have hdiv : (permWord n σ ⟨i, hi⟩).val / n = i := permWord_div_n σ ⟨i, hi⟩
          rw [hdiv]
      rw [hmapp]
      exact csMatK_range_prod_01 hk hm1 hmn
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_mat_mv, mul_one, invWeight_neg_one]
    by_cases hmatch : ∀ r : Fin n,
        (if hr : r.val < m then σ r = S.1.orderEmbOfFin S.2 ⟨r.val, hr⟩
         else σ r = T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T) ⟨r.val - m, by omega⟩)
    · have hS_eq_T : S = T := by
        apply Subtype.ext
        have hdisj : ∀ (x : Fin n), x ∈ S.1 → x ∈ T.1 := by
          intro x hxS
          have hxS' : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            rw [Finset.range_orderEmbOfFin S.1 S.2]; exact Finset.mem_coe.mpr hxS
          obtain ⟨i, hi⟩ := hxS'
          have hri := hmatch ⟨i.val, by omega⟩
          simp only [i.isLt, ↓reduceDIte] at hri
          by_contra hxnotT
          have hxTc : x ∈ T.1ᶜ := Finset.mem_compl.mpr hxnotT
          have hxTc' : x ∈ Set.range (T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T)) := by
            rw [Finset.range_orderEmbOfFin T.1ᶜ (compl_card_subsetCard T)]
            exact Finset.mem_coe.mpr hxTc
          obtain ⟨j, hj⟩ := hxTc'
          have hrj := hmatch ⟨m + j.val, by omega⟩
          have hnot : ¬ (m + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hrj
          have heq_idx : (⟨i.val, by omega⟩ : Fin n) = ⟨m + j.val, by omega⟩ :=
            σ.injective ((hri.trans hi |>.trans hj.symm).trans hrj.symm)
          have := congrArg Fin.val heq_idx
          dsimp at this; omega
        exact Finset.eq_of_subset_of_card_le hdisj (by rw [S.2, T.2])
      subst hS_eq_T
      have hsig : σ = subsetCanonPerm hmn S := Equiv.ext fun r => by
        have hr := hmatch r
        unfold subsetCanonPerm
        rw [Equiv.ofBijective_apply]
        split_ifs at hr ⊢ <;> exact hr
      have hprodX :
          ((List.ofFn (permWord n σ)).map (csSpecScalar F hmn S S)).prod =
          ((List.finRange n).map fun r => (MvPolynomial.X r : MvPolynomial (Fin n) F)).prod := by
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi : i < n := by simpa using h2
          simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange]
          rw [csSpecScalar_permWord]
          dsimp only [Fin.val_mk]
          by_cases hlt : i < m
          · have hm_i : σ ⟨i, hi⟩ = S.1.orderEmbOfFin S.2 ⟨i, hlt⟩ := by
              simpa [hlt] using hmatch ⟨i, hi⟩
            simp only [hlt, ↓reduceDIte, hm_i, decide_true, ↓reduceIte]
            exact congrArg MvPolynomial.X (Fin.ext rfl)
          · have hm_i : σ ⟨i, hi⟩ =
                S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S) ⟨i - m, by omega⟩ := by
              simpa [hlt] using hmatch ⟨i, hi⟩
            simp only [hlt, ↓reduceDIte, hm_i, decide_true, ↓reduceIte]
            exact congrArg MvPolynomial.X (Fin.ext rfl)
      rw [hprodX, prod_X_eq_monomial]
      have hexp : rowListExp (List.finRange n) = maskExp (fun _ : Fin n => true) := by
        ext r; simp [rowListExp_apply, maskExp_apply, List.count_finRange]
      rw [hexp]
      change (((Equiv.Perm.sign σ : ℤ) : F) •
        MvPolynomial.monomial (maskExp fun _ => true) (1 : F)).coeff (maskExp fun _ => true) = _
      simp [MvPolynomial.coeff_monomial, hsig]
    · push Not at hmatch
      rcases hmatch with ⟨r₀, hr₀⟩
      have hzero : ((List.ofFn (permWord n σ)).map (csSpecScalar F hmn S T)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨permWord n σ r₀, List.mem_ofFn.mpr ⟨r₀, rfl⟩, ?_⟩
        rw [csSpecScalar_permWord]
        split_ifs with hlt <;> simp_all
      rw [hzero, smul_zero, AddMonoidAlgebra.coeff_zero]
      have hne : ¬ (σ = subsetCanonPerm hmn S ∧ S = T) := by
        rintro ⟨rfl, rfl⟩
        apply hr₀
        split_ifs <;> simp [subsetCanonPerm, *]
      simp [hne]
  simp_rw [hterm]
  by_cases hST : S = T
  · subst hST
    simp only [and_true, ↓reduceIte]
    rw [Finset.sum_eq_single (subsetCanonPerm hmn S)]
    · simp [invWeight_neg_one]
    · intro σ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hST, and_false, ↓reduceIte, Finset.sum_const_zero]

private def wordRows {n : Nat} (w : FreeMonoid (Fin (n * n))) : List (Fin n) :=
  (FreeMonoid.toList w).map fun v => ⟨v.val / n, Nat.div_lt_of_lt_mul v.isLt⟩

open Classical in
/-- Support characterization for `ncEvalAlg (csSpec F hk hm S T) f`: every monomial in
entry `(p, q)` comes from a word `w` with matching `rowListExp` and nonzero `csSpecScalar`s. -/
private theorem csSpec_evalAlg_coeff_eq {F : Type} [CommRing F] {k n m : Nat}
    (hk : 2 ≤ k) (hm : m ≤ n) (S T : SubsetCard n m) (f : NCPoly F (n * n))
    (p q : Fin k) (e : Fin n →₀ Nat) :
    ((ncEvalAlg (csSpec F hk hm S T) f) p q).coeff e =
    ∑ w ∈ f.coeff.support,
      if rowListExp (wordRows w) = e ∧
          (∀ v ∈ FreeMonoid.toList w, csSpecScalar F hm S T v ≠ 0) then
        f.coeff w *
          (((FreeMonoid.toList w).map fun v => csMatK F k m (v.val / n) hk).prod p q)
      else 0 := by
  have hf := ncPoly_eq_sum_monomials f
  conv_lhs => rw [hf, map_sum]
  simp only [Matrix.sum_apply, ncEvalAlg_ncMonomial, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [csSpec_word_prod hk hm S T (FreeMonoid.toList w)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  let ws := FreeMonoid.toList w
  by_cases hhit : ∀ v ∈ ws, csSpecScalar F hm S T v ≠ 0
  · have hprodX : (ws.map (csSpecScalar F hm S T)).prod =
        MvPolynomial.monomial (rowListExp (wordRows w)) 1 := by
      rw [← prod_X_eq_monomial]
      congr 1
      unfold wordRows
      dsimp only [ws]
      rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      have hv0 := hhit v hv
      unfold csSpecScalar at hv0 ⊢
      split_ifs at hv0 ⊢ <;> first | rfl | exact absurd rfl hv0
    have hmat : ∀ (L : List Nat),
        (L.map fun r => csMatK (MvPolynomial (Fin n) F) k m r hk).prod =
          ((L.map fun r => csMatK F k m r hk).prod).map MvPolynomial.C := by
      intro L
      induction L with
      | nil => apply Matrix.ext; intro i j; simp [Matrix.one_apply]
      | cons r rs ih =>
          simp only [List.map_cons, List.prod_cons, ih]
          apply Matrix.ext; intro i j
          simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hr : csMatK (MvPolynomial (Fin n) F) k m r hk i t =
              MvPolynomial.C (csMatK F k m r hk i t) := by
            simp only [csMatK, Matrix.of_apply]; split_ifs <;> simp
          rw [hr]
    have hmat_entry : (ws.map fun v => csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk).prod p q =
        MvPolynomial.C ((ws.map fun v => csMatK F k m (v.val / n) hk).prod p q) := by
      have h := congrFun (congrFun (hmat (ws.map fun v => v.val / n)) p) q
      simpa only [List.map_map, Function.comp_def, Matrix.map_apply] using h
    have hconst : MvPolynomial.C (f.coeff w) * (MvPolynomial.monomial (rowListExp (wordRows w)) 1 *
        MvPolynomial.C ((ws.map fun v => csMatK F k m (v.val / n) hk).prod p q)) =
        MvPolynomial.monomial (rowListExp (wordRows w))
          (f.coeff w * (ws.map fun v => csMatK F k m (v.val / n) hk).prod p q) := by
      rw [show (MvPolynomial.C (f.coeff w) : MvPolynomial (Fin n) F) =
            MvPolynomial.monomial 0 (f.coeff w) from rfl,
          show (MvPolynomial.C ((ws.map fun v => csMatK F k m (v.val / n) hk).prod p q) :
            MvPolynomial (Fin n) F) =
            MvPolynomial.monomial 0 ((ws.map fun v => csMatK F k m (v.val / n) hk).prod p q) from rfl,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
          zero_add, add_zero, one_mul]
    change (MvPolynomial.C (f.coeff w) * ((ws.map (csSpecScalar F hm S T)).prod *
        ((ws.map fun (v : Fin (n * n)) =>
          csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk).prod p q))).coeff e = _
    rw [hprodX, hmat_entry, hconst, MvPolynomial.coeff_monomial]
    dsimp only [ws]
    by_cases hrow : rowListExp (wordRows w) = e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrow),
          ite_eq_left_of_eq_true _ _ (eq_true (And.intro hrow hhit))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrow),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hrow h.1)]
  · have hzero : (ws.map (csSpecScalar F hm S T)).prod = 0 := by
      have hex : ∃ v ∈ ws, csSpecScalar F hm S T v = 0 := by push Not at hhit; exact hhit
      rcases hex with ⟨v₀, hv₀, h0⟩
      exact List.prod_eq_zero (List.mem_map.mpr ⟨v₀, hv₀, h0⟩)
    change (MvPolynomial.C (f.coeff w) * ((ws.map (csSpecScalar F hm S T)).prod *
        ((ws.map fun (v : Fin (n * n)) =>
          csMatK (MvPolynomial (Fin n) F) k m (v.val / n) hk).prod p q))).coeff e = _
    have hfalse : ¬ (rowListExp (wordRows w) = e ∧
        ∀ v ∈ FreeMonoid.toList w, csSpecScalar F hm S T v ≠ 0) :=
      fun h => hhit h.2
    rw [hzero, zero_mul, mul_zero]
    have hc0 : (0 : MvPolynomial (Fin n) F).coeff e = 0 := by simp
    rw [hc0, ite_eq_right_of_eq_false _ _ (eq_false hfalse)]

/-- Layer-`m` Chien–Sinclair factor-rank bound for any `NCABP F (n * n) n` evaluating under
`csSpec` at `(0, 1)` (`1 ≤ m ≤ n`, `2 ≤ k`). -/
theorem cs_ncabp_factor_rank {F : Type} [Field F] {k n m : Nat} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (B : NCABP F (n * n) n) :
    PNP.HrubesWigdersonMatrixInvFormulaLB.HasFactorRankU
      (Matrix.of fun S T : SubsetCard n m =>
        ((ncEvalAlg (csSpec F hk hmn S T) B.evalPoly) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
          (maskExp fun _ : Fin n => true))
      (B.width ⟨m, Nat.lt_succ_of_le hmn⟩) := by
  let Lf : Fin (B.width ⟨m, Nat.lt_succ_of_le hmn⟩) → NCPoly F (n * n) := fun q =>
    ∑ u : Fin m → Fin (n * n), B.prefixVec m hmn u q • ncMonomial (List.ofFn u) 1
  let Rf : Fin (B.width ⟨m, Nat.lt_succ_of_le hmn⟩) → NCPoly F (n * n) := fun q =>
    ∑ v : Fin (n - m) → Fin (n * n), B.suffixVec m hmn v q • ncMonomial (List.ofFn v) 1
  have hLf_hom : ∀ q, IsHomogNCPoly m (Lf q) := by
    intro q; apply isHomogNCPoly_sum; intro u _
    have := isHomogNCPoly_ncMonomial (List.ofFn u) (1 : F)
    exact isHomogNCPoly_smul (B.prefixVec m hmn u q) (by simpa using this)
  have hRf_hom : ∀ q, IsHomogNCPoly (n - m) (Rf q) := by
    intro q; apply isHomogNCPoly_sum; intro v _
    have := isHomogNCPoly_ncMonomial (List.ofFn v) (1 : F)
    exact isHomogNCPoly_smul (B.suffixVec m hmn v q) (by simpa using this)
  let eAll : Fin n →₀ Nat := maskExp (fun _ : Fin n => true)
  let eL : Fin n →₀ Nat := maskExp (fun r : Fin n => decide (r.val < m))
  let eR : Fin n →₀ Nat := maskExp (fun r : Fin n => decide (m ≤ r.val))
  have heAll_eq : eL + eR = eAll := leftMask_add_rightMask n m
  have hL_ge_two : ∀ S T q (t : Fin k) (ht : 2 ≤ t.val) (e : Fin n →₀ Nat),
      ((ncEvalAlg (csSpec F hk hmn S T) (Lf q)) ⟨0, by omega⟩ t).coeff e = 0 := by
    intro S T q t ht e
    rw [csSpec_evalAlg_coeff_eq]
    apply Finset.sum_eq_zero; intro w hw
    split_ifs with hc
    · have hne_w : ncCoeff (FreeMonoid.toList w) (Lf q) ≠ 0 := by
        simpa [ncCoeff] using Finsupp.mem_support_iff.mp hw
      have hlen : (FreeMonoid.toList w).length = m := hLf_hom q (FreeMonoid.toList w) hne_w
      have hne : ((FreeMonoid.toList w).map fun v => v.val / n) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      have hz := csMatK_list_prod_zero_ge_two (F := F) (m := m) hk
        ((FreeMonoid.toList w).map fun v => v.val / n) ⟨0, by omega⟩ t (Or.inr ht) hne
      simp only [List.map_map, Function.comp_def] at hz
      rw [hz, mul_zero]
    · rfl
  have hL00_zero : ∀ S T q (e : Fin n →₀ Nat),
      (∀ r : Fin n, e r ≤ 1) →
      ((ncEvalAlg (csSpec F hk hmn S T) (Lf q)) ⟨0, by omega⟩ ⟨0, by omega⟩).coeff e = 0 := by
    intro S T q e he1
    rw [csSpec_evalAlg_coeff_eq]
    apply Finset.sum_eq_zero; intro w hw
    split_ifs with hc
    · have hne_w : ncCoeff (FreeMonoid.toList w) (Lf q) ≠ 0 := by
        simpa [ncCoeff] using Finsupp.mem_support_iff.mp hw
      have hlen : (FreeMonoid.toList w).length = m := hLf_hom q (FreeMonoid.toList w) hne_w
      by_cases hex : ∃ r ∈ (FreeMonoid.toList w).map (fun v => v.val / n), m ≤ r + 1
      · have hz := csMatK_list_prod_col0_zero (F := F) hk hex ⟨0, by omega⟩
        simp only [List.map_map, Function.comp_def] at hz
        rw [hz, mul_zero]
      · exfalso
        push Not at hex
        let rs : List (Fin n) := wordRows w
        have hmem_m1 : ∀ r ∈ rs, r.val + 1 < m := by
          intro r hr; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          exact hex _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hsub : rs.toFinset ⊆ Finset.univ.filter (fun r : Fin n => r.val + 1 < m) := by
          intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_m1 r (List.mem_toFinset.mp hr)⟩
        have hcard_lt : rs.toFinset.card ≤ m - 1 := by
          let emb : {r : Fin n // r.val + 1 < m} ↪ Fin (m - 1) :=
            ⟨fun r => ⟨r.1.val, by have := r.2; omega⟩, fun a b h => by
              have hv := congrArg (Fin.val : Fin (m - 1) → Nat) h
              exact Subtype.ext (Fin.ext hv)⟩
          calc rs.toFinset.card ≤ (Finset.univ.filter (fun r : Fin n => r.val + 1 < m)).card :=
                Finset.card_le_card hsub
            _ = Fintype.card {r : Fin n // r.val + 1 < m} := (Fintype.card_subtype _).symm
            _ ≤ Fintype.card (Fin (m - 1)) := Fintype.card_le_of_injective emb emb.injective
            _ = m - 1 := Fintype.card_fin _
        have hnot_nd : ¬ rs.Nodup := fun hnd => by
          have := List.toFinset_card_of_nodup hnd; have hlen_rs : rs.length = m := by simp [rs, wordRows, hlen]
          omega
        have hex_dup : ∃ r : Fin n, 2 ≤ rs.count r := by
          by_contra hno; push Not at hno
          exact hnot_nd (List.nodup_iff_count_le_one.mpr fun r => by have := hno r; omega)
        rcases hex_dup with ⟨r₀, hr₀⟩
        have he0 := congrArg (fun g : Fin n →₀ Nat => g r₀) hc.1
        rw [rowListExp_apply] at he0
        dsimp only [rs] at hr₀
        have := he1 r₀
        omega
    · rfl
  have hR11_mask : ∀ S T q (e : Fin n →₀ Nat),
      ((ncEvalAlg (csSpec F hk hmn S T) (Rf q)) ⟨1, by omega⟩ ⟨1, by omega⟩).coeff e ≠ 0 →
      (∀ r : Fin n, e r ≤ 1) → e = eR := by
    intro S T q e hne he1
    rw [csSpec_evalAlg_coeff_eq] at hne
    obtain ⟨w, hw, hif⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hif with hc
    · have hne_w : ncCoeff (FreeMonoid.toList w) (Rf q) ≠ 0 := by
        simpa [ncCoeff] using Finsupp.mem_support_iff.mp hw
      have hlen : (FreeMonoid.toList w).length = n - m := hRf_hom q (FreeMonoid.toList w) hne_w
      have hge : ∀ r ∈ (FreeMonoid.toList w).map (fun v => v.val / n), m ≤ r := by
        intro r hr
        by_contra hlt
        have hex : ∃ s ∈ (FreeMonoid.toList w).map (fun v => v.val / n), s < m := ⟨r, hr, by omega⟩
        have hz := csMatK_list_prod_row1_zero (F := F) hk hex ⟨1, by omega⟩
        simp only [List.map_map, Function.comp_def] at hz
        apply hif
        rw [hz, mul_zero]
      let rs : List (Fin n) := wordRows w
      have hrs_nd : rs.Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro r
        have := congrArg (fun g : Fin n →₀ Nat => g r) hc.1
        rw [rowListExp_apply] at this
        dsimp only [rs]
        have := he1 r; omega
      have hsub : rs.toFinset ⊆ Finset.univ.filter (fun r : Fin n => m ≤ r.val) := by
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge r.val (by
          obtain ⟨v, hv, hrv⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
          have := congrArg Fin.val hrv; dsimp at this; rw [← this]
          exact List.mem_map.mpr ⟨v, hv, rfl⟩)⟩
      have hcard_filt : (Finset.univ.filter (fun r : Fin n => m ≤ r.val)).card = n - m := by
        let emb : {r : Fin n // m ≤ r.val} ≃ Fin (n - m) :=
          { toFun := fun r => ⟨r.1.val - m, by have := r.2; omega⟩
            invFun := fun j => ⟨⟨m + j.val, by omega⟩, by dsimp; omega⟩
            left_inv := fun r => by apply Subtype.ext; apply Fin.ext; dsimp; have := r.2; omega
            right_inv := fun j => by apply Fin.ext; dsimp; omega }
        rw [← Fintype.card_subtype, Fintype.card_congr emb, Fintype.card_fin]
      have hcard_rs : rs.toFinset.card = n - m := by
        rw [List.toFinset_card_of_nodup hrs_nd]; simp [rs, wordRows, hlen]
      have heq_set : rs.toFinset = Finset.univ.filter (fun r : Fin n => m ≤ r.val) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_filt, hcard_rs])
      rw [← hc.1]
      ext r
      rw [rowListExp_apply, maskExp_apply]
      by_cases hr : m ≤ r.val
      · have hmem : r ∈ rs := List.mem_toFinset.mp (heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        have hc_ge1 : 1 ≤ rs.count r := List.count_pos_iff.mpr hmem
        have hc_le1 : rs.count r ≤ 1 := List.nodup_iff_count_le_one.mp hrs_nd r
        dsimp only [rs] at hc_ge1 hc_le1
        simp [hr]; omega
      · have hnot : r ∉ rs := fun hm' => by
          have := Finset.mem_filter.mp (heq_set ▸ List.mem_toFinset.mpr hm')
          exact hr this.2
        have h0 : (wordRows w).count r = 0 := List.count_eq_zero.mpr hnot
        simp [hr, h0]
    · contradiction
  let T₀ : SubsetCard n m :=
    ⟨(Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, by simp⟩
  let uFn : Fin (B.width ⟨m, Nat.lt_succ_of_le hmn⟩) → SubsetCard n m → F := fun q S =>
    ((ncEvalAlg (csSpec F hk hmn S T₀) (Lf q)) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff eL
  let vFn : Fin (B.width ⟨m, Nat.lt_succ_of_le hmn⟩) → SubsetCard n m → F := fun q T =>
    ((ncEvalAlg (csSpec F hk hmn T₀ T) (Rf q)) ⟨1, by omega⟩ ⟨1, by omega⟩).coeff eR
  have hL_indep : ∀ S T q,
      ((ncEvalAlg (csSpec F hk hmn S T) (Lf q)) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff eL =
      uFn q S := by
    intro S T q
    have hgen : ∀ T' : SubsetCard n m,
        ((ncEvalAlg (csSpec F hk hmn S T') (Lf q)) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff eL =
        ∑ w ∈ (Lf q).coeff.support,
          if rowListExp (wordRows w) = eL ∧ (∀ v ∈ FreeMonoid.toList w,
              ∃ hr : v.val / n < m,
                (⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
                  absurd v.isLt (by simp [h0]))⟩ : Fin n) =
                  S.1.orderEmbOfFin S.2 ⟨v.val / n, hr⟩) then
            (Lf q).coeff w *
              (((FreeMonoid.toList w).map fun v => csMatK F k m (v.val / n) hk).prod
                ⟨0, by omega⟩ ⟨1, by omega⟩)
          else 0 := by
      intro T'
      rw [csSpec_evalAlg_coeff_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcond : (rowListExp (wordRows w) = eL ∧
            ∀ v ∈ FreeMonoid.toList w, csSpecScalar F hmn S T' v ≠ 0) ↔
          (rowListExp (wordRows w) = eL ∧
            ∀ v ∈ FreeMonoid.toList w,
              ∃ hr : v.val / n < m,
                (⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
                  absurd v.isLt (by simp [h0]))⟩ : Fin n) =
                  S.1.orderEmbOfFin S.2 ⟨v.val / n, hr⟩) := by
        constructor
        · rintro ⟨hexp, hh⟩
          refine ⟨hexp, fun v hv => ?_⟩
          have hr_lt : v.val / n < m := by
            have := (mem_of_rowListExp_eq_maskExp hexp).2 ⟨v.val / n, Nat.div_lt_of_lt_mul v.isLt⟩
              (List.mem_map.mpr ⟨v, hv, rfl⟩)
            simpa using this
          have hh0 := hh v hv
          unfold csSpecScalar at hh0
          simp only [hr_lt, ↓reduceDIte] at hh0
          split_ifs at hh0 with hd
          · exact ⟨hr_lt, decide_eq_true_eq.mp hd⟩
          · exact absurd rfl hh0
        · rintro ⟨hexp, hh⟩
          refine ⟨hexp, fun v hv => ?_⟩
          obtain ⟨hr_lt, hc⟩ := hh v hv
          unfold csSpecScalar
          simp [hr_lt, hc, MvPolynomial.X_ne_zero]
      simp_rw [hcond]
    exact (hgen T).trans (hgen T₀).symm
  have hR_indep : ∀ S T q,
      ((ncEvalAlg (csSpec F hk hmn S T) (Rf q)) ⟨1, by omega⟩ ⟨1, by omega⟩).coeff eR =
      vFn q T := by
    intro S T q
    have hgen : ∀ S' : SubsetCard n m,
        ((ncEvalAlg (csSpec F hk hmn S' T) (Rf q)) ⟨1, by omega⟩ ⟨1, by omega⟩).coeff eR =
        ∑ w ∈ (Rf q).coeff.support,
          if rowListExp (wordRows w) = eR ∧ (∀ v ∈ FreeMonoid.toList w,
              ∃ hr : m ≤ v.val / n,
                (⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
                  absurd v.isLt (by simp [h0]))⟩ : Fin n) =
                  T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T) ⟨v.val / n - m, by
                    have := Nat.div_lt_of_lt_mul v.isLt; omega⟩) then
            (Rf q).coeff w *
              (((FreeMonoid.toList w).map fun v => csMatK F k m (v.val / n) hk).prod
                ⟨1, by omega⟩ ⟨1, by omega⟩)
          else 0 := by
      intro S'
      rw [csSpec_evalAlg_coeff_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcond : (rowListExp (wordRows w) = eR ∧
            ∀ v ∈ FreeMonoid.toList w, csSpecScalar F hmn S' T v ≠ 0) ↔
          (rowListExp (wordRows w) = eR ∧
            ∀ v ∈ FreeMonoid.toList w,
              ∃ hr : m ≤ v.val / n,
                (⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
                  absurd v.isLt (by simp [h0]))⟩ : Fin n) =
                  T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T) ⟨v.val / n - m, by
                    have := Nat.div_lt_of_lt_mul v.isLt; omega⟩) := by
        constructor
        · rintro ⟨hexp, hh⟩
          refine ⟨hexp, fun v hv => ?_⟩
          have hr_ge : m ≤ v.val / n := by
            have := (mem_of_rowListExp_eq_maskExp hexp).2 ⟨v.val / n, Nat.div_lt_of_lt_mul v.isLt⟩
              (List.mem_map.mpr ⟨v, hv, rfl⟩)
            simpa using this
          have hh0 := hh v hv
          unfold csSpecScalar at hh0
          simp only [show ¬ (v.val / n < m) by omega, ↓reduceDIte] at hh0
          split_ifs at hh0 with hd
          · exact ⟨hr_ge, decide_eq_true_eq.mp hd⟩
          · exact absurd rfl hh0
        · rintro ⟨hexp, hh⟩
          refine ⟨hexp, fun v hv => ?_⟩
          obtain ⟨hr_ge, hc⟩ := hh v hv
          have hr_nlt : ¬ (v.val / n < m) := by omega
          unfold csSpecScalar
          simp [hr_nlt, hc, MvPolynomial.X_ne_zero]
      simp_rw [hcond]
    exact (hgen S).trans (hgen T₀).symm
  refine ⟨uFn, vFn, ?_⟩
  ext S T
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hsplit := congrArg (ncEvalAlg (csSpec F hk hmn S T)) (ncabp_split_poly B m hmn)
  rw [hsplit, map_sum]
  simp only [Matrix.sum_apply, map_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (eL, eR)]
    · rw [hL_indep S T q, hR_indep S T q]
    · rintro ⟨a, b⟩ hab hne
      have he_le : ∀ r : Fin n, a r ≤ 1 ∧ b r ≤ 1 := by
        intro r
        have hsum := congrArg (fun g : Fin n →₀ Nat => g r) (Finset.mem_antidiagonal.mp hab)
        dsimp only at hsum
        have he1 : eAll r = 1 := by simp [eAll, maskExp_apply]
        rw [Finsupp.add_apply, he1] at hsum
        omega
      by_cases hb0 :
          ((ncEvalAlg (csSpec F hk hmn S T) (Rf q)) ⟨1, by omega⟩ ⟨1, by omega⟩).coeff b = 0
      · rw [hb0, mul_zero]
      · have hbeq : b = eR := hR11_mask S T q b hb0 (fun r => (he_le r).2)
        have haeq : a = eL := by
          have hsum : a + b = eAll := Finset.mem_antidiagonal.mp hab
          rw [hbeq, ← heAll_eq] at hsum
          exact add_right_cancel hsum
        exact absurd (Prod.ext haeq hbeq) hne
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_antidiagonal.mpr heAll_eq
  · intro t _ ht
    by_cases ht0 : t = ⟨0, by omega⟩
    · subst ht0
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have ha_le : ∀ r : Fin n, a r ≤ 1 := fun r => by
        have hsum := congrArg (fun g : Fin n →₀ Nat => g r) (Finset.mem_antidiagonal.mp hab)
        dsimp only at hsum
        have he1 : eAll r = 1 := by simp [eAll, maskExp_apply]
        rw [Finsupp.add_apply, he1] at hsum
        omega
      rw [hL00_zero S T q a ha_le, zero_mul]
    · have ht_ge2 : 2 ≤ t.val := by
        have h0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
        have h1 : t.val ≠ 1 := fun h => ht (Fin.ext h)
        omega
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ _
      rw [hL_ge_two S T q t ht_ge2 a, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Layer-`m` rank lower bound `Nat.choose n m ≤ B.width m` (`1 ≤ m ≤ n`) for any `NCABP` computing
`ncDet F n` modulo `Id(M_k)` (`k ≥ 2`) over **every** field `F`. -/
theorem chienSinclair_mk_width_ge {F : Type} [Field F] {k n m : Nat} (hk : 2 ≤ k)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {f : NCPoly F (n * n)}
    (heq : ModMatPIEquiv F k f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    Nat.choose n m ≤ B.width ⟨m, Nat.lt_succ_of_le hmn⟩ := by
  let Mdet : Matrix (SubsetCard n m) (SubsetCard n m) F := Matrix.of fun S T =>
    ((ncEvalAlg (csSpec F hk hmn S T) (ncDet F n)) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
      (maskExp fun _ : Fin n => true)
  let Mabp : Matrix (SubsetCard n m) (SubsetCard n m) F := Matrix.of fun S T =>
    ((ncEvalAlg (csSpec F hk hmn S T) B.evalPoly) ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
      (maskExp fun _ : Fin n => true)
  have hM_eq : Mabp = Mdet := by
    ext S T
    simp only [Mabp, Mdet, Matrix.of_apply]
    have hpi := heq (MvPolynomial (Fin n) F) (csSpec F hk hmn S T)
    rw [ncEvalAlg_ncMapCoeffs_eq, ncEvalAlg_ncMapCoeffs_eq, ← hB] at hpi
    exact congrArg (fun M => (M ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
      (maskExp fun _ : Fin n => true)) hpi
  have hMdet_sq : Mdet * Mdet = 1 := by
    ext S T
    rw [Matrix.mul_apply]
    have hdiag : ∀ A B : SubsetCard n m,
        Mdet A B = if A = B then invWeight (-1 : F) (subsetCanonPerm hmn A) else 0 :=
      fun A B => cs_ncDet_coeff_allOne hk hm1 hmn A B
    simp_rw [hdiag]
    rw [Finset.sum_eq_single S]
    · by_cases hST : S = T
      · subst hST; simp [invWeight_mul_self (by ring : (-1 : F) * (-1 : F) = 1)]
      · simp [hST]
    · intro U _ hUS
      simp [Ne.symm hUS]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrank_det : Nat.choose n m ≤ Mdet.rank := by
    calc Nat.choose n m
        = Fintype.card (SubsetCard n m) := (card_subsetCard n m).symm
      _ = (1 : Matrix (SubsetCard n m) (SubsetCard n m) F).rank := (Matrix.rank_one).symm
      _ = (Mdet * Mdet).rank := by rw [hMdet_sq]
      _ ≤ Mdet.rank := Matrix.rank_mul_le_left Mdet Mdet
  have hrank_abp := PNP.HrubesWigdersonMatrixInvFormulaLB.rank_le_of_hasFactorRankU
    (cs_ncabp_factor_rank hk hm1 hmn B)
  change Mabp.rank ≤ B.width ⟨m, Nat.lt_succ_of_le hmn⟩ at hrank_abp
  rw [hM_eq] at hrank_abp
  exact hrank_det.trans hrank_abp

/-- Layer-`0` width lower bound `1 ≤ B.width 0` for any `NCABP` computing `ncDet F n` modulo
`Id(M_k)` (`k ≥ 2`, `1 ≤ n`). -/
theorem chienSinclair_mk_width0_pos {F : Type} [Field F] {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {f : NCPoly F (n * n)}
    (heq : ModMatPIEquiv F k f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    1 ≤ B.width ⟨0, Nat.zero_lt_succ n⟩ := by
  by_contra h0
  have hw0 : B.width ⟨0, Nat.zero_lt_succ n⟩ = 0 := by omega
  have hzero : B.evalPoly = 0 := by
    apply eq_of_isHomog_of_ncCoeff_ofFn B.evalPoly_isHomog (isHomogNCPoly_zero n)
    intro w
    have hcoeff := B.ncCoeff_evalPoly_append 0 (Nat.zero_le n) Fin.elim0
      (fun j => w (Fin.cast (Nat.sub_zero n) j))
    have hlist : List.ofFn w = List.ofFn (Fin.elim0 : Fin 0 → Fin (n * n)) ++
        List.ofFn (fun j : Fin (n - 0) => w (Fin.cast (Nat.sub_zero n) j)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hlist, hcoeff]
    have hEmpty : IsEmpty (Fin (B.width ⟨0, Nat.zero_lt_succ n⟩)) :=
      ⟨fun q => by have hq := q.isLt; omega⟩
    unfold dotProduct
    exact Finset.sum_eq_zero fun q _ => hEmpty.elim q
  let i0 : Fin n := ⟨0, hn⟩
  let S0 : SubsetCard n 1 := ⟨{i0}, by simp⟩
  have hpi := heq (MvPolynomial (Fin n) F) (csSpec F hk hn S0 S0)
  rw [ncEvalAlg_ncMapCoeffs_eq, ncEvalAlg_ncMapCoeffs_eq, ← hB, hzero, map_zero] at hpi
  have hc := congrArg (fun M => (M ⟨0, by omega⟩ ⟨1, by omega⟩).coeff
    (maskExp fun _ : Fin n => true)) hpi
  simp only [Matrix.zero_apply, AddMonoidAlgebra.coeff_zero,
    cs_ncDet_coeff_allOne hk (le_refl 1) hn S0 S0, ↓reduceIte, invWeight_neg_one] at hc
  rcases Int.units_eq_one_or (Equiv.Perm.sign (subsetCanonPerm hn S0)) with hs | hs
  · simp [hs] at hc
  · simp [hs] at hc

/-- **Chien–Sinclair Exponential `NCABP` Lower Bound over `M_k(F)` (`k ≥ 2`) (`chienSinclair_mk_abp_lb`):**
Over **every** field `F`, for every `k ≥ 2` and `n ≥ 1`, any `NCABP F (n * n) n` computing
a polynomial `f ≡ ncDet F n (mod Id(M_k))` requires total size `≥ 2 ^ n`. -/
theorem chienSinclair_mk_abp_lb {F : Type} [Field F] {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {f : NCPoly F (n * n)}
    (heq : ModMatPIEquiv F k f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize := by
  have hlayer : ∀ m : Fin (n + 1), Nat.choose n m.val ≤ B.width m := by
    intro m
    cases hm : m.val with
    | zero =>
        have hmeq : m = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hm
        rw [hmeq, Nat.choose_zero_right]
        exact chienSinclair_mk_width0_pos hk hn heq B hB
    | succ r =>
        have hmeq : m = ⟨r + 1, by omega⟩ := Fin.ext hm
        rw [hmeq]
        exact chienSinclair_mk_width_ge hk (by omega) (by have := m.isLt; omega) heq B hB
  calc 2 ^ n
      = ∑ m ∈ Finset.range (n + 1), Nat.choose n m := (Nat.sum_range_choose n).symm
    _ = ∑ m : Fin (n + 1), Nat.choose n m.val :=
        (Fin.sum_univ_eq_sum_range (fun m => Nat.choose n m) (n + 1)).symm
    _ ≤ ∑ m : Fin (n + 1), B.width m := Finset.sum_le_sum fun m _ => hlayer m
    _ = B.totalSize := rfl

/-- **Chien–Sinclair Exponential `NCFormula` Lower Bound over `M_k(F)` (`k ≥ 2`) (`chienSinclair_mk_formula_lb`):**
Over **every** field `F`, for every `k ≥ 2` and `n ≥ 1`, any non-commutative algebraic formula
`φ : NCFormula F (n * n)` whose degree-`n` part computes `ncDet F n` modulo `Id(M_k)` satisfies
`2 ^ n ≤ (n + 1) * (φ.size + 1)` (and `2 ^ n ≤ (n + 1) * φ.size` when `φ.eval` is homogeneous). -/
theorem chienSinclair_mk_formula_lb {F : Type} [Field F] {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (φ : NCFormula F (n * n))
    (heq : ModMatPIEquiv F k (homogPart n φ.eval) (ncDet F n)) :
    2 ^ n ≤ (n + 1) * (φ.size + 1) ∧
    (IsHomogNCPoly n φ.eval → 2 ^ n ≤ (n + 1) * φ.size) := by
  constructor
  · obtain ⟨B, hB, hsz⟩ := ncFormula_to_ncABP φ n
    exact (chienSinclair_mk_abp_lb hk hn heq B hB).trans hsz
  · intro hhom
    obtain ⟨B, hB, hsz⟩ := ncFormula_to_ncABP_of_isHomog φ rfl hhom
    have heq' : ModMatPIEquiv F k φ.eval (ncDet F n) := by
      rwa [homogPart_eq_self_of_isHomog hhom] at heq
    exact (chienSinclair_mk_abp_lb hk hn heq' B hB).trans hsz

/-- **Infinite-Field Pointwise Chien–Sinclair Theorem (`chienSinclair_mk_abp_lb_of_infinite`):**
Over any `[Field F] [Infinite F]`, agreeing with `ncDet F n` at **point evaluations in `M_k(F)`**
(`k ≥ 2`, `n ≥ 1`) already forces `2 ^ n ≤ B.totalSize` and `2 ^ n ≤ (n + 1) * (φ.size + 1)`. -/
theorem chienSinclair_mk_abp_lb_of_infinite {F : Type} [Field F] [Infinite F] {k n : Nat}
    (hk : 2 ≤ k) (hn : 1 ≤ n) {f : NCPoly F (n * n)}
    (hpt : ModMatPointwise F k f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize :=
  chienSinclair_mk_abp_lb hk hn (modMatPointwise_implies_modPIEquiv_of_infinite k hpt) B hB

/-! ## Section 4: Quaternions, Clifford Algebras, and Finite-Group Algebras `F[G]` -/

/-- Surjective transfer: if an `F`-algebra family `Alg` admits an `R`-algebra surjection onto
`Matrix (Fin k) (Fin k) R` (`k ≥ 2`) for every commutative `F`-algebra `R`, then `ModPIEquiv Alg`
implies `2 ^ n ≤ B.totalSize`. -/
theorem chienSinclair_surjective_transfer {F : Type} [Field F] (Alg : FAlgFamily F)
    {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hsurj : ∀ (R : Type) [CommRing R] [Algebra F R],
      letI := Alg.instRing R
      letI := Alg.instAlg R
      ∃ ψ : Alg.obj R →ₐ[R] Matrix (Fin k) (Fin k) R, Function.Surjective ψ)
    {f : NCPoly F (n * n)} (heq : ModPIEquiv Alg f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize := by
  refine chienSinclair_mk_abp_lb hk hn ?_ B hB
  intro R _ _ A
  let := Alg.instRing R
  let := Alg.instAlg R
  obtain ⟨ψ, hψ⟩ := hsurj R
  choose pre hpre using hψ
  have hA := heq R (fun i => pre (A i))
  have hmap := congrArg ψ hA
  rw [ncEvalAlg_map, ncEvalAlg_map] at hmap
  simpa [hpre] using hmap

/-- Commutative quadratic extension `QuadExt R a = R × R` (`x + y ω` with `ω² = a`), used to
embed general quaternion algebras `ℍ[R, a, 0, b]` into `2 × 2` matrices. -/
@[ext]
structure QuadExt (R : Type*) (a : R) where
  -- Scalar part.
  re : R
  -- Coefficient of `ω` (`ω² = a`).
  im : R
  deriving DecidableEq, Repr

namespace QuadExt

section Ring

variable {R : Type*} [CommRing R] {a : R}

/-- Zero element of `QuadExt R a`. -/
def zero : QuadExt R a := ⟨0, 0⟩
/-- Multiplicative identity of `QuadExt R a`. -/
def one : QuadExt R a := ⟨1, 0⟩
/-- Addition in `QuadExt R a`. -/
def add (x y : QuadExt R a) : QuadExt R a := ⟨x.re + y.re, x.im + y.im⟩
/-- Negation in `QuadExt R a`. -/
def neg (x : QuadExt R a) : QuadExt R a := ⟨-x.re, -x.im⟩
/-- Subtraction in `QuadExt R a`. -/
def sub (x y : QuadExt R a) : QuadExt R a := ⟨x.re - y.re, x.im - y.im⟩
/-- Multiplication in `QuadExt R a` (`ω² = a`). -/
def mul (x y : QuadExt R a) : QuadExt R a :=
  ⟨x.re * y.re + a * x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Zero (QuadExt R a) := ⟨zero⟩
instance : One (QuadExt R a) := ⟨one⟩
instance : Add (QuadExt R a) := ⟨add⟩
instance : Neg (QuadExt R a) := ⟨neg⟩
instance : Sub (QuadExt R a) := ⟨sub⟩
instance : Mul (QuadExt R a) := ⟨mul⟩

@[simp] private lemma zero_re : (0 : QuadExt R a).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadExt R a).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadExt R a).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadExt R a).im = 0 := rfl
@[simp] private lemma add_re (x y : QuadExt R a) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : QuadExt R a) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : QuadExt R a) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : QuadExt R a) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : QuadExt R a) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : QuadExt R a) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : QuadExt R a) :
    (x * y).re = x.re * y.re + a * x.im * y.im := rfl
@[simp] private lemma mul_im (x y : QuadExt R a) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : NatCast (QuadExt R a) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadExt R a) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] private lemma natCast_re (n : ℕ) : (n : QuadExt R a).re = n := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : QuadExt R a).im = 0 := rfl
@[simp] private lemma intCast_re (z : ℤ) : (z : QuadExt R a).re = z := rfl
@[simp] private lemma intCast_im (z : ℤ) : (z : QuadExt R a).im = 0 := rfl

instance instCommRing : CommRing (QuadExt R a) where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast n := ⟨n, 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp [Nat.cast_succ]
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  npow := npowRec
  mul_comm x y := by ext <;> simp <;> ring

/-- Canonical ring embedding `R →+* QuadExt R a`. -/
def ofRingHom : R →+* QuadExt R a where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp] private lemma ofRingHom_re (r : R) : (ofRingHom (a := a) r).re = r := rfl
@[simp] private lemma ofRingHom_im (r : R) : (ofRingHom (a := a) r).im = 0 := rfl

instance instAlgebra : Algebra R (QuadExt R a) :=
  RingHom.toAlgebra ofRingHom

@[simp] private lemma algebraMap_def (r : R) :
    algebraMap R (QuadExt R a) r = ofRingHom r := rfl
@[simp] private lemma algebraMap_re (r : R) :
    (algebraMap R (QuadExt R a) r).re = r := rfl
@[simp] private lemma algebraMap_im (r : R) :
    (algebraMap R (QuadExt R a) r).im = 0 := rfl

/-- `ofRingHom` is injective over every commutative ring `R`. -/
theorem ofRingHom_injective : Function.Injective (ofRingHom (R := R) (a := a)) := by
  intro x y h; exact congrArg QuadExt.re h

end Ring

end QuadExt

/-- Embed any quaternion algebra `ℍ[R, a, 0, b]` into `Matrix (Fin 2) (Fin 2) (QuadExt R a)`. -/
def quaternionToMat2Quad {R : Type*} [CommRing R] (a b : R) :
    ℍ[R, a, 0, b] →ₐ[R] Matrix (Fin 2) (Fin 2) (QuadExt R a) where
  toFun q :=
    !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
       ⟨b * q.imJ, -b * q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)
  map_mul' x y := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · apply QuadExt.ext <;>
      · simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  map_zero' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)
  map_add' x y := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> (simp; try ring))
  commutes' r := by
    apply Matrix.ext; intro i j
    rw [QuaternionAlgebra.algebraMap_eq,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) (QuadExt R a)) r,
      Matrix.smul_apply, Matrix.one_apply, Algebra.smul_def]
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)

/-- `quaternionToMat2Quad` is injective over every commutative ring `R` and parameters `a, b`. -/
theorem quaternionToMat2Quad_injective {R : Type*} [CommRing R] (a b : R) :
    Function.Injective (quaternionToMat2Quad a b) := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [quaternionToMat2Quad, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  ext
  · exact congrArg QuadExt.re h00
  · exact congrArg QuadExt.im h00
  · exact congrArg QuadExt.re h01
  · exact congrArg QuadExt.im h01

/-- **Quaternion Amitsur–Levitzki PI Theorem (`quaternion_satisfies_stdPoly4`):**
Every quaternion algebra `ℍ[R, a, 0, b]` over **every** commutative ring `R` satisfies the
degree-`4` standard polynomial identity `stdPoly R 4 = 0`. -/
theorem quaternion_satisfies_stdPoly4 (R : Type*) [CommRing R] (a b : R) :
    IsPIOf R ℍ[R, a, 0, b] (stdPoly R 4) := by
  intro q
  apply quaternionToMat2Quad_injective a b
  rw [map_zero, ncEvalAlg_map]
  have hstd_map : ncMapCoeffs (algebraMap R (QuadExt R a)) (stdPoly R 4) =
      stdPoly (QuadExt R a) 4 := by
    apply ncCoeff_ext; intro w
    simp only [stdPoly, ncCoeff_ncMapCoeffs, ncCoeff_sum, ncCoeff_smul, ncCoeff_ncMonomial,
      mul_ite, mul_one, mul_zero, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [← ncEvalAlg_ncMapCoeffs_eq (F := R) (R := QuadExt R a), hstd_map,
    ncEvalAlg_matrix_eq_ncEvalMatrix]
  exact stdPoly_four_evalMatrix_two_eq_zero (R := QuadExt R a)
    (fun i => quaternionToMat2Quad a b (q i))

/-- Explicit `R`-algebra isomorphism `ℍ[R, 1, 0, 1] →ₐ[R] M_2(R)` for split quaternions,
surjective whenever `IsUnit (2 : R)`. -/
def splitQuatToMat2 {R : Type*} [CommRing R] : ℍ[R, 1, 0, 1] →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun q := !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
  map_one' := by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  map_zero' := by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    apply Matrix.ext; intro i j
    rw [Algebra.algebraMap_eq_smul_one (A := ℍ[R, 1, 0, 1]) r,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) R) r,
      Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp

/-- `splitQuatToMat2` is surjective whenever `IsUnit (2 : R)` (e.g. any field of char `≠ 2`). -/
theorem splitQuatToMat2_surjective {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    Function.Surjective (splitQuatToMat2 (R := R)) := by
  obtain ⟨u, hu⟩ := h2
  let inv2 : R := u.inv
  have h2i : (2 : R) * inv2 = 1 := hu ▸ u.val_inv
  intro M
  refine ⟨⟨inv2 * (M 0 0 + M 1 1), inv2 * (M 0 0 - M 1 1),
    inv2 * (M 0 1 + M 1 0), inv2 * (M 0 1 - M 1 0)⟩, ?_⟩
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [splitQuatToMat2, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply]
  · change inv2 * (M 0 0 + M 1 1) + inv2 * (M 0 0 - M 1 1) = M 0 0
    calc inv2 * (M 0 0 + M 1 1) + inv2 * (M 0 0 - M 1 1)
        = (2 : R) * inv2 * M 0 0 := by ring
      _ = M 0 0 := by rw [h2i, one_mul]
  · change inv2 * (M 0 1 + M 1 0) + inv2 * (M 0 1 - M 1 0) = M 0 1
    calc inv2 * (M 0 1 + M 1 0) + inv2 * (M 0 1 - M 1 0)
        = (2 : R) * inv2 * M 0 1 := by ring
      _ = M 0 1 := by rw [h2i, one_mul]
  · change inv2 * (M 0 1 + M 1 0) - inv2 * (M 0 1 - M 1 0) = M 1 0
    calc inv2 * (M 0 1 + M 1 0) - inv2 * (M 0 1 - M 1 0)
        = (2 : R) * inv2 * M 1 0 := by ring
      _ = M 1 0 := by rw [h2i, one_mul]
  · change inv2 * (M 0 0 + M 1 1) - inv2 * (M 0 0 - M 1 1) = M 1 1
    calc inv2 * (M 0 0 + M 1 1) - inv2 * (M 0 0 - M 1 1)
        = (2 : R) * inv2 * M 1 1 := by ring
      _ = M 1 1 := by rw [h2i, one_mul]

/-- Lifting `ℍ[R, a, 0, b]` to `M_2(QuadExt R a)` as a `QuadExt R a`-algebra homomorphism
from `ℍ[QuadExt R a, (a, 0), 0, (b, 0)]`, surjective whenever `IsUnit (2 * a * b)`. -/
def quatQuadToMat2 {R : Type*} [CommRing R] (a b : R) :
    ℍ[QuadExt R a, QuadExt.ofRingHom a, 0, QuadExt.ofRingHom b] →ₐ[QuadExt R a]
      Matrix (Fin 2) (Fin 2) (QuadExt R a) where
  toFun q :=
    let ω : QuadExt R a := ⟨0, 1⟩
    !![q.re + ω * q.imI, q.imJ + ω * q.imK;
       QuadExt.ofRingHom b * q.imJ - QuadExt.ofRingHom b * ω * q.imK, q.re - ω * q.imI]
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)
  map_mul' x y := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · apply QuadExt.ext <;>
      · simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  map_zero' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)
  map_add' x y := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> (simp; try ring))
  commutes' r := by
    apply Matrix.ext; intro i j
    rw [QuaternionAlgebra.algebraMap_eq,
      Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) (QuadExt R a)) r,
      Matrix.smul_apply, Matrix.one_apply, Algebra.smul_def]
    fin_cases i <;> fin_cases j <;> (apply QuadExt.ext <;> simp)

/-- `quatQuadToMat2 a b` is surjective onto `M_2(QuadExt R a)` whenever `2 * a * b` is a unit. -/
theorem quatQuadToMat2_surjective {R : Type*} [CommRing R] {a b : R}
    (h2ab : IsUnit (2 * a * b)) :
    Function.Surjective (quatQuadToMat2 (R := R) a b) := by
  have h2 : IsUnit (2 : QuadExt R a) := by
    obtain ⟨u, hu⟩ := h2ab
    have hu_inv : (2 : R) * (a * b * u.inv) = 1 := by
      calc (2 : R) * (a * b * u.inv) = (2 * a * b) * u.inv := by ring
        _ = u * u.inv := by rw [hu]
        _ = 1 := u.val_inv
    have h2l : (2 : QuadExt R a) * QuadExt.ofRingHom (a * b * u.inv) = 1 := by
      have h := congrArg (QuadExt.ofRingHom (R := R) (a := a)) hu_inv
      simpa only [map_mul, map_ofNat, map_one] using h
    exact ⟨⟨2, QuadExt.ofRingHom (a * b * u.inv), h2l,
      mul_comm (2 : QuadExt R a) _ ▸ h2l⟩, rfl⟩
  have ha : IsUnit (QuadExt.ofRingHom a : QuadExt R a) := by
    obtain ⟨u, hu⟩ := h2ab
    have hau : a * (2 * b * u.inv) = 1 := by
      calc a * (2 * b * u.inv) = (2 * a * b) * u.inv := by ring
        _ = u * u.inv := by rw [hu]
        _ = 1 := u.val_inv
    exact ⟨⟨QuadExt.ofRingHom a, QuadExt.ofRingHom (2 * b * u.inv),
      by rw [← map_mul, hau, map_one],
      by rw [← map_mul, mul_comm _ a, hau, map_one]⟩, rfl⟩
  have hb : IsUnit (QuadExt.ofRingHom b : QuadExt R a) := by
    obtain ⟨u, hu⟩ := h2ab
    have hbu : b * (2 * a * u.inv) = 1 := by
      calc b * (2 * a * u.inv) = (2 * a * b) * u.inv := by ring
        _ = u * u.inv := by rw [hu]
        _ = 1 := u.val_inv
    exact ⟨⟨QuadExt.ofRingHom b, QuadExt.ofRingHom (2 * a * u.inv),
      by rw [← map_mul, hbu, map_one],
      by rw [← map_mul, mul_comm _ b, hbu, map_one]⟩, rfl⟩
  have hω : IsUnit (⟨0, 1⟩ : QuadExt R a) := by
    obtain ⟨ua, hua⟩ := ha
    refine ⟨⟨⟨0, 1⟩, ⟨0, 1⟩ * ua.inv, ?_, ?_⟩, rfl⟩
    · have hω2 : (⟨0, 1⟩ : QuadExt R a) * ⟨0, 1⟩ = QuadExt.ofRingHom a := by
        ext <;> simp
      calc (⟨0, 1⟩ : QuadExt R a) * (⟨0, 1⟩ * ua.inv) = (⟨0, 1⟩ * ⟨0, 1⟩) * ua.inv := by ring
        _ = ua * ua.inv := by rw [hω2, hua]
        _ = 1 := ua.val_inv
    · have hω2 : (⟨0, 1⟩ : QuadExt R a) * ⟨0, 1⟩ = QuadExt.ofRingHom a := by
        ext <;> simp
      calc (⟨0, 1⟩ * ua.inv) * (⟨0, 1⟩ : QuadExt R a) = (⟨0, 1⟩ * ⟨0, 1⟩) * ua.inv := by ring
        _ = ua * ua.inv := by rw [hω2, hua]
        _ = 1 := ua.val_inv
  obtain ⟨u2, hu2⟩ := h2
  obtain ⟨ub, hub⟩ := hb
  obtain ⟨uω, huω⟩ := hω
  let i2 := u2.inv
  let ib := ub.inv
  let iω := uω.inv
  have h2i : (2 : QuadExt R a) * i2 = 1 := hu2 ▸ u2.val_inv
  have hbi : QuadExt.ofRingHom b * ib = 1 := hub ▸ ub.val_inv
  have hωi : (⟨0, 1⟩ : QuadExt R a) * iω = 1 := huω ▸ uω.val_inv
  intro M
  refine ⟨⟨i2 * (M 0 0 + M 1 1), i2 * iω * (M 0 0 - M 1 1),
    i2 * (M 0 1 + ib * M 1 0), i2 * iω * (M 0 1 - ib * M 1 0)⟩, ?_⟩
  have step1 : (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 0 - M 1 1)) =
      i2 * (M 0 0 - M 1 1) := by
    calc (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 0 - M 1 1))
        = (⟨0, 1⟩ * iω) * (i2 * (M 0 0 - M 1 1)) := by ring
      _ = i2 * (M 0 0 - M 1 1) := by rw [hωi, one_mul]
  have step2 : (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0)) =
      i2 * (M 0 1 - ib * M 1 0) := by
    calc (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0))
        = (⟨0, 1⟩ * iω) * (i2 * (M 0 1 - ib * M 1 0)) := by ring
      _ = i2 * (M 0 1 - ib * M 1 0) := by rw [hωi, one_mul]
  have step3 : QuadExt.ofRingHom b * (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0)) =
      i2 * (QuadExt.ofRingHom b * M 0 1 - M 1 0) := by
    calc QuadExt.ofRingHom b * (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0))
        = (⟨0, 1⟩ * iω) * i2 * (QuadExt.ofRingHom b * M 0 1 - (QuadExt.ofRingHom b * ib) * M 1 0) := by
            ring
      _ = i2 * (QuadExt.ofRingHom b * M 0 1 - M 1 0) := by rw [hωi, hbi, one_mul, one_mul]
  have step4 : QuadExt.ofRingHom b * (i2 * (M 0 1 + ib * M 1 0)) =
      i2 * (QuadExt.ofRingHom b * M 0 1 + M 1 0) := by
    calc QuadExt.ofRingHom b * (i2 * (M 0 1 + ib * M 1 0))
        = i2 * (QuadExt.ofRingHom b * M 0 1 + (QuadExt.ofRingHom b * ib) * M 1 0) := by ring
      _ = i2 * (QuadExt.ofRingHom b * M 0 1 + M 1 0) := by rw [hbi, one_mul]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [quatQuadToMat2, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply]
  · change i2 * (M 0 0 + M 1 1) + (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 0 - M 1 1)) = M 0 0
    rw [step1]
    calc i2 * (M 0 0 + M 1 1) + i2 * (M 0 0 - M 1 1)
        = (2 : QuadExt R a) * i2 * M 0 0 := by ring
      _ = M 0 0 := by rw [h2i, one_mul]
  · change i2 * (M 0 1 + ib * M 1 0) +
        (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0)) = M 0 1
    rw [step2]
    calc i2 * (M 0 1 + ib * M 1 0) + i2 * (M 0 1 - ib * M 1 0)
        = (2 : QuadExt R a) * i2 * M 0 1 := by ring
      _ = M 0 1 := by rw [h2i, one_mul]
  · change QuadExt.ofRingHom b * (i2 * (M 0 1 + ib * M 1 0)) -
        QuadExt.ofRingHom b * (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 1 - ib * M 1 0)) = M 1 0
    rw [step4, step3]
    calc i2 * (QuadExt.ofRingHom b * M 0 1 + M 1 0) -
          i2 * (QuadExt.ofRingHom b * M 0 1 - M 1 0)
        = (2 : QuadExt R a) * i2 * M 1 0 := by ring
      _ = M 1 0 := by rw [h2i, one_mul]
  · change i2 * (M 0 0 + M 1 1) - (⟨0, 1⟩ : QuadExt R a) * (i2 * iω * (M 0 0 - M 1 1)) = M 1 1
    rw [step1]
    calc i2 * (M 0 0 + M 1 1) - i2 * (M 0 0 - M 1 1)
        = (2 : QuadExt R a) * i2 * M 1 1 := by ring
      _ = M 1 1 := by rw [h2i, one_mul]

/-- **Chien–Sinclair Exponential Determinant Lower Bound over Quaternion Algebras
(`quaternion_chienSinclair_det_lb`):**
For any field `F` with `(2 : F) ≠ 0`, nonzero `a, b : F` (covering Hamilton quaternions `(-1, -1)`
and split quaternions `(1, 1)`), and `n ≥ 1`, any `NCABP F (n * n) n` computing `ncDet F n` modulo
`Id(ℍ[·, a, 0, b])` across commutative `F`-algebras requires total size `≥ 2 ^ n`. -/
theorem quaternion_chienSinclair_det_lb {F : Type} [Field F] {a b : F} (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {n : Nat} (hn : 1 ≤ n) {f : NCPoly F (n * n)}
    (heq : ∀ (R : Type) [CommRing R] [Algebra F R]
      (q : Fin (n * n) → ℍ[R, algebraMap F R a, 0, algebraMap F R b]),
      ncEvalAlg (F := R) q (ncMapCoeffs (algebraMap F R) f) =
        ncEvalAlg (F := R) q (ncMapCoeffs (algebraMap F R) (ncDet F n)))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize := by
  have h2ab : IsUnit (2 * a * b) := IsUnit.mk0 _ (mul_ne_zero (mul_ne_zero h2 ha) hb)
  refine chienSinclair_mk_abp_lb (k := 2) (le_refl 2) hn ?_ B hB
  intro R _ _ A
  let : Algebra F (QuadExt R (algebraMap F R a)) :=
    Algebra.compHom (QuadExt R (algebraMap F R a)) (algebraMap F R)
  have hsurj := quatQuadToMat2_surjective (R := R) (a := algebraMap F R a) (b := algebraMap F R b)
    (by simpa only [map_mul, map_ofNat] using h2ab.map (algebraMap F R))
  let Aq : Fin (n * n) → Matrix (Fin 2) (Fin 2) (QuadExt R (algebraMap F R a)) :=
    fun i => (A i).map QuadExt.ofRingHom
  choose pre hpre using hsurj
  have hq := heq (QuadExt R (algebraMap F R a)) (fun i => pre (Aq i))
  have hmap := congrArg (quatQuadToMat2 (algebraMap F R a) (algebraMap F R b)) hq
  rw [ncEvalAlg_map, ncEvalAlg_map] at hmap
  have hpre' : (fun i => quatQuadToMat2 (algebraMap F R a) (algebraMap F R b) (pre (Aq i))) = Aq := by
    funext i; exact hpre (Aq i)
  have hcomp : ∀ (p : NCPoly F (n * n)),
      ncMapCoeffs (algebraMap F (QuadExt R (algebraMap F R a))) p =
        ncMapCoeffs QuadExt.ofRingHom (ncMapCoeffs (algebraMap F R) p) := by
    intro p
    rw [ncMapCoeffs_comp]
    rfl
  rw [hpre', ncEvalAlg_matrix_eq_ncEvalMatrix, ncEvalAlg_matrix_eq_ncEvalMatrix] at hmap
  have hmap_det_eq : ∀ p : NCPoly F (n * n),
      ncEvalMatrix Aq (ncMapCoeffs (algebraMap F (QuadExt R (algebraMap F R a))) p) =
        (ncEvalMatrix A (ncMapCoeffs (algebraMap F R) p)).map QuadExt.ofRingHom := by
    intro p
    rw [hcomp p]
    exact ncEvalMatrix_mapRingHom QuadExt.ofRingHom A (ncMapCoeffs (algebraMap F R) p)
  rw [hmap_det_eq f, hmap_det_eq (ncDet F n)] at hmap
  ext i j
  exact QuadExt.ofRingHom_injective (congrFun (congrFun hmap i) j)

/-- Two-dimensional Clifford algebra `CliffordAlgebra (QuadraticMap.weightedSumSquares R ![a, b])`
satisfies `stdPoly R 4 = 0` over every commutative ring `R` via `CliffordAlgebraQuaternion.equiv`. -/
theorem clifford2_satisfies_stdPoly4 (R : Type*) [CommRing R] (a b : R) :
    IsPIOf R (CliffordAlgebra (QuadraticMap.weightedSumSquares R ![a, b])) (stdPoly R 4) := by
  have hiso : (QuadraticMap.weightedSumSquares R ![a, b]).IsometryEquiv
      (CliffordAlgebraQuaternion.Q a b) :=
    { toLinearEquiv := LinearEquiv.finTwoArrow R R
      map_app' := fun v => by
        simp [CliffordAlgebraQuaternion.Q_apply, QuadraticMap.weightedSumSquares, Fin.sum_univ_two] }
  let e1 : CliffordAlgebra (QuadraticMap.weightedSumSquares R ![a, b]) ≃ₐ[R]
      CliffordAlgebra (CliffordAlgebraQuaternion.Q a b) := CliffordAlgebra.equivOfIsometry hiso
  let e2 : CliffordAlgebra (CliffordAlgebraQuaternion.Q a b) ≃ₐ[R] ℍ[R, a, 0, b] :=
    CliffordAlgebraQuaternion.equiv
  let ψ := e2.toAlgHom.comp e1.toAlgHom
  intro x
  have hinj : Function.Injective ψ := e2.injective.comp e1.injective
  apply hinj
  rw [map_zero, ncEvalAlg_map]
  exact quaternion_satisfies_stdPoly4 R a b (fun i => ψ (x i))

/-- **Chien–Sinclair Exponential Determinant Lower Bound over 2D Clifford Algebras
(`clifford2_chienSinclair_det_lb`):**
For any field `F` with `(2 : F) ≠ 0`, nonzero `a, b : F`, and `n ≥ 1`, any `NCABP F (n * n) n`
computing `ncDet F n` modulo `Id(Cl_2)` across commutative `F`-algebras requires total size `≥ 2 ^ n`. -/
theorem clifford2_chienSinclair_det_lb {F : Type} [Field F] {a b : F} (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) {n : Nat} (hn : 1 ≤ n) {f : NCPoly F (n * n)}
    (heq : ∀ (R : Type) [CommRing R] [Algebra F R]
      (x : Fin (n * n) → CliffordAlgebra
        (QuadraticMap.weightedSumSquares R ![algebraMap F R a, algebraMap F R b])),
      ncEvalAlg (F := R) x (ncMapCoeffs (algebraMap F R) f) =
        ncEvalAlg (F := R) x (ncMapCoeffs (algebraMap F R) (ncDet F n)))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize := by
  refine quaternion_chienSinclair_det_lb h2 ha hb hn ?_ B hB
  intro R _ _ q
  have hiso : (QuadraticMap.weightedSumSquares R ![algebraMap F R a, algebraMap F R b]).IsometryEquiv
      (CliffordAlgebraQuaternion.Q (algebraMap F R a) (algebraMap F R b)) :=
    { toLinearEquiv := LinearEquiv.finTwoArrow R R
      map_app' := fun v => by
        simp [CliffordAlgebraQuaternion.Q_apply, QuadraticMap.weightedSumSquares,
          Fin.sum_univ_two, Algebra.smul_def] }
  let e1 : CliffordAlgebra (QuadraticMap.weightedSumSquares R ![algebraMap F R a, algebraMap F R b]) ≃ₐ[R]
      CliffordAlgebra (CliffordAlgebraQuaternion.Q (algebraMap F R a) (algebraMap F R b)) :=
    CliffordAlgebra.equivOfIsometry hiso
  let e2 : CliffordAlgebra (CliffordAlgebraQuaternion.Q (algebraMap F R a) (algebraMap F R b)) ≃ₐ[R]
      ℍ[R, algebraMap F R a, 0, algebraMap F R b] := CliffordAlgebraQuaternion.equiv
  let ψ := (e1.trans e2).symm
  have h1 := heq R (fun i => ψ (q i))
  have h2' := congrArg ψ.symm.toAlgHom h1
  rw [ncEvalAlg_map, ncEvalAlg_map] at h2'
  simpa [ψ] using h2'

/-- Left regular representation `R[G] →ₐ[R] Matrix G G R` of any finite-group algebra. -/
noncomputable def groupAlgRegRep (R G : Type*) [CommRing R] [Group G] [Fintype G] [DecidableEq G] :
    MonoidAlgebra R G →ₐ[R] Matrix G G R :=
  MonoidAlgebra.lift R (Matrix G G R) G
    { toFun := fun g => Matrix.of fun x y => if x = g * y then 1 else 0
      map_one' := by
        ext x y; simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext x y
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (h * y)]
        · simp [mul_assoc]
        · intro z _ hz; simp [hz]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem }

/-- The left regular representation `groupAlgRegRep` is injective, proving every finite-group
algebra `R[G]` embeds into `M_{|G|}(R)` (hence is a PI-algebra). -/
theorem groupAlgRegRep_injective (R G : Type*) [CommRing R] [Group G] [Fintype G] [DecidableEq G] :
    Function.Injective (groupAlgRegRep R G) := by
  intro a b hab
  have hcol : ∀ (x : MonoidAlgebra R G) (g : G), (groupAlgRegRep R G x) g 1 = x.coeff g := by
    intro x g
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ ih1 ih2 => simp [map_add, ih1, ih2]
    | single h c =>
        simp only [groupAlgRegRep, MonoidAlgebra.lift_single, MonoidHom.coe_mk,
          OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hgh : g = h <;> simp [hgh, eq_comm]
  apply MonoidAlgebra.ext
  ext g
  rw [← hcol a g, ← hcol b g, hab]

/-- Integer 2D irreducible representation of `S_3 = Equiv.Perm (Fin 3)` on `{e₀ - e₂, e₁ - e₂}`
mapped into `Matrix (Fin 2) (Fin 2) ℤ`. -/
def s3Mat2Int (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    (if (σ ⟨j.val, by omega⟩).val = i.val then 1 else 0) -
    (if (σ 2).val = i.val then 1 else 0)

/-- `s3Mat2Int` is a group homomorphism `S_3 →* Matrix (Fin 2) (Fin 2) ℤ` (verified by `decide`). -/
theorem s3Mat2Int_one : s3Mat2Int 1 = 1 := by decide

/-- `s3Mat2Int` preserves multiplication on `S_3` (verified by `decide`). -/
theorem s3Mat2Int_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3Mat2Int (σ * τ) = s3Mat2Int σ * s3Mat2Int τ := by
  revert σ τ; decide

/-- 2D representation `R[S_3] →ₐ[R] Matrix (Fin 2) (Fin 2) R` over any commutative ring `R`. -/
noncomputable def s3Rep2D (R : Type*) [CommRing R] :
    MonoidAlgebra R (Equiv.Perm (Fin 3)) →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) R) (Equiv.Perm (Fin 3))
    { toFun := fun σ => (s3Mat2Int σ).map (Int.castRingHom R)
      map_one' := by
        rw [s3Mat2Int_one]
        ext i j; simp [Matrix.one_apply]
      map_mul' := fun σ τ => by
        rw [s3Mat2Int_mul]
        ext i j; simp [Matrix.mul_apply] }

/-- Over any commutative ring `R` where `3` is invertible (`IsUnit (3 : R)`), `s3Rep2D R` is
surjective onto `Matrix (Fin 2) (Fin 2) R`. -/
theorem s3Rep2D_surjective {R : Type*} [CommRing R] (h3 : IsUnit (3 : R)) :
    Function.Surjective (s3Rep2D R) := by
  obtain ⟨u, hu⟩ := h3
  let inv3 : R := u.inv
  have h3i : (3 : R) * inv3 = 1 := hu ▸ u.val_inv
  let g1 : Equiv.Perm (Fin 3) := 1
  let gs : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let gc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let gsc : Equiv.Perm (Fin 3) := gs * gc
  have hE00 : s3Rep2D R (MonoidAlgebra.single g1 (2 * inv3) + MonoidAlgebra.single gs inv3 +
      MonoidAlgebra.single gc inv3 + MonoidAlgebra.single gsc (2 * inv3)) =
      !![1, 0; 0, 0] := by
    have hz : s3Mat2Int g1 + s3Mat2Int g1 + s3Mat2Int gs + s3Mat2Int gc +
        s3Mat2Int gsc + s3Mat2Int gsc = !![3, 0; 0, 0] := by decide
    have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hz
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [s3Rep2D, map_add, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast] at hij ⊢
    fin_cases i <;> fin_cases j
    · have hc : ((s3Mat2Int g1 0 0 : R) + (s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
          (s3Mat2Int gc 0 0 : R) + (s3Mat2Int gsc 0 0 : R) + (s3Mat2Int gsc 0 0 : R)) = 3 := by
        simpa using hij
      calc (2 * inv3 * (s3Mat2Int g1 0 0 : R) + inv3 * (s3Mat2Int gs 0 0 : R) +
            inv3 * (s3Mat2Int gc 0 0 : R) + 2 * inv3 * (s3Mat2Int gsc 0 0 : R))
          = ((s3Mat2Int g1 0 0 : R) + (s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
            (s3Mat2Int gc 0 0 : R) + (s3Mat2Int gsc 0 0 : R) +
            (s3Mat2Int gsc 0 0 : R)) * inv3 := by ring
        _ = (3 : R) * inv3 := by rw [hc]
        _ = 1 := h3i
    · have hc : ((s3Mat2Int g1 0 1 : R) + (s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
          (s3Mat2Int gc 0 1 : R) + (s3Mat2Int gsc 0 1 : R) + (s3Mat2Int gsc 0 1 : R)) = 0 := by
        simpa using hij
      calc (2 * inv3 * (s3Mat2Int g1 0 1 : R) + inv3 * (s3Mat2Int gs 0 1 : R) +
            inv3 * (s3Mat2Int gc 0 1 : R) + 2 * inv3 * (s3Mat2Int gsc 0 1 : R))
          = ((s3Mat2Int g1 0 1 : R) + (s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
            (s3Mat2Int gc 0 1 : R) + (s3Mat2Int gsc 0 1 : R) +
            (s3Mat2Int gsc 0 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 1 0 : R) + (s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
          (s3Mat2Int gc 1 0 : R) + (s3Mat2Int gsc 1 0 : R) + (s3Mat2Int gsc 1 0 : R)) = 0 := by
        simpa using hij
      calc (2 * inv3 * (s3Mat2Int g1 1 0 : R) + inv3 * (s3Mat2Int gs 1 0 : R) +
            inv3 * (s3Mat2Int gc 1 0 : R) + 2 * inv3 * (s3Mat2Int gsc 1 0 : R))
          = ((s3Mat2Int g1 1 0 : R) + (s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
            (s3Mat2Int gc 1 0 : R) + (s3Mat2Int gsc 1 0 : R) +
            (s3Mat2Int gsc 1 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 1 1 : R) + (s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
          (s3Mat2Int gc 1 1 : R) + (s3Mat2Int gsc 1 1 : R) + (s3Mat2Int gsc 1 1 : R)) = 0 := by
        simpa using hij
      calc (2 * inv3 * (s3Mat2Int g1 1 1 : R) + inv3 * (s3Mat2Int gs 1 1 : R) +
            inv3 * (s3Mat2Int gc 1 1 : R) + 2 * inv3 * (s3Mat2Int gsc 1 1 : R))
          = ((s3Mat2Int g1 1 1 : R) + (s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
            (s3Mat2Int gc 1 1 : R) + (s3Mat2Int gsc 1 1 : R) +
            (s3Mat2Int gsc 1 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
  have hE01 : s3Rep2D R (MonoidAlgebra.single g1 (-inv3) + MonoidAlgebra.single gs inv3 +
      MonoidAlgebra.single gc (-2 * inv3) + MonoidAlgebra.single gsc (-inv3)) =
      !![0, 1; 0, 0] := by
    have hz : -(s3Mat2Int g1) + s3Mat2Int gs + -(s3Mat2Int gc) + -(s3Mat2Int gc) +
        -(s3Mat2Int gsc) = !![0, 3; 0, 0] := by decide
    have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hz
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [s3Rep2D, map_add, map_neg, MonoidAlgebra.lift_single, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, eq_intCast] at hij ⊢
    fin_cases i <;> fin_cases j
    · have hc : (-(s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
          -(s3Mat2Int gc 0 0 : R) + -(s3Mat2Int gc 0 0 : R) + -(s3Mat2Int gsc 0 0 : R)) = 0 := by
        simpa using hij
      calc (-inv3 * (s3Mat2Int g1 0 0 : R) + inv3 * (s3Mat2Int gs 0 0 : R) +
            -2 * inv3 * (s3Mat2Int gc 0 0 : R) + -inv3 * (s3Mat2Int gsc 0 0 : R))
          = (-(s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
            -(s3Mat2Int gc 0 0 : R) + -(s3Mat2Int gc 0 0 : R) +
            -(s3Mat2Int gsc 0 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : (-(s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
          -(s3Mat2Int gc 0 1 : R) + -(s3Mat2Int gc 0 1 : R) + -(s3Mat2Int gsc 0 1 : R)) = 3 := by
        simpa using hij
      calc (-inv3 * (s3Mat2Int g1 0 1 : R) + inv3 * (s3Mat2Int gs 0 1 : R) +
            -2 * inv3 * (s3Mat2Int gc 0 1 : R) + -inv3 * (s3Mat2Int gsc 0 1 : R))
          = (-(s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
            -(s3Mat2Int gc 0 1 : R) + -(s3Mat2Int gc 0 1 : R) +
            -(s3Mat2Int gsc 0 1 : R)) * inv3 := by ring
        _ = (3 : R) * inv3 := by rw [hc]
        _ = 1 := h3i
    · have hc : (-(s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
          -(s3Mat2Int gc 1 0 : R) + -(s3Mat2Int gc 1 0 : R) + -(s3Mat2Int gsc 1 0 : R)) = 0 := by
        simpa using hij
      calc (-inv3 * (s3Mat2Int g1 1 0 : R) + inv3 * (s3Mat2Int gs 1 0 : R) +
            -2 * inv3 * (s3Mat2Int gc 1 0 : R) + -inv3 * (s3Mat2Int gsc 1 0 : R))
          = (-(s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
            -(s3Mat2Int gc 1 0 : R) + -(s3Mat2Int gc 1 0 : R) +
            -(s3Mat2Int gsc 1 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : (-(s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
          -(s3Mat2Int gc 1 1 : R) + -(s3Mat2Int gc 1 1 : R) + -(s3Mat2Int gsc 1 1 : R)) = 0 := by
        simpa using hij
      calc (-inv3 * (s3Mat2Int g1 1 1 : R) + inv3 * (s3Mat2Int gs 1 1 : R) +
            -2 * inv3 * (s3Mat2Int gc 1 1 : R) + -inv3 * (s3Mat2Int gsc 1 1 : R))
          = (-(s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
            -(s3Mat2Int gc 1 1 : R) + -(s3Mat2Int gc 1 1 : R) +
            -(s3Mat2Int gsc 1 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
  have hE10 : s3Rep2D R (MonoidAlgebra.single g1 inv3 + MonoidAlgebra.single gs (2 * inv3) +
      MonoidAlgebra.single gc (2 * inv3) + MonoidAlgebra.single gsc inv3) =
      !![0, 0; 1, 0] := by
    have hz : s3Mat2Int g1 + s3Mat2Int gs + s3Mat2Int gs + s3Mat2Int gc + s3Mat2Int gc +
        s3Mat2Int gsc = !![0, 0; 3, 0] := by decide
    have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hz
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [s3Rep2D, map_add, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast] at hij ⊢
    fin_cases i <;> fin_cases j
    · have hc : ((s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
          (s3Mat2Int gc 0 0 : R) + (s3Mat2Int gc 0 0 : R) + (s3Mat2Int gsc 0 0 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 0 0 : R) + 2 * inv3 * (s3Mat2Int gs 0 0 : R) +
            2 * inv3 * (s3Mat2Int gc 0 0 : R) + inv3 * (s3Mat2Int gsc 0 0 : R))
          = ((s3Mat2Int g1 0 0 : R) + (s3Mat2Int gs 0 0 : R) + (s3Mat2Int gs 0 0 : R) +
            (s3Mat2Int gc 0 0 : R) + (s3Mat2Int gc 0 0 : R) +
            (s3Mat2Int gsc 0 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
          (s3Mat2Int gc 0 1 : R) + (s3Mat2Int gc 0 1 : R) + (s3Mat2Int gsc 0 1 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 0 1 : R) + 2 * inv3 * (s3Mat2Int gs 0 1 : R) +
            2 * inv3 * (s3Mat2Int gc 0 1 : R) + inv3 * (s3Mat2Int gsc 0 1 : R))
          = ((s3Mat2Int g1 0 1 : R) + (s3Mat2Int gs 0 1 : R) + (s3Mat2Int gs 0 1 : R) +
            (s3Mat2Int gc 0 1 : R) + (s3Mat2Int gc 0 1 : R) +
            (s3Mat2Int gsc 0 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
          (s3Mat2Int gc 1 0 : R) + (s3Mat2Int gc 1 0 : R) + (s3Mat2Int gsc 1 0 : R)) = 3 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 1 0 : R) + 2 * inv3 * (s3Mat2Int gs 1 0 : R) +
            2 * inv3 * (s3Mat2Int gc 1 0 : R) + inv3 * (s3Mat2Int gsc 1 0 : R))
          = ((s3Mat2Int g1 1 0 : R) + (s3Mat2Int gs 1 0 : R) + (s3Mat2Int gs 1 0 : R) +
            (s3Mat2Int gc 1 0 : R) + (s3Mat2Int gc 1 0 : R) +
            (s3Mat2Int gsc 1 0 : R)) * inv3 := by ring
        _ = (3 : R) * inv3 := by rw [hc]
        _ = 1 := h3i
    · have hc : ((s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
          (s3Mat2Int gc 1 1 : R) + (s3Mat2Int gc 1 1 : R) + (s3Mat2Int gsc 1 1 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 1 1 : R) + 2 * inv3 * (s3Mat2Int gs 1 1 : R) +
            2 * inv3 * (s3Mat2Int gc 1 1 : R) + inv3 * (s3Mat2Int gsc 1 1 : R))
          = ((s3Mat2Int g1 1 1 : R) + (s3Mat2Int gs 1 1 : R) + (s3Mat2Int gs 1 1 : R) +
            (s3Mat2Int gc 1 1 : R) + (s3Mat2Int gc 1 1 : R) +
            (s3Mat2Int gsc 1 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
  have hE11 : s3Rep2D R (MonoidAlgebra.single g1 inv3 + MonoidAlgebra.single gs (-inv3) +
      MonoidAlgebra.single gc (-inv3) + MonoidAlgebra.single gsc (-2 * inv3)) =
      !![0, 0; 0, 1] := by
    have hz : s3Mat2Int g1 + -(s3Mat2Int gs) + -(s3Mat2Int gc) + -(s3Mat2Int gsc) +
        -(s3Mat2Int gsc) = !![0, 0; 0, 3] := by decide
    have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hz
    ext i j
    have hij := congrFun (congrFun hmap i) j
    simp only [s3Rep2D, map_add, map_neg, MonoidAlgebra.lift_single, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, eq_intCast] at hij ⊢
    fin_cases i <;> fin_cases j
    · have hc : ((s3Mat2Int g1 0 0 : R) + -(s3Mat2Int gs 0 0 : R) +
          -(s3Mat2Int gc 0 0 : R) + -(s3Mat2Int gsc 0 0 : R) + -(s3Mat2Int gsc 0 0 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 0 0 : R) + -inv3 * (s3Mat2Int gs 0 0 : R) +
            -inv3 * (s3Mat2Int gc 0 0 : R) + -2 * inv3 * (s3Mat2Int gsc 0 0 : R))
          = ((s3Mat2Int g1 0 0 : R) + -(s3Mat2Int gs 0 0 : R) +
            -(s3Mat2Int gc 0 0 : R) + -(s3Mat2Int gsc 0 0 : R) +
            -(s3Mat2Int gsc 0 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 0 1 : R) + -(s3Mat2Int gs 0 1 : R) +
          -(s3Mat2Int gc 0 1 : R) + -(s3Mat2Int gsc 0 1 : R) + -(s3Mat2Int gsc 0 1 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 0 1 : R) + -inv3 * (s3Mat2Int gs 0 1 : R) +
            -inv3 * (s3Mat2Int gc 0 1 : R) + -2 * inv3 * (s3Mat2Int gsc 0 1 : R))
          = ((s3Mat2Int g1 0 1 : R) + -(s3Mat2Int gs 0 1 : R) +
            -(s3Mat2Int gc 0 1 : R) + -(s3Mat2Int gsc 0 1 : R) +
            -(s3Mat2Int gsc 0 1 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 1 0 : R) + -(s3Mat2Int gs 1 0 : R) +
          -(s3Mat2Int gc 1 0 : R) + -(s3Mat2Int gsc 1 0 : R) + -(s3Mat2Int gsc 1 0 : R)) = 0 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 1 0 : R) + -inv3 * (s3Mat2Int gs 1 0 : R) +
            -inv3 * (s3Mat2Int gc 1 0 : R) + -2 * inv3 * (s3Mat2Int gsc 1 0 : R))
          = ((s3Mat2Int g1 1 0 : R) + -(s3Mat2Int gs 1 0 : R) +
            -(s3Mat2Int gc 1 0 : R) + -(s3Mat2Int gsc 1 0 : R) +
            -(s3Mat2Int gsc 1 0 : R)) * inv3 := by ring
        _ = 0 := by rw [hc, zero_mul]
    · have hc : ((s3Mat2Int g1 1 1 : R) + -(s3Mat2Int gs 1 1 : R) +
          -(s3Mat2Int gc 1 1 : R) + -(s3Mat2Int gsc 1 1 : R) + -(s3Mat2Int gsc 1 1 : R)) = 3 := by
        simpa using hij
      calc (inv3 * (s3Mat2Int g1 1 1 : R) + -inv3 * (s3Mat2Int gs 1 1 : R) +
            -inv3 * (s3Mat2Int gc 1 1 : R) + -2 * inv3 * (s3Mat2Int gsc 1 1 : R))
          = ((s3Mat2Int g1 1 1 : R) + -(s3Mat2Int gs 1 1 : R) +
            -(s3Mat2Int gc 1 1 : R) + -(s3Mat2Int gsc 1 1 : R) +
            -(s3Mat2Int gsc 1 1 : R)) * inv3 := by ring
        _ = (3 : R) * inv3 := by rw [hc]
        _ = 1 := h3i
  intro M
  refine ⟨M 0 0 • (MonoidAlgebra.single g1 (2 * inv3) + MonoidAlgebra.single gs inv3 +
        MonoidAlgebra.single gc inv3 + MonoidAlgebra.single gsc (2 * inv3)) +
      M 0 1 • (MonoidAlgebra.single g1 (-inv3) + MonoidAlgebra.single gs inv3 +
        MonoidAlgebra.single gc (-2 * inv3) + MonoidAlgebra.single gsc (-inv3)) +
      M 1 0 • (MonoidAlgebra.single g1 inv3 + MonoidAlgebra.single gs (2 * inv3) +
        MonoidAlgebra.single gc (2 * inv3) + MonoidAlgebra.single gsc inv3) +
      M 1 1 • (MonoidAlgebra.single g1 inv3 + MonoidAlgebra.single gs (-inv3) +
        MonoidAlgebra.single gc (-inv3) + MonoidAlgebra.single gsc (-2 * inv3)), ?_⟩
  simp only [map_add, map_smul, hE00, hE01, hE10, hE11]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Functorial group-algebra family `R ↦ MonoidAlgebra R G` for a finite group `G`. -/
noncomputable def groupAlgFAlgFamily (F : Type) [CommRing F] (G : Type) [Group G] :
    FAlgFamily F where
  obj R _ _ := MonoidAlgebra R G
  instRing _ _ _ := inferInstance
  instAlg _ _ _ := inferInstance

/-- **Chien–Sinclair Exponential Determinant Lower Bound over `F[S_3]` (`s3_groupAlg_chienSinclair_det_lb`):**
Over every field `F` with `(3 : F) ≠ 0` (including `ℚ`, `ℝ`, `ℂ`, and `ZMod 2`), any `NCABP`
computing `ncDet F n` (`n ≥ 1`) modulo `Id(F[S_3])` requires total size `≥ 2 ^ n`. -/
theorem s3_groupAlg_chienSinclair_det_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 1 ≤ n) {f : NCPoly F (n * n)}
    (heq : ModPIEquiv (groupAlgFAlgFamily F (Equiv.Perm (Fin 3))) f (ncDet F n))
    (B : NCABP F (n * n) n) (hB : B.evalPoly = f) :
    2 ^ n ≤ B.totalSize :=
  chienSinclair_surjective_transfer (groupAlgFAlgFamily F (Equiv.Perm (Fin 3)))
    (k := 2) (le_refl 2) hn
    (fun R _ _ => ⟨s3Rep2D R, s3Rep2D_surjective
      (by simpa only [map_ofNat] using (IsUnit.mk0 (3 : F) h3).map (algebraMap F R))⟩)
    heq B hB

/-! ## Section 5: Concrete `k = 1` vs. `k ≥ 2` Amitsur–Levitzki & `ncDet` `decide` Witnesses -/

/-- Decidable `2 × 2` commutator evaluation check over `ZMod p`. -/
def mat2CommZMod (p : Nat) (A B : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  A * B - B * A

/-- Concrete `decide` witnesses separating `k = 1` (`M_1`) from `k ≥ 2` (`M_2`, `M_3`, `UT_2`, `S_3`)
over `ZMod 2`, `ZMod 3`, and `ℤ`:
1. On `M_1(ZMod 2)` and `M_1(ZMod 3)`, all pairs commute and `ncDet_2` equals its order-reversed
   variant `x₁₁ x₀₀ - x₁₀ x₀₁`;
2. On `M_2(ZMod 2)` and `M_2(ZMod 3)`, `E_{01}` and `E_{10}` fail to commute, `ncDet_2` disagrees
   with its order-reversed variant even in characteristic `2` (`M_2(ZMod 2)`), and commutators
   disagree with their reverse in `M_2(ZMod 3)`;
3. On `UT_2(ℤ)`, `[E_{00}, E_{01}] ≠ 0` yet `[E_{00}, E_{01}] * [E_{01}, E_{11}] = 0`. -/
theorem chienSinclair_k1_vs_k_ge_2_decide_witnesses :
    (∀ (a b : ZMod 2),
      (!![a] : Matrix (Fin 1) (Fin 1) (ZMod 2)) * !![b] = !![b] * !![a]) ∧
    (∀ (a b : ZMod 3),
      (!![a] : Matrix (Fin 1) (Fin 1) (ZMod 3)) * !![b] = !![b] * !![a]) ∧
    (∀ (x00 x01 x10 x11 : ZMod 2),
      (!![x00] * !![x11] - !![x01] * !![x10] : Matrix (Fin 1) (Fin 1) (ZMod 2)) =
        !![x11] * !![x00] - !![x10] * !![x01]) ∧
    (mat2CommZMod 2 !![0, 1; 0, 0] !![0, 0; 1, 0] ≠ 0) ∧
    (mat2CommZMod 3 !![0, 1; 0, 0] !![0, 0; 1, 0] ≠ 0) ∧
    ((!![1, 0; 0, 0] * !![0, 0; 0, 1] - !![0, 1; 0, 0] * !![0, 0; 1, 0] :
        Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠
      !![0, 0; 0, 1] * !![1, 0; 0, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) ∧
    ((!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] :
        Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠
      !![0, 0; 1, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![0, 0; 1, 0]) ∧
    ((!![(0 : ℤ), 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) ≠ 0) ∧
    (((UT2Elem.mul ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).sub (UT2Elem.mul ⟨0, 1, 0⟩ ⟨1, 0, 0⟩)) ≠
      (UT2Elem.zero : UT2Elem ℤ)) ∧
    ((((UT2Elem.mul ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).sub (UT2Elem.mul ⟨0, 1, 0⟩ ⟨1, 0, 0⟩)).mul
      ((UT2Elem.mul ⟨0, 1, 0⟩ ⟨0, 0, 1⟩).sub (UT2Elem.mul ⟨0, 0, 1⟩ ⟨0, 1, 0⟩))) =
      (UT2Elem.zero : UT2Elem ℤ)) := by
  decide

end PNP.ChienSinclairPIAlgebraDetLBCore
