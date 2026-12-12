/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SSS09UpperTriangDepth2PITCore
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Depth-2 Circuits over Commutative Algebras: Fitting Splitting & PIT (`SSS '09`, Section 3)
Formalizes Section 3 (`Theorem 3.2`, `Theorem 1.6`, `Theorem 1.7`; conference `Lemma 13`, `Theorem 5`, `Theorem 6`)
of Chandan Saha, Ramprasad Saptharishi, and Nitin Saxena, *"The Power of Depth 2 Circuits over Algebras"*,
*FSTTCS 2009* (LIPIcs Vol. 4, pp. 371–382, `doi:10.4230/LIPIcs.FSTTCS.2009.2333`; `arXiv:0904.2058v1`,
`doi:10.48550/arXiv.0904.2058`, *ECCC* `TR09-036`) over **every** `[Field F]` without ACF/JNF/char restrictions:
1. `BasisCommAlgebra`, `BasisElem`, `leftRegMatrix_injective`, `CommAlgLinearFactor`, `CommAlgDepth2Circuit`.
2. `fitting_lemma_char_free`, `theorem3_2_guarded_idempotent_split` (`[SSS09-E2a, E2b]`), `F2Field4`/`F2Trunc3`
   witnesses, and `theorem3_2_local_product_decomposition`.
3. `local_nonunits_prod_eq_zero`, `maxIdealLocal_pow_finrank_eq_bot`, `sss09_e2c_nilpotency_sharp`,
   `commAlgLinearFactor_mul_eq_zero_iff`, `theorem1_6_local_comm_alg_compression_pit`, `theorem1_6_comm_alg_pit`.
4. `sss09_e3a_s1_rawIdeal_eq_bot`, `LocalRsdSucc`, `rawIdealRsd_quotient_algEquiv`,
   `theorem1_7_homogeneous_depth3_to_local_rsd`, `sss09_e3b_decoupled_s_ne_d_witness`.
-/
set_option autoImplicit false
namespace PNP.SSS09CommAlgebraLocalDecompPITCore
open scoped BigOperators
open MvPolynomial (C X)
open PNP.KS07Depth3 PNP.SSS09UpperTriangDepth2PITCore

/-! ## Section 1: Structure-Constant Algebras, Left-Regular Matrices, & Depth-2 `ΠΣ` Circuits -/
/-- Structure-constant presentation of a `k`-dimensional commutative unital `F`-algebra (`Problem 1.3`). -/
structure BasisCommAlgebra (F : Type) [CommRing F] (k : Nat) where
  mulTable : Fin k → Fin k → Fin k → F
  oneVec : Fin k → F
  mul_comm_law : ∀ a b c : Fin k, mulTable a b c = mulTable b a c
  mul_assoc_law : ∀ a b c e : Fin k,
    (∑ d : Fin k, mulTable a b d * mulTable d c e) = ∑ d : Fin k, mulTable b c d * mulTable a d e
  one_mul_law : ∀ b c : Fin k, (∑ a : Fin k, oneVec a * mulTable a b c) = if b = c then 1 else 0
/-- Coordinate vector carrier `Fin k → F` equipped with the multiplication of `A : BasisCommAlgebra F k`. -/
@[ext] structure BasisElem {F : Type} [CommRing F] {k : Nat} (A : BasisCommAlgebra F k) where
  coords : Fin k → F
deriving DecidableEq
namespace BasisElem
/-- Finite type instance on `BasisElem A` when `F` is finite. -/
instance instFintype {F : Type} [CommRing F] [Fintype F] {k : Nat} {A : BasisCommAlgebra F k} : Fintype (BasisElem A)
    := Fintype.ofEquiv (Fin k → F) ⟨mk, coords, fun _ => rfl, fun x => by cases x; rfl⟩
/-- Scalar action of `F` on `BasisElem A`. -/
instance instSMul {F : Type} [CommRing F] {k : Nat} {A : BasisCommAlgebra F k} : SMul F (BasisElem A) :=
  ⟨fun r x => ⟨r • x.coords⟩⟩
/-- Commutative ring structure on `BasisElem A` induced by `BasisCommAlgebra` laws. -/
instance instCommRing {F : Type} [CommRing F] {k : Nat} {A : BasisCommAlgebra F k} : CommRing (BasisElem A) :=
  let mulFn (x y : BasisElem A) : BasisElem A :=
    ⟨fun c => ∑ a : Fin k, ∑ b : Fin k, x.coords a * y.coords b * A.mulTable a b c⟩
  have hcomm : ∀ x y, mulFn x y = mulFn y x := fun x y => by
    ext c; dsimp only [mulFn]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [A.mul_comm_law]; ring
  have hone : ∀ x, mulFn ⟨A.oneVec⟩ x = x := fun x => by
    ext c; dsimp only [mulFn]; rw [Finset.sum_comm]
    have h : ∀ b : Fin k, (∑ a : Fin k, A.oneVec a * x.coords b * A.mulTable a b c) =
        x.coords b * (∑ a : Fin k, A.oneVec a * A.mulTable a b c) := fun b => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h, A.one_mul_law]; simp
  have hldist : ∀ x y z, mulFn x ⟨y.coords + z.coords⟩ = ⟨(mulFn x y).coords + (mulFn x z).coords⟩ :=
    fun x y z => by
      ext c; dsimp only [mulFn, Pi.add_apply]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  { add := fun x y => ⟨x.coords + y.coords⟩, zero := ⟨0⟩, neg := fun x => ⟨-x.coords⟩
    sub := fun x y => ⟨x.coords - y.coords⟩, mul := mulFn, one := ⟨A.oneVec⟩
    add_assoc := fun x y z => congrArg mk (add_assoc x.coords y.coords z.coords)
    zero_add := fun x => congrArg mk (zero_add x.coords), add_zero := fun x => congrArg mk (add_zero x.coords)
    nsmul := fun n x => ⟨n • x.coords⟩, nsmul_zero := fun x => congrArg mk (zero_nsmul x.coords)
    nsmul_succ := fun n x => congrArg mk (succ_nsmul x.coords n)
    sub_eq_add_neg := fun x y => congrArg mk (sub_eq_add_neg x.coords y.coords)
    zsmul := fun n x => ⟨n • x.coords⟩, zsmul_zero' := fun x => congrArg mk (zero_zsmul x.coords)
    zsmul_succ' := fun n x => congrArg mk (SubNegMonoid.zsmul_succ' n x.coords)
    zsmul_neg' := fun n x => congrArg mk (SubNegMonoid.zsmul_neg' n x.coords)
    neg_add_cancel := fun x => congrArg mk (neg_add_cancel x.coords)
    add_comm := fun x y => congrArg mk (add_comm x.coords y.coords)
    mul_assoc := fun x y z => by
      ext e
      have hL : (∑ d, ∑ c, (∑ a, ∑ b, x.coords a * y.coords b * A.mulTable a b d) * z.coords c * A.mulTable d c e) = ∑
          a, ∑ b, ∑ c, ∑ d, x.coords a * y.coords b * z.coords c * (A.mulTable a b d * A.mulTable d c e) := by
        trans (∑ c, ∑ a, ∑ b, ∑ d, x.coords a * y.coords b * z.coords c * (A.mulTable a b d * A.mulTable d c e))
        · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      have hR : (∑ a, ∑ d, x.coords a * (∑ b, ∑ c, y.coords b * z.coords c * A.mulTable b c d) * A.mulTable a d e) = ∑
          a, ∑ b, ∑ c, ∑ d, x.coords a * y.coords b * z.coords c * (A.mulTable b c d * A.mulTable a d e) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      change (∑ d, ∑ c, (∑ a, ∑ b, x.coords a * y.coords b * A.mulTable a b d) * z.coords c * A.mulTable d c e) =
        ∑ a, ∑ d, x.coords a * (∑ b, ∑ c, y.coords b * z.coords c * A.mulTable b c d) * A.mulTable a d e
      rw [hL, hR]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by simp_rw [← Finset.mul_sum, A.mul_assoc_law]
    one_mul := hone, mul_one := fun x => (hcomm x ⟨A.oneVec⟩).trans (hone x), left_distrib := hldist
    right_distrib := fun x y z => by
      change mulFn ⟨x.coords + y.coords⟩ z = ⟨(mulFn x z).coords + (mulFn y z).coords⟩
      rw [hcomm _ z, hldist, hcomm z x, hcomm z y]
    zero_mul := fun x => by ext c; change (∑ a, ∑ b, 0 * x.coords b * A.mulTable a b c) = 0; simp
    mul_zero := fun x => by ext c; change (∑ a, ∑ b, x.coords a * 0 * A.mulTable a b c) = 0; simp
    mul_comm := hcomm }
private theorem smul_mul_aux {F : Type} [CommRing F] {k : Nat} {A : BasisCommAlgebra F k} (r : F) (x y : BasisElem A)
    : (r • x) * y = r • (x * y) := by
  ext c; change (∑ a, ∑ b, (r * x.coords a) * y.coords b * A.mulTable a b c) =
    r * ∑ a, ∑ b, x.coords a * y.coords b * A.mulTable a b c
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
/-- `F`-module structure on `BasisElem A`. -/
instance instModule {F : Type} [CommRing F] {k : Nat} {A : BasisCommAlgebra F k} : Module F (BasisElem A) where
  smul := (· • ·); one_smul x := congrArg mk (one_smul F x.coords)
  mul_smul r s x := congrArg mk (mul_smul r s x.coords); smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.coords y.coords)
  add_smul r s x := congrArg mk (add_smul r s x.coords); zero_smul x := congrArg mk (zero_smul F x.coords)
/-- `F`-algebra structure on `BasisElem A` via `r ↦ r • 1`. -/
instance instAlgebra {F : Type} [CommRing F] {k : Nat} {A : BasisCommAlgebra F k} : Algebra F (BasisElem A) :=
  Algebra.ofModule smul_mul_aux fun r x y => by rw [mul_comm x, smul_mul_aux, mul_comm y]
/-- Linear equivalence `BasisElem A ≃ₗ[F] (Fin k → F)`. -/
def linearEquivPi {F : Type} [CommRing F] {k : Nat} (A : BasisCommAlgebra F k) : BasisElem A ≃ₗ[F] (Fin k → F) where
  toFun := coords; map_add' _ _ := rfl; map_smul' _ _ := rfl; invFun := mk
  left_inv x := (by cases x; rfl); right_inv _ := rfl
/-- Finite-dimensionality of `BasisElem A` over any field `[Field F]`. -/
instance instFiniteDimensional {F : Type} [Field F] {k : Nat} {A : BasisCommAlgebra F k} :
    FiniteDimensional F (BasisElem A) := Module.Finite.equiv (linearEquivPi A).symm
/-- `dim_F (BasisElem A) = k`. -/
theorem finrank_eq {F : Type} [Field F] {k : Nat} (A : BasisCommAlgebra F k) : Module.finrank F (BasisElem A) = k := by
  rw [LinearEquiv.finrank_eq (linearEquivPi A), Module.finrank_fin_fun]
/-- Faithful left-regular `k × k` matrix representation `u ↦ M_u` (`(M_u)_{c, b} = (u * e_b)_c`). -/
def leftRegMatrix {F : Type} [CommRing F] {k : Nat} (A : BasisCommAlgebra F k) : BasisElem A →ₐ[F] Matrix (Fin k) (Fin
    k) F where
  toFun u := Matrix.of fun c b => ∑ a : Fin k, u.coords a * A.mulTable a b c
  map_one' := by
    apply Matrix.ext; intro c b
    change (∑ a : Fin k, A.oneVec a * A.mulTable a b c) = (1 : Matrix (Fin k) (Fin k) F) c b
    rw [A.one_mul_law]; simp [Matrix.one_apply, eq_comm]
  map_mul' u v := by
    apply Matrix.ext; intro e c; simp only [Matrix.of_apply, Matrix.mul_apply]
    change (∑ a, (∑ p, ∑ q, u.coords p * v.coords q * A.mulTable p q a) * A.mulTable a c e) =
      ∑ d, (∑ p, u.coords p * A.mulTable p d e) * (∑ q, v.coords q * A.mulTable q c d)
    have hL : (∑ a, (∑ p, ∑ q, u.coords p * v.coords q * A.mulTable p q a) * A.mulTable a c e) = ∑ p, ∑ q, ∑ a,
        u.coords p * v.coords q * (A.mulTable p q a * A.mulTable a c e) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by ring
    have hR : (∑ d, (∑ p, u.coords p * A.mulTable p d e) * (∑ q, v.coords q * A.mulTable q c d)) = ∑ p, ∑ q, ∑ d,
        u.coords p * v.coords q * (A.mulTable q c d * A.mulTable p d e) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hL, hR]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      simp_rw [← Finset.mul_sum, A.mul_assoc_law]
  map_zero' := by apply Matrix.ext; intro c b; change (∑ a, 0 * A.mulTable a b c) = 0; simp
  map_add' u v := by
    apply Matrix.ext; intro c b; change (∑ a, (u.coords a + v.coords a) * A.mulTable a b c) = _
    simp_rw [add_mul, Finset.sum_add_distrib]; rfl
  commutes' r := by
    apply Matrix.ext; intro c b
    change (∑ a, (r * A.oneVec a) * A.mulTable a b c) = (algebraMap F (Matrix (Fin k) (Fin k) F) r) c b
    have h : (∑ a : Fin k, (r * A.oneVec a) * A.mulTable a b c) = r * ∑ a : Fin k, A.oneVec a * A.mulTable a b c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h, A.one_mul_law]; simp [Matrix.algebraMap_matrix_apply, eq_comm]
/-- Left-regular matrix embedding `BasisElem A →ₐ[F] Matrix (Fin k) (Fin k) F` is injective. -/
theorem leftRegMatrix_injective {F : Type} [CommRing F] {k : Nat} (A : BasisCommAlgebra F k) : Function.Injective
    (leftRegMatrix A) := by
  intro u v huv; ext c
  have hact : ∀ w : BasisElem A, ((leftRegMatrix A w).mulVec A.oneVec) c = w.coords c := fun w => by
    have hc := congrFun (congrArg coords (mul_one w)) c
    change (∑ a, ∑ b, w.coords a * A.oneVec b * A.mulTable a b c) = w.coords c at hc
    simp only [Matrix.mulVec, dotProduct, leftRegMatrix, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
    rw [← hc, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [← hact u, ← hact v, huv]
end BasisElem
/-- A linear factor `A₀ + ∑_{j : Fin n} A_j X_j` of a depth-2 (`ΠΣ`) circuit over `R` (`Eq. (1)`). -/
structure CommAlgLinearFactor (R : Type*) (n : Nat) where
  constCoeff : R
  varCoeffs : Fin n → R
deriving DecidableEq
namespace CommAlgLinearFactor
/-- Symbolic polynomial `C A₀ + ∑_{j : Fin n} C A_j * X_j ∈ MvPolynomial (Fin n) R`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {n : Nat} (T : CommAlgLinearFactor R n) :
    MvPolynomial (Fin n) R := C T.constCoeff + ∑ j : Fin n, C (T.varCoeffs j) * X j
/-- Point evaluation `A₀ + ∑_{j : Fin n} x_j • A_j ∈ R` at `x : Fin n → F`. -/
def evalAt {F : Type*} [CommSemiring F] {R : Type*} [CommSemiring R] [Algebra F R] {n : Nat}
    (T : CommAlgLinearFactor R n) (x : Fin n → F) : R := T.constCoeff + ∑ j : Fin n, x j • T.varCoeffs j
/-- Push a `CommAlgLinearFactor R n` along a function `φ : R → S`. -/
def map {R S : Type*} {n : Nat} (φ : R → S) (T : CommAlgLinearFactor R n) : CommAlgLinearFactor S n :=
  ⟨φ T.constCoeff, fun j => φ (T.varCoeffs j)⟩
/-- `MvPolynomial.map φ T.toMvPoly = (T.map φ).toMvPoly` for any ring homomorphism `φ : R →+* S`. -/
theorem map_toMvPoly {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat} (φ : R →+* S) (T : CommAlgLinearFactor
    R n) : MvPolynomial.map φ T.toMvPoly = (T.map φ).toMvPoly := by
  simp [toMvPoly, map, MvPolynomial.map_C, MvPolynomial.map_X]
/-- Predicate stating that `T` contains at least one unit coefficient (`A₀ ∈ Rˣ` or `∃ j, A_j ∈ Rˣ`). -/
def HasUnitCoeff {R : Type*} [Monoid R] {n : Nat} (T : CommAlgLinearFactor R n) : Prop :=
  IsUnit T.constCoeff ∨ ∃ j : Fin n, IsUnit (T.varCoeffs j)
end CommAlgLinearFactor
/-- A depth-2 (`ΠΣ`) circuit over a commutative algebra `R`: a list of `CommAlgLinearFactor R n`. -/
abbrev CommAlgDepth2Circuit (R : Type*) (n : Nat) := List (CommAlgLinearFactor R n)
/-- Symbolic polynomial `∏_{T ∈ D} T(X) ∈ MvPolynomial (Fin n) R` of a depth-2 circuit over `R`. -/
noncomputable def evalCommAlgCircuit {R : Type*} [CommSemiring R] {n : Nat} (D : CommAlgDepth2Circuit R n) :
    MvPolynomial (Fin n) R := (D.map CommAlgLinearFactor.toMvPoly).prod
/-- Concatenation of `CommAlgDepth2Circuit`s multiplies their symbolic polynomials. -/
theorem evalCommAlgCircuit_append {R : Type*} [CommSemiring R] {n : Nat} (D₁ D₂ : CommAlgDepth2Circuit R n) :
    evalCommAlgCircuit (D₁ ++ D₂) = evalCommAlgCircuit D₁ * evalCommAlgCircuit D₂ := by
  simp [evalCommAlgCircuit, List.map_append, List.prod_append]
/-- Direct point evaluation `∏_{T ∈ D} T(x) ∈ R` at `x : Fin n → F`. -/
def evalAtCommAlgCircuit {F : Type*} [CommSemiring F] {R : Type*} [CommSemiring R] [Algebra F R] {n : Nat} (D :
    CommAlgDepth2Circuit R n) (x : Fin n → F) : R := (D.map fun T => T.evalAt x).prod
/-- Push a `CommAlgDepth2Circuit R n` along a function `φ : R → S`. -/
def mapCommAlgCircuit {R S : Type*} {n : Nat} (φ : R → S) (D : CommAlgDepth2Circuit R n) : CommAlgDepth2Circuit S n :=
  D.map (CommAlgLinearFactor.map φ)
/-- `MvPolynomial.map φ` commutes with `evalCommAlgCircuit`. -/
theorem map_evalCommAlgCircuit {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat} (φ : R →+* S) (D :
    CommAlgDepth2Circuit R n) : MvPolynomial.map φ (evalCommAlgCircuit D) = evalCommAlgCircuit (mapCommAlgCircuit φ D)
    := by
  induction D with
  | nil => simp [evalCommAlgCircuit, mapCommAlgCircuit]
  | cons T tl ih => unfold evalCommAlgCircuit mapCommAlgCircuit at ih ⊢; simp [CommAlgLinearFactor.map_toMvPoly, ih]
/-- Symbolic evaluation via `MvPolynomial.eval (fun j => algebraMap F R (x j))` agrees with `evalAtCommAlgCircuit`. -/
theorem eval_evalCommAlgCircuit {F : Type*} [CommSemiring F] {R : Type*} [CommSemiring R] [Algebra F R] {n : Nat} (D :
    CommAlgDepth2Circuit R n) (x : Fin n → F) : MvPolynomial.eval (fun j => algebraMap F R (x j)) (evalCommAlgCircuit
    D) = evalAtCommAlgCircuit D x := by
  induction D with
  | nil => simp [evalCommAlgCircuit, evalAtCommAlgCircuit]
  | cons T tl ih =>
      unfold evalCommAlgCircuit evalAtCommAlgCircuit at ih ⊢; simp only [List.map_cons, List.prod_cons, map_mul, ih]
      congr 1; unfold CommAlgLinearFactor.toMvPoly CommAlgLinearFactor.evalAt
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_comm]

/-! ## Section 2: Characteristic-Free Fitting's Lemma & Guarded Idempotent Splitting (`Thm 3.2`) -/
private theorem nat_desc_stabilize (r : Nat → Nat) (k : Nat) (h0 : r 0 ≤ k) (hmono : ∀ t : Nat, r (t + 1) ≤ r t) : ∃ s
    ≤ k, r (s + 1) = r s := by
  induction k generalizing r with
  | zero => have h1 := hmono 0; exact ⟨0, le_rfl, by omega⟩
  | succ k ih =>
      by_cases h10 : r 1 = r 0
      · exact ⟨0, Nat.zero_le _, h10⟩
      · have hr1 : r 1 ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le (lt_of_le_of_ne (hmono 0) h10) h0)
        rcases ih (fun t => r (t + 1)) hr1 (fun t => hmono (t + 1)) with ⟨s, hs, heq⟩
        exact ⟨s + 1, Nat.succ_le_succ hs, heq⟩
/-- **Characteristic-Free Fitting's Lemma (`fitting_lemma_char_free`):** Over **every** field `[Field F]` and
`k`-dimensional `F`-space `V`, `ker(f ^ k) ⊓ range(f ^ k) = ⊥`, `ker(f ^ k) ⊔ range(f ^ k) = ⊤`, `range(f ^ (2k)) =
range(f ^ k)`, and `ker(f ^ (2k)) = ker(f ^ k)`. -/
theorem fitting_lemma_char_free {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : V →ₗ[F] V) :
    let k := Module.finrank F V
    LinearMap.range (f ^ (2 * k)) = LinearMap.range (f ^ k) ∧ LinearMap.ker (f ^ (2 * k)) = LinearMap.ker (f ^ k) ∧
    LinearMap.ker (f ^ k) ⊓ LinearMap.range (f ^ k) = ⊥ ∧ LinearMap.ker (f ^ k) ⊔ LinearMap.range (f ^ k) = ⊤ := by
  set k := Module.finrank F V
  have hrange_le : ∀ t : Nat, LinearMap.range (f ^ (t + 1)) ≤ LinearMap.range (f ^ t) := fun t _ ⟨x, hx⟩ =>
    ⟨f x, by simpa [pow_succ, Module.End.mul_apply] using hx⟩
  rcases nat_desc_stabilize (fun t => Module.finrank F (LinearMap.range (f ^ t))) k
    (Submodule.finrank_le _) (fun t => Submodule.finrank_mono (hrange_le t)) with ⟨s, hs, hrs⟩
  have hstab1 : LinearMap.range (f ^ (s + 1)) = LinearMap.range (f ^ s) :=
    Submodule.eq_of_le_of_finrank_eq (hrange_le s) hrs
  have hstab : ∀ m : Nat, LinearMap.range (f ^ (s + m)) = LinearMap.range (f ^ s) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        refine le_antisymm ((hrange_le (s + m)).trans ih.le) ?_
        rw [← ih]; rintro _ ⟨x, rfl⟩
        rcases (hstab1.symm ▸ ⟨x, rfl⟩ : (f ^ s) x ∈ LinearMap.range (f ^ (s + 1))) with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        calc (f ^ (s + m + 1)) u = (f ^ m) ((f ^ (s + 1)) u) := by
              rw [show s + m + 1 = m + (s + 1) by omega, pow_add, Module.End.mul_apply]
          _ = (f ^ m) ((f ^ s) x) := by rw [hu]
          _ = (f ^ (s + m)) x := by rw [show s + m = m + s by omega, pow_add, Module.End.mul_apply]
  have hRange : LinearMap.range (f ^ (2 * k)) = LinearMap.range (f ^ k) := by
    have h1 := hstab (2 * k - s); have h2 := hstab (k - s)
    rw [Nat.add_sub_of_le (by omega : s ≤ 2 * k)] at h1; rw [Nat.add_sub_of_le hs] at h2; exact h1.trans h2.symm
  have hker_le : LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (2 * k)) := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [two_mul, pow_add, Module.End.mul_apply, hx, map_zero]
  have hker_dim : Module.finrank F (LinearMap.ker (f ^ k)) = Module.finrank F (LinearMap.ker (f ^ (2 * k))) := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (f ^ k)
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (f ^ (2 * k)); rw [hRange] at hrn2; omega
  have hKer : LinearMap.ker (f ^ (2 * k)) = LinearMap.ker (f ^ k) :=
    (Submodule.eq_of_le_of_finrank_eq hker_le hker_dim).symm
  refine ⟨hRange, hKer, ?_, ?_⟩
  · rw [eq_bot_iff]; rintro y ⟨hyk, ⟨u, rfl⟩⟩; have hu2 : u ∈ LinearMap.ker (f ^ (2 * k)) := by
      rw [LinearMap.mem_ker, two_mul, pow_add, Module.End.mul_apply]; exact hyk
    rw [hKer, LinearMap.mem_ker] at hu2; exact hu2
  · rw [eq_top_iff]; intro x _
    rcases (hRange.symm ▸ ⟨x, rfl⟩ : (f ^ k) x ∈ LinearMap.range (f ^ (2 * k))) with ⟨u, hu⟩
    have hsub : x - (f ^ k) u ∈ LinearMap.ker (f ^ k) := by
      rw [LinearMap.mem_ker, map_sub, ← hu, two_mul, pow_add, Module.End.mul_apply, sub_self]
    exact (sub_add_cancel x ((f ^ k) u)) ▸ Submodule.add_mem_sup hsub ⟨u, rfl⟩
private def lmulLin (F : Type*) [CommSemiring F] {R : Type*} [CommSemiring R] [Algebra F R] (z : R) : R →ₗ[F] R where
  toFun x := z * x; map_add' := mul_add z; map_smul' _ _ := by simp [Algebra.smul_def, mul_left_comm]
private theorem lmulLin_pow_apply {F : Type*} [CommSemiring F] {R : Type*} [CommSemiring R] [Algebra F R] (z : R) (m :
    Nat) (x : R) : ((lmulLin F z) ^ m) x = z ^ m * x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Module.End.mul_apply, ih]; change z ^ m * (z * x) = z ^ (m + 1) * x; rw [pow_succ, mul_assoc]
/-- Direct-product `F`-algebra splitting `R ≃ₐ[F] (R ⧸ Ideal.span {1 - v}) × (R ⧸ Ideal.span {v})` induced by any
idempotent `v : R` (`v * v = v`). -/
noncomputable def idempotentQuotProdEquiv (F : Type*) [CommRing F] {R : Type*} [CommRing R] [Algebra F R] (v : R) (hv
    : v * v = v) : R ≃ₐ[F] (R ⧸ Ideal.span ({1 - v} : Set R)) × (R ⧸ Ideal.span ({v} : Set R)) := by
  let I1 : Ideal R := Ideal.span ({1 - v} : Set R); let I2 : Ideal R := Ideal.span ({v} : Set R)
  let φ : R →ₐ[F] (R ⧸ I1) × (R ⧸ I2) := (Ideal.Quotient.mkₐ F I1).prod (Ideal.Quotient.mkₐ F I2)
  have h1 : ∀ r ∈ I1, r * v = 0 := fun r hr => by
    rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
    calc (1 - v) * a * v = a * (v - v * v) := by ring
      _ = 0 := by rw [hv, sub_self, mul_zero]
  have h2 : ∀ r ∈ I2, r * (1 - v) = 0 := fun r hr => by
    rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
    calc v * a * (1 - v) = a * (v - v * v) := by ring
      _ = 0 := by rw [hv, sub_self, mul_zero]
  refine AlgEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun ⟨q₁, q₂⟩ => ?_⟩
  · have hq1 : x - y ∈ I1 := Ideal.Quotient.eq.mp (congrArg Prod.fst hxy)
    have hq2 : x - y ∈ I2 := Ideal.Quotient.eq.mp (congrArg Prod.snd hxy)
    have hsum : x - y = (x - y) * v + (x - y) * (1 - v) := (by ring)
    rw [h1 _ hq1, h2 _ hq2, add_zero] at hsum; exact sub_eq_zero.mp hsum
  · refine Quotient.inductionOn₂ q₁ q₂ fun r₁ r₂ => ⟨r₁ * v + r₂ * (1 - v), Prod.ext ?_ ?_⟩
    · exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r₂ - r₁, by ring⟩)
    · exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r₁ - r₂, by ring⟩)
/-- **`Theorem 3.2` (`FSTTCS Lemma 13`, Repaired Guarded Idempotent Splitting, `[SSS09-E2a, E2b]`):** Over **every**
`[Field F]` and `k`-dimensional commutative `F`-algebra `R`, any singular (`¬IsUnit z`) and non-nilpotent (`z ^ k ≠
0`) element `z` yields an idempotent `v = z ^ k * u ∉ {0, 1}` splitting `R`. -/
theorem theorem3_2_guarded_idempotent_split {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]
    [FiniteDimensional F R] (z : R) (hsing : ¬IsUnit z) (hnilp : z ^ Module.finrank F R ≠ 0) : ∃ v : R, v * v = v ∧ v
    ≠ 0 ∧ v ≠ 1 ∧ z ^ Module.finrank F R * (1 - v) = 0 ∧ 0 < Module.finrank F (R ⧸ Ideal.span ({1 - v} : Set R)) ∧ 0 <
    Module.finrank F (R ⧸ Ideal.span ({v} : Set R)) ∧ Module.finrank F (R ⧸ Ideal.span ({1 - v} : Set R)) +
    Module.finrank F (R ⧸ Ideal.span ({v} : Set R)) = Module.finrank F R := by
  set k := Module.finrank F R; rcases fitting_lemma_char_free (lmulLin F z) with ⟨_, _, _, hSup⟩
  have h1mem : (1 : R) ∈ LinearMap.ker ((lmulLin F z) ^ k) ⊔
      LinearMap.range ((lmulLin F z) ^ k) := hSup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1mem with ⟨x₀, hx₀, v, ⟨u, hvu⟩, hx₀v⟩
  rw [LinearMap.mem_ker, lmulLin_pow_apply] at hx₀; rw [lmulLin_pow_apply] at hvu
  have hzk : z ^ k * (1 - v) = 0 := (by rw [← eq_sub_iff_add_eq.mpr hx₀v]; exact hx₀); have hidem : v * v = v := by
    have hmul : v * (1 - v) = 0 := by
      calc v * (1 - v) = (z ^ k * u) * (1 - v) := by rw [hvu]
        _ = u * (z ^ k * (1 - v)) := by ring
        _ = 0 := by rw [hzk, mul_zero]
    exact (sub_eq_zero.mp (by simpa [mul_sub, mul_one] using hmul)).symm
  have hv0 : v ≠ 0 := fun h0 => hnilp (by simpa [h0] using hzk)
  have hv1 : v ≠ 1 := fun h1 => hsing <| by
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have : Subsingleton R := Module.finrank_zero_iff.mp (by omega : Module.finrank F R = 0)
      exact hnilp (Subsingleton.elim _ _)
    rw [h1] at hvu; refine isUnit_iff_exists_inv.mpr ⟨z ^ (k - 1) * u, ?_⟩
    calc z * (z ^ (k - 1) * u) = (z * z ^ (k - 1)) * u := by ring
      _ = z ^ k * u := by rw [mul_comm z, ← pow_succ, Nat.sub_add_cancel hkpos]
      _ = 1 := hvu
  let e := idempotentQuotProdEquiv F v hidem
  have hsum : Module.finrank F (R ⧸ Ideal.span ({1 - v} : Set R)) + Module.finrank F (R ⧸ Ideal.span ({v} : Set R)) =
      k := by
    rw [← Module.finrank_prod, ← LinearEquiv.finrank_eq e.toLinearEquiv]
  have : Nontrivial (R ⧸ Ideal.span ({1 - v} : Set R)) := ⟨⟨1, 0, fun h10 => hv0 <| by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10) with ⟨a, ha⟩
    calc v = 1 * v := (one_mul v).symm
      _ = ((1 - v) * a) * v := congrArg (· * v) ha
      _ = a * (v - v * v) := by ring
      _ = 0 := by rw [hidem, sub_self, mul_zero]⟩⟩
  have : Nontrivial (R ⧸ Ideal.span ({v} : Set R)) := ⟨⟨1, 0, fun h10 => hv1 <| by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10) with ⟨a, ha⟩
    have hsub : 1 - v = 0 := by
      calc 1 - v = 1 * (1 - v) := (one_mul _).symm
        _ = (v * a) * (1 - v) := congrArg (· * (1 - v)) ha
        _ = a * (v - v * v) := by ring
        _ = 0 := by rw [hidem, sub_self, mul_zero]
    exact (sub_eq_zero.mp hsub).symm⟩⟩
  exact ⟨v, hidem, hv0, hv1, hzk, Module.finrank_pos, Module.finrank_pos, hsum⟩
/-- Explicit `2`-dimensional extension `𝔽₄ = 𝔽₂[t]/(t² + t + 1)` over `ZMod 2` (`[SSS09-E2a]`). -/
@[ext] structure F2Field4 where
  a : ZMod 2
  b : ZMod 2
deriving DecidableEq, Fintype
/-- Scalar action of `ZMod 2` on `F2Field4`. -/
instance F2Field4.instSMul : SMul (ZMod 2) F2Field4 := ⟨fun r x => ⟨r * x.a, r * x.b⟩⟩
/-- Commutative ring structure on `F2Field4` (`t² = t + 1`). -/
instance F2Field4.instCommRing : CommRing F2Field4 where
  add x y := ⟨x.a + y.a, x.b + y.b⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.a, -x.b⟩; sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul x y := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩; one := ⟨1, 0⟩
  add_assoc := (by decide); zero_add := (by decide); add_zero := (by decide); add_comm := (by decide)
  nsmul n x := ⟨n • x.a, n • x.b⟩; nsmul_zero x := (by ext <;> exact zero_nsmul _)
  nsmul_succ n x := (by ext <;> exact succ_nsmul _ n); sub_eq_add_neg := (by decide); neg_add_cancel := (by decide)
  zsmul n x := ⟨n • x.a, n • x.b⟩; zsmul_zero' x := (by ext <;> exact zero_zsmul _)
  zsmul_succ' n x := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := (by ext <;> exact SubNegMonoid.zsmul_neg' n _)
  mul_assoc := (by decide); one_mul := (by decide); mul_one := (by decide); mul_comm := (by decide)
  left_distrib := (by decide); right_distrib := (by decide); zero_mul := (by decide); mul_zero := (by decide)
/-- Explicit `3`-dimensional local ring `𝔽₂[u]/(u³)` over `ZMod 2` (`[SSS09-E2a, E2b]`). -/
@[ext] structure F2Trunc3 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
deriving DecidableEq, Fintype
/-- Commutative ring structure on `F2Trunc3` (`u³ = 0`). -/
instance F2Trunc3.instCommRing : CommRing F2Trunc3 where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩; zero := ⟨0, 0, 0⟩; neg x := ⟨-x.c0, -x.c1, -x.c2⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩; one := ⟨1, 0, 0⟩
  mul x y := ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩
  add_assoc := (by decide); zero_add := (by decide); add_zero := (by decide); add_comm := (by decide)
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩; nsmul_zero x := (by ext <;> exact zero_nsmul _)
  nsmul_succ n x := (by ext <;> exact succ_nsmul _ n); sub_eq_add_neg := (by decide); neg_add_cancel := (by decide)
  zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩; zsmul_zero' x := (by ext <;> exact zero_zsmul _)
  zsmul_succ' n x := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := (by ext <;> exact SubNegMonoid.zsmul_neg' n _)
  mul_assoc := (by decide); one_mul := (by decide); mul_one := (by decide); mul_comm := (by decide)
  left_distrib := (by decide); right_distrib := (by decide); zero_mul := (by decide); mul_zero := (by decide)
/-- **`[SSS09-E2a]` Non-ACF Characteristic-`2` Fitting Splitting Witness (`𝔽₄ × 𝔽₂[u]/(u³)`):** `z = (t, u)` has no
`𝔽₂`-eigenvalue on `𝔽₄`, yet Fitting's `z ^ 5 * (t, 0) = (1, 0)` extracts `(1, 0)`. -/
theorem sss09_e2a_f2_non_acf_fitting_witness :
    let t4 : F2Field4 := ⟨0, 1⟩; let u3 : F2Trunc3 := ⟨0, 1, 0⟩
    let z : F2Field4 × F2Trunc3 := (t4, u3); let v : F2Field4 × F2Trunc3 := z ^ 5 * (t4, 0)
    (∀ μ : ZMod 2, ∀ x : F2Field4, x ≠ 0 → t4 * x ≠ μ • x) ∧
    ¬IsUnit z ∧ z ^ 5 ≠ 0 ∧ v * v = v ∧ v ≠ 0 ∧ v ≠ 1 ∧ v = (1, 0) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro hu; rcases isUnit_iff_exists_inv.mp hu with ⟨w, hw⟩; exact absurd hw (by revert w; decide)
/-- **`[SSS09-E2b]` Nilpotent & Unit Trap Falsification Witnesses on `𝔽₂[u]/(u³)`:** Nilpotent non-unit `zNil = u`
yields only `0`, and unit `zUnit = 1 + u` yields only `0, 1`. -/
theorem sss09_e2b_nilpotent_and_unit_traps :
    let zNil : F2Trunc3 := ⟨0, 1, 0⟩; let zUnit : F2Trunc3 := ⟨1, 1, 0⟩
    (¬IsUnit zNil ∧ zNil ^ 3 = 0 ∧ ∀ w : F2Trunc3, zNil ^ 3 * w = 0) ∧ (IsUnit zUnit ∧ zUnit ^ 3 ≠ 0 ∧
      ∀ w : F2Trunc3, (zUnit ^ 3 * w) * (zUnit ^ 3 * w) = zUnit ^ 3 * w → zUnit ^ 3 * w = 0 ∨ zUnit ^ 3 * w = 1) := by
  refine ⟨⟨?_, by decide, by decide⟩,
    ⟨isUnit_iff_exists_inv.mpr ⟨⟨1, 1, 1⟩, by decide⟩, by decide, by decide⟩⟩
  intro hu; rcases isUnit_iff_exists_inv.mp hu with ⟨w, hw⟩; exact absurd hw (by revert w; decide)
/-- A nontrivial commutative ring is **local with nilpotent maximal ideal** (`IsLocalCommAlg R`) when every non-unit
is nilpotent (`∀ z, ¬IsUnit z → IsNilpotent z`). -/
def IsLocalCommAlg (R : Type*) [CommRing R] : Prop := Nontrivial R ∧ ∀ z : R, ¬IsUnit z → IsNilpotent z
private theorem isLocalCommAlg_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (h : IsLocalCommAlg
    R) : IsLocalCommAlg S := by
  have : Nontrivial R := h.1; refine ⟨e.symm.toEquiv.nontrivial, fun s hs => ?_⟩
  rcases h.2 (e.symm s) (fun hu => hs (by simpa using hu.map e.toRingHom)) with ⟨n, hn⟩
  exact ⟨n, by simpa [← map_pow] using congrArg e hn⟩
private noncomputable def quotBotAlgEquiv (F : Type*) [CommRing F] {R : Type*} [CommRing R] [Algebra F R] : (R ⧸ (⊥ :
    Ideal R)) ≃ₐ[F] R := AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (⊥ : Ideal R) (AlgHom.id F R) fun _ hr => by simpa using hr)
    ⟨fun q₁ q₂ h => by
      rcases Ideal.Quotient.mk_surjective q₁ with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective q₂ with ⟨b, rfl⟩; change a = b at h; rw [h],
     fun r => ⟨Ideal.Quotient.mk ⊥ r, rfl⟩⟩
private noncomputable def quotQuotComapAlgEquiv (F : Type*) [CommRing F] {R : Type*} [CommRing R] [Algebra F R] (I :
    Ideal R) (J : Ideal (R ⧸ I)) : ((R ⧸ I) ⧸ J) ≃ₐ[F] (R ⧸ J.comap (Ideal.Quotient.mk I)) := by
  let K : Ideal R := J.comap (Ideal.Quotient.mk I)
  let ψ : R →ₐ[F] (R ⧸ I) ⧸ J := (Ideal.Quotient.mkₐ F J).comp (Ideal.Quotient.mkₐ F I)
  refine (AlgEquiv.ofBijective (Ideal.Quotient.liftₐ K ψ fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr hr)
    ⟨fun q₁ q₂ h => by
      rcases Ideal.Quotient.mk_surjective q₁ with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective q₂ with ⟨b, rfl⟩
      have hsub : Ideal.Quotient.mk J (Ideal.Quotient.mk I (a - b)) = 0 := by
        change ψ (a - b) = 0; rw [map_sub, sub_eq_zero]; exact h
      have hmem : a - b ∈ K := Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem),
     fun q => by
      rcases Ideal.Quotient.mk_surjective q with ⟨q₁, rfl⟩
      rcases Ideal.Quotient.mk_surjective q₁ with ⟨r, rfl⟩; exact ⟨Ideal.Quotient.mk K r, rfl⟩⟩).symm
/-- **Recursive Local Decomposition Theorem (`theorem3_2_local_product_decomposition`):** Over **every** `[Field F]`,
every finite-dimensional commutative `F`-algebra `R` decomposes via a list `Is : List (Ideal R)` (`Is.length ≤ dim_F
R`) into local `F`-algebras `R ⧸ I` with bijective product map. -/
theorem theorem3_2_local_product_decomposition (F : Type) [Field F] (R : Type) [CommRing R] [Algebra F R]
    [FiniteDimensional F R] : ∃ Is : List (Ideal R), Is.length ≤ Module.finrank F R ∧ (∀ I ∈ Is, IsLocalCommAlg (R ⧸
    I) ∧ 1 ≤ Module.finrank F (R ⧸ I)) ∧ ((Is.map fun I => Module.finrank F (R ⧸ I)).sum = Module.finrank F R) ∧ (∀ r
    : R, r = 0 ↔ ∀ I ∈ Is, Ideal.Quotient.mk I r = 0) ∧ Function.Bijective (fun (r : R) (i : Fin Is.length) =>
    Ideal.Quotient.mk (Is.get i) r) := by
  classical
  have hmain : ∀ (k : Nat) (S : Type) [CommRing S] [Algebra F S] [FiniteDimensional F S], Module.finrank F S = k → ∃
      Is : List (Ideal S), Is.length ≤ k ∧ (∀ I ∈ Is, IsLocalCommAlg (S ⧸ I) ∧ 1 ≤ Module.finrank F (S ⧸ I)) ∧
      ((Is.map fun I => Module.finrank F (S ⧸ I)).sum = k) ∧ (∀ s : S, s = 0 ↔ ∀ I ∈ Is, Ideal.Quotient.mk I s = 0) :=
      by
    intro k; refine Nat.strong_induction_on k fun k ih S _ _ _ hk => ?_
    by_cases hk0 : k = 0
    · subst hk0; have hsub : Subsingleton S := Module.finrank_zero_iff.mp hk
      exact ⟨[], le_rfl, by simp, by simp, fun s => ⟨fun _ => by simp, fun _ => hsub.elim s 0⟩⟩
    · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0; have hnt : Nontrivial S := by
        by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
        have h0 : Module.finrank F S = 0 := Module.finrank_zero_of_subsingleton; omega
      by_cases hall : ∀ z : S, ¬IsUnit z → z ^ k = 0
      · have hlocS : IsLocalCommAlg S := ⟨hnt, fun z hz => ⟨k, hall z hz⟩⟩
        let eb := quotBotAlgEquiv F (R := S)
        have hdim : Module.finrank F (S ⧸ (⊥ : Ideal S)) = k := (LinearEquiv.finrank_eq eb.toLinearEquiv).trans hk
        refine ⟨[⊥], hkpos, ?_, by simp [hdim], fun _ => ?_⟩
        · intro I hI; rw [List.mem_singleton.mp hI]
          exact ⟨isLocalCommAlg_of_ringEquiv eb.symm.toRingEquiv hlocS, by omega⟩
        · simp only [List.mem_singleton, forall_eq, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot]
      · push Not at hall; rcases hall with ⟨z, hsing, hnilp⟩
        rcases theorem3_2_guarded_idempotent_split (F := F) z hsing (hk ▸ hnilp) with ⟨v, hv, _, _, _, _, _, hsum12⟩
        let I1 : Ideal S := Ideal.span ({1 - v} : Set S); let I2 : Ideal S := Ideal.span ({v} : Set S)
        set k1 := Module.finrank F (S ⧸ I1); set k2 := Module.finrank F (S ⧸ I2)
        have hk12 : k1 + k2 = k := hsum12.trans hk
        rcases ih k1 (by omega) (S ⧸ I1) rfl with ⟨Is1, hlen1, hloc1, hsum1, hzero1⟩
        rcases ih k2 (by omega) (S ⧸ I2) rfl with ⟨Is2, hlen2, hloc2, hsum2, hzero2⟩
        let map1 : Ideal (S ⧸ I1) → Ideal S := fun J => J.comap (Ideal.Quotient.mk I1)
        let map2 : Ideal (S ⧸ I2) → Ideal S := fun J => J.comap (Ideal.Quotient.mk I2)
        let Is : List (Ideal S) := Is1.map map1 ++ Is2.map map2
        refine ⟨Is, by simp [Is]; omega, ?_, ?_, fun s => ⟨fun hs => by subst hs; simp, fun hs => ?_⟩⟩
        · intro K hK; simp only [Is, List.mem_append, List.mem_map] at hK; rcases hK with ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩
          · let eqv := quotQuotComapAlgEquiv F I1 J
            exact ⟨isLocalCommAlg_of_ringEquiv eqv.toRingEquiv (hloc1 J hJ).1,
              (LinearEquiv.finrank_eq eqv.toLinearEquiv) ▸ (hloc1 J hJ).2⟩
          · let eqv := quotQuotComapAlgEquiv F I2 J
            exact ⟨isLocalCommAlg_of_ringEquiv eqv.toRingEquiv (hloc2 J hJ).1,
              (LinearEquiv.finrank_eq eqv.toLinearEquiv) ▸ (hloc2 J hJ).2⟩
        · have hs1 : ((Is1.map map1).map fun K => Module.finrank F (S ⧸ K)) =
              Is1.map fun J => Module.finrank F ((S ⧸ I1) ⧸ J) := by
            rw [List.map_map]; exact List.map_congr_left fun J _ =>
              (LinearEquiv.finrank_eq (quotQuotComapAlgEquiv F I1 J).toLinearEquiv).symm
          have hs2 : ((Is2.map map2).map fun K => Module.finrank F (S ⧸ K)) = Is2.map fun J => Module.finrank F ((S ⧸
              I2) ⧸ J) := by
            rw [List.map_map]; exact List.map_congr_left fun J _ =>
              (LinearEquiv.finrank_eq (quotQuotComapAlgEquiv F I2 J).toLinearEquiv).symm
          simp only [Is, List.map_append, List.sum_append, hs1, hs2, hsum1, hsum2, hk12]
        · apply (idempotentQuotProdEquiv F v hv).injective; rw [map_zero]; apply Prod.ext
          · refine (hzero1 (Ideal.Quotient.mk I1 s)).mpr fun J hJ => Ideal.Quotient.eq_zero_iff_mem.mpr <|
              Ideal.mem_comap.mp (Ideal.Quotient.eq_zero_iff_mem.mp
                (hs (map1 J) (List.mem_append_left _ (List.mem_map_of_mem hJ))))
          · refine (hzero2 (Ideal.Quotient.mk I2 s)).mpr fun J hJ => Ideal.Quotient.eq_zero_iff_mem.mpr <|
              Ideal.mem_comap.mp (Ideal.Quotient.eq_zero_iff_mem.mp
                (hs (map2 J) (List.mem_append_right _ (List.mem_map_of_mem hJ))))
  rcases hmain (Module.finrank F R) R rfl with ⟨Is, hlen, hloc, hsum, hzero⟩
  refine ⟨Is, hlen, hloc, hsum, hzero, ?_⟩
  let Φ : R →ₗ[F] ((i : Fin Is.length) → R ⧸ Is.get i) :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ F (Is.get i)).toLinearMap
  have hinj : Function.Injective Φ := fun a b hab => sub_eq_zero.mp <| (hzero (a - b)).mpr fun I hI => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI; have hi := congrFun hab i
    dsimp only [Φ, LinearMap.pi_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at hi
    rw [map_sub, hi, sub_self]
  have hsum_fin : (∑ i : Fin Is.length, Module.finrank F (R ⧸ Is.get i)) = (Is.map fun I => Module.finrank F (R ⧸
      I)).sum := by
    clear hlen hloc hsum hzero Φ hinj
    induction Is with
    | nil => simp
    | cons I tl ih =>
        dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
        change Module.finrank F (R ⧸ I) + ∑ i : Fin tl.length, Module.finrank F (R ⧸ tl.get i) = _
        rw [List.map_cons, List.sum_cons, ih]
  have hdim_pi : Module.finrank F ((i : Fin Is.length) → R ⧸ Is.get i) = Module.finrank F R := by
    rw [Module.finrank_pi_fintype, hsum_fin, hsum]
  have hker : Module.finrank F (LinearMap.ker Φ) = 0 := (by rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot])
  have hrng : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; have hrn := LinearMap.finrank_range_add_finrank_ker Φ; omega
  exact ⟨hinj, LinearMap.range_eq_top.mp hrng⟩

/-! ## Section 3: Sharp Nakayama Nilpotency `𝔪^k = 0`, Unit Cancellation, & `Theorem 1.6` PIT -/
/-- Unique maximal ideal `{z : R | ¬IsUnit z}` of a local ring `R` satisfying `IsLocalCommAlg R`. -/
def maxIdealLocal (R : Type*) [CommRing R] (hloc : IsLocalCommAlg R) : Ideal R where
  carrier := {z : R | ¬IsUnit z}
  zero_mem' := by have := hloc.1; exact not_isUnit_zero
  add_mem' {a b} ha hb hu := by
    have := hloc.1; exact (Commute.isNilpotent_add (Commute.all a b) (hloc.2 a ha) (hloc.2 b hb)).not_isUnit hu
  smul_mem' _ {_} ha hu := ha (isUnit_of_mul_isUnit_right hu)
/-- **Sharp Nakayama Nilpotency Bound (`local_nonunits_prod_eq_zero`, `[SSS09-E2c]`):** In any `k`-dimensional
commutative `F`-algebra `R` (`k = finrank F R`) satisfying `IsLocalCommAlg R`, **every** `k`-fold product `∏_{i : Fin
k} m_i` of non-units vanishes identically (`𝔪^k = 0`). -/
theorem local_nonunits_prod_eq_zero {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R] [FiniteDimensional F
    R] (hloc : IsLocalCommAlg R) (μ : Fin (Module.finrank F R) → R) (hμ : ∀ i, ¬IsUnit (μ i)) : (∏ i : Fin
    (Module.finrank F R), μ i) = 0 := by
  let k := Module.finrank F R
  let pref (t : Nat) : R := if t ≤ k then ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t), μ i else 0
  have hpref_k : pref k = ∏ i : Fin k, μ i := by
    have hall : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := (by ext i; simp)
    simp only [pref, le_rfl, ↓reduceIte, hall]
  have hpref_step : ∀ t : Nat, pref (t + 1) = pref t * (if h : t < k then μ ⟨t, h⟩ else 0) := fun t => by
    by_cases hlt : t < k
    · have hle1 : t + 1 ≤ k := hlt; have hle0 : t ≤ k := Nat.le_of_lt hlt
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val < t + 1) = insert (⟨t, hlt⟩ : Fin k) (Finset.univ.filter
          (fun i : Fin k => i.val < t)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      simp only [pref, hle1, hle0, hlt, ↓reduceIte, ↓reduceDIte]; rw [hfilt, Finset.prod_insert (by simp), mul_comm]
    · have hnot1 : ¬(t + 1 ≤ k) := by omega
      simp [pref, hlt, hnot1]
  let S : Nat → Submodule F R := fun t => LinearMap.range (lmulLin F (pref t))
  have hS_le : ∀ t : Nat, S (t + 1) ≤ S t := fun t _ ⟨r, hr⟩ =>
    ⟨(if h : t < k then μ ⟨t, h⟩ else 0) * r, by
      change pref t * ((if h : t < k then μ ⟨t, h⟩ else 0) * r) = _; rw [← mul_assoc, ← hpref_step t]; exact hr⟩
  rcases nat_desc_stabilize (fun t => Module.finrank F (S t)) k
    (Submodule.finrank_le _) (fun t => Submodule.finrank_mono (hS_le t)) with ⟨s, hs, hrs⟩
  have hSeq : S (s + 1) = S s := Submodule.eq_of_le_of_finrank_eq (hS_le s) hrs
  by_cases hsk : s = k
  · have h0 : S (k + 1) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨r, rfl⟩; have hnot : ¬(k + 1 ≤ k) := (by omega)
      rw [Submodule.mem_bot]; simp [pref, hnot, lmulLin]
    have hpk_mem : pref k ∈ S k := ⟨1, by simp [lmulLin]⟩
    rw [hsk] at hSeq; rw [← hSeq, h0, Submodule.mem_bot] at hpk_mem; rwa [← hpref_k]
  · have hslt : s < k := lt_of_le_of_ne hs hsk; rcases hloc.2 (μ ⟨s, hslt⟩) (hμ ⟨s, hslt⟩) with ⟨N, hN⟩
    have hsub : ∀ q : Nat, ∀ x ∈ S s, ∃ r : R, pref s * (μ ⟨s, hslt⟩) ^ q * r = x := fun q => by
      induction q with
      | zero => rintro _ ⟨r, rfl⟩; exact ⟨r, by simp [lmulLin]⟩
      | succ q ih =>
          intro x hx; rcases ih x hx with ⟨r, hr⟩
          rcases (hSeq.symm ▸ ⟨r, rfl⟩ : pref s * r ∈ S (s + 1)) with ⟨r', hr'⟩
          have hr'' : pref s * μ ⟨s, hslt⟩ * r' = pref s * r := by
            change pref (s + 1) * r' = pref s * r at hr'; rw [hpref_step s] at hr'; simpa [hslt] using hr'
          refine ⟨r', ?_⟩
          calc pref s * (μ ⟨s, hslt⟩) ^ (q + 1) * r'
              = (μ ⟨s, hslt⟩) ^ q * (pref s * μ ⟨s, hslt⟩ * r') := by rw [pow_succ]; ring
            _ = (μ ⟨s, hslt⟩) ^ q * (pref s * r) := by rw [hr'']
            _ = pref s * (μ ⟨s, hslt⟩) ^ q * r := by ring
            _ = x := hr
    have hps0 : pref s = 0 := by
      rcases hsub N (pref s) ⟨1, by simp [lmulLin]⟩ with ⟨r, hr⟩; rw [hN, mul_zero, zero_mul] at hr; exact hr.symm
    have hzero_ge : ∀ d : Nat, pref (s + d) = 0 := fun d => by
      induction d with | zero => simpa using hps0 | succ d ih => rw [Nat.add_succ, hpref_step (s + d), ih, zero_mul]
    have hpk0 := hzero_ge (k - s); rw [Nat.add_sub_of_le hs] at hpk0; rwa [← hpref_k]
/-- Ideal-power form `(maxIdealLocal R hloc) ^ (Module.finrank F R) = ⊥` (`[SSS09-E2c]`). -/
theorem maxIdealLocal_pow_finrank_eq_bot {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]
    [FiniteDimensional F R] (hloc : IsLocalCommAlg R) : (maxIdealLocal R hloc) ^ Module.finrank F R = ⊥ := by
  let k := Module.finrank F R; let I := maxIdealLocal R hloc
  have haux : ∀ (t : Nat), t ≤ k → ∀ x ∈ I ^ t,
      ∀ g : Fin (k - t) → R, (∀ i, ¬IsUnit (g i)) → x * (∏ i : Fin (k - t), g i) = 0 := fun t => by
    induction t with
    | zero =>
        intro _ x _ g hg; have hg0 := local_nonunits_prod_eq_zero (F := F) hloc g hg
        change x * (∏ i : Fin k, g i) = 0; rw [hg0, mul_zero]
    | succ t ih =>
        intro ht x hx g hg; rw [pow_succ] at hx; refine Submodule.mul_induction_on hx (fun y hy m hm => ?_)
          (fun a b ha hb => by rw [add_mul, ha, hb, add_zero])
        let g' : Fin (k - t) → R := fun j => if h0 : j.val = 0 then m else g ⟨j.val - 1, by omega⟩
        have hg' : ∀ j, ¬IsUnit (g' j) := fun j => by dsimp only [g']; split_ifs <;> [exact hm; exact hg _]
        have hprod : m * (∏ i : Fin (k - (t + 1)), g i) = ∏ j : Fin (k - t), g' j := by
          let e : Fin ((k - (t + 1)) + 1) ≃ Fin (k - t) := finCongr (by omega)
          rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
          exact congrArg₂ (· * ·) (by simp [e, g']) (Finset.prod_congr rfl fun i _ => by simp [e, g'])
        calc (y * m) * (∏ i : Fin (k - (t + 1)), g i) = y * (m * ∏ i, g i) := by ring
          _ = y * (∏ j : Fin (k - t), g' j) := by rw [hprod]
          _ = 0 := ih (Nat.le_of_succ_le ht) y hy g' hg'
  rw [eq_bot_iff]; intro x hx
  have h0 := haux k le_rfl x hx (fun i => Fin.elim0 (Nat.sub_self k ▸ i)) (fun i => Fin.elim0 (Nat.sub_self k ▸ i))
  have h1 : (∏ i : Fin (k - k), Fin.elim0 (Nat.sub_self k ▸ i) : R) = 1 := by
    convert Finset.prod_empty; ext i; exact Fin.elim0 (Nat.sub_self k ▸ i)
  simpa [h1] using h0
/-- **`[SSS09-E2c]` Truncated Polynomial Sharpness Witness (`sss09_e2c_nilpotency_sharp`):** Over **every** `[Field
F]`, in `F[X]/(X^{m+1})`, `t = mk X` satisfies `t ^ m ≠ 0` and `t ^ (m + 1) = 0`. -/
theorem sss09_e2c_nilpotency_sharp (F : Type*) [Field F] (m : Nat) :
    let I : Ideal (Polynomial F) := Ideal.span ({Polynomial.X ^ (m + 1)} : Set (Polynomial F))
    let t : Polynomial F ⧸ I := Ideal.Quotient.mk I Polynomial.X
    ¬IsUnit t ∧ t ^ m ≠ 0 ∧ t ^ (m + 1) = 0 := by
  intro I t; have htm1 : t ^ (m + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have htm : t ^ m ≠ 0 := fun h0 => by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨q, hq⟩
    have hq_nz : q ≠ 0 := fun hqz => pow_ne_zero m (Polynomial.X_ne_zero (R := F)) (by simp [hqz] at hq)
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq_nz,
      Polynomial.natDegree_X_pow] at hdeg; omega
  have : Nontrivial (Polynomial F ⧸ I) := ⟨⟨t ^ m, 0, htm⟩⟩; exact ⟨IsNilpotent.not_isUnit ⟨m + 1, htm1⟩, htm, htm1⟩
private theorem coeff_add_poly {σ R : Type*} [CommSemiring R] (P Q : MvPolynomial σ R) (e : σ →₀ ℕ) : (P + Q).coeff e
    = P.coeff e + Q.coeff e := by
  rw [AddMonoidAlgebra.coeff_add]; rfl
/-- **Unit-Factor Cancellation (`commAlgLinearFactor_mul_eq_zero_iff`, `Theorem 1.6` Step 2):** Over **every**
commutative ring `R`, `T.HasUnitCoeff` implies `T.toMvPoly * Q = 0 ↔ Q = 0`. -/
theorem commAlgLinearFactor_mul_eq_zero_iff {R : Type*} [CommRing R] {n : Nat} {T : CommAlgLinearFactor R n} (hT :
    T.HasUnitCoeff) (Q : MvPolynomial (Fin n) R) : T.toMvPoly * Q = 0 ↔ Q = 0 := by
  classical
  refine ⟨fun hmul => ?_, fun h0 => by rw [h0, mul_zero]⟩
  by_contra hQ; have hne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  have hterm_coeff : ∀ (a : R) (j : Fin n) (e : Fin n →₀ ℕ), ((C a * X j) * Q).coeff e = ∑ p ∈ Finset.antidiagonal e,
      (if p.1 = Finsupp.single j 1 then a * Q.coeff p.2 else 0) := by
    intro a j e; rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
    by_cases hp1 : p.1 = Finsupp.single j 1
    · rw [hp1]; simp
    · have hne' : Finsupp.single j 1 ≠ p.1 := Ne.symm hp1; simp [hp1, hne']
  rcases hT with hu0 | ⟨j₀, huj⟩
  · obtain ⟨e₀, he₀, hmin⟩ := Q.support.exists_min_image (fun e => e.sum fun _ c => c) hne
    have hcoeff0 := congrArg (fun P : MvPolynomial (Fin n) R => P.coeff e₀) hmul
    rw [show (0 : MvPolynomial (Fin n) R).coeff e₀ = 0 by simp, CommAlgLinearFactor.toMvPoly,
      add_mul, coeff_add_poly, MvPolynomial.coeff_C_mul, Finset.sum_mul, MvPolynomial.coeff_sum] at hcoeff0
    have hsum0 : (∑ j : Fin n, ((C (T.varCoeffs j) * X j) * Q).coeff e₀) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hterm_coeff]; refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hp1
        · have hp_eq : p.1 + p.2 = e₀ := Finset.mem_antidiagonal.mp hp; have hnot : p.2 ∉ Q.support := fun hp2 => by
            have hle := hmin p.2 hp2; have hwt : (e₀.sum fun _ c => c) = 1 + (p.2.sum fun _ c => c) := by
              rw [← hp_eq, hp1, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]; simp
            omega
          rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
        · rfl
    rw [hsum0, add_zero] at hcoeff0; exact (MvPolynomial.mem_support_iff.mp he₀) (hu0.mul_right_eq_zero.mp hcoeff0)
  · obtain ⟨e₀, he₀, hmax⟩ := Q.support.exists_max_image (fun e => e j₀) hne
    let e' : Fin n →₀ ℕ := e₀ + Finsupp.single j₀ 1
    have hcoeff' := congrArg (fun P : MvPolynomial (Fin n) R => P.coeff e') hmul
    rw [show (0 : MvPolynomial (Fin n) R).coeff e' = 0 by simp, CommAlgLinearFactor.toMvPoly,
      add_mul, coeff_add_poly, MvPolynomial.coeff_C_mul, Finset.sum_mul, MvPolynomial.coeff_sum] at hcoeff'
    have hQe' : Q.coeff e' = 0 := by
      by_contra hnz; have hle := hmax e' (MvPolynomial.mem_support_iff.mpr hnz); simp [e'] at hle
    have hvar : ∀ j : Fin n, ((C (T.varCoeffs j) * X j) * Q).coeff e' =
        if j = j₀ then T.varCoeffs j₀ * Q.coeff e₀ else 0 := fun j => by
      rw [hterm_coeff]; by_cases hjj : j = j₀
      · subst hjj; simp only [↓reduceIte]; have hpair : (Finsupp.single j 1, e₀) ∈ Finset.antidiagonal e' := by
          simp [Finset.mem_antidiagonal, e', add_comm]
        rw [Finset.sum_eq_single (Finsupp.single j 1, e₀)]
        · simp
        · intro p hp hne_p; split_ifs with hp1
          · exfalso; apply hne_p
            have hp_eq : p.1 + p.2 = e₀ + Finsupp.single j 1 := Finset.mem_antidiagonal.mp hp
            rw [hp1, add_comm] at hp_eq; exact Prod.ext hp1 (add_right_cancel hp_eq)
          · rfl
        · intro habs; exact absurd hpair habs
      · simp only [hjj, ↓reduceIte]; refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hp1
        · have hp_eq := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hp)) j₀
          simp only [Finsupp.coe_add, Pi.add_apply, hp1, Finsupp.single_eq_of_ne (Ne.symm hjj),
            zero_add, e', Finsupp.single_eq_same] at hp_eq
          have hnot : p.2 ∉ Q.support := fun hp2 => by have hle := hmax p.2 hp2; omega
          rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
        · rfl
    rw [hQe', mul_zero, zero_add, Finset.sum_congr rfl fun j _ => hvar j] at hcoeff'
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff'
    exact (MvPolynomial.mem_support_iff.mp he₀) (huj.mul_right_eq_zero.mp hcoeff')
private theorem local_nonunit_factors_ge_finrank_eq_zero {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]
    [FiniteDimensional F R] {n : Nat} (hloc : IsLocalCommAlg R) (D : CommAlgDepth2Circuit R n) (hnonunit : ∀ T ∈ D,
    ¬T.HasUnitCoeff) (hlen : Module.finrank F R ≤ D.length) : evalCommAlgCircuit D = 0 := by
  classical
  let I := maxIdealLocal R hloc
  have hT_mem : ∀ T ∈ D, ∀ e, T.toMvPoly.coeff e ∈ I := fun T hT e => by
    have hnu := hnonunit T hT; unfold CommAlgLinearFactor.toMvPoly; rw [coeff_add_poly, MvPolynomial.coeff_sum]
    have hc_mem : (C T.constCoeff : MvPolynomial (Fin n) R).coeff e ∈ I := by
      rw [MvPolynomial.coeff_C]; by_cases h0 : 0 = e
      · simp only [h0, ↓reduceIte]; exact fun hu => hnu (Or.inl hu)
      · simp only [h0, ↓reduceIte]; exact I.zero_mem
    refine I.add_mem hc_mem (I.sum_mem fun j _ => ?_)
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
    by_cases hs : Finsupp.single j 1 = e
    · simp only [hs, ↓reduceIte, mul_one]; exact fun hu => hnu (Or.inr ⟨j, hu⟩)
    · simp only [hs, ↓reduceIte, mul_zero]; exact I.zero_mem
  have hprod_mem : ∀ gs : CommAlgDepth2Circuit R n, (∀ T ∈ gs, ∀ e, T.toMvPoly.coeff e ∈ I) →
      ∀ e, (evalCommAlgCircuit gs).coeff e ∈ I ^ gs.length := fun gs => by
    induction gs with
    | nil => intro _ _; simp only [List.length_nil, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | cons T tl ih =>
        intro hgs e; simp only [evalCommAlgCircuit, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        rw [MvPolynomial.coeff_mul]; exact Submodule.sum_mem _ fun p _ => Ideal.mul_mem_mul (hgs T (by simp) p.1)
          (ih (fun T' hT' => hgs T' (by simp [hT'])) p.2)
  set k := Module.finrank F R; rw [← List.take_append_drop k D, evalCommAlgCircuit_append]
  have htake0 : evalCommAlgCircuit (D.take k) = 0 := by
    apply MvPolynomial.ext; intro e; rw [show (0 : MvPolynomial (Fin n) R).coeff e = 0 by simp]
    have hm := hprod_mem (D.take k) (fun T hT => hT_mem T (List.mem_of_mem_take hT)) e
    rw [List.length_take_of_le hlen, maxIdealLocal_pow_finrank_eq_bot (F := F) hloc, Submodule.mem_bot] at hm
    exact hm
  rw [htake0, zero_mul]
/-- Linear coordinate substitution `MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin n) R` (`X_t ↦ ∑_j A_{t,j} X_j`). -/
noncomputable def substHomR {F : Type*} [CommRing F] (R : Type*) [CommRing R] [Algebra F R] {r n : Nat} (A : Matrix
    (Fin r) (Fin n) F) : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun t : Fin r => ∑ j : Fin n, C (algebraMap F R (A t j)) * X j
private theorem substHomR_injective {F : Type*} [CommRing F] (R : Type*) [CommRing R] [Algebra F R] {r n : Nat} (A :
    Matrix (Fin r) (Fin n) F) (Y : Matrix (Fin n) (Fin r) F) (hAY : A * Y = 1) : Function.Injective (substHomR R A) :=
    by
  have hcomp : (substHomR R Y).comp (substHomR R A) = AlgHom.id R (MvPolynomial (Fin r) R) := by
    apply MvPolynomial.algHom_ext; intro t
    simp only [AlgHom.comp_apply, AlgHom.id_apply, substHomR, MvPolynomial.aeval_X, map_sum,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ s : Fin r, (∑ j : Fin n, C (algebraMap F R (A t j)) *
        (C (algebraMap F R (Y j s)) * X s)) = C (algebraMap F R ((A * Y) t s)) * X s := fun s => by
      rw [Matrix.mul_apply, map_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, mul_assoc]
    simp_rw [hrow, hAY, Matrix.one_apply]
    simp [apply_ite (algebraMap F R), apply_ite (C : R →+* MvPolynomial (Fin r) R), ite_mul]
  intro P Q hPQ; have hP := congrArg (fun φ => φ P) hcomp; have hQ := congrArg (fun φ => φ Q) hcomp
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply] at hP hQ; rw [← hP, ← hQ, hPQ]
/-- **`Theorem 1.6` Local Basis-Compression Theorem (`theorem1_6_local_comm_alg_compression_pit`):** Over **every**
`[Field F]` (including `𝔽₂, 𝔽₃`, zero `|F| > d` assumption!) and `k`-dimensional local commutative `F`-algebra `R`,
every `D : CommAlgDepth2Circuit R n` compresses to `r ≤ k ^ 2 ≤ k ^ 3` variables. -/
theorem theorem1_6_local_comm_alg_compression_pit {F : Type} [Field F] {R : Type*} [CommRing R]
    [Algebra F R] [FiniteDimensional F R] {n : Nat} (hloc : IsLocalCommAlg R)
    (D : CommAlgDepth2Circuit R n) :
    let k := Module.finrank F R
    ∃ (r : Nat) (D_comp : CommAlgDepth2Circuit R r), r ≤ k ^ 2 ∧ r ≤ k ^ 3 ∧ D_comp.length ≤ k ∧
      (evalCommAlgCircuit D_comp = 0 ↔ evalCommAlgCircuit D = 0) := by
  classical
  set k := Module.finrank F R; have : Nontrivial R := hloc.1; have hkpos : 1 ≤ k := Module.finrank_pos
  let D' : CommAlgDepth2Circuit R n := D.filter fun T => decide (¬T.HasUnitCoeff)
  have hfilt_iff : evalCommAlgCircuit D = 0 ↔ evalCommAlgCircuit D' = 0 := by
    have hrec : ∀ (gs : CommAlgDepth2Circuit R n) (acc : MvPolynomial (Fin n) R), evalCommAlgCircuit gs * acc = 0 ↔
          evalCommAlgCircuit (gs.filter fun T => decide (¬T.HasUnitCoeff)) * acc = 0 := fun gs => by
      induction gs with
      | nil => intro _; rfl
      | cons T tl ih =>
          intro acc; by_cases hT : T.HasUnitCoeff
          · simp only [List.filter_cons, hT, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            change (T.toMvPoly * evalCommAlgCircuit tl) * acc = 0 ↔ _
            rw [mul_assoc, commAlgLinearFactor_mul_eq_zero_iff hT, ih acc]
          · simp only [List.filter_cons, hT, not_false_eq_true, decide_true, ↓reduceIte]
            change (T.toMvPoly * evalCommAlgCircuit tl) * acc = 0 ↔
              (T.toMvPoly * evalCommAlgCircuit (tl.filter _)) * acc = 0
            rw [show (T.toMvPoly * evalCommAlgCircuit tl) * acc =
                  evalCommAlgCircuit tl * (T.toMvPoly * acc) by ring,
                ih (T.toMvPoly * acc), show evalCommAlgCircuit (tl.filter _) * (T.toMvPoly * acc) =
                  (T.toMvPoly * evalCommAlgCircuit (tl.filter _)) * acc by ring]
    simpa only [mul_one] using hrec D 1
  by_cases hlen : k ≤ D'.length
  · have hz : evalCommAlgCircuit D' = 0 := local_nonunit_factors_ge_finrank_eq_zero (F := F) hloc D'
      (fun T hT => of_decide_eq_true (List.mem_filter.mp hT).2) hlen
    exact ⟨0, [⟨0, fun i => Fin.elim0 i⟩], Nat.zero_le _, Nat.zero_le _, hkpos,
      ⟨fun _ => hfilt_iff.mpr hz, fun _ => by simp [evalCommAlgCircuit, CommAlgLinearFactor.toMvPoly]⟩⟩
  · have hlt : D'.length < k := Nat.lt_of_not_ge hlen
    let b : Module.Basis (Fin k) F R := Module.finBasis F R
    let vecOf (T : CommAlgLinearFactor R n) (a : Fin k) : Fin n → F := fun j => b.repr (T.varCoeffs j) a
    let vecList : List (Fin n → F) := D'.flatMap fun T => (List.finRange k).map (vecOf T)
    have hvlen : vecList.length = D'.length * k := by
      dsimp only [vecList]; induction D' with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; ring
    let S : Finset (Fin n → F) := vecList.toFinset
    let W : Submodule F (Fin n → F) := Submodule.span F (S : Set (Fin n → F))
    set r := Module.finrank F W; have hr_le : r ≤ k ^ 2 := by
      calc r ≤ S.card := finrank_span_finset_le_card S
        _ ≤ vecList.length := List.toFinset_card_le vecList
        _ = D'.length * k := hvlen
        _ ≤ k * k := Nat.mul_le_mul_right k (Nat.le_of_lt hlt)
        _ = k ^ 2 := (sq k).symm
    have hr_le3 : r ≤ k ^ 3 := hr_le.trans (Nat.pow_le_pow_right hkpos (by decide))
    let wb : Module.Basis (Fin r) F W := Module.finBasis F W
    let B : Matrix (Fin r) (Fin n) F := Matrix.of fun t => (wb t : Fin n → F)
    have hrows : LinearIndependent F B.row := by
      have hli := wb.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
      convert hli using 1; funext t; ext j; rfl
    obtain ⟨Y, hBY⟩ := Depth3Circuit.exists_right_inverse_of_rows B hrows
    let coord (v : Fin n → F) : Fin r → F := if hv : v ∈ W then fun t => wb.repr ⟨v, hv⟩ t else 0
    let compressFactor (T : CommAlgLinearFactor R n) : CommAlgLinearFactor R r :=
      ⟨T.constCoeff, fun t => ∑ a : Fin k, (coord (vecOf T a) t) • b a⟩
    let D_comp : CommAlgDepth2Circuit R r := D'.map compressFactor
    have hT_subst : ∀ T ∈ D', substHomR R B (compressFactor T).toMvPoly = T.toMvPoly := fun T hT => by
      have hmem : ∀ a : Fin k, vecOf T a ∈ W := fun a => Submodule.subset_span <|
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩)
      have hvec : ∀ (a : Fin k) (j : Fin n),
          ∑ t : Fin r, coord (vecOf T a) t * B t j = b.repr (T.varCoeffs j) a := fun a j => by
        have hsum := congrArg (fun w : W => (w : Fin n → F) j) (wb.sum_repr ⟨vecOf T a, hmem a⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
        simpa [coord, hmem a, B] using hsum
      unfold CommAlgLinearFactor.toMvPoly compressFactor; dsimp only
      simp only [map_add, substHomR, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        map_sum, map_mul, MvPolynomial.aeval_X]
      congr 1
      calc (∑ t : Fin r, (∑ a : Fin k, C (coord (vecOf T a) t • b a)) *
              ∑ j : Fin n, C (algebraMap F R (B t j)) * X j)
          = ∑ j : Fin n, C (∑ a : Fin k, (∑ t : Fin r, coord (vecOf T a) t * B t j) • b a) * X j := by
            simp_rw [← map_sum (C : R →+* MvPolynomial (Fin n) R), Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [← mul_assoc, ← C.map_mul, ← Finset.sum_mul, ← map_sum (C : R →+* MvPolynomial (Fin n) R)]
            congr 1; apply congrArg C
            have hinner : ∀ (t : Fin r) (a : Fin k), (coord (vecOf T a) t • b a) * algebraMap F R (B t j) =
                  (coord (vecOf T a) t * B t j) • b a := fun t a => by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
            simp_rw [Finset.sum_mul, hinner, Finset.sum_smul]; exact Finset.sum_comm
        _ = ∑ j : Fin n, C (T.varCoeffs j) * X j :=
            Finset.sum_congr rfl fun j _ => by simp_rw [hvec _ j]; rw [b.sum_repr]
    have hprod_subst : substHomR R B (evalCommAlgCircuit D_comp) = evalCommAlgCircuit D' := by
      have hlist : ∀ gs : CommAlgDepth2Circuit R n,
          (∀ T ∈ gs, substHomR R B (compressFactor T).toMvPoly = T.toMvPoly) →
          substHomR R B (evalCommAlgCircuit (gs.map compressFactor)) = evalCommAlgCircuit gs := fun gs => by
        induction gs with
        | nil => intro _; simp [evalCommAlgCircuit]
        | cons T tl ih =>
            intro hgs
            change substHomR R B ((compressFactor T).toMvPoly * evalCommAlgCircuit (tl.map compressFactor)) =
              T.toMvPoly * evalCommAlgCircuit tl
            rw [map_mul, hgs T (by simp), ih (fun T' hT' => hgs T' (by simp [hT']))]
      exact hlist D' hT_subst
    refine ⟨r, D_comp, hr_le, hr_le3, by simp [D_comp]; omega, ?_⟩
    rw [hfilt_iff, ← hprod_subst]
    exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => substHomR_injective R B Y hBY (by rw [h0, map_zero])⟩
/-- Explicit arithmetic operation upper bound `poly(k^k, n, d)` for `Theorem 1.6` PIT. -/
def sss09CommAlgPITOps (k n d : Nat) : Nat := (k + 1) * (d * k ^ 3 + n * k ^ 4 + k ^ 3 * (k ^ 2 + 1) ^ k)
/-- **`Theorem 1.6` (`FSTTCS Theorem 5`, Full Deterministic Commutative-Algebra Depth-2 PIT):** Over **every** `[Field
F]` and `k`-dimensional commutative `F`-algebra `R`, `D` decomposes across `≤ k` local components into compressed
circuits of length `≤ k` in `r_i ≤ k ^ 2 ≤ k ^ 3` variables. -/
theorem theorem1_6_comm_alg_pit (F : Type) [Field F] (R : Type) [CommRing R]
    [Algebra F R] [FiniteDimensional F R] {n : Nat} (D : CommAlgDepth2Circuit R n) :
    let k := Module.finrank F R
    ∃ (Is : List (Ideal R)) (r : Fin Is.length → Nat)
      (D_comp : (i : Fin Is.length) → CommAlgDepth2Circuit (R ⧸ Is.get i) (r i)), Is.length ≤ k ∧
      (∀ i : Fin Is.length, r i ≤ k ^ 2 ∧ r i ≤ k ^ 3 ∧ (D_comp i).length ≤ k) ∧
      (evalCommAlgCircuit D = 0 ↔ ∀ i : Fin Is.length, evalCommAlgCircuit (D_comp i) = 0) ∧
      (1 ≤ k → 0 < sss09CommAlgPITOps k n D.length) := by
  classical
  set k := Module.finrank F R
  rcases theorem3_2_local_product_decomposition F R with ⟨Is, hlen, hloc, hsum, hzero, _⟩
  have hdim_le : ∀ i : Fin Is.length, Module.finrank F (R ⧸ Is.get i) ≤ k := fun i =>
    (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem Is i))).trans hsum.le
  have hex : ∀ i : Fin Is.length, ∃ (ri : Nat) (Dc : CommAlgDepth2Circuit (R ⧸ Is.get i) ri),
        ri ≤ k ^ 2 ∧ ri ≤ k ^ 3 ∧ Dc.length ≤ k ∧ (evalCommAlgCircuit Dc = 0 ↔
          evalCommAlgCircuit (mapCommAlgCircuit (Ideal.Quotient.mk (Is.get i)) D) = 0) := fun i => by
    rcases theorem1_6_local_comm_alg_compression_pit (F := F) (hloc (Is.get i) (List.get_mem Is i)).1
      (mapCommAlgCircuit (Ideal.Quotient.mk (Is.get i)) D) with ⟨ri, Dc, hr2, hr3, hdl, hiff⟩
    have hki := hdim_le i
    exact ⟨ri, Dc, hr2.trans (Nat.pow_le_pow_left hki 2), hr3.trans (Nat.pow_le_pow_left hki 3), hdl.trans hki, hiff⟩
  choose r D_comp hspec using hex
  refine ⟨Is, r, D_comp, hlen, fun i => ⟨(hspec i).1, (hspec i).2.1, (hspec i).2.2.1⟩, ?_, ?_⟩
  · refine ⟨fun h0 i => (hspec i).2.2.2.mpr (by rw [← map_evalCommAlgCircuit, h0, map_zero]), fun hall => ?_⟩
    apply MvPolynomial.ext; intro e; rw [show (0 : MvPolynomial (Fin n) R).coeff e = 0 by simp]
    refine (hzero ((evalCommAlgCircuit D).coeff e)).mpr fun I hI => ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hI
    have hi0 : MvPolynomial.map (Ideal.Quotient.mk (Is.get i)) (evalCommAlgCircuit D) = 0 := by
      rw [map_evalCommAlgCircuit]; exact (hspec i).2.2.2.mp (hall i)
    simpa [MvPolynomial.coeff_map] using congrArg (fun P => P.coeff e) hi0
  · intro hk; unfold sss09CommAlgPITOps
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ (Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) k)))

/-! ## Section 4: Explicit Local Algebra `R_{s,d}` (`Theorem 1.7`) & `[SSS09-E3a, E3b]` Witnesses -/
/-- Raw paper quotient ideal `I_{s,d} = ⟨{y_i y_j | i ≠ j} ∪ {y_i^d - y_j^d | i ≠ j}⟩` (`Theorem 1.7`). -/
noncomputable def rawIdealRsd (F : Type) [CommRing F] (s d : Nat) : Ideal (MvPolynomial (Fin s) F) :=
  Ideal.span ({P | ∃ i j : Fin s, i ≠ j ∧ P = X i * X j} ∪ {P | ∃ i j : Fin s, i ≠ j ∧ P = X i ^ d - X j ^ d})
/-- **`[SSS09-E3a]` `s = 1` Non-Local Infinite-Dimensional Failure Witness (`sss09_e3a_s1_rawIdeal_eq_bot`):** At `s =
1`, `rawIdealRsd F 1 d = ⊥`, so `F[y₁] ⧸ rawIdealRsd F 1 d` is not local and `y₁ ^ (d + 1) ≠ 0`. -/
theorem sss09_e3a_s1_rawIdeal_eq_bot (F : Type) [Field F] (d : Nat) : rawIdealRsd F 1 d = ⊥ ∧ (Ideal.Quotient.mk
    (rawIdealRsd F 1 d) (X 0)) ^ (d + 1) ≠ 0 ∧ ¬IsLocalCommAlg (MvPolynomial (Fin 1) F ⧸ rawIdealRsd F 1 d) := by
  have hbot : rawIdealRsd F 1 d = ⊥ := by
    unfold rawIdealRsd
    have hemp : ({P : MvPolynomial (Fin 1) F | ∃ i j : Fin 1, i ≠ j ∧ P = X i * X j} ∪ {P | ∃ i j : Fin 1, i ≠ j ∧ P =
        X i ^ d - X j ^ d}) = ∅ := by
      ext P; simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false, not_or]
      exact ⟨fun ⟨i, j, hne, _⟩ => hne (Subsingleton.elim i j), fun ⟨i, j, hne, _⟩ => hne (Subsingleton.elim i j)⟩
    rw [hemp, Ideal.span_empty]
  have hpow_nz : (X (0 : Fin 1) : MvPolynomial (Fin 1) F) ^ (d + 1) ≠ 0 :=
    pow_ne_zero (d + 1) (MvPolynomial.X_ne_zero (0 : Fin 1))
  refine ⟨hbot, fun hz => ?_, fun hloc => ?_⟩
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hbot, Submodule.mem_bot] at hz; exact hpow_nz hz
  · let e := quotBotAlgEquiv F (R := MvPolynomial (Fin 1) F)
    have hlocPoly : IsLocalCommAlg (MvPolynomial (Fin 1) F) := isLocalCommAlg_of_ringEquiv e.toRingEquiv (hbot ▸ hloc)
    have hnu : ¬IsUnit (X (0 : Fin 1) : MvPolynomial (Fin 1) F) := fun hu => by
      rcases isUnit_iff_exists_inv.mp hu with ⟨q, hq⟩
      have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → F)) hq; simp at hev
    rcases hlocPoly.2 (X 0) hnu with ⟨N, hN⟩
    exact pow_ne_zero N (MvPolynomial.X_ne_zero (0 : Fin 1)) hN
/-- Basis monomial tags `{1} ∪ {y_i^{p+1} | i : Fin s, p : Fin m} ∪ {w = y_0^{m+1}}` of `R_{s, m + 1}`. -/
inductive RsdTag (s m : Nat) where
  | one : RsdTag s m
  | mid : Fin s → Fin m → RsdTag s m
  | top : RsdTag s m
deriving DecidableEq
private def tagOfIdx {s m : Nat} (c : Fin (s * m + 2)) : RsdTag s m := if h0 : c.val = 0 then .one
  else if htop : c.val < s * m + 1 then
    let ip := finProdFinEquiv.symm ⟨c.val - 1, by omega⟩
    .mid ip.1 ip.2
  else .top
private def idxOfTag {s m : Nat} : RsdTag s m → Fin (s * m + 2)
  | .one => ⟨0, by omega⟩
  | .mid i p => ⟨(finProdFinEquiv (i, p)).val + 1, by have := (finProdFinEquiv (i, p)).isLt; omega⟩
  | .top => ⟨s * m + 1, by omega⟩
private theorem tagOfIdx_idxOfTag {s m : Nat} (t : RsdTag s m) : tagOfIdx (idxOfTag t) = t := by
  cases t with
  | one => rfl
  | top => simp [idxOfTag, tagOfIdx]
  | mid i p =>
      have hlt : (finProdFinEquiv (i, p)).val + 1 < s * m + 1 := by
        have := (finProdFinEquiv (i, p)).isLt; omega
      have hne0 : (finProdFinEquiv (i, p)).val + 1 ≠ 0 := (by omega)
      unfold idxOfTag tagOfIdx; simp only [hne0, hlt, ↓reduceDIte]
      have hfin : (⟨(finProdFinEquiv (i, p)).val + 1 - 1, by omega⟩ : Fin (s * m)) =
          finProdFinEquiv (i, p) := by ext; simp
      rw [hfin, Equiv.symm_apply_apply]
private theorem idxOfTag_tagOfIdx {s m : Nat} (c : Fin (s * m + 2)) : idxOfTag (tagOfIdx c) = c := by
  unfold tagOfIdx
  by_cases h0 : c.val = 0
  · simp only [h0, ↓reduceDIte, idxOfTag]; ext; exact h0.symm
  · by_cases htop : c.val < s * m + 1
    · simp only [h0, htop, ↓reduceDIte, idxOfTag]; ext; dsimp; rw [Prod.mk.eta, Equiv.apply_symm_apply]; dsimp
      have := Nat.pos_of_ne_zero h0; omega
    · simp only [h0, htop, ↓reduceDIte, idxOfTag]; ext; dsimp
      exact (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp htop) c.isLt).symm
private def degTag {s m : Nat} : RsdTag s m → Nat
  | .one => 0
  | .mid _ p => p.val + 1
  | .top => m + 1
private def mkMidOrTop {s m : Nat} (i : Fin s) (k : Nat) : Option (RsdTag s m) :=
  if h : k < m then some (.mid i ⟨k, h⟩) else if k = m then some .top else none
private def mulRsdTag {s m : Nat} : RsdTag s m → RsdTag s m → Option (RsdTag s m)
  | .one, y => some y
  | .mid i p, .one => some (.mid i p)
  | .top, .one => some .top
  | .mid i p, .mid j q => if i = j then mkMidOrTop i (p.val + q.val + 1) else none
  | _, _ => none
private theorem mulRsdTag_one_right {s m : Nat} (x : RsdTag s m) : mulRsdTag x .one = some x := by
  cases x <;> rfl
private theorem mulRsdTag_top_left {s m : Nat} {x : RsdTag s m} (hx : x ≠ .one) : mulRsdTag .top x = none := by
  cases x with | one => exact absurd rfl hx | mid _ _ => rfl | top => rfl
private theorem mulRsdTag_top_right {s m : Nat} {x : RsdTag s m} (hx : x ≠ .one) : mulRsdTag x .top = none := by
  cases x with | one => exact absurd rfl hx | mid _ _ => rfl | top => rfl
private theorem degTag_mul {s m : Nat} {u v w : RsdTag s m} (h : mulRsdTag u v = some w) : degTag w = degTag u +
    degTag v := by
  cases u with
  | one => cases h; simp [degTag]
  | top =>
      cases v with
      | one => cases h; simp [degTag]
      | mid _ _ => simp [mulRsdTag] at h
      | top => simp [mulRsdTag] at h
  | mid i p =>
      cases v with
      | one => cases h; simp [degTag]
      | top => simp [mulRsdTag] at h
      | mid j q =>
          dsimp only [mulRsdTag, mkMidOrTop] at h
          split_ifs at h <;> cases h <;> dsimp [degTag] <;> omega
private theorem mulRsdTag_comm {s m : Nat} (u v : RsdTag s m) : mulRsdTag u v = mulRsdTag v u := by
  cases u <;> cases v <;> try rfl
  rename_i i p j q; dsimp only [mulRsdTag, mkMidOrTop]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; have hadd : p.val + q.val + 1 = q.val + p.val + 1 := (by omega)
    by_cases hlt : p.val + q.val + 1 < m
    · have hlt' : q.val + p.val + 1 < m := by omega
      simp only [hlt, hlt', ↓reduceDIte]; congr 2; ext; exact hadd
    · have hlt' : ¬(q.val + p.val + 1 < m) := by omega
      simp only [hlt', ↓reduceDIte, hadd]
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
private theorem bind_mkMidOrTop {s m : Nat} (i k : Fin s) (a : Nat) (r : Fin m) : (mkMidOrTop i a).bind (fun d =>
    mulRsdTag d (.mid k r)) = if i = k then mkMidOrTop i (a + r.val + 1) else none := by
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; unfold mkMidOrTop
    by_cases ha : a < m
    · simp only [ha, ↓reduceDIte]; change (if i = i then mkMidOrTop i (a + r.val + 1) else none) = _
      simp [mkMidOrTop]
    · by_cases hae : a = m
      · have h1 : ¬(a + r.val + 1 < m) := by omega
        have h2 : ¬(a + r.val + 1 = m) := (by omega)
        simp only [ha, ↓reduceDIte, h1, h2, ↓reduceIte]; simp only [hae, ↓reduceIte]; rfl
      · have h1 : ¬(a + r.val + 1 < m) := by omega
        have h2 : ¬(a + r.val + 1 = m) := (by omega); simp only [ha, ↓reduceDIte, hae, ↓reduceIte, h1, h2]; rfl
  · simp only [hik, ↓reduceIte]; unfold mkMidOrTop
    by_cases ha : a < m
    · simp only [ha, ↓reduceDIte]; change (if i = k then _ else none) = none; simp [hik]
    · by_cases hae : a = m
      · simp only [ha, ↓reduceDIte]; simp only [hae, ↓reduceIte]; rfl
      · simp only [ha, ↓reduceDIte, hae, ↓reduceIte]; rfl
private theorem mulRsdTag_assoc {s m : Nat} (u v w : RsdTag s m) : (mulRsdTag u v).bind (fun d => mulRsdTag d w) =
    (mulRsdTag v w).bind (fun d => mulRsdTag u d) := by
  cases u with
  | one => change mulRsdTag v w = (mulRsdTag v w).bind some; cases mulRsdTag v w <;> rfl
  | top =>
      cases v with
      | one => rfl
      | top => cases w <;> rfl
      | mid j q =>
          change none = (mulRsdTag (.mid j q) w).bind (fun d => mulRsdTag .top d)
          cases hw : mulRsdTag (.mid j q) w with
          | none => rfl
          | some d =>
              exact (mulRsdTag_top_left fun hd => by
                have h := degTag_mul hw; subst hd; dsimp [degTag] at h; omega).symm
  | mid i p =>
      cases v with
      | one => rfl
      | top => change none = (mulRsdTag .top w).bind (fun d => mulRsdTag (.mid i p) d); cases w <;> rfl
      | mid j q =>
          cases w with
          | one =>
              change (mulRsdTag (.mid i p) (.mid j q)).bind (fun d => mulRsdTag d .one) =
                mulRsdTag (.mid i p) (.mid j q)
              cases mulRsdTag (.mid i p) (.mid j q) <;> [rfl; exact mulRsdTag_one_right _]
          | top =>
              change (mulRsdTag (.mid i p) (.mid j q)).bind (fun d => mulRsdTag d .top) = none
              cases hpq : mulRsdTag (.mid i p) (.mid j q) with
              | none => rfl
              | some d =>
                  exact mulRsdTag_top_right fun hd => by
                    have h := degTag_mul hpq; subst hd; dsimp [degTag] at h; omega
          | mid k r =>
              have hcomm2 : ((mulRsdTag (.mid j q) (.mid k r)).bind fun d => mulRsdTag (.mid i p) d) = (mulRsdTag
                  (.mid j q) (.mid k r)).bind fun d => mulRsdTag d (.mid i p) := by
                cases mulRsdTag (.mid j q) (.mid k r) <;> [rfl; exact mulRsdTag_comm (.mid i p) _]
              have hL : mulRsdTag (.mid i p) (.mid j q) =
                  if i = j then mkMidOrTop i (p.val + q.val + 1) else none := rfl
              have hR : mulRsdTag (.mid j q) (.mid k r) =
                  if j = k then mkMidOrTop j (q.val + r.val + 1) else none := rfl
              rw [hcomm2, hL, hR]
              by_cases hij : i = j <;> by_cases hjk : j = k
              · subst hij; subst hjk; simp only [↓reduceIte, bind_mkMidOrTop]
                have hsum : (q.val + r.val + 1) + p.val + 1 = (p.val + q.val + 1) + r.val + 1 := (by omega); rw [hsum]
              · subst hij; simp only [↓reduceIte, hjk, bind_mkMidOrTop]; rfl
              · subst hjk; have hji : j ≠ i := Ne.symm hij; simp only [hij, ↓reduceIte, bind_mkMidOrTop, hji]; rfl
              · simp [hij, hjk]
/-- Structure-constant presentation of `R_{s, m + 1}` (`dim = s * m + 2`) via `RsdTag s m`. -/
def rsdBasisAlgebra (F : Type) [CommRing F] (s m : Nat) : BasisCommAlgebra F (s * m + 2) where
  mulTable a b c := if mulRsdTag (tagOfIdx a) (tagOfIdx b) = some (tagOfIdx c) then 1 else 0
  oneVec c := if c = idxOfTag .one then 1 else 0
  mul_comm_law a b c := by rw [mulRsdTag_comm]
  mul_assoc_law a b c e := by
    have heval : ∀ (o : Option (RsdTag s m)) (step : RsdTag s m → Option (RsdTag s m)),
        (∑ d : Fin (s * m + 2), (if o = some (tagOfIdx d) then (1 : F) else 0) *
          (if step (tagOfIdx d) = some (tagOfIdx e) then 1 else 0)) =
        if o.bind step = some (tagOfIdx e) then 1 else 0 := fun o step => by
      cases o with
      | none => simp
      | some t =>
          rw [Finset.sum_eq_single (idxOfTag t)]
          · simp [tagOfIdx_idxOfTag]
          · intro d _ hne
            have hne' : some t ≠ some (tagOfIdx d) := fun h => hne (by
              rw [← idxOfTag_tagOfIdx d, Option.some.inj h])
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [heval (mulRsdTag (tagOfIdx a) (tagOfIdx b)) (fun t => mulRsdTag t (tagOfIdx c)),
      heval (mulRsdTag (tagOfIdx b) (tagOfIdx c)) (fun t => mulRsdTag (tagOfIdx a) t), mulRsdTag_assoc]
  one_mul_law b c := by
    rw [Finset.sum_eq_single (idxOfTag .one)]
    · simp only [↓reduceIte, one_mul, tagOfIdx_idxOfTag, mulRsdTag, Option.some.injEq]
      have hiff : tagOfIdx b = tagOfIdx c ↔ b = c :=
        ⟨fun h => by rw [← idxOfTag_tagOfIdx b, ← idxOfTag_tagOfIdx c, h], fun h => by rw [h]⟩
      simp [hiff]
    · intro a _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
/-- Finite-dimensional local commutative `F`-algebra `R_{s, m + 1}` (`dim = s * m + 2`) as `BasisElem`. -/
abbrev LocalRsdSucc (F : Type) [CommRing F] (s m : Nat) : Type := BasisElem (rsdBasisAlgebra F s m)
namespace LocalRsdSucc
/-- Basis vector of `LocalRsdSucc F s m` corresponding to `t : RsdTag s m`. -/
def basisVec {F : Type} [CommRing F] {s m : Nat} (t : RsdTag s m) : LocalRsdSucc F s m :=
  ⟨fun c => if c = idxOfTag t then 1 else 0⟩
private theorem basisVec_one {F : Type} [CommRing F] {s m : Nat} : (basisVec .one : LocalRsdSucc F s m) = 1 := rfl
private theorem basisVec_mul {F : Type} [CommRing F] {s m : Nat} (u v : RsdTag s m) : (basisVec u : LocalRsdSucc F s
    m) * basisVec v = match mulRsdTag u v with | some w => basisVec w | none => 0 := by
  ext c; change (∑ a, ∑ b, (if a = idxOfTag u then (1 : F) else 0) *
    (if b = idxOfTag v then 1 else 0) * (rsdBasisAlgebra F s m).mulTable a b c) = _
  rw [Finset.sum_eq_single (idxOfTag u)]
  · rw [Finset.sum_eq_single (idxOfTag v)]
    · simp only [↓reduceIte, one_mul, rsdBasisAlgebra, tagOfIdx_idxOfTag]
      cases h : mulRsdTag u v with
      | none => simp; rfl
      | some w =>
          have hiff : some w = some (tagOfIdx c) ↔ c = idxOfTag w :=
            ⟨fun hs => by rw [← idxOfTag_tagOfIdx c, ← Option.some.inj hs],
             fun hc => by rw [hc, tagOfIdx_idxOfTag]⟩
          simp [basisVec, hiff]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- Shared top-degree basis element `w = y_0^{m+1}` of `LocalRsdSucc F s m`. -/
def topUnit {F : Type} [CommRing F] {s m : Nat} : LocalRsdSucc F s m := basisVec .top
/-- Canonical generator `y_i` in `LocalRsdSucc F s m`. -/
def genY {F : Type} [CommRing F] {s m : Nat} (i : Fin s) : LocalRsdSucc F s m :=
  if hm : 0 < m then basisVec (.mid i ⟨0, hm⟩) else topUnit
private theorem genY_mul_and_pow {F : Type} [CommRing F] {s m : Nat} : (∀ i j : Fin s, i ≠ j → (genY i : LocalRsdSucc
    F s m) * genY j = 0) ∧ (∀ (i : Fin s) (p : Fin m), (genY i : LocalRsdSucc F s m) ^ (p.val + 1) = basisVec (.mid i
    p)) ∧ (∀ i : Fin s, (genY i : LocalRsdSucc F s m) ^ (m + 1) = topUnit) := by
  have hpow0 : ∀ (i : Fin s) (k : Nat) (hk : k < m),
      (genY i : LocalRsdSucc F s m) ^ (k + 1) = basisVec (.mid i ⟨k, hk⟩) := fun i k => by
    induction k with
    | zero => intro hk; simp [genY, hk]
    | succ k ih =>
        intro hk; have hm : 0 < m := by omega
        rw [pow_succ, ih (by omega), show (genY i : LocalRsdSucc F s m) = basisVec (.mid i ⟨0, hm⟩) by simp [genY, hm],
          basisVec_mul]; dsimp only [mulRsdTag, mkMidOrTop]; simp [hk]
  refine ⟨fun i j hij => ?_, fun i p => hpow0 i p.val p.isLt, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [genY, Nat.lt_irrefl, ↓reduceDIte, topUnit, basisVec_mul]; rfl
    · simp only [genY, hm, ↓reduceDIte, basisVec_mul, mulRsdTag, hij, ↓reduceIte]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [genY]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm); have hm' : 0 < k + 1 := (by omega)
      rw [pow_succ, hpow0 i k (by omega),
        show (genY i : LocalRsdSucc F s (k + 1)) = basisVec (.mid i ⟨0, hm'⟩) by simp [genY, hm'],
        basisVec_mul]; dsimp only [mulRsdTag, mkMidOrTop]; simp [topUnit]
/-- Exact vector-space dimension `dim_F (LocalRsdSucc F s m) = s * m + 2`. -/
theorem finrank_eq (F : Type) [Field F] (s m : Nat) : Module.finrank F (LocalRsdSucc F s m) = s * m + 2 :=
  BasisElem.finrank_eq (rsdBasisAlgebra F s m)
/-- `LocalRsdSucc F s m` is a local commutative `F`-algebra whose maximal ideal `coords 0 = 0` has nilpotency index `≤
m + 2`. -/
theorem isLocal_and_nilpotent (F : Type) [Field F] (s m : Nat) : IsLocalCommAlg (LocalRsdSucc F s m) ∧ ∀ a :
    LocalRsdSucc F s m, ¬IsUnit a → a ^ (m + 2) = 0 := by
  have hnil0 : ∀ a : LocalRsdSucc F s m, a.coords (idxOfTag .one) = 0 → a ^ (m + 2) = 0 := fun a ha0 => by
    let degGE (k : Nat) (b : LocalRsdSucc F s m) : Prop :=
      ∀ c : Fin (s * m + 2), degTag (tagOfIdx c) < k → b.coords c = 0
    have h1 : degGE 1 a := fun c hc => by
      cases ht : tagOfIdx c with
      | one => have hc0 : c = idxOfTag .one := (by rw [← idxOfTag_tagOfIdx c, ht]); rwa [hc0]
      | mid _ _ => rw [ht] at hc; dsimp [degTag] at hc; omega
      | top => rw [ht] at hc; dsimp [degTag] at hc; omega
    have hstep : ∀ {k : Nat} {b : LocalRsdSucc F s m}, degGE k b → degGE (k + 1) (b * a) :=
      fun {k b} hb c hc => by
        change (∑ u, ∑ v, b.coords u * a.coords v * (rsdBasisAlgebra F s m).mulTable u v c) = 0
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        dsimp only [rsdBasisAlgebra]
        split_ifs with hmul
        · have hd := degTag_mul hmul
          by_cases hv0 : degTag (tagOfIdx v) = 0
          · rw [h1 v (by omega), mul_zero, zero_mul]
          · rw [hb u (by omega), zero_mul, zero_mul]
        · rw [mul_zero]
    have hdeg_pos : ∀ k : Nat, degGE (k + 1) (a ^ (k + 1)) := fun k => by
      induction k with | zero => simpa only [zero_add, pow_one] using h1 | succ k ih => rw [pow_succ]; exact hstep ih
    ext c; refine hdeg_pos (m + 1) c ?_; cases tagOfIdx c <;> dsimp [degTag] <;> omega
  let idx0 : Fin (s * m + 2) := idxOfTag .one
  have hnt : Nontrivial (LocalRsdSucc F s m) := ⟨⟨1, 0, fun h => by
    have h10 : (1 : LocalRsdSucc F s m).coords idx0 = (0 : LocalRsdSucc F s m).coords idx0 :=
      congrFun (congrArg BasisElem.coords h) idx0
    change (if idx0 = idxOfTag .one then (1 : F) else 0) = 0 at h10; simp [idx0] at h10⟩⟩
  have hnil : ∀ a : LocalRsdSucc F s m, ¬IsUnit a → a ^ (m + 2) = 0 := fun a hnu => by
    by_cases ha0 : a.coords (idxOfTag .one) = 0
    · exact hnil0 a ha0
    · exfalso; apply hnu
      let c0 := a.coords (idxOfTag .one)
      let n : LocalRsdSucc F s m := c0⁻¹ • a - 1
      have hn0 : n.coords (idxOfTag .one) = 0 := by
        show c0⁻¹ * c0 - 1 = 0; rw [inv_mul_cancel₀ ha0, sub_self]
      have hnpow : (-n) ^ (m + 2) = 0 := hnil0 (-n) (by show -n.coords (idxOfTag .one) = 0; simp [hn0])
      let inv1 : LocalRsdSucc F s m := ∑ j ∈ Finset.range (m + 2), (-n) ^ j
      have hgeom : (1 + n) * inv1 = 1 := by
        have hg : ∀ t : Nat, (1 + n) * (∑ j ∈ Finset.range t, (-n) ^ j) = 1 - (-n) ^ t := fun t => by
          induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
        change (1 + n) * (∑ j ∈ Finset.range (m + 2), (-n) ^ j) = 1; rw [hg (m + 2), hnpow, sub_zero]
      have ha_eq : a = (c0 • (1 : LocalRsdSucc F s m)) * (1 + n) := by
        have h1n : 1 + n = c0⁻¹ • a := (by simp [n])
        rw [h1n, smul_mul_smul_comm, mul_inv_cancel₀ ha0, one_smul, one_mul]
      rw [ha_eq]
      exact IsUnit.mul (isUnit_iff_exists_inv.mpr ⟨c0⁻¹ • 1, by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ ha0, one_smul, mul_one]⟩)
        (isUnit_iff_exists_inv.mpr ⟨inv1, hgeom⟩)
  exact ⟨⟨hnt, fun z hz => ⟨m + 2, hnil z hz⟩⟩, hnil⟩
end LocalRsdSucc
/-- **Explicit Quotient Isomorphism (`rawIdealRsd_quotient_algEquiv`, `Theorem 1.7`):** For every `[Field F]`, `s ≥
2`, and `d = m + 1 ≥ 1`, `MvPolynomial (Fin s) F ⧸ rawIdealRsd F s (m + 1)` is `F`-algebra isomorphic to `LocalRsdSucc
F s m` (`dim_F = s * m + 2 = s * (d - 1) + 2`). -/
noncomputable def rawIdealRsd_quotient_algEquiv (F : Type) [Field F] {s : Nat} (hs : 2 ≤ s) (m : Nat) : (MvPolynomial
    (Fin s) F ⧸ rawIdealRsd F s (m + 1)) ≃ₐ[F] LocalRsdSucc F s m := by
  classical
  rcases LocalRsdSucc.genY_mul_and_pow (F := F) (s := s) (m := m) with ⟨horth, hpow_mid, hpow_top⟩
  let I := rawIdealRsd F s (m + 1)
  let φ : MvPolynomial (Fin s) F →ₐ[F] LocalRsdSucc F s m := MvPolynomial.aeval LocalRsdSucc.genY
  have hle : I ≤ RingHom.ker φ.toRingHom := Ideal.span_le.mpr fun Q hQ => by
    change φ Q = 0; rcases hQ with ⟨i, j, hij, rfl⟩ | ⟨i, j, _, rfl⟩
    · simp only [φ, map_mul, MvPolynomial.aeval_X]; exact horth i j hij
    · simp only [φ, map_sub, map_pow, MvPolynomial.aeval_X, hpow_top, sub_self]
  let Φ : (MvPolynomial (Fin s) F ⧸ I) →ₐ[F] LocalRsdSucc F s m := Ideal.Quotient.liftₐ I φ fun _ hP => hle hP
  let i0 : Fin s := ⟨0, by omega⟩
  let mkQ : MvPolynomial (Fin s) F →ₐ[F] (MvPolynomial (Fin s) F ⧸ I) := Ideal.Quotient.mkₐ F I
  let basisImg : RsdTag s m → MvPolynomial (Fin s) F ⧸ I
    | .one => 1
    | .mid i p => (mkQ (X i)) ^ (p.val + 1)
    | .top => (mkQ (X i0)) ^ (m + 1)
  let Ψ : LocalRsdSucc F s m →ₗ[F] (MvPolynomial (Fin s) F ⧸ I) :=
    { toFun := fun a => ∑ c : Fin (s * m + 2), a.coords c • basisImg (tagOfIdx c)
      map_add' := fun a b => by
        change (∑ c, (a.coords c + b.coords c) • basisImg (tagOfIdx c)) = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        change (∑ c, (r * a.coords c) • basisImg (tagOfIdx c)) = _
        simp only [mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hΦ_img : ∀ t : RsdTag s m, Φ (basisImg t) = LocalRsdSucc.basisVec t := fun t => by
    have hΦX : ∀ i : Fin s, Φ (mkQ (X i)) = LocalRsdSucc.genY i := fun i => by
      change Ideal.Quotient.lift I φ.toRingHom _ (Ideal.Quotient.mk I (X i)) = _; simp [φ]
    cases t with
    | one => simp [basisImg]; rfl
    | mid i p => simp only [basisImg, map_pow, hΦX, hpow_mid]
    | top => simp only [basisImg, map_pow, hΦX, hpow_top]; rfl
  have hΦΨ : ∀ a : LocalRsdSucc F s m, Φ (Ψ a) = a := fun a => by
    change Φ (∑ c : Fin (s * m + 2), a.coords c • basisImg (tagOfIdx c)) = a; simp only [map_sum, map_smul, hΦ_img]
    apply (BasisElem.linearEquivPi _).injective; simp only [map_sum, map_smul]; ext d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BasisElem.linearEquivPi, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LocalRsdSucc.basisVec, idxOfTag_tagOfIdx]
    rw [Finset.sum_eq_single d]
    · simp
    · intro c _ hcd; simp [Ne.symm hcd]
    · intro h; exact absurd (Finset.mem_univ d) h
  have hΨ_vec : ∀ t : RsdTag s m, Ψ (LocalRsdSucc.basisVec t) = basisImg t := fun t => by
    change ∑ c : Fin (s * m + 2), (if c = idxOfTag t then (1 : F) else 0) • basisImg (tagOfIdx c) = _
    rw [Finset.sum_eq_single (idxOfTag t)]
    · simp [tagOfIdx_idxOfTag]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmk_mul_zero : ∀ {i j : Fin s}, i ≠ j → mkQ (X i) * mkQ (X j) = 0 := fun {i j} hij => by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, j, hij, rfl⟩))
  have hmk_pow_eq : ∀ i j : Fin s, (mkQ (X i)) ^ (m + 1) = (mkQ (X j)) ^ (m + 1) := fun i j => by
    by_cases hij : i = j; · subst hij; rfl
    · rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, j, hij, rfl⟩))
  let S : Submodule F (MvPolynomial (Fin s) F ⧸ I) := LinearMap.range Ψ
  have hmulX : ∀ (i : Fin s) (q : MvPolynomial (Fin s) F ⧸ I), q ∈ S → q * mkQ (X i) ∈ S := by
    rintro i _ ⟨a, rfl⟩; change (∑ c : Fin (s * m + 2), a.coords c • basisImg (tagOfIdx c)) * mkQ (X i) ∈ S
    rw [Finset.sum_mul]; refine S.sum_mem fun c _ => ?_
    rw [smul_mul_assoc]; refine S.smul_mem (a.coords c) ?_
    cases ht : tagOfIdx c with
    | one =>
        dsimp only [basisImg]; rw [one_mul]
        by_cases hm : 0 < m
        · exact ⟨LocalRsdSucc.basisVec (.mid i ⟨0, hm⟩), by simpa [basisImg] using hΨ_vec (.mid i ⟨0, hm⟩)⟩
        · have hm0 : m = 0 := by omega
          subst hm0; exact ⟨LocalRsdSucc.basisVec .top, (hΨ_vec .top).trans (by simpa [basisImg] using hmk_pow_eq i0 i)⟩
    | mid k p =>
        dsimp only [basisImg]
        by_cases hki : k = i
        · subst hki; rw [← pow_succ]; by_cases hp : p.val + 1 < m
          · exact ⟨LocalRsdSucc.basisVec (.mid k ⟨p.val + 1, hp⟩), hΨ_vec (.mid k ⟨p.val + 1, hp⟩)⟩
          · have hpm : p.val + 1 + 1 = m + 1 := by omega
            rw [hpm, hmk_pow_eq k i0]; exact ⟨LocalRsdSucc.basisVec .top, hΨ_vec .top⟩
        · rw [pow_succ, mul_assoc, hmk_mul_zero hki, mul_zero]; exact S.zero_mem
    | top =>
        dsimp only [basisImg]
        let j : Fin s := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hji : j ≠ i := by
          by_cases hi0 : i.val = 0
          · simp [j, hi0, Fin.ext_iff]
          · simp [j, hi0, Fin.ext_iff]; omega
        rw [hmk_pow_eq i0 j, pow_succ, mul_assoc, hmk_mul_zero hji, mul_zero]; exact S.zero_mem
  have hallS : ∀ q : MvPolynomial (Fin s) F ⧸ I, q ∈ S := fun q =>
    Quotient.inductionOn q fun P =>
      @MvPolynomial.induction_on F (Fin s) _ (fun P => mkQ P ∈ S) P (fun c => ⟨c • LocalRsdSucc.basisVec .one, by
          rw [map_smul, hΨ_vec .one, MvPolynomial.C_eq_smul_one, map_smul, map_one]⟩)
        (fun f g hf hg => by rw [map_add]; exact S.add_mem hf hg)
        (fun f i hf => by rw [map_mul]; exact hmulX i (mkQ f) hf)
  refine AlgEquiv.ofBijective Φ ⟨fun q₁ q₂ h => ?_, fun a => ⟨Ψ a, hΦΨ a⟩⟩
  rcases hallS (q₁ - q₂) with ⟨a, ha⟩
  have ha0 : a = 0 := (by rw [← hΦΨ a, ha, map_sub, h, sub_self])
  rw [ha0, map_zero] at ha; exact sub_eq_zero.mp ha.symm
/-- `j`-th linear factor `∑_{i : Fin s} ℓ_{i,j}(X) • y_i` over `LocalRsdSucc F s m` (`Theorem 1.7`). -/
def rsdLinearFactor {F : Type} [CommRing F] {s m n : Nat} (forms : Fin s → Fin (m + 1) → LinForm F n) (j : Fin (m +
    1)) : CommAlgLinearFactor (LocalRsdSucc F s m) n where
  constCoeff := ∑ i : Fin s, (forms i j).const • LocalRsdSucc.genY i
  varCoeffs v := ∑ i : Fin s, (forms i j).coeffs v • LocalRsdSucc.genY i
/-- Depth-2 (`ΠΣ`) circuit `∏_{j : Fin (m + 1)} (∑_{i : Fin s} ℓ_{i,j}(X) • y_i)` over `LocalRsdSucc F s m`. -/
def rsdDepth2Circuit {F : Type} [CommRing F] {s m n : Nat} (forms : Fin s → Fin (m + 1) → LinForm F n) :
    CommAlgDepth2Circuit (LocalRsdSucc F s m) n := List.ofFn (rsdLinearFactor forms)
/-- **`Theorem 1.7` (`FSTTCS Theorem 6`, `theorem1_7_homogeneous_depth3_to_local_rsd`):** Over **every** `[Field F]`,
`s : Nat`, and `d = m + 1`, `rsdDepth2Circuit forms` over the `(s * m + 2)`-dimensional local algebra `LocalRsdSucc F
s m` evaluates symbolically to `MvPolynomial.map ι (∑_i ∏_j ℓ_{i,j}) * C topUnit` and vanishes iff `∑_i ∏_j ℓ_{i,j} =
0`. -/
theorem theorem1_7_homogeneous_depth3_to_local_rsd {F : Type} [Field F] {s m n : Nat} (forms : Fin s → Fin (m + 1) →
    LinForm F n) : Module.finrank F (LocalRsdSucc F s m) = s * m + 2 ∧ IsLocalCommAlg (LocalRsdSucc F s m) ∧
    evalCommAlgCircuit (rsdDepth2Circuit forms) = MvPolynomial.map (algebraMap F (LocalRsdSucc F s m)) (∑ i : Fin s, ∏
    j : Fin (m + 1), (forms i j).toPoly) * C LocalRsdSucc.topUnit ∧ (evalCommAlgCircuit (rsdDepth2Circuit forms) = 0 ↔
    (∑ i : Fin s, ∏ j : Fin (m + 1), (forms i j).toPoly) = 0) := by
  classical
  rcases LocalRsdSucc.genY_mul_and_pow (F := F) (s := s) (m := m) with ⟨horth, _, hpow_top⟩
  let ι : F →+* LocalRsdSucc F s m := algebraMap F (LocalRsdSucc F s m)
  have hfac : ∀ j : Fin (m + 1), (rsdLinearFactor forms j).toMvPoly =
      ∑ i : Fin s, MvPolynomial.map ι (forms i j).toPoly * C (LocalRsdSucc.genY i) := fun j => by
    unfold rsdLinearFactor CommAlgLinearFactor.toMvPoly LinForm.toPoly; dsimp only
    have h1 : (C (∑ i : Fin s, (forms i j).const • LocalRsdSucc.genY i) : MvPolynomial (Fin n) (LocalRsdSucc F s m)) =
        ∑ i : Fin s, C (ι ((forms i j).const)) * C (LocalRsdSucc.genY i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, C.map_mul]
    have h2 : (∑ v : Fin n, C (∑ i : Fin s, (forms i j).coeffs v • LocalRsdSucc.genY i) * X v) = ∑ i : Fin s, (∑ v :
        Fin n, C (ι ((forms i j).coeffs v)) * X v) * C (LocalRsdSucc.genY i) := by
      simp_rw [map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Algebra.smul_def, C.map_mul]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]; ring
  have hprod_eq : evalCommAlgCircuit (rsdDepth2Circuit forms) = MvPolynomial.map ι (∑ i : Fin s, ∏ j : Fin (m + 1),
      (forms i j).toPoly) * C LocalRsdSucc.topUnit := by
    have hofFn : evalCommAlgCircuit (rsdDepth2Circuit forms) = ∏ j : Fin (m + 1), (rsdLinearFactor forms j).toMvPoly
        := by
      unfold evalCommAlgCircuit rsdDepth2Circuit; rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [hofFn]
    by_cases hm0 : m = 0
    · subst hm0; rw [Fin.prod_univ_one, hfac 0, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      have hg0 : (LocalRsdSucc.genY i : LocalRsdSucc F s 0) = LocalRsdSucc.topUnit := (by simpa using hpow_top i)
      rw [Fin.prod_univ_one, hg0]
    · have horthC : ∀ i i' : Fin s, i ≠ i' →
          (C (LocalRsdSucc.genY i) : MvPolynomial (Fin n) (LocalRsdSucc F s m)) *
            C (LocalRsdSucc.genY i') = 0 := fun i i' hne => by
        rw [← C.map_mul, horth i i' hne, C.map_zero]
      have hind : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1),
          (∏ j : Fin k, (rsdLinearFactor forms ⟨j.val, by omega⟩).toMvPoly) =
            ∑ i : Fin s, MvPolynomial.map ι (∏ j : Fin k, (forms i ⟨j.val, by omega⟩).toPoly) *
              C ((LocalRsdSucc.genY i : LocalRsdSucc F s m) ^ k) := fun k => by
        induction k with
        | zero => intro hk1; omega
        | succ k ih =>
            intro _ hkm; by_cases hk0 : k = 0
            · subst hk0; rw [Fin.prod_univ_one]; dsimp only [Fin.val_zero]; rw [hfac ⟨0, by omega⟩]
              exact Finset.sum_congr rfl fun i _ => by rw [Fin.prod_univ_one, pow_one]; rfl
            · rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih (Nat.pos_of_ne_zero hk0) (by omega), hfac, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_eq_single i]
              · rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                rw [map_mul, pow_succ, C.map_mul]; ring
              · intro i' _ hii'
                have hzero : (C ((LocalRsdSucc.genY i : LocalRsdSucc F s m) ^ k) :
                    MvPolynomial (Fin n) (LocalRsdSucc F s m)) * C (LocalRsdSucc.genY i') = 0 := by
                  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
                  rw [pow_succ, C.map_mul, mul_assoc, horthC i i' (Ne.symm hii'), mul_zero]
                let Pi := MvPolynomial.map ι (∏ j : Fin k, (forms i ⟨j.val, by omega⟩).toPoly)
                let Qi' := MvPolynomial.map ι (forms i' ⟨k, by omega⟩).toPoly
                rw [show (Pi * C ((LocalRsdSucc.genY i : LocalRsdSucc F s m) ^ k)) *
                    (Qi' * C (LocalRsdSucc.genY i')) = Pi * Qi' *
                      ((C ((LocalRsdSucc.genY i : LocalRsdSucc F s m) ^ k) :
                        MvPolynomial (Fin n) (LocalRsdSucc F s m)) * C (LocalRsdSucc.genY i')) by ring,
                  hzero, mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
      have htop_step := hind (m + 1) (by omega) le_rfl
      rw [show (∏ j : Fin (m + 1), (rsdLinearFactor forms j).toMvPoly) =
        ∏ j : Fin (m + 1), (rsdLinearFactor forms ⟨j.val, j.isLt⟩).toMvPoly from rfl, htop_step]
      simp_rw [hpow_top, ← Finset.sum_mul, map_sum]
  refine ⟨LocalRsdSucc.finrank_eq F s m, (LocalRsdSucc.isLocal_and_nilpotent F s m).1, hprod_eq, ?_⟩
  rw [hprod_eq]; refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero, zero_mul]⟩
  apply MvPolynomial.ext; intro e
  have h0' : C LocalRsdSucc.topUnit * MvPolynomial.map ι (∑ i : Fin s, ∏ j : Fin (m + 1), (forms i j).toPoly) = 0 := by
    rw [mul_comm (C LocalRsdSucc.topUnit), h0]
  have hc := congrArg (fun R : LocalRsdSucc F s m => R.coords (idxOfTag .top))
    (congrArg (fun P : MvPolynomial (Fin n) (LocalRsdSucc F s m) => P.coeff e) h0')
  have htop_c : ∀ c : F, (LocalRsdSucc.topUnit * ι c).coords (idxOfTag .top) = c := fun c => by
    rw [mul_comm LocalRsdSucc.topUnit (ι c), ← Algebra.smul_def]
    change c * (LocalRsdSucc.basisVec .top).coords (idxOfTag .top) = c; simp [LocalRsdSucc.basisVec]
  have hrhs0 : ((0 : MvPolynomial (Fin n) (LocalRsdSucc F s m)).coeff e).coords (idxOfTag .top) = 0 := by simp; rfl
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, htop_c, hrhs0] at hc; simpa using hc
/-- **`[SSS09-E3b]` Decoupled `s ≠ d` Witnesses (`sss09_e3b_decoupled_s_ne_d_witness`):** Verifies `Theorem 1.7` on
`(s = 3, d = 2, dim = 5)` and `(s = 2, d = 4, dim = 8)` (`s ≠ d`). -/
theorem sss09_e3b_decoupled_s_ne_d_witness (F : Type) [Field F] : Module.finrank F (LocalRsdSucc F 3 1) = 5 ∧
    Module.finrank F (LocalRsdSucc F 2 3) = 8 ∧ (∀ forms : Fin 3 → Fin 2 → LinForm F 2, evalCommAlgCircuit
    (rsdDepth2Circuit forms) = 0 ↔ (∑ i : Fin 3, ∏ j : Fin 2, (forms i j).toPoly) = 0) ∧ (∀ forms : Fin 2 → Fin 4 →
    LinForm F 2, evalCommAlgCircuit (rsdDepth2Circuit forms) = 0 ↔ (∑ i : Fin 2, ∏ j : Fin 4, (forms i j).toPoly) = 0)
    := ⟨by simpa using LocalRsdSucc.finrank_eq F 3 1, by simpa using LocalRsdSucc.finrank_eq F 2 3,
      fun f => (theorem1_7_homogeneous_depth3_to_local_rsd f).2.2.2,
      fun f => (theorem1_7_homogeneous_depth3_to_local_rsd f).2.2.2⟩
end PNP.SSS09CommAlgebraLocalDecompPITCore
