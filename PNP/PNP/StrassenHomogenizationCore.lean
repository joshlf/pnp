/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strassen Homogenization, Coordinate Shifts, & Division Arithmetic Circuits

This module establishes the algebraic and circuit foundations for Volker Strassen's
*Vermeidung von Divisionen* (*J. Reine Angew. Math.* 264:184–202, 1973,
`doi:10.1515/crll.1973.264.184`):

1. **Homogeneous Components & Coordinate Translations (`Section 1`):**
   - Exposes `homogComp k p := MvPolynomial.homogeneousComponent k p` on
     `MvPolynomial (Fin n) R` with its exact sum decomposition `sum_homogComp_range_eq`
     (`p.totalDegree ≤ d → ∑ k ≤ d, homogComp k p = p`) and exact Cauchy-convolution
     multiplication law `homogComp_mul`.
   - Defines coordinate translation `shiftPoly a p` (`X_i ↦ X_i + a_i`) and its ring
     automorphism `shiftPolyEquiv a`, proving `shiftPoly_neg_cancel`,
     `coeff_zero_shiftPoly` (`(shiftPoly a p).coeff 0 = MvPolynomial.eval a p`), exact
     degree preservation `totalDegree_shiftPoly`, and its fraction-field lift
     `shiftFracEquiv a` on `FractionRing (MvPolynomial (Fin n) F)`.
2. **Division-Free & Division Arithmetic Circuits (`Section 2`):**
   - Defines straight-line division-free circuits `ArithCircuit R n` (`const`, `var`,
     `add`, `sub`, `mul`), exact bridges to `PNP.IdealProofSystem.AlgCircuit`, and the
     linear-overhead circuit shift compiler `shiftArithCircuit a C` (`2 * n + C.size`
     gates).
   - Defines arithmetic circuits with binary division `DivArithCircuit F n`, equipped
     with BOTH partial pointwise evaluation `evalPoint? C a` (`DefinedAtPoint C a`) and
     partial formal rational-function evaluation `evalFrac? C` in
     `FractionRing (MvPolynomial (Fin n) F)` (`DefinedInFrac C`), together with canonical
     numerator/denominator witnesses (`canonNumDenWires`, `canonDenomList`) and exact
     soundness/completeness bridges between pointwise and rational semantics.
3. **Syntactically Homogeneous Circuits & Unconditional Homogenization (`Section 3`):**
   - Defines `HomogGate R n` and `HomogMultiCircuit R n m` with statically checked gate
     degrees guaranteeing `MvPolynomial.IsHomogeneous` at every single wire, together
     with reusable homogeneous DAG builders (`emitHomogSumSameDeg`, `emitTruncMulHomog`)
     and zero-overhead conversion to `ArithCircuit`.
   - Proves **Strassen's Homogenization Theorem (`strassen_homogenization`)**: over every
     commutative ring `[CommRing R]`, every well-formed division-free `C : ArithCircuit R n`
     compiles to a well-formed multi-output homogeneous circuit computing all homogeneous
     components `homogComp 0 C.toMvPoly, …, homogComp d C.toMvPoly` simultaneously in at
     most `(d + 1)^2 * C.size` gates.
-/

namespace PNP.StrassenHomogenizationCore

open scoped BigOperators
open MvPolynomial

/-! ## Section 1: Homogeneous Components & Coordinate Translation -/

/-- Homogeneous component of degree `k` of a multivariate polynomial
`p : MvPolynomial (Fin n) R`. -/
noncomputable abbrev homogComp {R : Type*} [CommSemiring R] {n : Nat} (k : Nat)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.homogeneousComponent k p

/-- Every homogeneous component `homogComp k p` is homogeneous of degree `k`. -/
theorem isHomogeneous_homogComp {R : Type*} [CommSemiring R] {n : Nat} (k : Nat)
    (p : MvPolynomial (Fin n) R) : (homogComp k p).IsHomogeneous k :=
  MvPolynomial.homogeneousComponent_isHomogeneous k p

/-- The degree-`0` homogeneous component equals the constant polynomial `C (p.coeff 0)`. -/
@[simp]
theorem homogComp_zero_eq_C_coeff_zero {R : Type*} [CommSemiring R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : homogComp 0 p = MvPolynomial.C (p.coeff 0) :=
  MvPolynomial.homogeneousComponent_zero p

/-- Homogeneous component of a constant polynomial `C c`. -/
theorem homogComp_C {R : Type*} [CommSemiring R] {n : Nat} (c : R) (k : Nat) :
    homogComp k (MvPolynomial.C c : MvPolynomial (Fin n) R) =
      if k = 0 then MvPolynomial.C c else 0 := by
  cases k with
  | zero => simp [homogComp]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact MvPolynomial.homogeneousComponent_eq_zero (k' + 1) (MvPolynomial.C c) (by
      rw [MvPolynomial.totalDegree_C]; exact Nat.succ_pos _)

/-- Homogeneous component of `1`. -/
theorem homogComp_one {R : Type*} [CommSemiring R] {n : Nat} (k : Nat) :
    homogComp k (1 : MvPolynomial (Fin n) R) = if k = 0 then 1 else 0 := by
  simpa using homogComp_C (R := R) (n := n) 1 k

/-- Homogeneous component of `0`. -/
@[simp]
theorem homogComp_zero {R : Type*} [CommSemiring R] {n : Nat} (k : Nat) :
    homogComp k (0 : MvPolynomial (Fin n) R) = 0 :=
  map_zero _

/-- Homogeneous component of an indeterminate `X i`. -/
theorem homogComp_X {R : Type*} [CommSemiring R] {n : Nat} (i : Fin n) (k : Nat) :
    homogComp k (MvPolynomial.X i : MvPolynomial (Fin n) R) =
      if k = 1 then MvPolynomial.X i else 0 := by
  exact MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X R i)

/-- `homogComp k` preserves addition. -/
@[simp]
theorem homogComp_add {R : Type*} [CommSemiring R] {n : Nat} (k : Nat)
    (p q : MvPolynomial (Fin n) R) :
    homogComp k (p + q) = homogComp k p + homogComp k q :=
  map_add _ p q

/-- `homogComp k` preserves negation. -/
@[simp]
theorem homogComp_neg {R : Type*} [CommRing R] {n : Nat} (k : Nat)
    (p : MvPolynomial (Fin n) R) :
    homogComp k (-p) = -homogComp k p :=
  map_neg _ p

/-- `homogComp k` preserves subtraction. -/
@[simp]
theorem homogComp_sub {R : Type*} [CommRing R] {n : Nat} (k : Nat)
    (p q : MvPolynomial (Fin n) R) :
    homogComp k (p - q) = homogComp k p - homogComp k q :=
  map_sub _ p q

/-- `homogComp k` commutes with multiplication by a constant polynomial `C c`. -/
@[simp]
theorem homogComp_C_mul {R : Type*} [CommSemiring R] {n : Nat} (k : Nat) (c : R)
    (p : MvPolynomial (Fin n) R) :
    homogComp k (MvPolynomial.C c * p) = MvPolynomial.C c * homogComp k p :=
  MvPolynomial.homogeneousComponent_C_mul p k c

/-- `homogComp k p = 0` whenever `p.totalDegree < k`. -/
theorem homogComp_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R] {n : Nat}
    {k : Nat} {p : MvPolynomial (Fin n) R} (h : p.totalDegree < k) :
    homogComp k p = 0 :=
  MvPolynomial.homogeneousComponent_eq_zero k p h

/-- Any polynomial of `totalDegree ≤ d` equals the sum of its homogeneous components
of degrees `0, …, d`. -/
theorem sum_homogComp_range_eq {R : Type*} [CommSemiring R] {n d : Nat}
    {p : MvPolynomial (Fin n) R} (hd : p.totalDegree ≤ d) :
    ∑ k ∈ Finset.range (d + 1), homogComp k p = p := by
  have hsub : Finset.range (p.totalDegree + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ hd)
  rw [← Finset.sum_subset hsub]
  · exact MvPolynomial.sum_homogeneousComponent p
  · intro k _ hnot
    exact homogComp_eq_zero_of_totalDegree_lt (by
      simp only [Finset.mem_range] at hnot
      omega)

/-- `Fin (d + 1)` version of `sum_homogComp_range_eq`. -/
theorem sum_homogComp_fin_eq {R : Type*} [CommSemiring R] {n d : Nat}
    {p : MvPolynomial (Fin n) R} (hd : p.totalDegree ≤ d) :
    ∑ k : Fin (d + 1), homogComp k.val p = p := by
  rw [Fin.sum_univ_eq_sum_range (fun k => homogComp k p) (d + 1)]
  exact sum_homogComp_range_eq hd

/-- Exact Cauchy-convolution identity for homogeneous components of a product:
`homogComp k (p * q) = ∑ i ∈ Finset.range (k + 1), homogComp i p * homogComp (k - i) q`. -/
theorem homogComp_mul {R : Type*} [CommSemiring R] {n : Nat} (k : Nat)
    (p q : MvPolynomial (Fin n) R) :
    homogComp k (p * q) =
      ∑ i ∈ Finset.range (k + 1), homogComp i p * homogComp (k - i) q := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree = k
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = k := by
      have hx' := Finset.mem_antidiagonal.mp hx
      rw [← map_add, hx', hm]
    have hx1_mem : x.1.degree ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single x.1.degree]
    · have hx2 : x.2.degree = k - x.1.degree := by omega
      simp [hx2]
    · intro a _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd hx1_mem hnot
  · simp only [hm, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = m.degree := by
      have hx' := Finset.mem_antidiagonal.mp hx
      rw [← map_add, hx']
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : x.1.degree = a <;> by_cases h2 : x.2.degree = k - a
    · exfalso; apply hm; omega
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

/-- Coordinate-translation ring homomorphism `X_i ↦ X_i + C (a i)` on
`MvPolynomial (Fin n) R`. -/
noncomputable def shiftPolyHom {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i))

/-- Translate a multivariate polynomial `p` by `a : Fin n → R`, sending `p(X)` to
`p(X + a)`. -/
noncomputable def shiftPoly {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  shiftPolyHom a p

/-- `shiftPoly` fixes constants `C c`. -/
@[simp]
theorem shiftPoly_C {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) (c : R) :
    shiftPoly a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftPoly, shiftPolyHom]

/-- `shiftPoly a` sends `X i` to `X i + C (a i)`. -/
@[simp]
theorem shiftPoly_X {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) (i : Fin n) :
    shiftPoly a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i) := by
  simp [shiftPoly, shiftPolyHom]

/-- `shiftPoly a` preserves addition. -/
@[simp]
theorem shiftPoly_add {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p q : MvPolynomial (Fin n) R) :
    shiftPoly a (p + q) = shiftPoly a p + shiftPoly a q :=
  map_add (shiftPolyHom a) p q

/-- `shiftPoly a` preserves subtraction. -/
@[simp]
theorem shiftPoly_sub {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p q : MvPolynomial (Fin n) R) :
    shiftPoly a (p - q) = shiftPoly a p - shiftPoly a q :=
  map_sub (shiftPolyHom a) p q

/-- `shiftPoly a` preserves multiplication. -/
@[simp]
theorem shiftPoly_mul {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p q : MvPolynomial (Fin n) R) :
    shiftPoly a (p * q) = shiftPoly a p * shiftPoly a q :=
  map_mul (shiftPolyHom a) p q

/-- Shifting by `0` is the identity map. -/
@[simp]
theorem shiftPoly_zero_point {R : Type*} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : shiftPoly (0 : Fin n → R) p = p := by
  have h : shiftPolyHom (0 : Fin n → R) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPolyHom]
    · intro i; simp [shiftPolyHom]
  exact RingHom.congr_fun h p

/-- Composition law `shiftPoly b (shiftPoly a p) = shiftPoly (a + b) p`. -/
theorem shiftPoly_comp {R : Type*} [CommRing R] {n : Nat} (a b : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    shiftPoly b (shiftPoly a p) = shiftPoly (a + b) p := by
  have h : (shiftPolyHom b).comp (shiftPolyHom a) = shiftPolyHom (a + b) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPolyHom]
    · intro i
      simp only [RingHom.comp_apply, shiftPolyHom, MvPolynomial.eval₂Hom_X',
        map_add, MvPolynomial.eval₂Hom_C, Pi.add_apply]
      ring
  exact RingHom.congr_fun h p

/-- Inverse translation cancels: `shiftPoly (-a) (shiftPoly a p) = p`. -/
@[simp]
theorem shiftPoly_neg_cancel {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    shiftPoly (-a) (shiftPoly a p) = p := by
  rw [shiftPoly_comp, add_neg_cancel, shiftPoly_zero_point]

/-- Forward translation cancels inverse translation: `shiftPoly a (shiftPoly (-a) p) = p`. -/
@[simp]
theorem shiftPoly_cancel_neg {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    shiftPoly a (shiftPoly (-a) p) = p := by
  rw [shiftPoly_comp, neg_add_cancel, shiftPoly_zero_point]

/-- Coordinate translation packaged as a ring automorphism
`MvPolynomial (Fin n) R ≃+* MvPolynomial (Fin n) R`. -/
noncomputable def shiftPolyEquiv {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) :
    MvPolynomial (Fin n) R ≃+* MvPolynomial (Fin n) R where
  toFun := shiftPoly a
  invFun := shiftPoly (-a)
  left_inv := shiftPoly_neg_cancel a
  right_inv := shiftPoly_cancel_neg a
  map_mul' := shiftPoly_mul a
  map_add' := shiftPoly_add a

/-- Pointwise evaluation of a shifted polynomial: `(shiftPoly a p)(x) = p(x + a)`. -/
theorem eval_shiftPoly {R : Type*} [CommRing R] {n : Nat} (a x : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval x (shiftPoly a p) = MvPolynomial.eval (x + a) p := by
  have h : (MvPolynomial.eval x).comp (shiftPolyHom a) = MvPolynomial.eval (x + a) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPolyHom]
    · intro i; simp [shiftPolyHom, Pi.add_apply]
  exact RingHom.congr_fun h p

/-- The constant coefficient of `shiftPoly a p` equals `MvPolynomial.eval a p`. -/
theorem coeff_zero_shiftPoly {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    (shiftPoly a p).coeff 0 = MvPolynomial.eval a p := by
  have h0 : (shiftPoly a p).coeff 0 = MvPolynomial.eval (0 : Fin n → R) (shiftPoly a p) := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [h0, eval_shiftPoly, zero_add]

private lemma totalDegree_X_add_C_le {R : Type*} [CommRing R] {n : Nat} (i : Fin n) (c : R) :
    (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · by_cases hR : Nontrivial R
    · rw [MvPolynomial.totalDegree_X]
    · have := not_nontrivial_iff_subsingleton.mp hR
      rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) R) 0]
      simp
  · simp

private lemma totalDegree_shiftPoly_monomial_le {R : Type*} [CommRing R] {n : Nat}
    (a : Fin n → R) (s : Fin n →₀ Nat) (c : R) :
    (shiftPoly a (MvPolynomial.monomial s c)).totalDegree ≤ s.degree := by
  have hmon : shiftPoly a (MvPolynomial.monomial s c) =
      MvPolynomial.C c * s.prod (fun i e => (MvPolynomial.X i + MvPolynomial.C (a i)) ^ e) := by
    simp [shiftPoly, shiftPolyHom, MvPolynomial.eval₂Hom_monomial]
  rw [hmon]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.zero_add]
  refine (MvPolynomial.totalDegree_finsetProd s.support _).trans ?_
  have hle : ∑ i ∈ s.support, ((MvPolynomial.X i + MvPolynomial.C (a i)) ^ s i).totalDegree ≤
      ∑ i ∈ s.support, s i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((MvPolynomial.X i + MvPolynomial.C (a i)) ^ s i).totalDegree
        ≤ s i * (MvPolynomial.X i + MvPolynomial.C (a i)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ (totalDegree_X_add_C_le i (a i))
      _ = s i := Nat.mul_one _
  exact hle

/-- Coordinate translation never increases `totalDegree`. -/
theorem totalDegree_shiftPoly_le {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    (shiftPoly a p).totalDegree ≤ p.totalDegree := by
  rw [p.as_sum]
  unfold shiftPoly
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun s hs => ?_
  refine (totalDegree_shiftPoly_monomial_le a s (p.coeff s)).trans ?_
  rw [← p.as_sum]
  exact Finset.le_sup (f := fun m : Fin n →₀ Nat => m.degree) hs

/-- Coordinate translation preserves `totalDegree` identically. -/
@[simp]
theorem totalDegree_shiftPoly {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    (shiftPoly a p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_shiftPoly_le a p)
  have h := totalDegree_shiftPoly_le (-a) (shiftPoly a p)
  rwa [shiftPoly_neg_cancel] at h

/-- Lift of coordinate translation `shiftPolyEquiv a` to the rational function field
`FractionRing (MvPolynomial (Fin n) F)`. -/
noncomputable def shiftFracEquiv {F : Type*} [Field F] {n : Nat} (a : Fin n → F) :
    FractionRing (MvPolynomial (Fin n) F) ≃+* FractionRing (MvPolynomial (Fin n) F) :=
  IsFractionRing.ringEquivOfRingEquiv (shiftPolyEquiv a)

/-- `shiftFracEquiv a` agrees with `shiftPoly a` on polynomials embedded via `algebraMap`. -/
@[simp]
theorem shiftFracEquiv_algebraMap {F : Type*} [Field F] {n : Nat} (a : Fin n → F)
    (p : MvPolynomial (Fin n) F) :
    shiftFracEquiv a (algebraMap (MvPolynomial (Fin n) F) _ p) =
      algebraMap (MvPolynomial (Fin n) F) _ (shiftPoly a p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (shiftPolyEquiv a) p

/-- `shiftFracEquiv (-a)` is the exact left inverse of `shiftFracEquiv a`. -/
@[simp]
theorem shiftFracEquiv_neg_cancel {F : Type*} [Field F] {n : Nat} (a : Fin n → F)
    (r : FractionRing (MvPolynomial (Fin n) F)) :
    shiftFracEquiv (-a) (shiftFracEquiv a r) = r := by
  have hcomp :
      ((shiftFracEquiv (-a)).toRingHom.comp (shiftFracEquiv a).toRingHom) = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin n) F)
    intro p
    simp [shiftFracEquiv_algebraMap]
  exact RingHom.congr_fun hcomp r

/-- `shiftFracEquiv a` is the exact left inverse of `shiftFracEquiv (-a)`. -/
@[simp]
theorem shiftFracEquiv_cancel_neg {F : Type*} [Field F] {n : Nat} (a : Fin n → F)
    (r : FractionRing (MvPolynomial (Fin n) F)) :
    shiftFracEquiv a (shiftFracEquiv (-a) r) = r := by
  simpa using shiftFracEquiv_neg_cancel (-a) r

/-! ## Section 2: Division-Free & Division Arithmetic Circuits -/

/-- Single gate of a straight-line division-free commutative arithmetic circuit over `R` in `n`
variables (`const`, `var`, `add`, `sub`, `mul`). Wire indices reference strictly earlier gates. -/
inductive ArithGate (R : Type*) (n : Nat) where
  -- Constant leaf `c`.
  | const (c : R)
  -- Input variable leaf `x_i`.
  | var (i : Fin n)
  -- Addition gate `u + v`.
  | add (u v : Nat)
  -- Subtraction gate `u - v`.
  | sub (u v : Nat)
  -- Multiplication gate `u * v`.
  | mul (u v : Nat)
  deriving DecidableEq, Repr

/-- Local acyclicity check ensuring referenced wires strictly precede `idx`. -/
def ArithGate.valid {R : Type*} {n : Nat} (idx : Nat) : ArithGate R n → Bool
  | .const _ => true
  | .var _ => true
  | .add u v => decide (u < idx) && decide (v < idx)
  | .sub u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)

/-- Sequential acyclicity check for a list of `ArithGate`s starting at wire index `idx`. -/
def arithGatesValid {R : Type*} {n : Nat} : Nat → List (ArithGate R n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && arithGatesValid (idx + 1) gs

/-- Straight-line division-free commutative arithmetic circuit over `R` in `n` variables. -/
structure ArithCircuit (R : Type*) (n : Nat) where
  -- Ordered list of gates.
  gates : List (ArithGate R n)
  -- Designated output wire index.
  out : Nat
  deriving DecidableEq, Repr

/-- Gate count (`size`) of an `ArithCircuit`. -/
def ArithCircuit.size {R : Type*} {n : Nat} (C : ArithCircuit R n) : Nat :=
  C.gates.length

/-- Decidable well-formedness predicate for an `ArithCircuit`. -/
def ArithCircuit.WellFormed {R : Type*} {n : Nat} (C : ArithCircuit R n) : Bool :=
  arithGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Evaluate one `ArithGate` in a ring `S` given scalar map `φ : R → S`, variable assignment
`x : Fin n → S`, and previously evaluated wire values `vals`. -/
def evalArithGate {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (vals : List S) : ArithGate R n → S
  | .const c => φ c
  | .var i => x i
  | .add u v => vals.getD u 0 + vals.getD v 0
  | .sub u v => vals.getD u 0 - vals.getD v 0
  | .mul u v => vals.getD u 0 * vals.getD v 0

/-- Sequentially evaluate a list of `ArithGate`s, appending each wire value to `acc`. -/
def evalArithGates {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) : List S → List (ArithGate R n) → List S
  | acc, [] => acc
  | acc, g :: gs =>
    let v := evalArithGate φ x acc g
    evalArithGates φ x (acc ++ [v]) gs

/-- Evaluate an `ArithCircuit` in an arbitrary target ring `S`. -/
def ArithCircuit.evalRing {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (C : ArithCircuit R n) : S :=
  (evalArithGates φ x [] C.gates).getD C.out 0

/-- Pointwise evaluation of an `ArithCircuit` over its ground ring `R`. -/
def ArithCircuit.eval {R : Type*} [Ring R] {n : Nat}
    (C : ArithCircuit R n) (x : Fin n → R) : R :=
  C.evalRing id x

/-- Formal multivariate polynomial computed by an `ArithCircuit` in `MvPolynomial (Fin n) R`. -/
noncomputable def ArithCircuit.toMvPoly {R : Type*} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : MvPolynomial (Fin n) R :=
  C.evalRing MvPolynomial.C MvPolynomial.X

/-- Append law for `evalArithGates`. -/
theorem evalArithGates_append {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs₁ gs₂ : List (ArithGate R n)) :
    evalArithGates φ x acc (gs₁ ++ gs₂) =
      evalArithGates φ x (evalArithGates φ x acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- Length law for `evalArithGates`. -/
theorem evalArithGates_length {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (ArithGate R n)) :
    (evalArithGates φ x acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalArithGates]
  | cons g gs ih => simp [evalArithGates, ih]; omega

/-- Prefix invariance for `evalArithGates`: earlier wire values never change when appending gates. -/
theorem evalArithGates_prefix_getD {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (ArithGate R n))
    {i : Nat} (hi : i < acc.length) :
    (evalArithGates φ x acc gs).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalArithGates]
    rw [ih _ (by simp; omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

/-- Append law for `arithGatesValid`. -/
theorem arithGatesValid_append {R : Type*} {n : Nat}
    (gs₁ gs₂ : List (ArithGate R n)) (idx : Nat) :
    arithGatesValid idx (gs₁ ++ gs₂) =
      (arithGatesValid idx gs₁ && arithGatesValid (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [arithGatesValid]
  | cons g gs₁ ih =>
    simp only [List.cons_append, arithGatesValid, ih (idx + 1), List.length_cons, Bool.and_assoc]
    rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

/-- Functoriality of `evalArithGates` under any ring homomorphism `f : S →+* T`. -/
theorem map_evalArithGates {R S T : Type*} [Ring S] [Ring T] {n : Nat}
    (f : S →+* T) (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (ArithGate R n)) :
    (evalArithGates φ x acc gs).map f =
      evalArithGates (fun c => f (φ c)) (fun i => f (x i)) (acc.map f) gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalArithGates]
    rw [ih]
    congr 1
    rw [List.map_append, List.map_singleton]
    congr 2
    cases g with
    | const c => rfl
    | var i => rfl
    | add u v =>
      simp only [evalArithGate, map_add, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases acc[u]? <;> cases acc[v]? <;> simp
    | sub u v =>
      simp only [evalArithGate, map_sub, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases acc[u]? <;> cases acc[v]? <;> simp
    | mul u v =>
      simp only [evalArithGate, map_mul, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases acc[u]? <;> cases acc[v]? <;> simp

/-- Pointwise evaluation of `C.toMvPoly` agrees identically with `C.eval`. -/
theorem eval_toMvPoly_eq_eval {R : Type*} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (x : Fin n → R) :
    MvPolynomial.eval x C.toMvPoly = C.eval x := by
  unfold ArithCircuit.toMvPoly ArithCircuit.eval ArithCircuit.evalRing
  have hm := map_evalArithGates (MvPolynomial.eval x) MvPolynomial.C MvPolynomial.X [] C.gates
  have hget : ∀ (l : List (MvPolynomial (Fin n) R)) (i : Nat),
      MvPolynomial.eval x (l.getD i 0) = (l.map (MvPolynomial.eval x)).getD i 0 := by
    intro l i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? <;> simp
  rw [hget, hm]
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, List.map_nil]
  rfl

/-- Embed a `PNP.IdealProofSystem.AlgCircuit R n` into an `ArithCircuit R n` with identical
gate count. -/
def ArithCircuit.ofAlgCircuit {R : Type} {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) : ArithCircuit R n where
  gates := C.gates.map fun
    | .const c => .const c
    | .var i => .var i
    | .add u v => .add u v
    | .mul u v => .mul u v
  out := C.out

private def compileArithGateToAlgBlock {R : Type} {n : Nat} (k : Nat) :
    ArithGate R n → List (PNP.IdealProofSystem.AlgGate R n)
  | .const c => [.const c, .const c]
  | .var i => [.var i, .var i]
  | .add u v => [.add (2 * u + 2) (2 * v + 2), .add (2 * u + 2) (2 * v + 2)]
  | .sub u v => [.mul 0 (2 * v + 2), .add (2 * u + 2) (2 * k + 1)]
  | .mul u v => [.mul (2 * u + 2) (2 * v + 2), .mul (2 * u + 2) (2 * v + 2)]

private def compileArithGatesToAlg {R : Type} {n : Nat} :
    Nat → List (ArithGate R n) → List (PNP.IdealProofSystem.AlgGate R n)
  | _, [] => []
  | k, g :: gs => compileArithGateToAlgBlock k g ++ compileArithGatesToAlg (k + 1) gs

/-- Compile any `ArithCircuit R n` into a standard `PNP.IdealProofSystem.AlgCircuit R n`
(eliminating `sub` via wire `0 = -1`) in `2 * C.size + 1` gates. -/
def ArithCircuit.toAlgCircuit {R : Type} [Ring R] {n : Nat}
    (C : ArithCircuit R n) : PNP.IdealProofSystem.AlgCircuit R n where
  gates := (.const (-1 : R)) :: compileArithGatesToAlg 0 C.gates
  out := 2 * C.out + 2

private lemma compileArithGatesToAlg_length {R : Type} {n : Nat}
    (k : Nat) (gs : List (ArithGate R n)) :
    (compileArithGatesToAlg k gs).length = 2 * gs.length := by
  induction gs generalizing k with
  | nil => simp [compileArithGatesToAlg]
  | cons g gs ih =>
    have hblk : (compileArithGateToAlgBlock k g).length = 2 := by cases g <;> rfl
    simp [compileArithGatesToAlg, hblk, ih]; omega

private lemma algGatesValid_append_local {R : Type} {n : Nat}
    (gs₁ gs₂ : List (PNP.IdealProofSystem.AlgGate R n)) (idx : Nat) :
    PNP.IdealProofSystem.algGatesValid idx (gs₁ ++ gs₂) =
      (PNP.IdealProofSystem.algGatesValid idx gs₁ &&
        PNP.IdealProofSystem.algGatesValid (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [PNP.IdealProofSystem.algGatesValid]
  | cons g gs₁ ih =>
    simp only [List.cons_append, PNP.IdealProofSystem.algGatesValid, ih (idx + 1),
      List.length_cons, Bool.and_assoc]
    rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private lemma compileArithGatesToAlg_valid {R : Type} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate R n)),
      arithGatesValid k gs = true →
      PNP.IdealProofSystem.algGatesValid (2 * k + 1) (compileArithGatesToAlg k gs) = true
  | _, [], _ => rfl
  | k, g :: gs, h => by
    simp only [arithGatesValid, Bool.and_eq_true] at h
    simp only [compileArithGatesToAlg, algGatesValid_append_local, Bool.and_eq_true]
    have hblk_len : (compileArithGateToAlgBlock k g).length = 2 := by cases g <;> rfl
    refine ⟨?_, ?_⟩
    · cases g with
      | const _ | var _ =>
        simp [compileArithGateToAlgBlock, PNP.IdealProofSystem.algGatesValid,
          PNP.IdealProofSystem.AlgGate.valid]
      | add u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp [compileArithGateToAlgBlock, PNP.IdealProofSystem.algGatesValid,
          PNP.IdealProofSystem.AlgGate.valid]
        omega
      | sub u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp [compileArithGateToAlgBlock, PNP.IdealProofSystem.algGatesValid,
          PNP.IdealProofSystem.AlgGate.valid]
        omega
    · rw [hblk_len, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
      exact compileArithGatesToAlg_valid (k + 1) gs h.2

private lemma evalAlgGates_append_local {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S)
    (gs₁ gs₂ : List (PNP.IdealProofSystem.AlgGate R n)) :
    PNP.IdealProofSystem.evalAlgGates φ x acc (gs₁ ++ gs₂) =
      PNP.IdealProofSystem.evalAlgGates φ x
        (PNP.IdealProofSystem.evalAlgGates φ x acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

private lemma getD_append_left_local {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_local {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma compileArithGatesToAlg_eval {R : Type} [CommRing R] {n : Nat} :
    ∀ (gs : List (ArithGate R n)) (k : Nat)
      (aVals : List (MvPolynomial (Fin n) R)) (gVals : List (MvPolynomial (Fin n) R)),
      aVals.length = k →
      gVals.length = 2 * k + 1 →
      gVals.getD 0 0 = MvPolynomial.C (-1 : R) →
      (∀ i < k, gVals.getD (2 * i + 2) 0 = aVals.getD i 0) →
      arithGatesValid k gs = true →
      ∀ i < k + gs.length,
        (PNP.IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X
          gVals (compileArithGatesToAlg k gs)).getD (2 * i + 2) 0 =
        (evalArithGates MvPolynomial.C MvPolynomial.X aVals gs).getD i 0
  | [], k, aVals, gVals, _, _, _, hinv, _ => by
    intro i hi; simpa [compileArithGatesToAlg, evalArithGates, PNP.IdealProofSystem.evalAlgGates]
      using hinv i (by simpa using hi)
  | g :: gs, k, aVals, gVals, haLen, hgLen, hg0, hinv, hval => by
    simp only [arithGatesValid, Bool.and_eq_true] at hval
    simp only [compileArithGatesToAlg, evalAlgGates_append_local, evalArithGates]
    let v := evalArithGate MvPolynomial.C MvPolynomial.X aVals g
    let gVals1 := PNP.IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X
      gVals (compileArithGateToAlgBlock k g)
    have hstep : gVals1.length = 2 * (k + 1) + 1 ∧
        gVals1.getD 0 0 = MvPolynomial.C (-1 : R) ∧
        (∀ i < k, gVals1.getD (2 * i + 2) 0 = aVals.getD i 0) ∧
        gVals1.getD (2 * k + 2) 0 = v := by
      cases g with
      | const c =>
        dsimp only [gVals1, compileArithGateToAlgBlock, v, evalArithGate,
          PNP.IdealProofSystem.evalAlgGates, PNP.IdealProofSystem.evalAlgGate]
        refine ⟨by simp [hgLen]; omega, ?_, ?_, ?_⟩
        · rw [getD_append_left_local _ _ _ _ (by simp [hgLen]),
            getD_append_left_local _ _ _ _ (by omega)]; exact hg0
        · intro i hi
          rw [getD_append_left_local _ _ _ _ (by simp [hgLen]; omega),
            getD_append_left_local _ _ _ _ (by omega)]
          exact hinv i hi
        · rw [getD_append_right_local _ _ _ _ (by simp [hgLen])]
          simp [hgLen]
      | var j =>
        dsimp only [gVals1, compileArithGateToAlgBlock, v, evalArithGate,
          PNP.IdealProofSystem.evalAlgGates, PNP.IdealProofSystem.evalAlgGate]
        refine ⟨by simp [hgLen]; omega, ?_, ?_, ?_⟩
        · rw [getD_append_left_local _ _ _ _ (by simp [hgLen]),
            getD_append_left_local _ _ _ _ (by omega)]; exact hg0
        · intro i hi
          rw [getD_append_left_local _ _ _ _ (by simp [hgLen]; omega),
            getD_append_left_local _ _ _ _ (by omega)]
          exact hinv i hi
        · rw [getD_append_right_local _ _ _ _ (by simp [hgLen])]
          simp [hgLen]
      | add u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        dsimp only [gVals1, compileArithGateToAlgBlock, v, evalArithGate,
          PNP.IdealProofSystem.evalAlgGates, PNP.IdealProofSystem.evalAlgGate]
        refine ⟨by simp [hgLen]; omega, ?_, ?_, ?_⟩
        · rw [getD_append_left_local _ _ _ _ (by simp [hgLen]),
            getD_append_left_local _ _ _ _ (by omega)]; exact hg0
        · intro i hi
          rw [getD_append_left_local _ _ _ _ (by simp [hgLen]; omega),
            getD_append_left_local _ _ _ _ (by omega)]
          exact hinv i hi
        · rw [getD_append_right_local _ _ _ _ (by simp [hgLen])]
          simp only [List.length_append, List.length_singleton, hgLen,
            show 2 * k + 2 - (2 * k + 1 + 1) = 0 by omega, List.getD_cons_zero]
          rw [getD_append_left_local _ _ _ _ (by omega),
            getD_append_left_local _ _ _ _ (by omega),
            hinv u hval.1.1, hinv w hval.1.2]
      | mul u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        dsimp only [gVals1, compileArithGateToAlgBlock, v, evalArithGate,
          PNP.IdealProofSystem.evalAlgGates, PNP.IdealProofSystem.evalAlgGate]
        refine ⟨by simp [hgLen]; omega, ?_, ?_, ?_⟩
        · rw [getD_append_left_local _ _ _ _ (by simp [hgLen]),
            getD_append_left_local _ _ _ _ (by omega)]; exact hg0
        · intro i hi
          rw [getD_append_left_local _ _ _ _ (by simp [hgLen]; omega),
            getD_append_left_local _ _ _ _ (by omega)]
          exact hinv i hi
        · rw [getD_append_right_local _ _ _ _ (by simp [hgLen])]
          simp only [List.length_append, List.length_singleton, hgLen,
            show 2 * k + 2 - (2 * k + 1 + 1) = 0 by omega, List.getD_cons_zero]
          rw [getD_append_left_local _ _ _ _ (by omega),
            getD_append_left_local _ _ _ _ (by omega),
            hinv u hval.1.1, hinv w hval.1.2]
      | sub u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        dsimp only [gVals1, compileArithGateToAlgBlock, v, evalArithGate,
          PNP.IdealProofSystem.evalAlgGates, PNP.IdealProofSystem.evalAlgGate]
        refine ⟨by simp [hgLen]; omega, ?_, ?_, ?_⟩
        · rw [getD_append_left_local _ _ _ _ (by simp [hgLen]),
            getD_append_left_local _ _ _ _ (by omega)]; exact hg0
        · intro i hi
          rw [getD_append_left_local _ _ _ _ (by simp [hgLen]; omega),
            getD_append_left_local _ _ _ _ (by omega)]
          exact hinv i hi
        · rw [getD_append_right_local _ _ _ _ (by simp [hgLen])]
          simp only [List.length_append, List.length_singleton, hgLen,
            show 2 * k + 2 - (2 * k + 1 + 1) = 0 by omega, List.getD_cons_zero]
          rw [getD_append_left_local _ _ _ _ (by omega),
            getD_append_right_local _ _ _ _ (by omega), hgLen, Nat.sub_self,
            List.getD_cons_zero, hg0, hinv u hval.1.1, hinv w hval.1.2]
          simp [sub_eq_add_neg]
    have hinv1 : ∀ i < k + 1, gVals1.getD (2 * i + 2) 0 = (aVals ++ [v]).getD i 0 := by
      intro i hi
      by_cases hik : i < k
      · rw [getD_append_left_local _ _ _ _ (by omega)]
        exact hstep.2.2.1 i hik
      · have hieq : i = k := by omega
        subst hieq
        rw [getD_append_right_local _ _ _ _ (by omega), haLen, Nat.sub_self]
        exact hstep.2.2.2
    have ih := compileArithGatesToAlg_eval gs (k + 1) (aVals ++ [v]) gVals1
      (by simp [haLen]) hstep.1 hstep.2.1 hinv1 hval.2
    intro i hi
    exact ih i (by simp at hi; omega)

/-- Correctness, well-formedness, and `2 * C.size + 1` gate bound for
`ArithCircuit.toAlgCircuit`. -/
theorem ArithCircuit.toAlgCircuit_spec {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (hWF : C.WellFormed = true) :
    C.toAlgCircuit.WellFormed = true ∧
    C.toAlgCircuit.numGates = 2 * C.size + 1 ∧
    C.toAlgCircuit.toMvPoly = C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  refine ⟨?_, ?_, ?_⟩
  · simp only [PNP.IdealProofSystem.AlgCircuit.WellFormed, ArithCircuit.toAlgCircuit,
      PNP.IdealProofSystem.algGatesValid, PNP.IdealProofSystem.AlgGate.valid,
      List.length_cons, compileArithGatesToAlg_length, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨compileArithGatesToAlg_valid 0 C.gates hWF.1, by omega⟩
  · simp [ArithCircuit.toAlgCircuit, PNP.IdealProofSystem.AlgCircuit.numGates,
      ArithCircuit.size, compileArithGatesToAlg_length]
  · unfold PNP.IdealProofSystem.AlgCircuit.toMvPoly PNP.IdealProofSystem.AlgCircuit.evalHom
      ArithCircuit.toMvPoly ArithCircuit.evalRing
    simp only [ArithCircuit.toAlgCircuit, PNP.IdealProofSystem.evalAlgGates,
      PNP.IdealProofSystem.evalAlgGate, List.nil_append]
    exact compileArithGatesToAlg_eval C.gates 0 [] [MvPolynomial.C (-1 : R)]
      rfl rfl rfl (fun _ h => nomatch h) hWF.1 C.out (by simpa using hWF.2)

/-- Prepend `2 * n` gates computing `X_j` (wire `2 * j`) and `C (a j)` (wire `2 * j + 1`),
then remap every gate of `C` with index offset `2 * n`, replacing `.var j` by
`.add (2 * j) (2 * j + 1)` (`X_j + a_j`). -/
def shiftArithPrefix {R : Type*} {n : Nat} (a : Fin n → R) : List (ArithGate R n) :=
  (List.finRange n).flatMap fun j => [.var j, .const (a j)]

/-- Remap a single `ArithGate` for coordinate shift by offset `2 * n`. -/
def shiftArithGate {R : Type*} {n : Nat} : ArithGate R n → ArithGate R n
  | .const c => .const c
  | .var j => .add (2 * j.val) (2 * j.val + 1)
  | .add u v => .add (2 * n + u) (2 * n + v)
  | .sub u v => .sub (2 * n + u) (2 * n + v)
  | .mul u v => .mul (2 * n + u) (2 * n + v)

/-- Compile a coordinate-shifted circuit computing `shiftPoly a C.toMvPoly` in
`2 * n + C.size` gates. -/
def shiftArithCircuit {R : Type*} {n : Nat} (a : Fin n → R) (C : ArithCircuit R n) :
    ArithCircuit R n where
  gates := shiftArithPrefix a ++ C.gates.map shiftArithGate
  out := 2 * n + C.out

private lemma shiftArithPrefix_length {R : Type*} {n : Nat} (a : Fin n → R) :
    (shiftArithPrefix a).length = 2 * n := by
  unfold shiftArithPrefix
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  omega

private lemma shiftArithPrefix_valid {R : Type*} {n : Nat} (a : Fin n → R) (idx : Nat) :
    arithGatesValid idx (shiftArithPrefix a) = true := by
  have aux : ∀ (l : List (Fin n)) (k : Nat),
      arithGatesValid k (l.flatMap fun j => [.var j, .const (a j)]) = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j js ih =>
      intro k
      simp [arithGatesValid, ArithGate.valid, ih]
  exact aux (List.finRange n) idx

private lemma shiftArithPrefix_eval {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) :
    let vals := evalArithGates MvPolynomial.C MvPolynomial.X [] (shiftArithPrefix a)
    vals.length = 2 * n ∧
    ∀ j : Fin n,
      vals.getD (2 * j.val) 0 = MvPolynomial.X j ∧
      vals.getD (2 * j.val + 1) 0 = MvPolynomial.C (a j) := by
  have aux : ∀ (l : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)),
      let res := evalArithGates MvPolynomial.C MvPolynomial.X acc
        (l.flatMap fun j => [.var j, .const (a j)])
      res.length = acc.length + 2 * l.length ∧
      ∀ (k : Nat) (hk : k < l.length),
        res.getD (acc.length + 2 * k) 0 = MvPolynomial.X (l[k]'hk) ∧
        res.getD (acc.length + 2 * k + 1) 0 = MvPolynomial.C (a (l[k]'hk)) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨by simp [evalArithGates], fun _ h => by simp at h⟩
    | cons j js ih =>
      intro acc
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, evalArithGates,
        evalArithGate]
      set acc1 := acc ++ [MvPolynomial.X j] ++ [MvPolynomial.C (a j)]
      have hlen1 : acc1.length = acc.length + 2 := by simp [acc1]
      obtain ⟨hlen, hget⟩ := ih acc1
      refine ⟨by rw [hlen, hlen1]; simp; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
        constructor
        · rw [evalArithGates_prefix_getD _ _ _ _ (by omega)]
          dsimp only [acc1]
          rw [getD_append_left_local _ _ _ _ (by simp),
            getD_append_right_local _ _ _ _ le_rfl, Nat.sub_self]; rfl
        · rw [evalArithGates_prefix_getD _ _ _ _ (by omega)]
          dsimp only [acc1]
          rw [getD_append_right_local _ _ _ _ (by simp), List.length_append,
            List.length_singleton, Nat.sub_self]; rfl
      | succ k' =>
        have hk' : k' < js.length := by simp at hk; omega
        have h' := hget k' hk'
        simp only [List.getElem_cons_succ]
        rw [show acc.length + 2 * (k' + 1) = acc1.length + 2 * k' by omega]
        exact h'
  obtain ⟨hlen, hget⟩ := aux (List.finRange n) []
  refine ⟨by simpa [shiftArithPrefix] using hlen, fun j => ?_⟩
  have h := hget j.val (by simp)
  simpa [shiftArithPrefix, List.getElem_finRange] using h

private lemma shiftArithGates_valid {R : Type*} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate R n)),
      arithGatesValid k gs = true →
      arithGatesValid (2 * n + k) (gs.map shiftArithGate) = true
  | _, [], _ => rfl
  | k, g :: gs, h => by
    simp only [arithGatesValid, Bool.and_eq_true] at h
    simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases g with
      | const _ => rfl
      | var j =>
        simp only [shiftArithGate, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        have := j.isLt; omega
      | add u v | sub u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [shiftArithGate, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        omega
    · rw [show 2 * n + k + 1 = 2 * n + (k + 1) by omega]
      exact shiftArithGates_valid (k + 1) gs h.2

private lemma shiftArithGates_eval {R : Type*} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ (gs : List (ArithGate R n))
      (origAcc shiftAcc : List (MvPolynomial (Fin n) R)),
      shiftAcc.length = 2 * n + origAcc.length →
      (∀ j : Fin n,
        shiftAcc.getD (2 * j.val) 0 = MvPolynomial.X j ∧
        shiftAcc.getD (2 * j.val + 1) 0 = MvPolynomial.C (a j)) →
      (∀ i < origAcc.length,
        shiftAcc.getD (2 * n + i) 0 = shiftPoly a (origAcc.getD i 0)) →
      arithGatesValid origAcc.length gs = true →
      ∀ i < origAcc.length + gs.length,
        (evalArithGates MvPolynomial.C MvPolynomial.X shiftAcc
          (gs.map shiftArithGate)).getD (2 * n + i) 0 =
        shiftPoly a ((evalArithGates MvPolynomial.C MvPolynomial.X origAcc gs).getD i 0)
  | [], origAcc, shiftAcc, _, _, hinv, _ => by
    intro i hi; simpa [evalArithGates] using hinv i (by simpa using hi)
  | g :: gs, origAcc, shiftAcc, hlen, hpre, hinv, hval => by
    simp only [arithGatesValid, Bool.and_eq_true] at hval
    simp only [List.map_cons, evalArithGates]
    let vOrig := evalArithGate MvPolynomial.C MvPolynomial.X origAcc g
    let vShift := evalArithGate MvPolynomial.C MvPolynomial.X shiftAcc (shiftArithGate g)
    have hvEq : vShift = shiftPoly a vOrig := by
      cases g with
      | const c => simp [vShift, vOrig, shiftArithGate, evalArithGate]
      | var j =>
        simp only [vShift, vOrig, shiftArithGate, evalArithGate, shiftPoly_X]
        rw [(hpre j).1, (hpre j).2]
      | add u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        simp only [vShift, vOrig, shiftArithGate, evalArithGate, shiftPoly_add]
        rw [hinv u hval.1.1, hinv w hval.1.2]
      | sub u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        simp only [vShift, vOrig, shiftArithGate, evalArithGate, shiftPoly_sub]
        rw [hinv u hval.1.1, hinv w hval.1.2]
      | mul u w =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        simp only [vShift, vOrig, shiftArithGate, evalArithGate, shiftPoly_mul]
        rw [hinv u hval.1.1, hinv w hval.1.2]
    have hpre1 : ∀ j : Fin n,
        (shiftAcc ++ [vShift]).getD (2 * j.val) 0 = MvPolynomial.X j ∧
        (shiftAcc ++ [vShift]).getD (2 * j.val + 1) 0 = MvPolynomial.C (a j) := fun j => by
      have hj := j.isLt
      rw [getD_append_left_local _ _ _ _ (by omega),
        getD_append_left_local _ _ _ _ (by omega)]
      exact hpre j
    have hinv1 : ∀ i < (origAcc ++ [vOrig]).length,
        (shiftAcc ++ [vShift]).getD (2 * n + i) 0 =
          shiftPoly a ((origAcc ++ [vOrig]).getD i 0) := by
      intro i hi
      by_cases hlt : i < origAcc.length
      · rw [getD_append_left_local _ _ _ _ (by omega),
          getD_append_left_local _ _ _ _ hlt]
        exact hinv i hlt
      · have hieq : i = origAcc.length := by simp at hi; omega
        subst hieq
        rw [getD_append_right_local shiftAcc _ _ _ (by omega),
          getD_append_right_local origAcc _ _ _ le_rfl, hlen, Nat.sub_self, Nat.sub_self]
        exact hvEq
    have ih := shiftArithGates_eval a gs (origAcc ++ [vOrig]) (shiftAcc ++ [vShift])
      (by simp [hlen]; omega) hpre1 hinv1 (by simpa [List.length_append] using hval.2)
    intro i hi
    exact ih i (by simp only [List.length_append, List.length_cons] at hi ⊢; omega)

/-- Correctness, well-formedness, and `2 * n + C.size` gate bound for `shiftArithCircuit`. -/
theorem shiftArithCircuit_spec {R : Type*} [CommRing R] {n : Nat}
    (a : Fin n → R) (C : ArithCircuit R n) (hWF : C.WellFormed = true) :
    (shiftArithCircuit a C).WellFormed = true ∧
    (shiftArithCircuit a C).size = 2 * n + C.size ∧
    (shiftArithCircuit a C).toMvPoly = shiftPoly a C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  refine ⟨?_, ?_, ?_⟩
  · simp only [ArithCircuit.WellFormed, shiftArithCircuit, arithGatesValid_append,
      shiftArithPrefix_valid, shiftArithPrefix_length, Nat.zero_add, List.length_append,
      List.length_map, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simpa using shiftArithGates_valid 0 C.gates hWF.1, by omega⟩
  · simp [shiftArithCircuit, ArithCircuit.size, shiftArithPrefix_length]
  · unfold ArithCircuit.toMvPoly ArithCircuit.evalRing
    simp only [shiftArithCircuit, evalArithGates_append]
    obtain ⟨hlen, hpre⟩ := shiftArithPrefix_eval a
    exact shiftArithGates_eval a C.gates [] _ (by simpa using hlen) hpre
      (fun _ h => nomatch h) hWF.1 C.out (by simpa using hWF.2)

/-- Single gate of a straight-line commutative arithmetic circuit with binary division gates
over a field `F` in `n` variables. -/
inductive DivArithGate (F : Type*) (n : Nat) where
  -- Constant leaf `c`.
  | const (c : F)
  -- Input variable leaf `x_i`.
  | var (i : Fin n)
  -- Addition gate `u + v`.
  | add (u v : Nat)
  -- Subtraction gate `u - v`.
  | sub (u v : Nat)
  -- Multiplication gate `u * v`.
  | mul (u v : Nat)
  -- Binary division gate `u / v`.
  | div (u v : Nat)
  deriving DecidableEq, Repr

/-- Local acyclicity check for a `DivArithGate`. -/
def DivArithGate.valid {F : Type*} {n : Nat} (idx : Nat) : DivArithGate F n → Bool
  | .const _ => true
  | .var _ => true
  | .add u v => decide (u < idx) && decide (v < idx)
  | .sub u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)
  | .div u v => decide (u < idx) && decide (v < idx)

/-- Sequential acyclicity check for a list of `DivArithGate`s. -/
def divArithGatesValid {F : Type*} {n : Nat} : Nat → List (DivArithGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && divArithGatesValid (idx + 1) gs

/-- Straight-line commutative arithmetic circuit with binary division gates over `F` in `n`
variables. -/
structure DivArithCircuit (F : Type*) (n : Nat) where
  -- Ordered list of gates.
  gates : List (DivArithGate F n)
  -- Designated output wire index.
  out : Nat
  deriving DecidableEq, Repr

/-- Gate count (`size`) of a `DivArithCircuit`. -/
def DivArithCircuit.size {F : Type*} {n : Nat} (C : DivArithCircuit F n) : Nat :=
  C.gates.length

/-- Number of division gates in a `DivArithCircuit`. -/
def DivArithCircuit.divCount {F : Type*} {n : Nat} (C : DivArithCircuit F n) : Nat :=
  C.gates.countP fun | .div _ _ => true | _ => false

/-- Decidable well-formedness predicate for a `DivArithCircuit`. -/
def DivArithCircuit.WellFormed {F : Type*} {n : Nat} (C : DivArithCircuit F n) : Bool :=
  divArithGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Embed any division-free `ArithCircuit` into a `DivArithCircuit` with `divCount = 0`. -/
def DivArithCircuit.ofArithCircuit {F : Type*} {n : Nat} (C : ArithCircuit F n) :
    DivArithCircuit F n where
  gates := C.gates.map fun
    | .const c => .const c
    | .var i => .var i
    | .add u v => .add u v
    | .sub u v => .sub u v
    | .mul u v => .mul u v
  out := C.out

/-- Partial pointwise wire evaluator at `a : Fin n → F`; returns `none` iff some `.div u v`
gate encounters a zero denominator at `a`. -/
def evalPointWires? {F : Type*} [Field F] [DecidableEq F] {n : Nat} (a : Fin n → F) :
    List F → List (DivArithGate F n) → Option (List F)
  | acc, [] => some acc
  | acc, .const c :: gs => evalPointWires? a (acc ++ [c]) gs
  | acc, .var i :: gs => evalPointWires? a (acc ++ [a i]) gs
  | acc, .add u v :: gs => evalPointWires? a (acc ++ [acc.getD u 0 + acc.getD v 0]) gs
  | acc, .sub u v :: gs => evalPointWires? a (acc ++ [acc.getD u 0 - acc.getD v 0]) gs
  | acc, .mul u v :: gs => evalPointWires? a (acc ++ [acc.getD u 0 * acc.getD v 0]) gs
  | acc, .div u v :: gs =>
    let d := acc.getD v 0
    if d = 0 then none
    else evalPointWires? a (acc ++ [acc.getD u 0 / d]) gs

/-- Partial pointwise evaluation of a `DivArithCircuit` at `a : Fin n → F`. -/
def DivArithCircuit.evalPoint? {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) : Option F :=
  (evalPointWires? a [] C.gates).map fun vals => vals.getD C.out 0

/-- Predicate asserting that `C` is well-defined at point `a : Fin n → F` (every division gate
evaluates to a nonzero denominator at `a`). -/
def DivArithCircuit.DefinedAtPoint {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (C : DivArithCircuit F n) (a : Fin n → F) : Prop :=
  (C.evalPoint? a).isSome = true

/-- Partial formal wire evaluator in the rational function field
`FractionRing (MvPolynomial (Fin n) F)`; returns `none` iff some `.div u v` gate divides by
the formal zero rational function. -/
noncomputable def evalFracWires? {F : Type*} [Field F] {n : Nat} :
    List (FractionRing (MvPolynomial (Fin n) F)) →
      List (DivArithGate F n) →
      Option (List (FractionRing (MvPolynomial (Fin n) F)))
  | acc, [] => some acc
  | acc, .const c :: gs =>
    evalFracWires? (acc ++ [algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.C c)]) gs
  | acc, .var i :: gs =>
    evalFracWires? (acc ++ [algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X i)]) gs
  | acc, .add u v :: gs => evalFracWires? (acc ++ [acc.getD u 0 + acc.getD v 0]) gs
  | acc, .sub u v :: gs => evalFracWires? (acc ++ [acc.getD u 0 - acc.getD v 0]) gs
  | acc, .mul u v :: gs => evalFracWires? (acc ++ [acc.getD u 0 * acc.getD v 0]) gs
  | acc, .div u v :: gs =>
    let d := acc.getD v 0
    haveI : Decidable (d = 0) := Classical.propDecidable _
    if d = 0 then none
    else evalFracWires? (acc ++ [acc.getD u 0 / d]) gs

/-- Partial formal rational-function evaluation of `C : DivArithCircuit F n` in
`FractionRing (MvPolynomial (Fin n) F)`. -/
noncomputable def DivArithCircuit.evalFrac? {F : Type*} [Field F] {n : Nat}
    (C : DivArithCircuit F n) : Option (FractionRing (MvPolynomial (Fin n) F)) :=
  (evalFracWires? [] C.gates).map fun vals => vals.getD C.out 0

/-- Predicate asserting that `C` has no formal division by `0` in
`FractionRing (MvPolynomial (Fin n) F)`. -/
def DivArithCircuit.DefinedInFrac {F : Type*} [Field F] {n : Nat}
    (C : DivArithCircuit F n) : Prop :=
  C.evalFrac?.isSome = true

/-- Canonical unreduced numerator/denominator polynomial pairs `(P_i, Q_i)` computed
syntactically along the gates of a `DivArithCircuit`. -/
noncomputable def canonNumDenWires {F : Type*} [Field F] {n : Nat} :
    List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F) →
      List (DivArithGate F n) →
      List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)
  | acc, [] => acc
  | acc, .const c :: gs => canonNumDenWires (acc ++ [(MvPolynomial.C c, 1)]) gs
  | acc, .var i :: gs => canonNumDenWires (acc ++ [(MvPolynomial.X i, 1)]) gs
  | acc, .add u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonNumDenWires (acc ++ [(pu * qv + pv * qu, qu * qv)]) gs
  | acc, .sub u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonNumDenWires (acc ++ [(pu * qv - pv * qu, qu * qv)]) gs
  | acc, .mul u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonNumDenWires (acc ++ [(pu * pv, qu * qv)]) gs
  | acc, .div u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonNumDenWires (acc ++ [(pu * qv, qu * pv)]) gs

/-- Canonical list of formal denominator numerator-polynomials `P_v` occurring at `.div u v`
gates of a `DivArithCircuit`. -/
noncomputable def canonDenomListAux {F : Type*} [Field F] {n : Nat} :
    List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F) →
      List (DivArithGate F n) →
      List (MvPolynomial (Fin n) F)
  | _, [] => []
  | acc, .const c :: gs => canonDenomListAux (acc ++ [(MvPolynomial.C c, 1)]) gs
  | acc, .var i :: gs => canonDenomListAux (acc ++ [(MvPolynomial.X i, 1)]) gs
  | acc, .add u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonDenomListAux (acc ++ [(pu * qv + pv * qu, qu * qv)]) gs
  | acc, .sub u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonDenomListAux (acc ++ [(pu * qv - pv * qu, qu * qv)]) gs
  | acc, .mul u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    canonDenomListAux (acc ++ [(pu * pv, qu * qv)]) gs
  | acc, .div u v :: gs =>
    let pu := (acc.getD u (0, 1)).1; let qu := (acc.getD u (0, 1)).2
    let pv := (acc.getD v (0, 1)).1; let qv := (acc.getD v (0, 1)).2
    pv :: canonDenomListAux (acc ++ [(pu * qv, qu * pv)]) gs

/-- Canonical list of denominator polynomials for a `DivArithCircuit`. -/
noncomputable def DivArithCircuit.canonDenomList {F : Type*} [Field F] {n : Nat}
    (C : DivArithCircuit F n) : List (MvPolynomial (Fin n) F) :=
  canonDenomListAux [] C.gates

private lemma ite_pos_local {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private lemma ite_neg_local {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private lemma algebraMap_frac_ne_zero {F : Type*} [Field F] {n : Nat}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p ≠ 0 := by
  intro h0
  apply hp
  exact IsFractionRing.injective (MvPolynomial (Fin n) F)
    (FractionRing (MvPolynomial (Fin n) F)) (by simpa using h0)

private lemma ne_zero_of_eval_ne_zero {F : Type*} [Field F] {n : Nat}
    {a : Fin n → F} {p : MvPolynomial (Fin n) F} (h : MvPolynomial.eval a p ≠ 0) : p ≠ 0 := by
  intro h0; subst h0; exact h (by simp)

/-- Core inductive invariant linking pointwise evaluation at `a`, formal rational-function
evaluation in `FractionRing`, and canonical `(P_i, Q_i)` pairs. -/
theorem evalPointWires?_to_evalFracWires? {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) :
    ∀ (gs : List (DivArithGate F n))
      (pVals : List F)
      (fVals : List (FractionRing (MvPolynomial (Fin n) F)))
      (ndVals : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F))
      (pFinal : List F),
      pVals.length = ndVals.length →
      fVals.length = ndVals.length →
      (∀ i < ndVals.length,
        MvPolynomial.eval a (ndVals.getD i (0, 1)).2 ≠ 0 ∧
        fVals.getD i 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (ndVals.getD i (0, 1)).1 /
            algebraMap (MvPolynomial (Fin n) F) _ (ndVals.getD i (0, 1)).2 ∧
        pVals.getD i 0 =
          MvPolynomial.eval a (ndVals.getD i (0, 1)).1 /
            MvPolynomial.eval a (ndVals.getD i (0, 1)).2) →
      divArithGatesValid ndVals.length gs = true →
      evalPointWires? a pVals gs = some pFinal →
      ∃ fFinal,
        evalFracWires? fVals gs = some fFinal ∧
        fFinal.length = pFinal.length ∧
        pFinal.length = ndVals.length + gs.length ∧
        (canonNumDenWires ndVals gs).length = ndVals.length + gs.length ∧
        (∀ i < pFinal.length,
          let pq := (canonNumDenWires ndVals gs).getD i (0, 1)
          MvPolynomial.eval a pq.2 ≠ 0 ∧
          fFinal.getD i 0 =
            algebraMap (MvPolynomial (Fin n) F) _ pq.1 /
              algebraMap (MvPolynomial (Fin n) F) _ pq.2 ∧
          pFinal.getD i 0 =
            MvPolynomial.eval a pq.1 / MvPolynomial.eval a pq.2) ∧
        (∀ q ∈ canonDenomListAux ndVals gs, MvPolynomial.eval a q ≠ 0)
  | [], pVals, fVals, ndVals, pFinal, hpLen, hfLen, hinv, _, hpt => by
    simp only [evalPointWires?, Option.some.injEq] at hpt
    subst hpt
    refine ⟨fVals, rfl, by omega, by omega, by simp [canonNumDenWires], ?_, ?_⟩
    · intro i hi; exact hinv i (by omega)
    · intro q hq; simp [canonDenomListAux] at hq
  | g :: gs, pVals, fVals, ndVals, pFinal, hpLen, hfLen, hinv, hval, hpt => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hval
    have step : ∀ (vp : F) (vf : FractionRing (MvPolynomial (Fin n) F))
        (np nq : MvPolynomial (Fin n) F),
        MvPolynomial.eval a nq ≠ 0 →
        vf = algebraMap (MvPolynomial (Fin n) F) _ np /
          algebraMap (MvPolynomial (Fin n) F) _ nq →
        vp = MvPolynomial.eval a np / MvPolynomial.eval a nq →
        evalPointWires? a (pVals ++ [vp]) gs = some pFinal →
        ∃ fFinal,
          evalFracWires? (fVals ++ [vf]) gs = some fFinal ∧
          fFinal.length = pFinal.length ∧
          pFinal.length = ndVals.length + (g :: gs).length ∧
          (canonNumDenWires (ndVals ++ [(np, nq)]) gs).length = ndVals.length + (g :: gs).length ∧
          (∀ i < pFinal.length,
            let pq := (canonNumDenWires (ndVals ++ [(np, nq)]) gs).getD i (0, 1)
            MvPolynomial.eval a pq.2 ≠ 0 ∧
            fFinal.getD i 0 =
              algebraMap (MvPolynomial (Fin n) F) _ pq.1 /
                algebraMap (MvPolynomial (Fin n) F) _ pq.2 ∧
            pFinal.getD i 0 =
              MvPolynomial.eval a pq.1 / MvPolynomial.eval a pq.2) ∧
          (∀ q ∈ canonDenomListAux (ndVals ++ [(np, nq)]) gs, MvPolynomial.eval a q ≠ 0) := by
      intro vp vf np nq hnq hvf hvp hpt'
      have hinv' : ∀ i < (ndVals ++ [(np, nq)]).length,
          MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 ≠ 0 ∧
          (fVals ++ [vf]).getD i 0 =
            algebraMap (MvPolynomial (Fin n) F) _ ((ndVals ++ [(np, nq)]).getD i (0, 1)).1 /
              algebraMap (MvPolynomial (Fin n) F) _ ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 ∧
          (pVals ++ [vp]).getD i 0 =
            MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).1 /
              MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 := by
        intro i hi
        by_cases hlt : i < ndVals.length
        · rw [getD_append_left_local ndVals _ i _ hlt,
            getD_append_left_local fVals _ i _ (by omega),
            getD_append_left_local pVals _ i _ (by omega)]
          exact hinv i hlt
        · have hieq : i = ndVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local ndVals _ _ _ le_rfl,
            getD_append_right_local fVals _ _ _ (by omega),
            getD_append_right_local pVals _ _ _ (by omega),
            hpLen, hfLen, Nat.sub_self]
          exact ⟨hnq, hvf, hvp⟩
      obtain ⟨fFinal, hf, hfl, hpl, hndl, hall, hdens⟩ :=
        evalPointWires?_to_evalFracWires? a gs (pVals ++ [vp]) (fVals ++ [vf])
          (ndVals ++ [(np, nq)]) pFinal (by simp [hpLen]) (by simp [hfLen]) hinv'
          (by simpa [List.length_append] using hval.2) hpt'
      exact ⟨fFinal, hf, hfl, by simp at hpl ⊢; omega, by simp at hndl ⊢; omega, hall, hdens⟩
    cases g with
    | const c =>
      exact step c (algebraMap _ _ (MvPolynomial.C c)) (MvPolynomial.C c) 1
        (by simp) (by simp) (by simp) hpt
    | var j =>
      exact step (a j) (algebraMap _ _ (MvPolynomial.X j)) (MvPolynomial.X j) 1
        (by simp) (by simp) (by simp) hpt
    | add u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      have hqu' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) qu ≠ 0 :=
        algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqu)
      have hqv' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) qv ≠ 0 :=
        algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqv)
      exact step (pVals.getD u 0 + pVals.getD v 0) (fVals.getD u 0 + fVals.getD v 0)
        (pu * qv + pv * qu) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hqu' hqv']; ring)
        (by rw [hpu, hpv, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hqu hqv]; ring)
        hpt
    | sub u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      have hqu' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) qu ≠ 0 :=
        algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqu)
      have hqv' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) qv ≠ 0 :=
        algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqv)
      exact step (pVals.getD u 0 - pVals.getD v 0) (fVals.getD u 0 - fVals.getD v 0)
        (pu * qv - pv * qu) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hqu' hqv']; ring)
        (by rw [hpu, hpv, map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hqu hqv]; ring)
        hpt
    | mul u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      exact step (pVals.getD u 0 * pVals.getD v 0) (fVals.getD u 0 * fVals.getD v 0)
        (pu * pv) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_mul, map_mul]; ring)
        (by rw [hpu, hpv, map_mul, map_mul]; ring)
        hpt
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only [evalPointWires?] at hpt
      by_cases hd0 : pVals.getD v 0 = 0
      · rw [ite_pos_local hd0] at hpt; cases hpt
      · rw [ite_neg_local hd0] at hpt
        obtain ⟨hqu, hfu, hpu⟩ := hinv u hval.1.1
        obtain ⟨hqv, hfv, hpv⟩ := hinv v hval.1.2
        let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
        let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
        have hpv_ev : MvPolynomial.eval a pv ≠ 0 := by
          intro h0
          apply hd0
          rw [hpv, h0, zero_div]
        have hpv' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) pv ≠ 0 :=
          algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hpv_ev)
        have hqv' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) qv ≠ 0 :=
          algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqv)
        have hfv_nz : fVals.getD v 0 ≠ 0 := by
          rw [hfv]
          exact div_ne_zero hpv' hqv'
        obtain ⟨fFinal, hf, hfl, hpl, hndl, hall, hdens⟩ :=
          step (pVals.getD u 0 / pVals.getD v 0) (fVals.getD u 0 / fVals.getD v 0)
            (pu * qv) (qu * pv)
            (by rw [map_mul]; exact mul_ne_zero hqu hpv_ev)
            (by rw [hfu, hfv, map_mul, map_mul, div_div_div_eq])
            (by rw [hpu, hpv, map_mul, map_mul, div_div_div_eq])
            hpt
        refine ⟨fFinal, ?_, hfl, hpl, hndl, hall, ?_⟩
        · dsimp only [evalFracWires?]
          simp only [hfv_nz, ↓reduceIte]
          exact hf
        · intro q hq
          simp only [canonDenomListAux, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact hpv_ev
          · exact hdens q hq'

/-- **Pointwise-to-Rational Soundness (`definedAtPoint_implies_definedInFrac`):**
If `C : DivArithCircuit F n` is well-formed and defined at `a : Fin n → F`, then `C` has no
formal division by zero in `FractionRing (MvPolynomial (Fin n) F)`. -/
theorem definedAtPoint_implies_definedInFrac {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {C : DivArithCircuit F n} {a : Fin n → F}
    (hWF : C.WellFormed = true) (hDef : C.DefinedAtPoint a) :
    C.DefinedInFrac := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  simp only [DivArithCircuit.DefinedAtPoint, DivArithCircuit.evalPoint?, Option.isSome_map,
    Option.isSome_iff_exists] at hDef
  obtain ⟨pFinal, hpt⟩ := hDef
  obtain ⟨fFinal, hf, _, _, _, _, _⟩ :=
    evalPointWires?_to_evalFracWires? a C.gates [] [] [] pFinal rfl rfl
      (fun _ h => nomatch h) hWF.1 hpt
  simp [DivArithCircuit.DefinedInFrac, DivArithCircuit.evalFrac?, hf]

/-- Core inductive invariant linking formal rational evaluation in `FractionRing` to
canonical `(P_i, Q_i)` pairs and non-vanishing of `canonDenomList`. -/
theorem evalFracWires?_canonNumDen {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (fVals : List (FractionRing (MvPolynomial (Fin n) F)))
      (ndVals : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F))
      (fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      fVals.length = ndVals.length →
      (∀ i < ndVals.length,
        (ndVals.getD i (0, 1)).2 ≠ 0 ∧
        fVals.getD i 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (ndVals.getD i (0, 1)).1 /
            algebraMap (MvPolynomial (Fin n) F) _ (ndVals.getD i (0, 1)).2) →
      divArithGatesValid ndVals.length gs = true →
      evalFracWires? fVals gs = some fFinal →
      fFinal.length = ndVals.length + gs.length ∧
      (canonNumDenWires ndVals gs).length = ndVals.length + gs.length ∧
      (∀ i < fFinal.length,
        let pq := (canonNumDenWires ndVals gs).getD i (0, 1)
        pq.2 ≠ 0 ∧
        fFinal.getD i 0 =
          algebraMap (MvPolynomial (Fin n) F) _ pq.1 /
            algebraMap (MvPolynomial (Fin n) F) _ pq.2) ∧
      (∀ q ∈ canonDenomListAux ndVals gs, q ≠ 0)
  | [], fVals, ndVals, fFinal, hfLen, hinv, _, hf => by
    simp only [evalFracWires?, Option.some.injEq] at hf
    subst hf
    refine ⟨by omega, by simp [canonNumDenWires], ?_, ?_⟩
    · intro i hi; exact hinv i (by omega)
    · intro q hq; simp [canonDenomListAux] at hq
  | g :: gs, fVals, ndVals, fFinal, hfLen, hinv, hval, hf => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hval
    have step : ∀ (vf : FractionRing (MvPolynomial (Fin n) F))
        (np nq : MvPolynomial (Fin n) F),
        nq ≠ 0 →
        vf = algebraMap (MvPolynomial (Fin n) F) _ np /
          algebraMap (MvPolynomial (Fin n) F) _ nq →
        evalFracWires? (fVals ++ [vf]) gs = some fFinal →
        fFinal.length = ndVals.length + (g :: gs).length ∧
        (canonNumDenWires (ndVals ++ [(np, nq)]) gs).length = ndVals.length + (g :: gs).length ∧
        (∀ i < fFinal.length,
          let pq := (canonNumDenWires (ndVals ++ [(np, nq)]) gs).getD i (0, 1)
          pq.2 ≠ 0 ∧
          fFinal.getD i 0 =
            algebraMap (MvPolynomial (Fin n) F) _ pq.1 /
              algebraMap (MvPolynomial (Fin n) F) _ pq.2) ∧
        (∀ q ∈ canonDenomListAux (ndVals ++ [(np, nq)]) gs, q ≠ 0) := by
      intro vf np nq hnq hvf hf'
      have hinv' : ∀ i < (ndVals ++ [(np, nq)]).length,
          ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 ≠ 0 ∧
          (fVals ++ [vf]).getD i 0 =
            algebraMap (MvPolynomial (Fin n) F) _ ((ndVals ++ [(np, nq)]).getD i (0, 1)).1 /
              algebraMap (MvPolynomial (Fin n) F) _ ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 := by
        intro i hi
        by_cases hlt : i < ndVals.length
        · rw [getD_append_left_local ndVals _ i _ hlt,
            getD_append_left_local fVals _ i _ (by omega)]
          exact hinv i hlt
        · have hieq : i = ndVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local ndVals _ _ _ le_rfl,
            getD_append_right_local fVals _ _ _ (by omega), hfLen, Nat.sub_self]
          exact ⟨hnq, hvf⟩
      obtain ⟨hfl, hndl, hall, hdens⟩ :=
        evalFracWires?_canonNumDen gs (fVals ++ [vf]) (ndVals ++ [(np, nq)]) fFinal
          (by simp [hfLen]) hinv' (by simpa [List.length_append] using hval.2) hf'
      exact ⟨by simp at hfl ⊢; omega, by simp at hndl ⊢; omega, hall, hdens⟩
    cases g with
    | const c => exact step _ (MvPolynomial.C c) 1 one_ne_zero (by simp) hf
    | var j => exact step _ (MvPolynomial.X j) 1 one_ne_zero (by simp) hf
    | add u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      have hqu' := algebraMap_frac_ne_zero hqu
      have hqv' := algebraMap_frac_ne_zero hqv
      exact step (fVals.getD u 0 + fVals.getD v 0) (pu * qv + pv * qu) (qu * qv)
        (mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hqu' hqv']; ring) hf
    | sub u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      have hqu' := algebraMap_frac_ne_zero hqu
      have hqv' := algebraMap_frac_ne_zero hqv
      exact step (fVals.getD u 0 - fVals.getD v 0) (pu * qv - pv * qu) (qu * qv)
        (mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hqu' hqv']; ring) hf
    | mul u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hfu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hfv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      exact step (fVals.getD u 0 * fVals.getD v 0) (pu * pv) (qu * qv) (mul_ne_zero hqu hqv)
        (by rw [hfu, hfv, map_mul, map_mul]; ring) hf
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only [evalFracWires?] at hf
      by_cases hd0 : fVals.getD v 0 = 0
      · rw [ite_pos_local hd0] at hf; cases hf
      · rw [ite_neg_local hd0] at hf
        obtain ⟨hqu, hfu⟩ := hinv u hval.1.1
        obtain ⟨hqv, hfv⟩ := hinv v hval.1.2
        let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
        let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
        have hpv : pv ≠ 0 := by
          intro h0
          apply hd0
          dsimp only [pv] at h0
          rw [hfv, h0, map_zero, zero_div]
        obtain ⟨hfl, hndl, hall, hdens⟩ :=
          step (fVals.getD u 0 / fVals.getD v 0) (pu * qv) (qu * pv) (mul_ne_zero hqu hpv)
            (by rw [hfu, hfv, map_mul, map_mul, div_div_div_eq]) hf
        refine ⟨hfl, hndl, hall, fun q hq => ?_⟩
        simp only [canonDenomListAux, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hpv
        · exact hdens q hq'

/-- Every canonical denominator polynomial of a formally defined `DivArithCircuit` is nonzero. -/
theorem canonDenomList_ne_zero {F : Type*} [Field F] {n : Nat}
    {C : DivArithCircuit F n} (hWF : C.WellFormed = true) (hDef : C.DefinedInFrac) :
    ∀ q ∈ C.canonDenomList, q ≠ 0 := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  simp only [DivArithCircuit.DefinedInFrac, DivArithCircuit.evalFrac?, Option.isSome_map,
    Option.isSome_iff_exists] at hDef
  obtain ⟨fFinal, hf⟩ := hDef
  exact (evalFracWires?_canonNumDen C.gates [] [] fFinal rfl (fun _ h => nomatch h) hWF.1 hf).2.2.2

/-- If every canonical denominator polynomial is nonzero at `a`, then `evalPointWires? a`
succeeds along the entire gate list. -/
theorem evalPointWires?_of_canonDenom_ne_zero {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) :
    ∀ (gs : List (DivArithGate F n))
      (pVals : List F)
      (ndVals : List (MvPolynomial (Fin n) F × MvPolynomial (Fin n) F)),
      pVals.length = ndVals.length →
      (∀ i < ndVals.length,
        MvPolynomial.eval a (ndVals.getD i (0, 1)).2 ≠ 0 ∧
        pVals.getD i 0 =
          MvPolynomial.eval a (ndVals.getD i (0, 1)).1 /
            MvPolynomial.eval a (ndVals.getD i (0, 1)).2) →
      divArithGatesValid ndVals.length gs = true →
      (∀ q ∈ canonDenomListAux ndVals gs, MvPolynomial.eval a q ≠ 0) →
      (evalPointWires? a pVals gs).isSome = true
  | [], _, _, _, _, _, _ => rfl
  | g :: gs, pVals, ndVals, hpLen, hinv, hval, hdens => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hval
    have step : ∀ (vp : F) (np nq : MvPolynomial (Fin n) F),
        MvPolynomial.eval a nq ≠ 0 →
        vp = MvPolynomial.eval a np / MvPolynomial.eval a nq →
        (∀ q ∈ canonDenomListAux (ndVals ++ [(np, nq)]) gs, MvPolynomial.eval a q ≠ 0) →
        (evalPointWires? a (pVals ++ [vp]) gs).isSome = true := by
      intro vp np nq hnq hvp hdens'
      have hinv' : ∀ i < (ndVals ++ [(np, nq)]).length,
          MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 ≠ 0 ∧
          (pVals ++ [vp]).getD i 0 =
            MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).1 /
              MvPolynomial.eval a ((ndVals ++ [(np, nq)]).getD i (0, 1)).2 := by
        intro i hi
        by_cases hlt : i < ndVals.length
        · rw [getD_append_left_local ndVals _ i _ hlt,
            getD_append_left_local pVals _ i _ (by omega)]
          exact hinv i hlt
        · have hieq : i = ndVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local ndVals _ _ _ le_rfl,
            getD_append_right_local pVals _ _ _ (by omega), hpLen, Nat.sub_self]
          exact ⟨hnq, hvp⟩
      exact evalPointWires?_of_canonDenom_ne_zero a gs (pVals ++ [vp]) (ndVals ++ [(np, nq)])
        (by simp [hpLen]) hinv' (by simpa [List.length_append] using hval.2) hdens'
    cases g with
    | const c => exact step c (MvPolynomial.C c) 1 (by simp) (by simp) hdens
    | var j => exact step (a j) (MvPolynomial.X j) 1 (by simp) (by simp) hdens
    | add u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      exact step (pVals.getD u 0 + pVals.getD v 0) (pu * qv + pv * qu) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hpu, hpv, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hqu hqv]; ring) hdens
    | sub u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      exact step (pVals.getD u 0 - pVals.getD v 0) (pu * qv - pv * qu) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hpu, hpv, map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hqu hqv]; ring) hdens
    | mul u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      exact step (pVals.getD u 0 * pVals.getD v 0) (pu * pv) (qu * qv)
        (by rw [map_mul]; exact mul_ne_zero hqu hqv)
        (by rw [hpu, hpv, map_mul, map_mul]; ring) hdens
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hqu, hpu⟩ := hinv u hval.1.1
      obtain ⟨hqv, hpv⟩ := hinv v hval.1.2
      let pu := (ndVals.getD u (0, 1)).1; let qu := (ndVals.getD u (0, 1)).2
      let pv := (ndVals.getD v (0, 1)).1; let qv := (ndVals.getD v (0, 1)).2
      have hpv_ev : MvPolynomial.eval a pv ≠ 0 :=
        hdens pv (by simp [canonDenomListAux, pv])
      have hdv_nz : pVals.getD v 0 ≠ 0 := by
        rw [hpv]; exact div_ne_zero hpv_ev hqv
      dsimp only [evalPointWires?]
      simp only [hdv_nz, ↓reduceIte]
      exact step (pVals.getD u 0 / pVals.getD v 0) (pu * qv) (qu * pv)
        (by rw [map_mul]; exact mul_ne_zero hqu hpv_ev)
        (by rw [hpu, hpv, map_mul, map_mul, div_div_div_eq])
        (fun q hq => hdens q (List.mem_cons_of_mem _ hq))

/-- **Non-Vanishing Canonical Denominators Imply `DefinedAtPoint`:**
If `C` is well-formed and every `q ∈ C.canonDenomList` satisfies `eval a q ≠ 0`, then
`C.DefinedAtPoint a`. -/
theorem definedAtPoint_of_eval_canonDenoms_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {n : Nat} {C : DivArithCircuit F n} {a : Fin n → F}
    (hWF : C.WellFormed = true)
    (hdens : ∀ q ∈ C.canonDenomList, MvPolynomial.eval a q ≠ 0) :
    C.DefinedAtPoint a := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  simp only [DivArithCircuit.DefinedAtPoint, DivArithCircuit.evalPoint?, Option.isSome_map]
  exact evalPointWires?_of_canonDenom_ne_zero a C.gates [] [] rfl
    (fun _ h => nomatch h) hWF.1 hdens

/-- Reduced rational witness for a `DivArithCircuit`: a choice of numerator/denominator pairs
`(num i, den i)` representing every wire's rational function `r_i = num i / den i` with
`den i ≠ 0` and `num v ≠ 0` at every `.div u v` gate. -/
structure ReducedRationalWitness {F : Type*} [Field F] {n : Nat} (C : DivArithCircuit F n) where
  -- Wire numerators.
  num : Nat → MvPolynomial (Fin n) F
  -- Wire denominators.
  den : Nat → MvPolynomial (Fin n) F
  -- Formal wire values in `FractionRing`.
  fracVals : List (FractionRing (MvPolynomial (Fin n) F))
  -- Formal evaluation succeeds.
  eval_eq : evalFracWires? [] C.gates = some fracVals
  -- Denominators are formally nonzero.
  den_ne_zero : ∀ i < C.size, den i ≠ 0
  -- Witness matches every wire's rational function.
  frac_eq : ∀ i < C.size,
    fracVals.getD i 0 =
      algebraMap (MvPolynomial (Fin n) F) _ (num i) /
        algebraMap (MvPolynomial (Fin n) F) _ (den i)

/-- List of all nonzero polynomials (`den i` for every wire plus `num v` at every `.div u v`
gate) whose non-vanishing at `a` guarantees `C.DefinedAtPoint a`. -/
noncomputable def ReducedRationalWitness.nonvanishingPolys {F : Type*} [Field F] {n : Nat}
    {C : DivArithCircuit F n} (W : ReducedRationalWitness C) :
    List (MvPolynomial (Fin n) F) :=
  (List.range C.size).map W.den ++
    C.gates.filterMap fun | .div _ v => some (W.num v) | _ => none

private lemma evalFracWires?_length {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (acc fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      evalFracWires? acc gs = some fFinal →
      fFinal.length = acc.length + gs.length
  | [], acc, fFinal, h => by simp [evalFracWires?] at h; subst h; simp
  | g :: gs, acc, fFinal, h => by
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ =>
      have := evalFracWires?_length gs _ fFinal h
      simp at this ⊢; omega
    | div u v =>
      dsimp only [evalFracWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_local hd0] at h; cases h
      · rw [ite_neg_local hd0] at h
        have := evalFracWires?_length gs _ fFinal h
        simp at this ⊢; omega

private lemma evalFracWires?_prefix_getD {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (acc fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      evalFracWires? acc gs = some fFinal →
      ∀ i < acc.length, fFinal.getD i 0 = acc.getD i 0
  | [], acc, fFinal, h, i, _ => by simp [evalFracWires?] at h; subst h; rfl
  | g :: gs, acc, fFinal, h, i, hi => by
    have step : ∀ (x : FractionRing (MvPolynomial (Fin n) F)),
        evalFracWires? (acc ++ [x]) gs = some fFinal →
        fFinal.getD i 0 = acc.getD i 0 := by
      intro x hx
      rw [evalFracWires?_prefix_getD gs (acc ++ [x]) fFinal hx i (by simp; omega),
        getD_append_left_local acc [x] i 0 hi]
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => exact step _ h
    | div u v =>
      dsimp only [evalFracWires?] at h
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_local hd0] at h; cases h
      · rw [ite_neg_local hd0] at h
        exact step _ h

private lemma evalFracWires?_div_ne_zero {F : Type*} [Field F] {n : Nat} :
    ∀ (gs : List (DivArithGate F n))
      (acc fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      divArithGatesValid acc.length gs = true →
      evalFracWires? acc gs = some fFinal →
      ∀ u v, DivArithGate.div u v ∈ gs → fFinal.getD v 0 ≠ 0
  | [], _, _, _, _, _, _, h => by simp at h
  | g :: gs, acc, fFinal, hval, hf, u0, v0, hmem => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hval
    simp only [List.mem_cons] at hmem
    cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ =>
      rcases hmem with h1 | h2
      · cases h1
      · exact evalFracWires?_div_ne_zero gs _ fFinal
          (by simpa [List.length_append] using hval.2) hf u0 v0 h2
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only [evalFracWires?] at hf
      by_cases hd0 : acc.getD v 0 = 0
      · rw [ite_pos_local hd0] at hf; cases hf
      · rw [ite_neg_local hd0] at hf
        rcases hmem with h1 | h2
        · cases h1
          have hp := evalFracWires?_prefix_getD gs (acc ++ [acc.getD u0 0 / acc.getD v0 0])
            fFinal hf v0 (by simp; omega)
          rw [hp, getD_append_left_local acc _ v0 0 hval.1.2]
          exact hd0
        · exact evalFracWires?_div_ne_zero gs _ fFinal
            (by simpa [List.length_append] using hval.2) hf u0 v0 h2

/-- Every polynomial in `W.nonvanishingPolys` is formally nonzero. -/
theorem ReducedRationalWitness.nonvanishingPolys_ne_zero {F : Type*} [Field F] {n : Nat}
    {C : DivArithCircuit F n} (hWF : C.WellFormed = true) (W : ReducedRationalWitness C) :
    ∀ q ∈ W.nonvanishingPolys, q ≠ 0 := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  intro q hq
  simp only [ReducedRationalWitness.nonvanishingPolys, List.mem_append, List.mem_map,
    List.mem_range, List.mem_filterMap] at hq
  rcases hq with ⟨i, hi, rfl⟩ | ⟨g, hg_mem, hg_eq⟩
  · exact W.den_ne_zero i hi
  · cases g with
    | const _ | var _ | add _ _ | sub _ _ | mul _ _ => simp at hg_eq
    | div u v =>
      simp only [Option.some.injEq] at hg_eq
      subst hg_eq
      have hv_lt : v < C.size := by
        have aux : ∀ (k : Nat) (gs : List (DivArithGate F n)),
            divArithGatesValid k gs = true →
            DivArithGate.div u v ∈ gs → v < k + gs.length := by
          intro k gs
          induction gs generalizing k with
          | nil => intro _ h; simp at h
          | cons g' gs' ih =>
            intro hv hm
            simp only [divArithGatesValid, Bool.and_eq_true] at hv
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm'
            · simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              simp; omega
            · have := ih (k + 1) hv.2 hm'
              simp; omega
        simpa [DivArithCircuit.size] using aux 0 C.gates hWF.1 hg_mem
      have hnz := evalFracWires?_div_ne_zero C.gates [] W.fracVals hWF.1 W.eval_eq u v hg_mem
      rw [W.frac_eq v hv_lt] at hnz
      intro h0
      apply hnz
      rw [h0, map_zero, zero_div]

private lemma frac_eval_eq_of_div_eq {F : Type*} [Field F] {n : Nat} (a : Fin n → F)
    {p₁ q₁ p₂ q₂ : MvPolynomial (Fin n) F}
    (hq₁ : MvPolynomial.eval a q₁ ≠ 0) (hq₂ : MvPolynomial.eval a q₂ ≠ 0)
    (heq : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p₁ /
        algebraMap (MvPolynomial (Fin n) F) _ q₁ =
      algebraMap (MvPolynomial (Fin n) F) _ p₂ /
        algebraMap (MvPolynomial (Fin n) F) _ q₂) :
    MvPolynomial.eval a p₁ / MvPolynomial.eval a q₁ =
      MvPolynomial.eval a p₂ / MvPolynomial.eval a q₂ := by
  have hq₁' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hq₁)
  have hq₂' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hq₂)
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F))
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hq₁' hq₂').mp heq
  have hev := congrArg (MvPolynomial.eval a) hcross
  rw [map_mul, map_mul] at hev
  exact (div_eq_div_iff hq₁ hq₂).mpr hev

private lemma evalPointWires?_of_reduced_aux {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (a : Fin n → F) (P Q : Nat → MvPolynomial (Fin n) F) :
    ∀ (gs : List (DivArithGate F n))
      (pVals : List F)
      (fVals fFinal : List (FractionRing (MvPolynomial (Fin n) F))),
      pVals.length = fVals.length →
      divArithGatesValid fVals.length gs = true →
      evalFracWires? fVals gs = some fFinal →
      (∀ i < fVals.length + gs.length,
        MvPolynomial.eval a (Q i) ≠ 0 ∧
        fFinal.getD i 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (P i) /
            algebraMap (MvPolynomial (Fin n) F) _ (Q i)) →
      (∀ u v, DivArithGate.div u v ∈ gs → MvPolynomial.eval a (P v) ≠ 0) →
      (∀ i < fVals.length, pVals.getD i 0 = MvPolynomial.eval a (P i) / MvPolynomial.eval a (Q i)) →
      (evalPointWires? a pVals gs).isSome = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | g :: gs, pVals, fVals, fFinal, hlen, hval, hf, hwit, hdivP, hinv => by
    simp only [divArithGatesValid, Bool.and_eq_true] at hval
    have hcur_wit := hwit fVals.length (by simp)
    have step : ∀ (vp : F) (vf : FractionRing (MvPolynomial (Fin n) F)),
        evalFracWires? (fVals ++ [vf]) gs = some fFinal →
        (∀ (np nq : MvPolynomial (Fin n) F),
          MvPolynomial.eval a nq ≠ 0 →
          vf = algebraMap (MvPolynomial (Fin n) F) _ np /
            algebraMap (MvPolynomial (Fin n) F) _ nq →
          vp = MvPolynomial.eval a np / MvPolynomial.eval a nq) →
        (∃ np nq : MvPolynomial (Fin n) F,
          MvPolynomial.eval a nq ≠ 0 ∧
          vf = algebraMap (MvPolynomial (Fin n) F) _ np /
            algebraMap (MvPolynomial (Fin n) F) _ nq) →
        (evalPointWires? a (pVals ++ [vp]) gs).isSome = true := by
      intro vp vf hf' hvp ⟨np, nq, hnq, hvf⟩
      have hvf_eq : fFinal.getD fVals.length 0 = vf := by
        rw [evalFracWires?_prefix_getD gs (fVals ++ [vf]) fFinal hf' fVals.length (by simp),
          getD_append_right_local fVals [vf] _ 0 le_rfl, Nat.sub_self]; rfl
      have hvp_PQ : vp = MvPolynomial.eval a (P fVals.length) / MvPolynomial.eval a (Q fVals.length) := by
        rw [hvp np nq hnq hvf]
        exact frac_eval_eq_of_div_eq a hnq hcur_wit.1 (hvf.symm.trans (hvf_eq.symm.trans hcur_wit.2))
      have hinv' : ∀ i < (fVals ++ [vf]).length,
          (pVals ++ [vp]).getD i 0 = MvPolynomial.eval a (P i) / MvPolynomial.eval a (Q i) := by
        intro i hi
        by_cases hlt : i < fVals.length
        · rw [getD_append_left_local pVals _ i 0 (by omega)]; exact hinv i hlt
        · have hieq : i = fVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local pVals _ _ 0 (by omega), hlen, Nat.sub_self]
          exact hvp_PQ
      exact evalPointWires?_of_reduced_aux a P Q gs (pVals ++ [vp]) (fVals ++ [vf]) fFinal
        (by simp [hlen]) (by simpa [List.length_append] using hval.2) hf'
        (fun i hi => hwit i (by simp at hi ⊢; omega))
        (fun u v hm => hdivP u v (List.mem_cons_of_mem _ hm)) hinv'
    have hf_get : ∀ i < fVals.length,
        fVals.getD i 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (P i) /
            algebraMap (MvPolynomial (Fin n) F) _ (Q i) := fun i hi => by
      have hp := evalFracWires?_prefix_getD (g :: gs) fVals fFinal hf i hi
      rw [← hp]
      exact (hwit i (by simp; omega)).2
    cases g with
    | const c =>
      exact step c _ hf
        (fun np nq hnq hvf => by
          have h := frac_eval_eq_of_div_eq a (p₁ := MvPolynomial.C c) (q₁ := 1)
            (by simp) hnq (by simpa using hvf)
          simpa using h)
        ⟨MvPolynomial.C c, 1, by simp, by simp⟩
    | var j =>
      exact step (a j) _ hf
        (fun np nq hnq hvf => by
          have h := frac_eval_eq_of_div_eq a (p₁ := MvPolynomial.X j) (q₁ := 1)
            (by simp) hnq (by simpa using hvf)
          simpa using h)
        ⟨MvPolynomial.X j, 1, by simp, by simp⟩
    | add u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hqu := (hwit u (by simp; omega)).1
      have hqv := (hwit v (by simp; omega)).1
      have hqu' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqu)
      have hqv' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqv)
      have hvf_eq : fVals.getD u 0 + fVals.getD v 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (P u * Q v + P v * Q u) /
            algebraMap (MvPolynomial (Fin n) F) _ (Q u * Q v) := by
        rw [hf_get u hval.1.1, hf_get v hval.1.2, map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ hqu' hqv']
        ring
      have hvp_eq : pVals.getD u 0 + pVals.getD v 0 =
          MvPolynomial.eval a (P u * Q v + P v * Q u) / MvPolynomial.eval a (Q u * Q v) := by
        rw [hinv u hval.1.1, hinv v hval.1.2, map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ hqu hqv]
        ring
      exact step _ _ hf
        (fun np nq hnq hvf => hvp_eq.trans (frac_eval_eq_of_div_eq a
          (by rw [map_mul]; exact mul_ne_zero hqu hqv) hnq (hvf_eq.symm.trans hvf)))
        ⟨P u * Q v + P v * Q u, Q u * Q v, by rw [map_mul]; exact mul_ne_zero hqu hqv, hvf_eq⟩
    | sub u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hqu := (hwit u (by simp; omega)).1
      have hqv := (hwit v (by simp; omega)).1
      have hqu' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqu)
      have hqv' := algebraMap_frac_ne_zero (ne_zero_of_eval_ne_zero hqv)
      have hvf_eq : fVals.getD u 0 - fVals.getD v 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (P u * Q v - P v * Q u) /
            algebraMap (MvPolynomial (Fin n) F) _ (Q u * Q v) := by
        rw [hf_get u hval.1.1, hf_get v hval.1.2, map_sub, map_mul, map_mul, map_mul,
          div_sub_div _ _ hqu' hqv']
        ring
      have hvp_eq : pVals.getD u 0 - pVals.getD v 0 =
          MvPolynomial.eval a (P u * Q v - P v * Q u) / MvPolynomial.eval a (Q u * Q v) := by
        rw [hinv u hval.1.1, hinv v hval.1.2, map_sub, map_mul, map_mul, map_mul,
          div_sub_div _ _ hqu hqv]
        ring
      exact step _ _ hf
        (fun np nq hnq hvf => hvp_eq.trans (frac_eval_eq_of_div_eq a
          (by rw [map_mul]; exact mul_ne_zero hqu hqv) hnq (hvf_eq.symm.trans hvf)))
        ⟨P u * Q v - P v * Q u, Q u * Q v, by rw [map_mul]; exact mul_ne_zero hqu hqv, hvf_eq⟩
    | mul u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hqu := (hwit u (by simp; omega)).1
      have hqv := (hwit v (by simp; omega)).1
      have hvf_eq : fVals.getD u 0 * fVals.getD v 0 =
          algebraMap (MvPolynomial (Fin n) F) _ (P u * P v) /
            algebraMap (MvPolynomial (Fin n) F) _ (Q u * Q v) := by
        rw [hf_get u hval.1.1, hf_get v hval.1.2, map_mul, map_mul]; ring
      have hvp_eq : pVals.getD u 0 * pVals.getD v 0 =
          MvPolynomial.eval a (P u * P v) / MvPolynomial.eval a (Q u * Q v) := by
        rw [hinv u hval.1.1, hinv v hval.1.2, map_mul, map_mul]; ring
      exact step _ _ hf
        (fun np nq hnq hvf => hvp_eq.trans (frac_eval_eq_of_div_eq a
          (by rw [map_mul]; exact mul_ne_zero hqu hqv) hnq (hvf_eq.symm.trans hvf)))
        ⟨P u * P v, Q u * Q v, by rw [map_mul]; exact mul_ne_zero hqu hqv, hvf_eq⟩
    | div u v =>
      simp only [DivArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      dsimp only [evalFracWires?] at hf
      by_cases hd0 : fVals.getD v 0 = 0
      · rw [ite_pos_local hd0] at hf; cases hf
      · rw [ite_neg_local hd0] at hf
        have hqu := (hwit u (by simp; omega)).1
        have hqv := (hwit v (by simp; omega)).1
        have hpv : MvPolynomial.eval a (P v) ≠ 0 := hdivP u v List.mem_cons_self
        have hdv_nz : pVals.getD v 0 ≠ 0 := by
          rw [hinv v hval.1.2]; exact div_ne_zero hpv hqv
        dsimp only [evalPointWires?]
        simp only [hdv_nz, ↓reduceIte]
        have hvf_eq : fVals.getD u 0 / fVals.getD v 0 =
            algebraMap (MvPolynomial (Fin n) F) _ (P u * Q v) /
              algebraMap (MvPolynomial (Fin n) F) _ (Q u * P v) := by
          rw [hf_get u hval.1.1, hf_get v hval.1.2, map_mul, map_mul, div_div_div_eq]
        have hvp_eq : pVals.getD u 0 / pVals.getD v 0 =
            MvPolynomial.eval a (P u * Q v) / MvPolynomial.eval a (Q u * P v) := by
          rw [hinv u hval.1.1, hinv v hval.1.2, map_mul, map_mul, div_div_div_eq]
        exact step _ _ hf
          (fun np nq hnq hvf => hvp_eq.trans (frac_eval_eq_of_div_eq a
            (by rw [map_mul]; exact mul_ne_zero hqu hpv) hnq (hvf_eq.symm.trans hvf)))
          ⟨P u * Q v, Q u * P v, by rw [map_mul]; exact mul_ne_zero hqu hpv, hvf_eq⟩

/-- **Reduced-Witness Point Validity (`definedAtPoint_of_reduced_witness`):**
If every polynomial in a reduced rational witness `W.nonvanishingPolys` is nonzero at `a`,
then `C.DefinedAtPoint a` holds. -/
theorem definedAtPoint_of_reduced_witness {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    {C : DivArithCircuit F n} {a : Fin n → F} (hWF : C.WellFormed = true)
    (W : ReducedRationalWitness C)
    (hnonvan : ∀ q ∈ W.nonvanishingPolys, MvPolynomial.eval a q ≠ 0) :
    C.DefinedAtPoint a := by
  simp only [DivArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  simp only [DivArithCircuit.DefinedAtPoint, DivArithCircuit.evalPoint?, Option.isSome_map]
  refine evalPointWires?_of_reduced_aux a W.num W.den C.gates [] [] W.fracVals rfl hWF.1
    W.eval_eq ?_ ?_ (fun _ h => nomatch h)
  · intro i hi
    have hi' : i < C.size := by simpa [DivArithCircuit.size] using hi
    refine ⟨hnonvan (W.den i) ?_, W.frac_eq i hi'⟩
    simp only [ReducedRationalWitness.nonvanishingPolys, List.mem_append, List.mem_map,
      List.mem_range]
    exact Or.inl ⟨i, hi', rfl⟩
  · intro u v hmem
    refine hnonvan (W.num v) ?_
    simp only [ReducedRationalWitness.nonvanishingPolys, List.mem_append, List.mem_filterMap]
    exact Or.inr ⟨.div u v, hmem, rfl⟩

/-! ## Section 3: Syntactically Homogeneous Circuits & Strassen Homogenization -/

/-- Single gate of a syntactically homogeneous straight-line arithmetic circuit over `R` in
`n` variables. Every wire carries a statically tracked degree, and addition/subtraction only
combine wires of equal syntactic degree. -/
inductive HomogGate (R : Type*) (n : Nat) where
  -- Typed zero polynomial of homogeneous degree `k`.
  | zeroDeg (k : Nat)
  -- Constant scalar leaf `c` of degree `0`.
  | const (c : R)
  -- Input variable leaf `x_i` of degree `1`.
  | var (i : Fin n)
  -- Same-degree addition `u + v`.
  | add (u v : Nat)
  -- Same-degree subtraction `u - v`.
  | sub (u v : Nat)
  -- Degree-adding multiplication `u * v`.
  | mul (u v : Nat)
  deriving DecidableEq, Repr

/-- Tracked syntactic degree of one `HomogGate` given prior wire degrees `degs`. -/
def HomogGate.degStep {R : Type*} {n : Nat} (degs : List Nat) : HomogGate R n → Nat
  | .zeroDeg k => k
  | .const _ => 0
  | .var _ => 1
  | .add u _ => degs.getD u 0
  | .sub u _ => degs.getD u 0
  | .mul u v => degs.getD u 0 + degs.getD v 0

/-- Local well-formedness & homogeneity check for a `HomogGate` given prior wire degrees
`degs` (of length `degs.length`). -/
def HomogGate.valid {R : Type*} {n : Nat} (degs : List Nat) : HomogGate R n → Bool
  | .zeroDeg _ => true
  | .const _ => true
  | .var _ => true
  | .add u v =>
    decide (u < degs.length) && decide (v < degs.length) &&
      decide (degs.getD u 0 = degs.getD v 0)
  | .sub u v =>
    decide (u < degs.length) && decide (v < degs.length) &&
      decide (degs.getD u 0 = degs.getD v 0)
  | .mul u v =>
    decide (u < degs.length) && decide (v < degs.length)

/-- Compute tracked wire degrees along a list of `HomogGate`s. -/
def evalHomogDegs {R : Type*} {n : Nat} : List Nat → List (HomogGate R n) → List Nat
  | degs, [] => degs
  | degs, g :: gs => evalHomogDegs (degs ++ [g.degStep degs]) gs

/-- Check sequential well-formedness and homogeneity along a list of `HomogGate`s. -/
def homogGatesValid {R : Type*} {n : Nat} : List Nat → List (HomogGate R n) → Bool
  | _, [] => true
  | degs, g :: gs => g.valid degs && homogGatesValid (degs ++ [g.degStep degs]) gs

/-- Evaluate one `HomogGate` in a ring `S`. -/
def evalHomogGate {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (vals : List S) : HomogGate R n → S
  | .zeroDeg _ => 0
  | .const c => φ c
  | .var i => x i
  | .add u v => vals.getD u 0 + vals.getD v 0
  | .sub u v => vals.getD u 0 - vals.getD v 0
  | .mul u v => vals.getD u 0 * vals.getD v 0

/-- Sequentially evaluate a list of `HomogGate`s. -/
def evalHomogGates {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) : List S → List (HomogGate R n) → List S
  | acc, [] => acc
  | acc, g :: gs => evalHomogGates φ x (acc ++ [evalHomogGate φ x acc g]) gs

/-- Forget degree tags on `HomogGate`, producing a division-free `ArithGate` of identical
semantics. -/
def HomogGate.toArithGate {R : Type*} [Zero R] {n : Nat} : HomogGate R n → ArithGate R n
  | .zeroDeg _ => .const 0
  | .const c => .const c
  | .var i => .var i
  | .add u v => .add u v
  | .sub u v => .sub u v
  | .mul u v => .mul u v

/-- Append law for `evalHomogDegs`. -/
theorem evalHomogDegs_append {R : Type*} {n : Nat} (degs : List Nat)
    (gs₁ gs₂ : List (HomogGate R n)) :
    evalHomogDegs degs (gs₁ ++ gs₂) = evalHomogDegs (evalHomogDegs degs gs₁) gs₂ := by
  induction gs₁ generalizing degs with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- Length law for `evalHomogDegs`. -/
theorem evalHomogDegs_length {R : Type*} {n : Nat} (degs : List Nat)
    (gs : List (HomogGate R n)) :
    (evalHomogDegs degs gs).length = degs.length + gs.length := by
  induction gs generalizing degs with
  | nil => simp [evalHomogDegs]
  | cons g gs ih => simp [evalHomogDegs, ih]; omega

/-- Prefix invariance for `evalHomogDegs`. -/
theorem evalHomogDegs_prefix_getD {R : Type*} {n : Nat} (degs : List Nat)
    (gs : List (HomogGate R n)) {i : Nat} (hi : i < degs.length) :
    (evalHomogDegs degs gs).getD i 0 = degs.getD i 0 := by
  induction gs generalizing degs with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalHomogDegs]
    rw [ih _ (by simp; omega), getD_append_left_local degs _ i 0 hi]

/-- Append law for `homogGatesValid`. -/
theorem homogGatesValid_append {R : Type*} {n : Nat} (degs : List Nat)
    (gs₁ gs₂ : List (HomogGate R n)) :
    homogGatesValid degs (gs₁ ++ gs₂) =
      (homogGatesValid degs gs₁ && homogGatesValid (evalHomogDegs degs gs₁) gs₂) := by
  induction gs₁ generalizing degs with
  | nil => simp [homogGatesValid, evalHomogDegs]
  | cons g gs₁ ih =>
    simp only [List.cons_append, homogGatesValid, evalHomogDegs, ih, Bool.and_assoc]

/-- Append law for `evalHomogGates`. -/
theorem evalHomogGates_append {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs₁ gs₂ : List (HomogGate R n)) :
    evalHomogGates φ x acc (gs₁ ++ gs₂) =
      evalHomogGates φ x (evalHomogGates φ x acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

/-- Length law for `evalHomogGates`. -/
theorem evalHomogGates_length {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (HomogGate R n)) :
    (evalHomogGates φ x acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalHomogGates]
  | cons g gs ih => simp [evalHomogGates, ih]; omega

/-- Prefix invariance for `evalHomogGates`. -/
theorem evalHomogGates_prefix_getD {R S : Type*} [Ring S] {n : Nat}
    (φ : R → S) (x : Fin n → S) (acc : List S) (gs : List (HomogGate R n))
    {i : Nat} (hi : i < acc.length) :
    (evalHomogGates φ x acc gs).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalHomogGates]
    rw [ih _ (by simp; omega), getD_append_left_local acc _ i 0 hi]

/-- Every wire of a valid list of `HomogGate`s evaluates to a homogeneous polynomial of its
tracked syntactic degree. -/
theorem evalHomogGates_isHomogeneous_aux {R : Type*} [CommRing R] {n : Nat} :
    ∀ (gs : List (HomogGate R n)) (degs : List Nat) (vals : List (MvPolynomial (Fin n) R)),
      vals.length = degs.length →
      (∀ i < degs.length, (vals.getD i 0).IsHomogeneous (degs.getD i 0)) →
      homogGatesValid degs gs = true →
      ∀ i < degs.length + gs.length,
        ((evalHomogGates MvPolynomial.C MvPolynomial.X vals gs).getD i 0).IsHomogeneous
          ((evalHomogDegs degs gs).getD i 0)
  | [], degs, vals, _, hinv, _ => by
    intro i hi; simpa [evalHomogGates, evalHomogDegs] using hinv i (by simpa using hi)
  | g :: gs, degs, vals, hlen, hinv, hval => by
    simp only [homogGatesValid, Bool.and_eq_true] at hval
    simp only [evalHomogGates, evalHomogDegs]
    let v := evalHomogGate MvPolynomial.C MvPolynomial.X vals g
    let d := g.degStep degs
    have hvd : v.IsHomogeneous d := by
      cases g with
      | zeroDeg k => exact MvPolynomial.isHomogeneous_zero (Fin n) R k
      | const c => exact MvPolynomial.isHomogeneous_C (Fin n) c
      | var j => exact MvPolynomial.isHomogeneous_X R j
      | add u w =>
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hu := hinv u hval.1.1.1
        have hw := hinv w hval.1.1.2
        rw [← hval.1.2] at hw
        exact hu.add hw
      | sub u w =>
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hu := hinv u hval.1.1.1
        have hw := hinv w hval.1.1.2
        rw [← hval.1.2] at hw
        exact hu.sub hw
      | mul u w =>
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        exact (hinv u hval.1.1).mul (hinv w hval.1.2)
    have hinv1 : ∀ i < (degs ++ [d]).length,
        ((vals ++ [v]).getD i 0).IsHomogeneous ((degs ++ [d]).getD i 0) := by
      intro i hi
      by_cases hlt : i < degs.length
      · rw [getD_append_left_local vals _ i 0 (by omega),
          getD_append_left_local degs _ i 0 hlt]
        exact hinv i hlt
      · have hieq : i = degs.length := by simp at hi; omega
        subst hieq
        rw [getD_append_right_local vals _ _ 0 (by omega),
          getD_append_right_local degs _ _ 0 le_rfl, hlen, Nat.sub_self]
        exact hvd
    have ih := evalHomogGates_isHomogeneous_aux gs (degs ++ [d]) (vals ++ [v])
      (by simp [hlen]) hinv1 hval.2
    intro i hi
    exact ih i (by simp only [List.length_append, List.length_cons] at hi ⊢; omega)

/-- Forgetting homogeneity tags preserves well-formedness (`arithGatesValid`) and all wire
polynomials identically. -/
theorem homogGatesToArithGates_spec {R : Type*} [CommRing R] {n : Nat} :
    ∀ (gs : List (HomogGate R n)) (degs : List Nat) (vals : List (MvPolynomial (Fin n) R)),
      vals.length = degs.length →
      homogGatesValid degs gs = true →
      arithGatesValid degs.length (gs.map HomogGate.toArithGate) = true ∧
      evalArithGates MvPolynomial.C MvPolynomial.X vals (gs.map HomogGate.toArithGate) =
        evalHomogGates MvPolynomial.C MvPolynomial.X vals gs
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | g :: gs, degs, vals, hlen, hval => by
    simp only [homogGatesValid, Bool.and_eq_true] at hval
    have hg_val : g.toArithGate.valid degs.length = true := by
      cases g with
      | zeroDeg _ | const _ | var _ => rfl
      | add u v | sub u v =>
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        simp [HomogGate.toArithGate, ArithGate.valid, hval.1.1.1, hval.1.1.2]
      | mul u v =>
        simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        simp [HomogGate.toArithGate, ArithGate.valid, hval.1.1, hval.1.2]
    have hg_ev : evalArithGate MvPolynomial.C MvPolynomial.X vals g.toArithGate =
        evalHomogGate MvPolynomial.C MvPolynomial.X vals g := by
      cases g <;> simp [HomogGate.toArithGate, evalArithGate, evalHomogGate]
    have ih := homogGatesToArithGates_spec gs (degs ++ [g.degStep degs])
      (vals ++ [evalHomogGate MvPolynomial.C MvPolynomial.X vals g])
      (by simp [hlen]) hval.2
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, arithGatesValid, hg_val, Bool.true_and]
      simpa [List.length_append] using ih.1
    · simp only [List.map_cons, evalArithGates, evalHomogGates, hg_ev]
      exact ih.2

/-- Multi-output syntactically homogeneous straight-line arithmetic circuit. -/
structure HomogMultiCircuit (R : Type*) (n m : Nat) where
  -- Ordered list of homogeneous gates.
  gates : List (HomogGate R n)
  -- Wire index of each output `j : Fin m`.
  outs : Fin m → Nat
  -- Declared homogeneous degree of each output `j : Fin m`.
  outDegs : Fin m → Nat

/-- Gate count (`size`) of a `HomogMultiCircuit`. -/
def HomogMultiCircuit.size {R : Type*} {n m : Nat} (H : HomogMultiCircuit R n m) : Nat :=
  H.gates.length

/-- Decidable well-formedness predicate for a `HomogMultiCircuit`. -/
def HomogMultiCircuit.WellFormed {R : Type*} {n m : Nat} (H : HomogMultiCircuit R n m) : Bool :=
  let degs := evalHomogDegs [] H.gates
  homogGatesValid [] H.gates &&
    (List.finRange m).all fun j =>
      decide (H.outs j < H.gates.length) && decide (degs.getD (H.outs j) 0 = H.outDegs j)

/-- Formal polynomial evaluated at output `j : Fin m` of a `HomogMultiCircuit`. -/
noncomputable def HomogMultiCircuit.evalOut {R : Type*} [CommRing R] {n m : Nat}
    (H : HomogMultiCircuit R n m) (j : Fin m) : MvPolynomial (Fin n) R :=
  (evalHomogGates MvPolynomial.C MvPolynomial.X [] H.gates).getD (H.outs j) 0

/-- Every wire of a well-formed `HomogMultiCircuit` is homogeneous of its tracked degree, and
every output `j` is homogeneous of degree `H.outDegs j`. -/
theorem HomogMultiCircuit.wire_isHomogeneous {R : Type*} [CommRing R] {n m : Nat}
    (H : HomogMultiCircuit R n m) (hWF : H.WellFormed = true) :
    (∀ i < H.size,
      ((evalHomogGates MvPolynomial.C MvPolynomial.X [] H.gates).getD i 0).IsHomogeneous
        ((evalHomogDegs [] H.gates).getD i 0)) ∧
    (∀ j : Fin m, (H.evalOut j).IsHomogeneous (H.outDegs j)) := by
  simp only [HomogMultiCircuit.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at hWF
  have hall := evalHomogGates_isHomogeneous_aux H.gates [] [] rfl
    (fun _ h => nomatch h) hWF.1
  refine ⟨fun i hi => hall i (by simpa [HomogMultiCircuit.size] using hi), fun j => ?_⟩
  have hj := hWF.2 j
  have h := hall (H.outs j) (by simpa using hj.1)
  rwa [hj.2] at h

/-- Emit a left-linear sum of wires `ws` all sharing homogeneous degree `k`.
Uses `ws.length - 1` gates when `ws ≠ []`, and `1` `.zeroDeg k` gate when `ws = []`. -/
def emitHomogSumSameDeg {R : Type*} {n : Nat} (k : Nat) :
    List (HomogGate R n) → List Nat → List (HomogGate R n) × Nat
  | gs, [] => (gs ++ [.zeroDeg k], gs.length)
  | gs, [w] => (gs, w)
  | gs, w :: ws =>
    let (gs₁, rest) := emitHomogSumSameDeg k gs ws
    (gs₁ ++ [.add w rest], gs₁.length)

/-- Full specification for `emitHomogSumSameDeg`: exact gate count, validity, degree `k`,
and polynomial sum evaluation. -/
theorem emitHomogSumSameDeg_spec {R : Type*} [CommRing R] {n : Nat} (k : Nat)
    (gs : List (HomogGate R n)) (ws : List Nat)
    (hvalid : homogGatesValid [] gs = true)
    (hws : ∀ w ∈ ws, w < gs.length ∧ (evalHomogDegs [] gs).getD w 0 = k) :
    ∃ ext : List (HomogGate R n),
      (emitHomogSumSameDeg k gs ws).1 = gs ++ ext ∧
      (ws ≠ [] → ext.length = ws.length - 1) ∧
      ext.length ≤ ws.length + 1 ∧
      homogGatesValid [] (emitHomogSumSameDeg k gs ws).1 = true ∧
      (emitHomogSumSameDeg k gs ws).2 < (emitHomogSumSameDeg k gs ws).1.length ∧
      (evalHomogDegs [] (emitHomogSumSameDeg k gs ws).1).getD
          (emitHomogSumSameDeg k gs ws).2 0 = k ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (emitHomogSumSameDeg k gs ws).1).getD
          (emitHomogSumSameDeg k gs ws).2 0 =
        (ws.map fun w =>
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0).sum := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨[.zeroDeg k], rfl, fun h => absurd rfl h, by simp, ?_, by simp [emitHomogSumSameDeg],
      ?_, ?_⟩
    · simp [emitHomogSumSameDeg, homogGatesValid_append, hvalid, homogGatesValid, HomogGate.valid]
    · simp only [emitHomogSumSameDeg, evalHomogDegs_append, evalHomogDegs, HomogGate.degStep]
      have hlen : (evalHomogDegs [] gs).length = gs.length := by
        simp [evalHomogDegs_length]
      rw [getD_append_right_local _ _ _ 0 (by omega), hlen, Nat.sub_self]; rfl
    · simp only [emitHomogSumSameDeg, evalHomogGates_append, evalHomogGates, evalHomogGate]
      have hlen : (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).length = gs.length := by
        simp [evalHomogGates_length]
      rw [getD_append_right_local _ _ _ 0 (by omega), hlen, Nat.sub_self]; rfl
  | cons w ws ih =>
    cases ws with
    | nil =>
      have hw := hws w List.mem_cons_self
      refine ⟨[], by simp [emitHomogSumSameDeg], fun _ => rfl, by simp,
        by simpa [emitHomogSumSameDeg] using hvalid, hw.1, hw.2, by simp [emitHomogSumSameDeg]⟩
    | cons w₂ ws₂ =>
      have hw := hws w List.mem_cons_self
      have hws' : ∀ u ∈ (w₂ :: ws₂), u < gs.length ∧ (evalHomogDegs [] gs).getD u 0 = k :=
        fun u hu => hws u (List.mem_cons_of_mem _ hu)
      obtain ⟨ext₁, heq₁, hne₁, _, hval₁, hout₁, hdeg₁, hev₁⟩ := ih gs hvalid hws'
      set res₁ := emitHomogSumSameDeg k gs (w₂ :: ws₂)
      have hlen₁ : ext₁.length = ws₂.length := by simpa using hne₁ (by simp)
      have hw_lt₁ : w < res₁.1.length := by rw [heq₁, List.length_append]; omega
      have hdegs₁_len : (evalHomogDegs [] res₁.1).length = res₁.1.length := by
        simp [evalHomogDegs_length]
      have hvals₁_len : (evalHomogGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
          res₁.1.length := by simp [evalHomogGates_length]
      have hw_deg₁ : (evalHomogDegs [] res₁.1).getD w 0 = k := by
        rw [heq₁, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
          simp [evalHomogDegs_length]; exact hw.1)]
        exact hw.2
      have hw_ev₁ : (evalHomogGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := by
        rw [heq₁, evalHomogGates_append]
        exact evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _ ext₁
          (by rw [evalHomogGates_length]; simp; exact hw.1)
      refine ⟨ext₁ ++ [.add w res₁.2], ?_, fun _ => by simp [hlen₁], by simp [hlen₁], ?_,
        by simp [emitHomogSumSameDeg], ?_, ?_⟩
      · simp [emitHomogSumSameDeg, res₁, heq₁, List.append_assoc]
      · change homogGatesValid [] (res₁.1 ++ [.add w res₁.2]) = true
        rw [homogGatesValid_append, hval₁, Bool.true_and]
        simp only [homogGatesValid, HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq,
          hdegs₁_len]
        exact ⟨⟨⟨hw_lt₁, hout₁⟩, hw_deg₁.trans hdeg₁.symm⟩, trivial⟩
      · change (evalHomogDegs [] (res₁.1 ++ [.add w res₁.2])).getD res₁.1.length 0 = k
        rw [evalHomogDegs_append]
        simp only [evalHomogDegs, HomogGate.degStep]
        rw [getD_append_right_local _ _ _ 0 (by omega), hdegs₁_len, Nat.sub_self]
        exact hw_deg₁
      · change (evalHomogGates MvPolynomial.C MvPolynomial.X []
            (res₁.1 ++ [.add w res₁.2])).getD res₁.1.length 0 = _
        rw [evalHomogGates_append]
        simp only [evalHomogGates, evalHomogGate]
        rw [getD_append_right_local _ _ _ 0 (by omega), hvals₁_len, Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [hw_ev₁, hev₁]
        simp only [List.map_cons, List.sum_cons]

/-- Emit a parallel layer of gates (none referencing each other) and update wire list. -/
theorem evalHomogLayer_spec {R : Type*} [CommRing R] {n : Nat}
    (gs layer : List (HomogGate R n))
    (hvalid : homogGatesValid [] gs = true)
    (hlayer : ∀ (j : Nat) (hj : j < layer.length),
      (layer[j]'hj).valid (evalHomogDegs [] gs) = true) :
    homogGatesValid [] (gs ++ layer) = true ∧
    (∀ (j : Nat) (hj : j < layer.length),
      (evalHomogDegs [] (gs ++ layer)).getD (gs.length + j) 0 =
        (layer[j]'hj).degStep (evalHomogDegs [] gs)) ∧
    (∀ (j : Nat) (hj : j < layer.length),
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ layer)).getD (gs.length + j) 0 =
        evalHomogGate MvPolynomial.C MvPolynomial.X
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs) (layer[j]'hj)) := by
  have hvalid_mono : ∀ (g : HomogGate R n) (d₁ d₂ : List Nat),
      g.valid d₁ = true → g.valid (d₁ ++ d₂) = true ∧ g.degStep (d₁ ++ d₂) = g.degStep d₁ := by
    intro g d₁ d₂ hg
    cases g with
    | zeroDeg _ | const _ | var _ => exact ⟨rfl, rfl⟩
    | add u v | sub u v =>
      simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      refine ⟨?_, ?_⟩
      · simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
          getD_append_left_local d₁ d₂ u 0 hg.1.1, getD_append_left_local d₁ d₂ v 0 hg.1.2]
        exact ⟨⟨by omega, by omega⟩, hg.2⟩
      · dsimp only [HomogGate.degStep]
        exact getD_append_left_local d₁ d₂ u 0 hg.1.1
    | mul u v =>
      simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      refine ⟨?_, ?_⟩
      · simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, List.length_append]
        exact ⟨by omega, by omega⟩
      · dsimp only [HomogGate.degStep]
        rw [getD_append_left_local d₁ d₂ u 0 hg.1, getD_append_left_local d₁ d₂ v 0 hg.2]
  have hev_mono : ∀ (g : HomogGate R n) (d₁ : List Nat) (v₁ v₂ : List (MvPolynomial (Fin n) R)),
      v₁.length = d₁.length → g.valid d₁ = true →
      evalHomogGate MvPolynomial.C MvPolynomial.X (v₁ ++ v₂) g =
        evalHomogGate MvPolynomial.C MvPolynomial.X v₁ g := by
    intro g d₁ v₁ v₂ hlen hg
    cases g with
    | zeroDeg _ | const _ | var _ => rfl
    | add u v | sub u v =>
      simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      dsimp only [evalHomogGate]
      rw [getD_append_left_local v₁ v₂ u 0 (by omega),
        getD_append_left_local v₁ v₂ v 0 (by omega)]
    | mul u v =>
      simp only [HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
      dsimp only [evalHomogGate]
      rw [getD_append_left_local v₁ v₂ u 0 (by omega),
        getD_append_left_local v₁ v₂ v 0 (by omega)]
  have aux : ∀ (l : List (HomogGate R n)) (dBase : List Nat) (vBase : List (MvPolynomial (Fin n) R))
      (dExt : List Nat) (vExt : List (MvPolynomial (Fin n) R)),
      vBase.length = dBase.length → vExt.length = dExt.length →
      (∀ (j : Nat) (hj : j < l.length), (l[j]'hj).valid dBase = true) →
      homogGatesValid (dBase ++ dExt) l = true ∧
      (∀ (j : Nat) (hj : j < l.length),
        (evalHomogDegs (dBase ++ dExt) l).getD (dBase.length + dExt.length + j) 0 =
          (l[j]'hj).degStep dBase) ∧
      (∀ (j : Nat) (hj : j < l.length),
        (evalHomogGates MvPolynomial.C MvPolynomial.X (vBase ++ vExt) l).getD
            (vBase.length + vExt.length + j) 0 =
          evalHomogGate MvPolynomial.C MvPolynomial.X vBase (l[j]'hj)) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ _; exact ⟨rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons g l' ih =>
      intro dBase vBase dExt vExt hlb hle hl
      have hg0 := hl 0 (by simp)
      have hgm := hvalid_mono g dBase dExt hg0
      have hge := hev_mono g dBase vBase vExt hlb hg0
      have hl' : ∀ (j : Nat) (hj : j < l'.length), (l'[j]'hj).valid dBase = true :=
        fun j hj => hl (j + 1) (by simp; omega)
      have ih' := ih dBase vBase (dExt ++ [g.degStep (dBase ++ dExt)])
        (vExt ++ [evalHomogGate MvPolynomial.C MvPolynomial.X (vBase ++ vExt) g])
        hlb (by simp [hle]) hl'
      refine ⟨?_, ?_, ?_⟩
      · simp only [homogGatesValid, hgm.1, Bool.true_and, List.append_assoc]
        exact ih'.1
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, evalHomogDegs]
          rw [evalHomogDegs_prefix_getD _ _ (by simp),
            getD_append_right_local (dBase ++ dExt) _ _ 0 (by simp),
            List.length_append, Nat.sub_self]
          exact hgm.2
        | succ j' =>
          have hj' : j' < l'.length := by simp at hj; omega
          simp only [List.getElem_cons_succ, evalHomogDegs, List.append_assoc]
          have h := ih'.2.1 j' hj'
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, evalHomogGates]
          rw [evalHomogGates_prefix_getD _ _ _ _ (by simp),
            getD_append_right_local (vBase ++ vExt) _ _ 0 (by simp),
            List.length_append, Nat.sub_self]
          exact hge
        | succ j' =>
          have hj' : j' < l'.length := by simp at hj; omega
          simp only [List.getElem_cons_succ, evalHomogGates, List.append_assoc]
          have h := ih'.2.2 j' hj'
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hdl : (evalHomogDegs [] gs).length = gs.length := by simp [evalHomogDegs_length]
  have hvl : (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).length = gs.length := by
    simp [evalHomogGates_length]
  obtain ⟨hv, hd, he⟩ := aux layer (evalHomogDegs [] gs)
    (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs) [] [] (by omega) rfl hlayer
  refine ⟨?_, ?_, ?_⟩
  · rw [homogGatesValid_append, hvalid, Bool.true_and]
    simpa using hv
  · intro j hj
    rw [evalHomogDegs_append]
    simpa [hdl] using hd j hj
  · intro j hj
    rw [evalHomogGates_append]
    simpa [hvl] using he j hj

/-- Emit one degree-`k` homogeneous Cauchy convolution step `∑_{i=0}^k u_i * v_{k - i}`
using `k + 1` multiplication gates and `k` addition gates (`2 * k + 1` gates total). -/
def emitTruncMulDegK {R : Type*} {n : Nat} (d k : Nat) (wu wv : Fin (d + 1) → Nat)
    (gs : List (HomogGate R n)) : List (HomogGate R n) × Nat :=
  let base := gs.length
  let prods : List (HomogGate R n) := List.ofFn fun i : Fin (k + 1) =>
    HomogGate.mul
      (wu ⟨min i.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (wv ⟨min (k - i.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  let prodWires : List Nat := List.ofFn fun i : Fin (k + 1) => base + i.val
  emitHomogSumSameDeg k (gs ++ prods) prodWires

/-- Emit all `d + 1` degree components `k = 0, …, d` of a truncated homogeneous product
in exactly `∑_{k=0}^d (2k + 1) = (d + 1)^2` homogeneous gates. -/
def emitTruncMulAux {R : Type*} {n : Nat} (d : Nat) (wu wv : Fin (d + 1) → Nat) :
    Nat → List (HomogGate R n) → List Nat → List (HomogGate R n) × List Nat
  | 0, gs, accW => (gs, accW)
  | m + 1, gs, accW =>
    let (gs₁, acc₁) := emitTruncMulAux d wu wv m gs accW
    let (gs₂, wK) := emitTruncMulDegK d m wu wv gs₁
    (gs₂, acc₁ ++ [wK])

/-- Truncated homogeneous Cauchy-convolution gate emitter for all degrees `0..d`. -/
def emitTruncMulHomog {R : Type*} {n : Nat} (d : Nat) (wu wv : Fin (d + 1) → Nat)
    (gs : List (HomogGate R n)) : List (HomogGate R n) × (Fin (d + 1) → Nat) :=
  let (gs', ws) := emitTruncMulAux d wu wv (d + 1) gs []
  (gs', fun k => ws.getD k.val 0)

/-- Exact specification of `emitTruncMulDegK`: adds exactly `2 * k + 1` homogeneous gates
computing `∑_{i=0}^k u_i * v_{k - i}` at syntactic degree `k`. -/
theorem emitTruncMulDegK_spec {R : Type*} [CommRing R] {n : Nat} (d k : Nat) (hk : k ≤ d)
    (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate R n))
    (hvalid : homogGatesValid [] gs = true)
    (hwu : ∀ j : Fin (d + 1), wu j < gs.length ∧ (evalHomogDegs [] gs).getD (wu j) 0 = j.val)
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧ (evalHomogDegs [] gs).getD (wv j) 0 = j.val) :
    ∃ ext : List (HomogGate R n),
      (emitTruncMulDegK d k wu wv gs).1 = gs ++ ext ∧
      ext.length = 2 * k + 1 ∧
      homogGatesValid [] (emitTruncMulDegK d k wu wv gs).1 = true ∧
      (emitTruncMulDegK d k wu wv gs).2 < (emitTruncMulDegK d k wu wv gs).1.length ∧
      (evalHomogDegs [] (emitTruncMulDegK d k wu wv gs).1).getD
          (emitTruncMulDegK d k wu wv gs).2 0 = k ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (emitTruncMulDegK d k wu wv gs).1).getD
          (emitTruncMulDegK d k wu wv gs).2 0 =
        ∑ i ∈ Finset.range (k + 1),
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
              (wu ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 *
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
              (wv ⟨min (k - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 := by
  unfold emitTruncMulDegK
  set prods : List (HomogGate R n) := List.ofFn fun i : Fin (k + 1) =>
    HomogGate.mul
      (wu ⟨min i.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (wv ⟨min (k - i.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  set prodWires : List Nat := List.ofFn fun i : Fin (k + 1) => gs.length + i.val
  have hdl : (evalHomogDegs [] gs).length = gs.length := by simp [evalHomogDegs_length]
  have hlayer : ∀ (j : Nat) (hj : j < prods.length),
      (prods[j]'hj).valid (evalHomogDegs [] gs) = true := by
    intro j hj
    simp only [prods, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, hdl]
    exact ⟨(hwu _).1, (hwv _).1⟩
  obtain ⟨hmid_val, hmid_deg, hmid_ev⟩ := evalHomogLayer_spec gs prods hvalid hlayer
  have hpw : ∀ w ∈ prodWires, w < (gs ++ prods).length ∧
      (evalHomogDegs [] (gs ++ prods)).getD w 0 = k := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hw
    have hi_lt : i.val < prods.length := by rw [List.length_ofFn]; exact i.isLt
    refine ⟨by rw [List.length_append, List.length_ofFn]; exact Nat.add_lt_add_left i.isLt _, ?_⟩
    rw [hmid_deg i.val hi_lt]
    simp only [prods, List.getElem_ofFn, HomogGate.degStep]
    rw [(hwu _).2, (hwv _).2]
    dsimp only
    have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have h1 : min i.val d = i.val := Nat.min_eq_left (by omega)
    have h2 : min (k - i.val) d = k - i.val := Nat.min_eq_left (by omega)
    rw [h1, h2]
    omega
  obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, hdegSum, hevSum⟩ :=
    emitHomogSumSameDeg_spec k (gs ++ prods) prodWires hmid_val hpw
  have hlenSum : extSum.length = k := by
    simpa [prodWires] using hneSum (by simp [prodWires])
  refine ⟨prods ++ extSum, by rw [heqSum, List.append_assoc],
    by simp [prods, hlenSum]; omega, hvalSum, houtSum, hdegSum, ?_⟩
  rw [hevSum]
  have hmap : prodWires.map (fun w =>
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ prods)).getD w 0) =
      List.ofFn fun i : Fin (k + 1) =>
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
            (wu ⟨min i.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 *
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
            (wv ⟨min (k - i.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 := by
    apply List.ext_getElem
    · simp [prodWires]
    · intro idx h1 h2
      have hidx : idx < k + 1 := by simpa [prodWires] using h1
      simp only [prodWires, List.getElem_map, List.getElem_ofFn]
      rw [hmid_ev idx (by rw [List.length_ofFn]; exact hidx)]
      simp only [prods, List.getElem_ofFn, evalHomogGate]
  rw [hmap, List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
        (wu ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 *
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
        (wv ⟨min (k - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0) (k + 1)

private lemma emitTruncMulAux_spec {R : Type*} [CommRing R] {n : Nat} (d : Nat)
    (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate R n))
    (hvalid : homogGatesValid [] gs = true)
    (hwu : ∀ j : Fin (d + 1), wu j < gs.length ∧ (evalHomogDegs [] gs).getD (wu j) 0 = j.val)
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧ (evalHomogDegs [] gs).getD (wv j) 0 = j.val) :
    ∀ m : Nat, m ≤ d + 1 →
      let res := emitTruncMulAux d wu wv m gs []
      ∃ ext : List (HomogGate R n),
        res.1 = gs ++ ext ∧
        ext.length = m ^ 2 ∧
        homogGatesValid [] res.1 = true ∧
        res.2.length = m ∧
        (∀ i < m, res.2.getD i 0 < res.1.length ∧
          (evalHomogDegs [] res.1).getD (res.2.getD i 0) 0 = i) ∧
        (∀ i < m,
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD i 0) 0 =
            ∑ a ∈ Finset.range (i + 1),
              (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
                  (wu ⟨min a d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 *
                (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
                  (wv ⟨min (i - a) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], by simp [emitTruncMulAux], by simp, hvalid, rfl,
      fun _ h => by omega, fun _ h => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hws₀, hdeg₀, hev₀⟩ := ih (Nat.le_of_lt hk)
    set res₀ := emitTruncMulAux d wu wv k gs []
    have hwu₀ : ∀ j : Fin (d + 1), wu j < res₀.1.length ∧
        (evalHomogDegs [] res₀.1).getD (wu j) 0 = j.val := fun j => by
      refine ⟨by rw [heq₀, List.length_append]; have := (hwu j).1; omega, ?_⟩
      rw [heq₀, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
        simp [evalHomogDegs_length]; exact (hwu j).1)]
      exact (hwu j).2
    have hwv₀ : ∀ j : Fin (d + 1), wv j < res₀.1.length ∧
        (evalHomogDegs [] res₀.1).getD (wv j) 0 = j.val := fun j => by
      refine ⟨by rw [heq₀, List.length_append]; have := (hwv j).1; omega, ?_⟩
      rw [heq₀, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
        simp [evalHomogDegs_length]; exact (hwv j).1)]
      exact (hwv j).2
    obtain ⟨extK, heqK, hlenK, hvalK, houtK, hdegK, hevK⟩ :=
      emitTruncMulDegK_spec d k (by omega) wu wv res₀.1 hval₀ hwu₀ hwv₀
    refine ⟨ext₀ ++ extK, ?_, ?_, hvalK, by simp [emitTruncMulAux, res₀, hws₀], ?_, ?_⟩
    · simp only [emitTruncMulAux, res₀] at heqK ⊢
      rw [heqK, heq₀, List.append_assoc]
    · simp only [List.length_append, hlen₀, hlenK]; ring
    · intro i hi
      change (res₀.2 ++ [(emitTruncMulDegK d k wu wv res₀.1).2]).getD i 0 <
          (emitTruncMulDegK d k wu wv res₀.1).1.length ∧
        (evalHomogDegs [] (emitTruncMulDegK d k wu wv res₀.1).1).getD
          ((res₀.2 ++ [(emitTruncMulDegK d k wu wv res₀.1).2]).getD i 0) 0 = i
      by_cases hlt : i < k
      · rw [getD_append_left_local res₀.2 _ i 0 (by omega)]
        have hi₀ := hdeg₀ i hlt
        refine ⟨by rw [heqK, List.length_append]; have := hi₀.1; omega, ?_⟩
        rw [heqK, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
          simp [evalHomogDegs_length]; exact hi₀.1)]
        exact hi₀.2
      · have hieq : i = k := by omega
        subst hieq
        rw [getD_append_right_local res₀.2 _ _ 0 (by omega), hws₀, Nat.sub_self]
        exact ⟨houtK, hdegK⟩
    · intro i hi
      change (evalHomogGates MvPolynomial.C MvPolynomial.X []
          (emitTruncMulDegK d k wu wv res₀.1).1).getD
          ((res₀.2 ++ [(emitTruncMulDegK d k wu wv res₀.1).2]).getD i 0) 0 = _
      by_cases hlt : i < k
      · rw [getD_append_left_local res₀.2 _ i 0 (by omega)]
        rw [heqK, evalHomogGates_append, evalHomogGates_prefix_getD _ _ _ _ (by
          simp [evalHomogGates_length]; exact (hdeg₀ i hlt).1)]
        exact hev₀ i hlt
      · have hieq : i = k := by omega
        subst hieq
        rw [getD_append_right_local res₀.2 _ _ 0 (by omega), hws₀, Nat.sub_self,
          List.getD_cons_zero, hevK]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [heq₀, evalHomogGates_append,
          evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs) ext₀
            (by rw [evalHomogGates_length]; simp; exact (hwu _).1),
          evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs) ext₀
            (by rw [evalHomogGates_length]; simp; exact (hwv _).1)]

/-- Full specification of `emitTruncMulHomog`: adds **exactly `(d + 1)^2`** homogeneous gates
computing the degree-`0..d` Cauchy convolution of two homogeneous wire vectors `wu` and `wv`. -/
theorem emitTruncMulHomog_spec {R : Type*} [CommRing R] {n : Nat} (d : Nat)
    (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate R n))
    (hvalid : homogGatesValid [] gs = true)
    (hwu : ∀ j : Fin (d + 1), wu j < gs.length ∧ (evalHomogDegs [] gs).getD (wu j) 0 = j.val)
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧ (evalHomogDegs [] gs).getD (wv j) 0 = j.val) :
    let res := emitTruncMulHomog d wu wv gs
    ∃ ext : List (HomogGate R n),
      res.1 = gs ++ ext ∧
      ext.length = (d + 1) ^ 2 ∧
      homogGatesValid [] res.1 = true ∧
      (∀ k : Fin (d + 1), res.2 k < res.1.length ∧
        (evalHomogDegs [] res.1).getD (res.2 k) 0 = k.val) ∧
      (∀ k : Fin (d + 1),
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2 k) 0 =
          ∑ i ∈ Finset.range (k.val + 1),
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
                (wu ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0 *
              (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD
                (wv ⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0) := by
  obtain ⟨ext, heq, hlen, hval, _, hdeg, hev⟩ :=
    emitTruncMulAux_spec d wu wv gs hvalid hwu hwv (d + 1) le_rfl
  exact ⟨ext, heq, hlen, hval, fun k => hdeg k.val k.isLt, fun k => hev k.val k.isLt⟩

/-- Sequential gate compiler for Strassen homogenization of a division-free `ArithCircuit`. -/
def homogenizeArithGates {R : Type*} {n : Nat} (d : Nat) :
    List (ArithGate R n) →
      List (HomogGate R n) →
      List (Fin (d + 1) → Nat) →
      List (HomogGate R n) × List (Fin (d + 1) → Nat)
  | [], outGs, wMap => (outGs, wMap)
  | .const c :: gs, outGs, wMap =>
    let base := outGs.length
    let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 0 then .const c else .zeroDeg k.val
    homogenizeArithGates d gs (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .var j :: gs, outGs, wMap =>
    let base := outGs.length
    let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 1 then .var j else .zeroDeg k.val
    homogenizeArithGates d gs (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .add u v :: gs, outGs, wMap =>
    let base := outGs.length
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
      .add (wu k) (wv k)
    homogenizeArithGates d gs (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .sub u v :: gs, outGs, wMap =>
    let base := outGs.length
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
      .sub (wu k) (wv k)
    homogenizeArithGates d gs (outGs ++ layer)
      (wMap ++ [(fun k : Fin (d + 1) => base + k.val)])
  | .mul u v :: gs, outGs, wMap =>
    let wu := wMap.getD u (fun _ => 0)
    let wv := wMap.getD v (fun _ => 0)
    let (outGs', wOut) := emitTruncMulHomog d wu wv outGs
    homogenizeArithGates d gs outGs' (wMap ++ [wOut])

/-- Strassen homogenization compiler: maps any division-free `C : ArithCircuit R n` and degree
bound `d` to a multi-output syntactically homogeneous circuit computing
`homogComp 0 C.toMvPoly, …, homogComp d C.toMvPoly`. -/
def homogenizeArithCircuit {R : Type*} {n : Nat} (d : Nat) (C : ArithCircuit R n) :
    HomogMultiCircuit R n (d + 1) :=
  let (gs, wMap) := homogenizeArithGates d C.gates [] []
  { gates := gs
    outs := wMap.getD C.out (fun _ => 0)
    outDegs := fun k => k.val }

private lemma homogenizeArithGates_spec {R : Type*} [CommRing R] {n : Nat} (d : Nat) :
    ∀ (gs : List (ArithGate R n))
      (outGs : List (HomogGate R n))
      (wMap : List (Fin (d + 1) → Nat))
      (accVals : List (MvPolynomial (Fin n) R)),
      wMap.length = accVals.length →
      homogGatesValid [] outGs = true →
      (∀ i < accVals.length, ∀ k : Fin (d + 1),
        wMap.getD i (fun _ => 0) k < outGs.length ∧
        (evalHomogDegs [] outGs).getD (wMap.getD i (fun _ => 0) k) 0 = k.val ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] outGs).getD
            (wMap.getD i (fun _ => 0) k) 0 =
          homogComp k.val (accVals.getD i 0)) →
      arithGatesValid accVals.length gs = true →
      let res := homogenizeArithGates d gs outGs wMap
      let finalVals := evalArithGates MvPolynomial.C MvPolynomial.X accVals gs
      ∃ ext : List (HomogGate R n),
        res.1 = outGs ++ ext ∧
        ext.length ≤ (d + 1) ^ 2 * gs.length ∧
        homogGatesValid [] res.1 = true ∧
        res.2.length = finalVals.length ∧
        ∀ i < finalVals.length, ∀ k : Fin (d + 1),
          res.2.getD i (fun _ => 0) k < res.1.length ∧
          (evalHomogDegs [] res.1).getD (res.2.getD i (fun _ => 0) k) 0 = k.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD
              (res.2.getD i (fun _ => 0) k) 0 =
            homogComp k.val (finalVals.getD i 0)
  | [], outGs, wMap, accVals, hwLen, hval, hinv, _ =>
    ⟨[], by simp [homogenizeArithGates], by simp, hval, hwLen, hinv⟩
  | g :: gs, outGs, wMap, accVals, hwLen, hval, hinv, hgval => by
    simp only [arithGatesValid, Bool.and_eq_true] at hgval
    have d1_le_sq : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    have stepLayer : ∀ (layer : List (HomogGate R n)) (vNew : MvPolynomial (Fin n) R)
        (hllen : layer.length = d + 1),
        (∀ (j : Nat) (hj : j < layer.length),
          (layer[j]'hj).valid (evalHomogDegs [] outGs) = true) →
        (∀ k : Fin (d + 1),
          (layer[k.val]'(by omega)).degStep (evalHomogDegs [] outGs) = k.val) →
        (∀ k : Fin (d + 1),
          evalHomogGate MvPolynomial.C MvPolynomial.X
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] outGs)
            (layer[k.val]'(by omega)) = homogComp k.val vNew) →
        let res := homogenizeArithGates d gs (outGs ++ layer)
          (wMap ++ [fun k : Fin (d + 1) => outGs.length + k.val])
        let finalVals := evalArithGates MvPolynomial.C MvPolynomial.X (accVals ++ [vNew]) gs
        ∃ ext : List (HomogGate R n),
          res.1 = outGs ++ ext ∧
          ext.length ≤ (d + 1) ^ 2 * (g :: gs).length ∧
          homogGatesValid [] res.1 = true ∧
          res.2.length = finalVals.length ∧
          ∀ i < finalVals.length, ∀ k : Fin (d + 1),
            res.2.getD i (fun _ => 0) k < res.1.length ∧
            (evalHomogDegs [] res.1).getD (res.2.getD i (fun _ => 0) k) 0 = k.val ∧
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD
                (res.2.getD i (fun _ => 0) k) 0 =
              homogComp k.val (finalVals.getD i 0) := by
      intro layer vNew hllen hlval hldeg hlev
      obtain ⟨hval1, hdeg1, hev1⟩ := evalHomogLayer_spec outGs layer hval hlval
      have hinv1 : ∀ i < (accVals ++ [vNew]).length, ∀ k : Fin (d + 1),
          (wMap ++ [fun k : Fin (d + 1) => outGs.length + k.val]).getD i (fun _ => 0) k <
            (outGs ++ layer).length ∧
          (evalHomogDegs [] (outGs ++ layer)).getD
              ((wMap ++ [fun k : Fin (d + 1) => outGs.length + k.val]).getD i (fun _ => 0) k) 0 =
            k.val ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] (outGs ++ layer)).getD
              ((wMap ++ [fun k : Fin (d + 1) => outGs.length + k.val]).getD i (fun _ => 0) k) 0 =
            homogComp k.val ((accVals ++ [vNew]).getD i 0) := by
        intro i hi k
        by_cases hlt : i < accVals.length
        · rw [getD_append_left_local wMap _ i _ (by omega),
            getD_append_left_local accVals _ i _ hlt]
          have hi₀ := hinv i hlt k
          refine ⟨by rw [List.length_append]; have := hi₀.1; omega, ?_, ?_⟩
          · rw [evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
              simp [evalHomogDegs_length]; exact hi₀.1)]
            exact hi₀.2.1
          · rw [evalHomogGates_append, evalHomogGates_prefix_getD _ _ _ _ (by
              simp [evalHomogGates_length]; exact hi₀.1)]
            exact hi₀.2.2
        · have hieq : i = accVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local wMap _ _ _ (by omega), hwLen, Nat.sub_self,
            getD_append_right_local accVals _ _ _ le_rfl, Nat.sub_self]
          simp only [List.getD_cons_zero]
          refine ⟨by rw [List.length_append, hllen]; exact Nat.add_lt_add_left k.isLt _, ?_, ?_⟩
          · rw [hdeg1 k.val (by omega)]; exact hldeg k
          · rw [hev1 k.val (by omega)]; exact hlev k
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hinvT⟩ :=
        homogenizeArithGates_spec d gs (outGs ++ layer)
          (wMap ++ [fun k : Fin (d + 1) => outGs.length + k.val])
          (accVals ++ [vNew]) (by simp [hwLen]) hval1 hinv1
          (by simpa [List.length_append] using hgval.2)
      refine ⟨layer ++ extT, by rw [heqT, List.append_assoc], ?_, hvalT, hwlenT, hinvT⟩
      simp only [List.length_append, hllen, List.length_cons]
      nlinarith
    cases g with
    | const c =>
      let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 0 then .const c else .zeroDeg k.val
      exact stepLayer layer (MvPolynomial.C c) (by simp [layer])
        (fun j hj => by
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> rfl)
        (fun k => by
          simp only [layer, List.getElem_ofFn]
          split_ifs with h0 <;> simp [HomogGate.degStep, h0])
        (fun k => by
          simp only [layer, List.getElem_ofFn, homogComp_C]
          split_ifs <;> simp [evalHomogGate])
    | var j =>
      let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 1 then .var j else .zeroDeg k.val
      exact stepLayer layer (MvPolynomial.X j) (by simp [layer])
        (fun idx hidx => by
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> rfl)
        (fun k => by
          simp only [layer, List.getElem_ofFn]
          split_ifs with h1 <;> simp [HomogGate.degStep, h1])
        (fun k => by
          simp only [layer, List.getElem_ofFn, homogComp_X]
          split_ifs <;> simp [evalHomogGate])
    | add u v =>
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) => .add (wu k) (wv k)
      have hdl : (evalHomogDegs [] outGs).length = outGs.length := by simp [evalHomogDegs_length]
      exact stepLayer layer (accVals.getD u 0 + accVals.getD v 0) (by simp [layer])
        (fun idx hidx => by
          simp only [layer, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true,
            decide_eq_true_eq, hdl]
          have hu := hinv u hgval.1.1 ⟨idx, by simpa [layer] using hidx⟩
          have hv := hinv v hgval.1.2 ⟨idx, by simpa [layer] using hidx⟩
          exact ⟨⟨hu.1, hv.1⟩, hu.2.1.trans hv.2.1.symm⟩)
        (fun k => by
          simp only [layer, List.getElem_ofFn, HomogGate.degStep]
          exact (hinv u hgval.1.1 k).2.1)
        (fun k => by
          simp only [layer, List.getElem_ofFn, evalHomogGate, homogComp_add]
          rw [(hinv u hgval.1.1 k).2.2, (hinv v hgval.1.2 k).2.2])
    | sub u v =>
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      let layer : List (HomogGate R n) := List.ofFn fun k : Fin (d + 1) => .sub (wu k) (wv k)
      have hdl : (evalHomogDegs [] outGs).length = outGs.length := by simp [evalHomogDegs_length]
      exact stepLayer layer (accVals.getD u 0 - accVals.getD v 0) (by simp [layer])
        (fun idx hidx => by
          simp only [layer, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true,
            decide_eq_true_eq, hdl]
          have hu := hinv u hgval.1.1 ⟨idx, by simpa [layer] using hidx⟩
          have hv := hinv v hgval.1.2 ⟨idx, by simpa [layer] using hidx⟩
          exact ⟨⟨hu.1, hv.1⟩, hu.2.1.trans hv.2.1.symm⟩)
        (fun k => by
          simp only [layer, List.getElem_ofFn, HomogGate.degStep]
          exact (hinv u hgval.1.1 k).2.1)
        (fun k => by
          simp only [layer, List.getElem_ofFn, evalHomogGate, homogComp_sub]
          rw [(hinv u hgval.1.1 k).2.2, (hinv v hgval.1.2 k).2.2])
    | mul u v =>
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
      let wu := wMap.getD u (fun _ => 0)
      let wv := wMap.getD v (fun _ => 0)
      obtain ⟨extM, heqM, hlenM, hvalM, hdegM, hevM⟩ :=
        emitTruncMulHomog_spec d wu wv outGs hval
          (fun j => ⟨(hinv u hgval.1.1 j).1, (hinv u hgval.1.1 j).2.1⟩)
          (fun j => ⟨(hinv v hgval.1.2 j).1, (hinv v hgval.1.2 j).2.1⟩)
      set resM := emitTruncMulHomog d wu wv outGs
      have hinv1 : ∀ i < (accVals ++ [accVals.getD u 0 * accVals.getD v 0]).length,
          ∀ k : Fin (d + 1),
            (wMap ++ [resM.2]).getD i (fun _ => 0) k < resM.1.length ∧
            (evalHomogDegs [] resM.1).getD ((wMap ++ [resM.2]).getD i (fun _ => 0) k) 0 = k.val ∧
            (evalHomogGates MvPolynomial.C MvPolynomial.X [] resM.1).getD
                ((wMap ++ [resM.2]).getD i (fun _ => 0) k) 0 =
              homogComp k.val ((accVals ++ [accVals.getD u 0 * accVals.getD v 0]).getD i 0) := by
        intro i hi k
        by_cases hlt : i < accVals.length
        · rw [getD_append_left_local wMap _ i _ (by omega),
            getD_append_left_local accVals _ i _ hlt]
          have hi₀ := hinv i hlt k
          refine ⟨by rw [heqM, List.length_append]; omega, ?_, ?_⟩
          · rw [heqM, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
              simp [evalHomogDegs_length]; exact hi₀.1)]
            exact hi₀.2.1
          · rw [heqM, evalHomogGates_append, evalHomogGates_prefix_getD _ _ _ _ (by
              simp [evalHomogGates_length]; exact hi₀.1)]
            exact hi₀.2.2
        · have hieq : i = accVals.length := by simp at hi; omega
          subst hieq
          rw [getD_append_right_local wMap _ _ _ (by omega), hwLen, Nat.sub_self,
            getD_append_right_local accVals _ _ _ le_rfl, Nat.sub_self]
          simp only [List.getD_cons_zero]
          refine ⟨(hdegM k).1, (hdegM k).2, ?_⟩
          rw [hevM k, homogComp_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_le : a ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hmin1 : min a d = a := Nat.min_eq_left (by omega)
          have hmin2 : min (k.val - a) d = k.val - a := Nat.min_eq_left (by omega)
          rw [(hinv u hgval.1.1 _).2.2, (hinv v hgval.1.2 _).2.2]
          simp [hmin1, hmin2]
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hinvT⟩ :=
        homogenizeArithGates_spec d gs resM.1 (wMap ++ [resM.2])
          (accVals ++ [accVals.getD u 0 * accVals.getD v 0])
          (by simp [hwLen]) hvalM hinv1 (by simpa [List.length_append] using hgval.2)
      refine ⟨extM ++ extT, ?_, ?_, hvalT, hwlenT, hinvT⟩
      · change (homogenizeArithGates d gs resM.1 (wMap ++ [resM.2])).1 = _
        rw [heqT, heqM, List.append_assoc]
      · simp only [List.length_append, hlenM, List.length_cons]
        nlinarith

/-- **Strassen Homogenization Theorem (`strassen_homogenization`):**
Over every commutative ring `[CommRing R]`, every well-formed division-free arithmetic circuit
`C : ArithCircuit R n` of size `s` and degree bound `d` compiles into a well-formed multi-output
syntactically homogeneous circuit `H := homogenizeArithCircuit d C` such that:
1. `H.WellFormed = true` (every wire computes a homogeneous polynomial of its tracked degree),
2. `H.size ≤ (d + 1)^2 * C.size` (exact constant `1`!),
3. Every output `k : Fin (d + 1)` computes `homogComp k.val C.toMvPoly` identically in
   `MvPolynomial (Fin n) R`. -/
theorem strassen_homogenization {R : Type*} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (d : Nat) (hWF : C.WellFormed = true) :
    let H := homogenizeArithCircuit d C
    H.WellFormed = true ∧
    H.size ≤ (d + 1) ^ 2 * C.size ∧
    (∀ i < H.size,
      ((evalHomogGates MvPolynomial.C MvPolynomial.X [] H.gates).getD i 0).IsHomogeneous
        ((evalHomogDegs [] H.gates).getD i 0)) ∧
    (∀ k : Fin (d + 1), H.evalOut k = homogComp k.val C.toMvPoly) := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨ext, heq, hlen, hval, _, hinv⟩ :=
    homogenizeArithGates_spec d C.gates [] [] [] rfl rfl (fun _ h => nomatch h) hWF.1
  set H := homogenizeArithCircuit d C
  have hgs : H.gates = ext := by simpa [H, homogenizeArithCircuit] using heq
  have hFinalLen : (evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates).length =
      C.gates.length := by simp [evalArithGates_length]
  have hOutInv : ∀ k : Fin (d + 1),
      H.outs k < H.gates.length ∧
      (evalHomogDegs [] H.gates).getD (H.outs k) 0 = k.val ∧
      H.evalOut k = homogComp k.val C.toMvPoly := fun k => by
    exact hinv C.out (by rw [hFinalLen]; exact hWF.2) k
  have hHWF : H.WellFormed = true := by
    simp only [HomogMultiCircuit.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, true_implies, decide_eq_true_eq]
    exact ⟨hval, fun k => ⟨(hOutInv k).1, (hOutInv k).2.1⟩⟩
  refine ⟨hHWF, by simpa [HomogMultiCircuit.size, ArithCircuit.size, hgs] using hlen,
    (H.wire_isHomogeneous hHWF).1, fun k => (hOutInv k).2.2⟩

/-- Emit a left-linear sum of arbitrary-degree `ArithGate` wires `ws` (using `ws.length - 1`
gates when `ws ≠ []`, or `1` constant-zero gate when `ws = []`). -/
def emitArithSum {R : Type*} [Zero R] {n : Nat} :
    List (ArithGate R n) → List Nat → List (ArithGate R n) × Nat
  | gs, [] => (gs ++ [.const 0], gs.length)
  | gs, [w] => (gs, w)
  | gs, w :: ws =>
    let (gs₁, rest) := emitArithSum gs ws
    (gs₁ ++ [.add w rest], gs₁.length)

/-- Full specification of `emitArithSum`: exact gate count, validity, and polynomial sum. -/
theorem emitArithSum_spec {R : Type*} [CommRing R] {n : Nat}
    (gs : List (ArithGate R n)) (ws : List Nat)
    (hvalid : arithGatesValid 0 gs = true) (hws : ∀ w ∈ ws, w < gs.length) :
    ∃ ext : List (ArithGate R n),
      (emitArithSum gs ws).1 = gs ++ ext ∧
      (ws ≠ [] → ext.length = ws.length - 1) ∧
      arithGatesValid 0 (emitArithSum gs ws).1 = true ∧
      (emitArithSum gs ws).2 < (emitArithSum gs ws).1.length ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] (emitArithSum gs ws).1).getD
          (emitArithSum gs ws).2 0 =
        (ws.map fun w =>
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0).sum := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨[.const 0], rfl, fun h => absurd rfl h, ?_, by simp [emitArithSum], ?_⟩
    · simp [emitArithSum, arithGatesValid_append, hvalid, arithGatesValid, ArithGate.valid]
    · simp only [emitArithSum, evalArithGates_append, evalArithGates, evalArithGate]
      have hlen : (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).length = gs.length := by
        simp [evalArithGates_length]
      rw [getD_append_right_local _ _ _ 0 (by omega), hlen, Nat.sub_self]; simp
  | cons w ws ih =>
    cases ws with
    | nil =>
      refine ⟨[], by simp [emitArithSum], fun _ => rfl, by simpa [emitArithSum] using hvalid,
        hws w List.mem_cons_self, by simp [emitArithSum]⟩
    | cons w₂ ws₂ =>
      have hw := hws w List.mem_cons_self
      obtain ⟨ext₁, heq₁, hne₁, hval₁, hout₁, hev₁⟩ :=
        ih gs hvalid (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      set res₁ := emitArithSum gs (w₂ :: ws₂)
      have hlen₁ : ext₁.length = ws₂.length := by simpa using hne₁ (by simp)
      have hw_lt₁ : w < res₁.1.length := by rw [heq₁, List.length_append]; omega
      have hvals₁_len : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).length =
          res₁.1.length := by simp [evalArithGates_length]
      have hw_ev₁ : (evalArithGates MvPolynomial.C MvPolynomial.X [] res₁.1).getD w 0 =
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD w 0 := by
        rw [heq₁, evalArithGates_append, evalArithGates_prefix_getD _ _ _ _ (by
          simp [evalArithGates_length]; exact hw)]
      refine ⟨ext₁ ++ [.add w res₁.2], by simp [emitArithSum, res₁, heq₁, List.append_assoc],
        fun _ => by simp [hlen₁], ?_, by simp [emitArithSum], ?_⟩
      · change arithGatesValid 0 (res₁.1 ++ [.add w res₁.2]) = true
        rw [arithGatesValid_append, hval₁, Bool.true_and]
        simp [arithGatesValid, ArithGate.valid, hw_lt₁, hout₁]
      · change (evalArithGates MvPolynomial.C MvPolynomial.X []
            (res₁.1 ++ [.add w res₁.2])).getD res₁.1.length 0 = _
        rw [evalArithGates_append]
        simp only [evalArithGates, evalArithGate]
        rw [getD_append_right_local _ _ _ 0 (by omega), hvals₁_len, Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [hw_ev₁, hev₁]
        simp only [List.map_cons, List.sum_cons]

/-- Sum all `m` outputs of a `HomogMultiCircuit` into a single-output division-free
`ArithCircuit`. -/
def HomogMultiCircuit.sumOutputsToArith {R : Type*} [Zero R] {n m : Nat}
    (H : HomogMultiCircuit R n m) : ArithCircuit R n :=
  let baseGs := H.gates.map HomogGate.toArithGate
  let outWires := List.ofFn H.outs
  let (gsFinal, outIdx) := emitArithSum baseGs outWires
  ⟨gsFinal, outIdx⟩

/-- Correctness and size bound for `HomogMultiCircuit.sumOutputsToArith`. -/
theorem HomogMultiCircuit.sumOutputsToArith_spec {R : Type*} [CommRing R] {n d : Nat}
    (H : HomogMultiCircuit R n (d + 1)) (hWF : H.WellFormed = true) :
    H.sumOutputsToArith.WellFormed = true ∧
    H.sumOutputsToArith.size = H.size + d ∧
    H.sumOutputsToArith.toMvPoly = ∑ k : Fin (d + 1), H.evalOut k := by
  simp only [HomogMultiCircuit.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at hWF
  obtain ⟨haval, haev⟩ := homogGatesToArithGates_spec H.gates [] [] rfl hWF.1
  let baseGs := H.gates.map HomogGate.toArithGate
  let outWires := List.ofFn H.outs
  have how : ∀ w ∈ outWires, w < baseGs.length := by
    intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hw
    simpa [baseGs] using (hWF.2 k).1
  obtain ⟨ext, heq, hne, hvalS, houtS, hevS⟩ := emitArithSum_spec baseGs outWires haval how
  have hextLen : ext.length = d := by simpa [outWires] using hne (by simp [outWires])
  refine ⟨?_, ?_, ?_⟩
  · simp only [HomogMultiCircuit.sumOutputsToArith, ArithCircuit.WellFormed, Bool.and_eq_true]
    exact ⟨hvalS, decide_eq_true houtS⟩
  · dsimp only [HomogMultiCircuit.sumOutputsToArith, ArithCircuit.size, HomogMultiCircuit.size]
    change (emitArithSum baseGs outWires).1.length = H.gates.length + d
    rw [heq, List.length_append, hextLen]
    simp [baseGs]
  · unfold HomogMultiCircuit.sumOutputsToArith ArithCircuit.toMvPoly ArithCircuit.evalRing
    dsimp only
    rw [hevS]
    have hmap : outWires.map (fun w =>
        (evalArithGates MvPolynomial.C MvPolynomial.X [] baseGs).getD w 0) =
        List.ofFn H.evalOut := by
      apply List.ext_getElem
      · simp [outWires]
      · intro idx h1 h2
        have hidx : idx < d + 1 := by simpa [outWires] using h1
        simp only [outWires, List.getElem_map, List.getElem_ofFn, baseGs, haev,
          HomogMultiCircuit.evalOut]
    rw [hmap, List.sum_ofFn]

/-- **Single-Output Strassen Homogenization Corollary (`strassen_homogenization_sum`):**
Any well-formed `C : ArithCircuit R n` computing a polynomial of `totalDegree ≤ d` compiles
via homogeneous components into a division-free `ArithCircuit` computing `C.toMvPoly`
identically in at most `(d + 1)^2 * C.size + d` gates. -/
theorem strassen_homogenization_sum {R : Type*} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (d : Nat) (hWF : C.WellFormed = true)
    (hdeg : C.toMvPoly.totalDegree ≤ d) :
    let C' := (homogenizeArithCircuit d C).sumOutputsToArith
    C'.WellFormed = true ∧
    C'.size ≤ (d + 1) ^ 2 * C.size + d ∧
    C'.toMvPoly = C.toMvPoly := by
  obtain ⟨hHWF, hHsize, _, hHout⟩ := strassen_homogenization C d hWF
  obtain ⟨hWF', hSize', hPoly'⟩ :=
    (homogenizeArithCircuit d C).sumOutputsToArith_spec hHWF
  refine ⟨hWF', by omega, ?_⟩
  rw [hPoly']
  simp_rw [hHout]
  exact sum_homogComp_fin_eq hdeg

end PNP.StrassenHomogenizationCore
