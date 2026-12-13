/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AFSSV16InterleavingAndReadKPIT
import PNP.ACDM20InverseLinearABPRITCore
import PNP.NonCommutativeFormulaAndABPCore
import PNP.ROABPAndEvalDimensionCore

/-!
# Invertible Matrix Image for Non-Commutative ABPs (`ACDM20` Lemma 14 & Theorem 2)

This module formalizes Section 4.1 (`Lemma 14` inlined and `Theorem 2`) of V. Arvind, Abhranil
Chatterjee, Rajit Datta, and Partha Mukhopadhyay, *"A Special Case of Rational Identity Testing
and the Brešar-Klep Theorem"* (*MFCS 2020*, LIPIcs Vol. 170, pp. 10:1–10:14,
`https://doi.org/10.4230/LIPIcs.MFCS.2020.10`), anchored on `AFSSV16InterleavingAndReadKPIT`
(`ggRoabpHittingSet` / `gg20_roabp_hitting_set_spec`):

1. **General Layered ABPs & Inlined `Lemma 14` (`LayeredNCABP`, `homogSliceABP`, `cyclicShiftABP`):**
   - `homogSliceABP A d` extracts the exact degree-`d` homogeneous component `homogComp d f` of a
     depth-`L`, width-`W` non-commutative ABP in homogeneous width `(L + 1) * W`.
   - `cyclicShiftABP hd B k` (`k : Fin d`) shifts a degree-`d` width-`W` homogeneous ABP into
     width `W * W`, matching the `(d + 1 - j) mod d` cyclic-shift convention (0-indexed `r : Fin d`
     maps to `shiftIdx r = ⟨(d - r.val) % d, ...⟩`).
2. **Set-Multilinear `ROABP` Construction & Block-Cyclic Substitution (`Eq. (1)`, `cycleDiagMat`):**
   - Each shifted slice compiles into a shared-order `ROABP F (d * n) (2 * W_s)` (`maxLayerLen ≤ 2`),
     whose `d`-fold Kronecker product via `ROABP.mul` has width `(2 * W_s) ^ d` and
     `maxLayerLen ≤ 2 * d + 1`.
   - Evaluating at `cycleDiagMat a` yields a diagonal `d × d` matrix whose `(r, r)` entry equals
     `SM(f_d^{σ_{shiftIdx r}})(a)`, so `det(f_d(cycleDiagMat a)) = ∏_k SM(f_d^{σ_k})(a)`.
3. **Lagrange Curve, Homogeneous Scaling, & Deterministic `Theorem 2` (`acdm20_thm2_invertible_image`):**
   - Interpolates `H := ggRoabpHittingSet (d * n) W_prod (2 * d) BasePts` along a Lagrange curve
     `L_curve` of degree `≤ |H| - 1` (`det(f_d(cycleDiagMat (L_curve z)))` has degree
     `≤ d ^ 2 * (|H| - 1)`), extracts `f_d` from potentially inhomogeneous `f` via `t • M_i`
     (`det(f(t • M))` has degree `d ^ 2` with `t^{d^2}` coefficient `det(f_d(M))`), and constructs
     an explicit `d × d` tuple `M` over any field satisfying
     `|F| ≥ max(|H|, d ^ 2 + 1, ggMaxDeg + 1, d ^ 2 * (|H| - 1) + 1)` with `IsUnit (evalNCPolyAlg M f)`.
   - Handles `d = 0` (`acdm20_thm2_deg_zero`) explicitly alongside the `1 ≤ d` theorem.
-/

set_option autoImplicit false

namespace PNP.ACDM20InvertibleImageTheorem

open scoped BigOperators Matrix Polynomial
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.NonCommutativeFormulaAndABP
open PNP.ROABPAndEvalDimension

private lemma mulAddFinLt {p k n : Nat} (hp : p < k) (i : Fin n) : p * n + i.val < k * n :=
  calc p * n + i.val < p * n + n := Nat.add_lt_add_left i.isLt _
    _ = (p + 1) * n := (Nat.succ_mul p n).symm
    _ ≤ k * n := Nat.mul_le_mul_right n hp

section HomogeneousAndLayeredABP

/-- Embed a fixed-length tuple `w : Fin d → Fin n` into `NCMonomial n` (`FreeMonoid (Fin n)`). -/
def freeMonoidOfFn {n d : Nat} (w : Fin d → Fin n) : NCMonomial n :=
  FreeMonoid.ofList (List.ofFn w)

/-- Word length of `freeMonoidOfFn w` is `d`. -/
@[simp] lemma length_freeMonoidOfFn {n d : Nat} (w : Fin d → Fin n) :
    (freeMonoidOfFn w).length = d := by
  change (FreeMonoid.toList (freeMonoidOfFn w)).length = d
  simp [freeMonoidOfFn]

/-- `freeMonoidOfFn` is injective on `Fin d → Fin n`. -/
lemma freeMonoidOfFn_injective {n d : Nat} :
    Function.Injective (freeMonoidOfFn (n := n) (d := d)) := by
  intro u v huv
  have hlist : List.ofFn u = List.ofFn v := by
    simpa [freeMonoidOfFn] using congrArg FreeMonoid.toList huv
  ext j
  have h := congrArg (fun xs : List (Fin n) => xs[j.val]?) hlist
  simp only [List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.some.injEq] at h
  exact congrArg Fin.val h

/-- Every monomial of length `d` arises as `freeMonoidOfFn w`. -/
lemma exists_freeMonoidOfFn_of_length {n d : Nat} {m : NCMonomial n} (hm : m.length = d) :
    ∃ w : Fin d → Fin n, freeMonoidOfFn w = m := by
  have hlen : m.toList.length = d := hm
  refine ⟨fun j => m.toList[j.val]'(hlen ▸ j.isLt), ?_⟩
  apply FreeMonoid.toList.injective
  rw [freeMonoidOfFn, FreeMonoid.toList_ofList]
  exact List.ext_getElem (by simp [hlen]) fun i hi _ => by simp

/-- Appending letter `i` via `Fin.snoc` right-multiplies `freeMonoidOfFn` by `FreeMonoid.of i`. -/
lemma freeMonoidOfFn_snoc {n t : Nat} (w : Fin t → Fin n) (i : Fin n) :
    freeMonoidOfFn (Fin.snoc w i) = freeMonoidOfFn w * FreeMonoid.of i := by
  apply FreeMonoid.toList.injective
  simp only [freeMonoidOfFn, FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of]
  refine List.ext_getElem (by simp) fun q hq _ => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · simp [Fin.snoc, h]
  · have hqt : q = t := by simp only [List.length_ofFn] at hq; omega
    subst hqt; simp [Fin.snoc]

/-- Degree-`d` homogeneous component of a non-commutative polynomial `p : NCPoly F n`. -/
noncomputable def homogComp {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (p : NCPoly F n) : NCPoly F n :=
  ∑ w ∈ p.coeff.support, if w.length = d then MonoidAlgebra.single w (p.coeff w) else 0

/-- Coefficient characterization of the degree-`d` homogeneous component `homogComp d p`. -/
@[simp] theorem coeff_homogComp {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (p : NCPoly F n) (w : NCMonomial n) :
    (homogComp d p).coeff w = if w.length = d then p.coeff w else 0 := by
  simp only [homogComp, coeff_finset_sum]
  by_cases hw : w.length = d
  · simp only [hw, ↓reduceIte]
    by_cases hmem : w ∈ p.coeff.support
    · rw [Finset.sum_eq_single w]
      · simp [hw]
      · intro w' _ hne; split_ifs <;> simp [hne]
      · intro h; exact absurd hmem h
    · have hc0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun w' hw' => ?_
      have hne : w' ≠ w := fun h => hmem (h ▸ hw')
      split_ifs <;> simp [hne]
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun w' _ => ?_
    split_ifs with hlen
    · have hne : w' ≠ w := fun h => hw (h ▸ hlen)
      simp [hne]
    · rfl

/-- Any polynomial of word length `≤ D` equals the sum of its homogeneous parts `0..D`. -/
theorem sum_homogComp_eq {F : Type*} [CommRing F] {n : Nat}
    (D : Nat) (p : NCPoly F n) (hdeg : ∀ w : NCMonomial n, D < w.length → p.coeff w = 0) :
    ∑ d ∈ Finset.range (D + 1), homogComp d p = p := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext w
  change (∑ d ∈ Finset.range (D + 1), homogComp d p).coeff w = p.coeff w
  rw [coeff_finset_sum]
  by_cases hle : w.length ≤ D
  · rw [Finset.sum_eq_single w.length]
    · simp
    · intro d _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h
  · rw [hdeg w (Nat.lt_of_not_ge hle)]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hne : w.length ≠ d := by have := Finset.mem_range.mp hd; omega
    simp [hne]

/-- Finite-support expansion of `evalNCPolyAlg v p`. -/
lemma evalNCPolyAlg_eq_sum_support {F A : Type*} [CommRing F] [Semiring A] [Algebra F A]
    {n : Nat} (v : Fin n → A) (p : NCPoly F n) :
    evalNCPolyAlg v p =
      ∑ w ∈ p.coeff.support, algebraMap F A (p.coeff w) * FreeMonoid.lift v w := by
  rw [evalNCPolyAlg, MonoidAlgebra.lift_apply']
  rfl

/-- Embed an affine linear form `L : AffineLF F n` as a degree-`≤ 1` element of `NCPoly F n`. -/
noncomputable def affineLFToNCPoly {F : Type*} [CommRing F] {n : Nat}
    (L : PNP.ACDM20InverseLinearABPRITCore.AffineLF F n) : NCPoly F n :=
  ncC L.const + ∑ i : Fin n, ncC (L.coeff i) * ncX i

/-- Evaluation of `affineLFToNCPoly L` agrees with `L.evalAlg M`. -/
lemma evalNCPolyAlg_affineLFToNCPoly {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : Nat} (M : Fin n → A) (L : PNP.ACDM20InverseLinearABPRITCore.AffineLF F n) :
    evalNCPolyAlg M (affineLFToNCPoly L) = L.evalAlg M := by
  simp only [affineLFToNCPoly, PNP.ACDM20InverseLinearABPRITCore.AffineLF.evalAlg,
    map_add, map_sum, map_mul, evalNCPolyAlg_ncC, evalNCPolyAlg_ncX]

private lemma coeff_mul_affineLFToNCPoly_one {F : Type*} [CommRing F] {n : Nat}
    (p : NCPoly F n) (L : PNP.ACDM20InverseLinearABPRITCore.AffineLF F n) :
    (p * affineLFToNCPoly L).coeff 1 = p.coeff 1 * L.const := by
  simp only [affineLFToNCPoly, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ncC_eq_single]
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul 1 (fun _ _ => by simp)]
  have hrest : (p * ∑ i : Fin n, MonoidAlgebra.single (1 : NCMonomial n) (L.coeff i) * ncX i).coeff 1 = 0 := by
    rw [Finset.mul_sum, coeff_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d' hd' => by
      have hl := congrArg FreeMonoid.length hd'
      change (d'.toList ++ [i]).length = 0 at hl; simp at hl
  rw [hrest, add_zero]

private lemma coeff_mul_affineLFToNCPoly_snoc {F : Type*} [CommRing F] {n : Nat}
    (p : NCPoly F n) (L : PNP.ACDM20InverseLinearABPRITCore.AffineLF F n)
    (w : NCMonomial n) (i : Fin n) :
    (p * affineLFToNCPoly L).coeff (w * FreeMonoid.of i) =
      p.coeff (w * FreeMonoid.of i) * L.const + p.coeff w * L.coeff i := by
  simp only [affineLFToNCPoly, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ncC_eq_single]
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (w * FreeMonoid.of i) (fun _ _ => by simp)]
  congr 1
  rw [Finset.mul_sum, coeff_finset_sum, Finset.sum_eq_single i]
  · rw [ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    exact MonoidAlgebra.coeff_mul_single_eq_coeff_mul w fun _ _ => mul_left_inj (FreeMonoid.of i)
  · intro j _ hne
    rw [ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    refine MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d' hd' => ?_
    have hlast := congrArg (fun x : NCMonomial n => x.toList.getLast?) hd'
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.getLast?_append_of_ne_nil _
      (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at hlast
    exact hne hlast
  · intro h; exact absurd (Finset.mem_univ i) h

/-- General (possibly non-homogeneous) layered non-commutative ABP of depth `L` and width `W`
whose edges carry affine linear forms `AffineLF F n`. -/
structure LayeredNCABP (F : Type*) (n L W : Nat) where
  -- Initial vector at layer `0`.
  startVec : Fin W → F
  -- Edge matrix of affine linear forms between layers `k` and `k + 1`.
  edgeForm : Fin L → Fin W → Fin W → PNP.ACDM20InverseLinearABPRITCore.AffineLF F n
  -- Final acceptance vector at layer `L`.
  acceptVec : Fin W → F

namespace LayeredNCABP

/-- Formal polynomial vector at layer `k ≤ L` of a `LayeredNCABP`. -/
noncomputable def stateFormal {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) : (k : Nat) → k ≤ L → (Fin W → NCPoly F n)
  | 0, _ => fun v => ncC (A.startVec v)
  | k + 1, hk =>
    let prev := A.stateFormal k (Nat.le_of_succ_le hk)
    fun v => ∑ u : Fin W, prev u * affineLFToNCPoly (A.edgeForm ⟨k, hk⟩ u v)

/-- Formal non-commutative polynomial computed by a `LayeredNCABP`. -/
noncomputable def evalFormal {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) : NCPoly F n :=
  ∑ v : Fin W, A.stateFormal L le_rfl v * ncC (A.acceptVec v)

/-- Algebraic state propagation at layer `k ≤ L`. -/
def stateAlg {F S : Type*} [CommRing F] [Ring S] [Algebra F S] {n L W : Nat}
    (A : LayeredNCABP F n L W) (M : Fin n → S) : (k : Nat) → k ≤ L → (Fin W → S)
  | 0, _ => fun v => algebraMap F S (A.startVec v)
  | k + 1, hk =>
    let prev := A.stateAlg M k (Nat.le_of_succ_le hk)
    fun v => ∑ u : Fin W, prev u * (A.edgeForm ⟨k, hk⟩ u v).evalAlg M

/-- Matrix-algebra evaluation of a `LayeredNCABP` at `M : Fin n → S`. -/
def evalAlg {F S : Type*} [CommRing F] [Ring S] [Algebra F S] {n L W : Nat}
    (A : LayeredNCABP F n L W) (M : Fin n → S) : S :=
  ∑ v : Fin W, A.stateAlg M L le_rfl v * algebraMap F S (A.acceptVec v)

/-- Evaluating `A.evalFormal` in any `F`-algebra agrees with `A.evalAlg`. -/
@[simp] theorem evalNCPolyAlg_evalFormal {F S : Type*} [CommRing F] [Ring S] [Algebra F S]
    {n L W : Nat} (A : LayeredNCABP F n L W) (M : Fin n → S) :
    evalNCPolyAlg M A.evalFormal = A.evalAlg M := by
  have hst : ∀ (k : Nat) (hk : k ≤ L) (v : Fin W),
      evalNCPolyAlg M (A.stateFormal k hk v) = A.stateAlg M k hk v := by
    intro k; induction k with
    | zero => intro hk v; simp [stateFormal, stateAlg]
    | succ k ih =>
      intro hk v
      simp only [stateFormal, stateAlg, map_sum, map_mul, evalNCPolyAlg_affineLFToNCPoly]
      exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (ih (Nat.le_of_succ_le hk) u)
  simp only [evalFormal, evalAlg, map_sum, map_mul, evalNCPolyAlg_ncC]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * _) (hst L le_rfl v)

/-- Degree upper bound: every monomial in `A.evalFormal` has length `≤ L`. -/
theorem coeff_evalFormal_eq_zero_of_lt {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (w : NCMonomial n) (hw : L < w.length) :
    A.evalFormal.coeff w = 0 := by
  have hst : ∀ (k : Nat) (hk : k ≤ L) (v : Fin W) (m : NCMonomial n),
      k < m.length → (A.stateFormal k hk v).coeff m = 0 := by
    intro k; induction k with
    | zero =>
      intro hk v m hm
      simp only [stateFormal, ncC_eq_single, coeff_single_apply]
      split_ifs with heq; exfalso; subst heq; simp at hm; rfl
    | succ k ih =>
      intro hk v m hm
      simp only [stateFormal, coeff_finset_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [affineLFToNCPoly, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ncC_eq_single]
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul m (fun _ _ => by simp),
        ih (Nat.le_of_succ_le hk) u m (by omega), zero_mul, zero_add]
      rw [Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
      by_cases hlen : ∃ u' : NCMonomial n, m = u' * FreeMonoid.of i
      · rcases hlen with ⟨u', rfl⟩
        have hu' : k < u'.length := by
          have hl : (u' * FreeMonoid.of i).length = u'.length + 1 := by
            change (u'.toList ++ [i]).length = u'.toList.length + 1; simp
          omega
        rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul u' (fun _ _ => mul_left_inj (FreeMonoid.of i)),
          ih (Nat.le_of_succ_le hk) u u' hu', zero_mul]
      · exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d' hd' => hlen ⟨d', hd'.symm⟩
  simp only [evalFormal, coeff_finset_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ncC_eq_single, MonoidAlgebra.coeff_mul_single_eq_coeff_mul w (fun _ _ => by simp),
    hst L le_rfl v w hw, zero_mul]

/-- Constant-part transition matrix of layer `k : Fin L`. -/
def constStepMat {F : Type*} {n L W : Nat} (A : LayeredNCABP F n L W) (k : Fin L) :
    Matrix (Fin W) (Fin W) F :=
  Matrix.of fun u v => (A.edgeForm k u v).const

private def constSegMatAux {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (a : Nat) : Nat → Matrix (Fin W) (Fin W) F
  | 0 => 1
  | m + 1 =>
    constSegMatAux A a m * (if h : a + m < L then A.constStepMat ⟨a + m, h⟩ else 1)

/-- Constant-only matrix product from layer `a` to layer `b` (`0` when `b < a` or `L < b`). -/
def constSegMat {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (a b : Nat) : Matrix (Fin W) (Fin W) F :=
  if a ≤ b ∧ b ≤ L then constSegMatAux A a (b - a) else 0

/-- Constant-edge segment `A.constSegMat a a` is the identity matrix `1`. -/
@[simp] lemma constSegMat_self {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) {a : Nat} (ha : a ≤ L) :
    A.constSegMat a a = 1 := by
  simp [constSegMat, ha, constSegMatAux]

/-- Right-extension recurrence for `A.constSegMat a (b + 1)`. -/
lemma constSegMat_succ {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) {a b : Nat} (hab : a ≤ b) (hb : b < L) :
    A.constSegMat a (b + 1) = A.constSegMat a b * A.constStepMat ⟨b, hb⟩ := by
  have h1 : a ≤ b ∧ b ≤ L := ⟨hab, hb.le⟩
  have h2 : a ≤ b + 1 ∧ b + 1 ≤ L := ⟨by omega, hb⟩
  simp only [constSegMat, h1, h2, Nat.sub_add_comm hab, constSegMatAux]
  have hlt : a + (b - a) < L := by omega
  have hidx : (⟨a + (b - a), hlt⟩ : Fin L) = ⟨b, hb⟩ := Fin.ext (Nat.add_sub_of_le hab)
  simp [hlt, hidx]

/-- **Inlined `Lemma 14` (Part 2 — Homogenization of `LayeredNCABP`):**
Extracts the degree-`d` homogeneous component `homogComp d A.evalFormal` into a width-`(L + 1) * W`
homogeneous ABP `HomogNCABP F n d ((L + 1) * W)`. -/
private def homogSliceEdge {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (l₁ l₂ : Fin (L + 1)) (u v : Fin W) (i : Fin n) : F :=
  if h : l₁.val < l₂.val then
    let j : Fin L := ⟨l₂.val - 1, by omega⟩
    ∑ r : Fin W, A.constSegMat l₁.val j.val u r * (A.edgeForm j r v).coeff i
  else 0

/-- Homogenized `HomogNCABP` extracting the degree-`d` component of `A : LayeredNCABP F n L W`. -/
def homogSliceABP {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) : HomogNCABP F n d ((L + 1) * W) where
  startVec p :=
    let lu := finProdFinEquiv.symm p
    if lu.1.val = 0 then A.startVec lu.2 else 0
  layerWeight _ i p q :=
    let lu := finProdFinEquiv.symm p
    let lv := finProdFinEquiv.symm q
    homogSliceEdge A lu.1 lv.1 lu.2 lv.2 i
  acceptVec p :=
    let lu := finProdFinEquiv.symm p
    Matrix.mulVec (A.constSegMat lu.1.val L) A.acceptVec lu.2

private lemma homogSlice_startVec {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (l : Fin (L + 1)) (u : Fin W) :
    (A.homogSliceABP d).startVec (finProdFinEquiv (l, u)) =
      if l.val = 0 then A.startVec u else 0 := by
  dsimp only [homogSliceABP]; rw [finProdFinEquiv.symm_apply_apply]

private lemma homogSlice_layerWeight {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (t : Fin d) (i : Fin n)
    (l₁ l₂ : Fin (L + 1)) (u v : Fin W) :
    (A.homogSliceABP d).layerWeight t i (finProdFinEquiv (l₁, u)) (finProdFinEquiv (l₂, v)) =
      if h : l₁.val < l₂.val then
        let j : Fin L := ⟨l₂.val - 1, by omega⟩
        ∑ r : Fin W, A.constSegMat l₁.val j.val u r * (A.edgeForm j r v).coeff i
      else 0 := by
  dsimp only [homogSliceABP]; rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]; rfl

private lemma homogSlice_layerWeight_succ {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (t : Fin d) (i : Fin n)
    (l₁ : Fin (L + 1)) (k : Nat) (hk : k < L) (u v : Fin W) :
    (A.homogSliceABP d).layerWeight t i (finProdFinEquiv (l₁, u))
      (finProdFinEquiv (⟨k + 1, by omega⟩, v)) =
      if l₁.val ≤ k then
        ∑ r : Fin W, A.constSegMat l₁.val k u r * (A.edgeForm ⟨k, hk⟩ r v).coeff i
      else 0 := by
  rw [homogSlice_layerWeight]
  by_cases hl : l₁.val ≤ k
  · have hlt : l₁.val < k + 1 := Nat.lt_succ_of_le hl
    simp only [hlt, ↓reduceDIte, hl, ↓reduceIte]
    rfl
  · have hnot : ¬ l₁.val < k + 1 := by omega
    simp [hnot, hl]

private lemma homogSlice_acceptVec {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (l : Fin (L + 1)) (u : Fin W) :
    (A.homogSliceABP d).acceptVec (finProdFinEquiv (l, u)) =
      Matrix.mulVec (A.constSegMat l.val L) A.acceptVec u := by
  dsimp only [homogSliceABP]; rw [finProdFinEquiv.symm_apply_apply]

/-- **Homogenization Soundness (`homogSliceABP_evalFormal`):**
`(A.homogSliceABP d).evalFormal = homogComp d A.evalFormal`. -/
theorem homogSliceABP_evalFormal {F : Type*} [CommRing F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) :
    (A.homogSliceABP d).evalFormal = homogComp d A.evalFormal := by
  let H := A.homogSliceABP d
  let prefSum (k : Nat) (hk : k ≤ L) (t : Nat) (ht : t ≤ d) (w : Fin t → Fin n) (v : Fin W) : F :=
    ∑ l : Fin (L + 1), if l.val ≤ k then
      ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
        A.constSegMat l.val k u v
    else 0
  have hlayer0 : ∀ (t : Nat) (ht : t < d) (i : Fin n) (p : Fin ((L + 1) * W)) (u : Fin W),
      H.layerWeight ⟨t, ht⟩ i p (finProdFinEquiv (0, u)) = 0 := fun t ht i p u => by
    obtain ⟨⟨l, u'⟩, rfl⟩ := finProdFinEquiv.surjective p
    dsimp only [H]
    simp only [homogSlice_layerWeight, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
  have hst0_zero : ∀ (t' : Nat) (ht : t' + 1 ≤ d) (u : Fin W),
      H.stateFormal (t' + 1) ht (finProdFinEquiv ((0 : Fin (L + 1)), u)) = 0 := fun t' ht u => by
    dsimp only [HomogNCABP.stateFormal]
    exact Finset.sum_eq_zero fun i _ => by simp [hlayer0 t' ht i _ u]
  have hpref : ∀ (k : Nat) (hk : k ≤ L) (t : Nat) (ht : t ≤ d) (w : Fin t → Fin n) (v : Fin W),
      prefSum k hk t ht w v = (A.stateFormal k hk v).coeff (freeMonoidOfFn w) := by
    intro k
    induction k with
    | zero =>
      intro hk t ht w v
      dsimp only [prefSum]
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · simp only [Fin.val_zero, le_refl, ↓reduceIte, A.constSegMat_self (Nat.zero_le L),
          Matrix.one_apply]
        cases t with
        | zero =>
          have hw1 : freeMonoidOfFn w = 1 := by simp [freeMonoidOfFn, List.ofFn_zero]
          rw [hw1]
          dsimp only [H]
          simp_rw [HomogNCABP.coeff_stateFormal_zero_one, homogSlice_startVec]
          simp [stateFormal, ncC_eq_single]
        | succ t' =>
          have hA0 : (A.stateFormal 0 hk v).coeff (freeMonoidOfFn w) = 0 := by
            simp only [stateFormal, ncC_eq_single, coeff_single_apply]
            split_ifs with heq
            · exfalso; have hl := congrArg FreeMonoid.length heq; simp at hl
            · rfl
          rw [hA0]
          exact Finset.sum_eq_zero fun u _ => by rw [hst0_zero t' ht u]; simp
      · intro l _ hne
        have : ¬ l.val ≤ 0 := fun hl => hne (Fin.ext (Nat.eq_zero_of_le_zero hl))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ 0) h
    | succ k ih =>
      intro hk t ht w v
      let lk1 : Fin (L + 1) := ⟨k + 1, by omega⟩
      have hsplitL : prefSum (k + 1) hk t ht w v =
          (∑ l : Fin (L + 1), if l.val ≤ k then
            ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
              A.constSegMat l.val (k + 1) u v else 0) +
          (∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (lk1, u))).coeff (freeMonoidOfFn w) *
            A.constSegMat (k + 1) (k + 1) u v) := by
        dsimp only [prefSum]
        have hpart : ∀ l : Fin (L + 1),
            (if l.val ≤ k + 1 then
              ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
                A.constSegMat l.val (k + 1) u v else 0) =
            (if l.val ≤ k then
              ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
                A.constSegMat l.val (k + 1) u v else 0) +
            (if l = lk1 then
              ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (lk1, u))).coeff (freeMonoidOfFn w) *
                A.constSegMat (k + 1) (k + 1) u v else 0) := by
          intro l
          by_cases hle : l.val ≤ k
          · have hneq : l ≠ lk1 := fun h => by
              have hv := congrArg Fin.val h; dsimp only [lk1] at hv; omega
            simp [hle, Nat.le_succ_of_le hle, hneq]
          · by_cases heq : l = lk1
            · subst heq; simp [lk1, hle]
            · have hnot : ¬ l.val ≤ k + 1 := fun h =>
                heq (Fin.ext (by dsimp only [lk1]; omega))
              simp [hle, heq, hnot]
        simp_rw [hpart, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single lk1]
        · simp
        · intro l _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ lk1) h
      have hterm1 : (∑ l : Fin (L + 1), if l.val ≤ k then
            ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
              A.constSegMat l.val (k + 1) u v else 0) =
          ∑ r : Fin W, (A.stateFormal k (Nat.le_of_succ_le hk) r).coeff (freeMonoidOfFn w) *
            (A.edgeForm ⟨k, hk⟩ r v).const := by
        have hrewrite : ∀ l : Fin (L + 1),
            (if l.val ≤ k then
              ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
                A.constSegMat l.val (k + 1) u v else 0) =
            ∑ r : Fin W, (if l.val ≤ k then
              ∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
                A.constSegMat l.val k u r else 0) * (A.edgeForm ⟨k, hk⟩ r v).const := by
          intro l
          split_ifs with hl
          · rw [A.constSegMat_succ hl hk]
            simp_rw [Matrix.mul_apply, constStepMat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
            ring
          · simp
        simp_rw [hrewrite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul]
        change prefSum k (Nat.le_of_succ_le hk) t ht w r * (A.edgeForm ⟨k, hk⟩ r v).const = _
        rw [ih (Nat.le_of_succ_le hk) t ht w r]
      have hterm2 : (∑ u : Fin W, (H.stateFormal t ht (finProdFinEquiv (lk1, u))).coeff
            (freeMonoidOfFn w) * A.constSegMat (k + 1) (k + 1) u v) =
          match t with
          | 0 => 0
          | t' + 1 =>
            let w' : Fin t' → Fin n := fun q => w q.castSucc
            let i : Fin n := w (Fin.last t')
            ∑ r : Fin W, (A.stateFormal k (Nat.le_of_succ_le hk) r).coeff (freeMonoidOfFn w') *
              (A.edgeForm ⟨k, hk⟩ r v).coeff i := by
        cases t with
        | zero =>
          have hw1 : freeMonoidOfFn w = 1 := by simp [freeMonoidOfFn, List.ofFn_zero]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [hw1, HomogNCABP.coeff_stateFormal_zero_one]
          have h0 : H.startVec (finProdFinEquiv (lk1, u)) = 0 := by
            dsimp only [H]; rw [homogSlice_startVec]; simp [lk1]
          rw [h0, zero_mul]
        | succ t' =>
          dsimp only
          let w' : Fin t' → Fin n := fun q => w q.castSucc
          let i : Fin n := w (Fin.last t')
          have hw_snoc : freeMonoidOfFn w = freeMonoidOfFn w' * FreeMonoid.of i := by
            have heq : w = Fin.snoc w' i := by
              funext q; refine Fin.lastCases ?_ ?_ q <;> simp [w', i]
            rw [heq, freeMonoidOfFn_snoc]
          rw [A.constSegMat_self hk]
          simp_rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ v]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [hw_snoc,
            HomogNCABP.coeff_stateFormal_mul_of H t' ht (freeMonoidOfFn w') i (finProdFinEquiv (lk1, v))]
          simp only [HomogNCABP.stepRow]
          rw [← finProdFinEquiv.sum_comp]
          simp_rw [Fintype.sum_prod_type]
          have hwt : ∀ (l : Fin (L + 1)) (u : Fin W),
              (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                H.layerWeight ⟨t', ht⟩ i (finProdFinEquiv (l, u)) (finProdFinEquiv (lk1, v)) =
              ∑ r : Fin W, (if l.val ≤ k then
                (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                  A.constSegMat l.val k u r else 0) * (A.edgeForm ⟨k, hk⟩ r v).coeff i := by
            intro l u
            dsimp only [H, lk1]
            rw [homogSlice_layerWeight_succ A d ⟨t', ht⟩ i l k hk u v]
            by_cases hl : l.val ≤ k
            · simp only [hl, ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
            · simp [hl]
          simp_rw [hwt]
          have hswap1 : (∑ l : Fin (L + 1), ∑ u : Fin W, ∑ r : Fin W,
              (if l.val ≤ k then
                (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                  A.constSegMat l.val k u r else 0) * (A.edgeForm ⟨k, hk⟩ r v).coeff i) =
              ∑ r : Fin W, ∑ l : Fin (L + 1), ∑ u : Fin W,
                (if l.val ≤ k then
                  (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                    A.constSegMat l.val k u r else 0) * (A.edgeForm ⟨k, hk⟩ r v).coeff i := by
            calc _ = ∑ l : Fin (L + 1), ∑ r : Fin W, ∑ u : Fin W,
                  (if l.val ≤ k then
                    (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                      A.constSegMat l.val k u r else 0) * (A.edgeForm ⟨k, hk⟩ r v).coeff i :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [← Finset.sum_mul]
          have hpf : (∑ l : Fin (L + 1), ∑ u : Fin W, if l.val ≤ k then
              (H.stateFormal t' (Nat.le_of_succ_le ht) (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w') *
                A.constSegMat l.val k u r else 0) =
              prefSum k (Nat.le_of_succ_le hk) t' (Nat.le_of_succ_le ht) w' r := by
            dsimp only [prefSum]
            exact Finset.sum_congr rfl fun l _ => by by_cases hl : l.val ≤ k <;> simp [hl]
          rw [hpf, ih (Nat.le_of_succ_le hk) t' (Nat.le_of_succ_le ht) w' r]
      rw [hsplitL, hterm1, hterm2]
      dsimp only [stateFormal]
      rw [coeff_finset_sum]
      cases t with
      | zero =>
        have hw1 : freeMonoidOfFn w = 1 := by simp [freeMonoidOfFn, List.ofFn_zero]
        rw [hw1, add_zero]
        exact Finset.sum_congr rfl fun r _ => (coeff_mul_affineLFToNCPoly_one _ _).symm
      | succ t' =>
        let w' : Fin t' → Fin n := fun q => w q.castSucc
        let i : Fin n := w (Fin.last t')
        have hw_snoc : freeMonoidOfFn w = freeMonoidOfFn w' * FreeMonoid.of i := by
          have heq : w = Fin.snoc w' i := by
            funext q; refine Fin.lastCases ?_ ?_ q <;> simp [w', i]
          rw [heq, freeMonoidOfFn_snoc]
        rw [hw_snoc, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => (coeff_mul_affineLFToNCPoly_snoc _ _ _ _).symm
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  change H.evalFormal.coeff m = (homogComp d A.evalFormal).coeff m
  rw [coeff_homogComp]
  by_cases hm : m.length = d
  · simp only [hm, ↓reduceIte]
    obtain ⟨w, rfl⟩ := exists_freeMonoidOfFn_of_length hm
    rw [HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec, ← finProdFinEquiv.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hacc : ∀ (l : Fin (L + 1)) (u : Fin W),
        H.acceptVec (finProdFinEquiv (l, u)) =
          ∑ v : Fin W, A.constSegMat l.val L u v * A.acceptVec v := fun l u => by
      dsimp only [H]; rw [homogSlice_acceptVec, Matrix.mulVec, dotProduct]
    simp_rw [hacc, Finset.mul_sum]
    have hsw : (∑ l : Fin (L + 1), ∑ u : Fin W, ∑ v : Fin W,
        (H.stateFormal d le_rfl (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
          (A.constSegMat l.val L u v * A.acceptVec v)) =
        ∑ v : Fin W, prefSum L le_rfl d le_rfl w v * A.acceptVec v := by
      have hl : ∀ v : Fin W,
          (∑ l : Fin (L + 1), ∑ u : Fin W,
            (H.stateFormal d le_rfl (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
              (A.constSegMat l.val L u v * A.acceptVec v)) =
          (∑ l : Fin (L + 1), if l.val ≤ L then
            ∑ u : Fin W, (H.stateFormal d le_rfl (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
              A.constSegMat l.val L u v else 0) * A.acceptVec v := fun v => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by
          have hlL : l.val ≤ L := Nat.le_of_lt_succ l.isLt
          simp only [hlL, ↓reduceIte, Finset.sum_mul, mul_assoc]
      have hcomm : (∑ v : Fin W, ∑ l : Fin (L + 1), ∑ u : Fin W,
          (H.stateFormal d le_rfl (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
            (A.constSegMat l.val L u v * A.acceptVec v)) =
          ∑ l : Fin (L + 1), ∑ u : Fin W, ∑ v : Fin W,
            (H.stateFormal d le_rfl (finProdFinEquiv (l, u))).coeff (freeMonoidOfFn w) *
              (A.constSegMat l.val L u v * A.acceptVec v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      rw [← hcomm]
      exact Finset.sum_congr rfl fun v _ => hl v
    rw [hsw]
    simp_rw [hpref L le_rfl d le_rfl w]
    simp only [evalFormal, coeff_finset_sum, ncC_eq_single]
    exact Finset.sum_congr rfl fun v _ =>
      (MonoidAlgebra.coeff_mul_single_eq_coeff_mul (freeMonoidOfFn w) fun _ _ => by simp).symm
  · simp only [hm, ↓reduceIte]
    exact H.coeff_evalFormal_eq_zero_of_length_ne m hm

end LayeredNCABP

end HomogeneousAndLayeredABP

section CyclicShiftAndLemma14

/-- Canonical cyclic shift index matching 1-indexed `(d + 1 - j) mod d`: for `0 ≤ r < d`
(`j = r + 1`), `shiftIdx r = ⟨(d - r.val) % d, ...⟩`. -/
def shiftIdx {d : Nat} (r : Fin d) : Fin d :=
  ⟨(d - r.val) % d, Nat.mod_lt _ (Fin.pos r)⟩

/-- `shiftIdx` is an involution on `Fin d`. -/
lemma shiftIdx_involutive {d : Nat} (r : Fin d) : shiftIdx (shiftIdx r) = r := by
  have hd : 0 < d := Fin.pos r
  ext
  dsimp only [shiftIdx]
  rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
  · simp [← hr0]
  · have hlt : d - r.val < d := Nat.sub_lt hd hrpos
    rw [Nat.mod_eq_of_lt hlt]
    have hlt2 : d - (d - r.val) = r.val := Nat.sub_sub_self r.isLt.le
    rw [hlt2, Nat.mod_eq_of_lt r.isLt]

/-- `shiftIdx` is bijective on `Fin d`. -/
lemma shiftIdx_bijective {d : Nat} : Function.Bijective (shiftIdx (d := d)) :=
  Function.Involutive.bijective shiftIdx_involutive

/-- Cyclic rotation of a length-`d` word `w : Fin d → Fin n` by `k : Fin d` positions:
`(cyclicShiftWord hd k w) q = w ((q + d - k) mod d)`. -/
def cyclicShiftWord {n d : Nat} (hd : 0 < d) (k : Fin d) (w : Fin d → Fin n) : Fin d → Fin n :=
  fun q => w ⟨(q.val + (d - k.val)) % d, Nat.mod_lt _ hd⟩

/-- Cyclic word rotation `cyclicShiftWord hd k` is bijective on `Fin d → Fin n`. -/
lemma cyclicShiftWord_bijective {n d : Nat} (hd : 0 < d) (k : Fin d) :
    Function.Bijective (cyclicShiftWord (n := n) hd k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cyclicShiftWord hd (shiftIdx k), ?_, ?_⟩
  · intro w; ext q
    simp only [cyclicShiftWord, shiftIdx]
    rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · have hk_eq : k = ⟨0, hd⟩ := Fin.ext hk0.symm
      subst hk_eq
      exact congrArg (fun idx => (w idx).val) (Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt]))
    · have hlt : d - k.val < d := Nat.sub_lt hd hkpos
      refine congrArg (fun idx => (w idx).val) (Fin.ext ?_)
      simp only [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self k.isLt.le]
      rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le k.isLt.le,
        Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
  · intro w; ext q
    simp only [cyclicShiftWord, shiftIdx]
    rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · have hk_eq : k = ⟨0, hd⟩ := Fin.ext hk0.symm
      subst hk_eq
      exact congrArg (fun idx => (w idx).val) (Fin.ext (by simp [Nat.mod_eq_of_lt q.isLt]))
    · have hlt : d - k.val < d := Nat.sub_lt hd hkpos
      refine congrArg (fun idx => (w idx).val) (Fin.ext ?_)
      simp only [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self k.isLt.le]
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel k.isLt.le,
        Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]

/-- Cyclically shifted homogeneous degree-`d` polynomial `f^{σ_k}` matching
`(cyclicShiftWord hd k)` on degree-`d` words. -/
noncomputable def cyclicShiftNCPoly {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (hd : 0 < d) (k : Fin d) (p : NCPoly F n) : NCPoly F n :=
  ∑ w : Fin d → Fin n, MonoidAlgebra.single (freeMonoidOfFn w)
    (p.coeff (freeMonoidOfFn (cyclicShiftWord hd k w)))

/-- Coefficient of `cyclicShiftNCPoly d hd k p` on `freeMonoidOfFn w`. -/
@[simp] lemma coeff_cyclicShiftNCPoly {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (hd : 0 < d) (k : Fin d) (p : NCPoly F n) (w : Fin d → Fin n) :
    (cyclicShiftNCPoly d hd k p).coeff (freeMonoidOfFn w) =
      p.coeff (freeMonoidOfFn (cyclicShiftWord hd k w)) := by
  rw [cyclicShiftNCPoly, coeff_finset_sum, Finset.sum_eq_single w]
  · simp
  · intro w' _ hne
    rw [coeff_single_apply]
    split_ifs with heq
    · exact absurd (freeMonoidOfFn_injective heq) hne
    · rfl
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Non-vanishing of a homogeneous degree-`d` polynomial under cyclic word shifts. -/
lemma cyclicShiftNCPoly_ne_zero {F : Type*} [CommRing F] {n : Nat}
    (d : Nat) (hd : 0 < d) (k : Fin d) {p : NCPoly F n}
    (hp_hom : homogComp d p = p) (hp_nz : p ≠ 0) :
    cyclicShiftNCPoly d hd k p ≠ 0 := by
  have hex : ∃ m : NCMonomial n, p.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    apply hp_nz; apply MonoidAlgebra.coeffEquiv.injective; ext m; exact hall m
  obtain ⟨m, hm⟩ := hex
  have hlen : m.length = d := by
    by_contra hne
    have h0 : (homogComp d p).coeff m = 0 := by simp [coeff_homogComp, hne]
    rw [hp_hom] at h0; exact hm h0
  obtain ⟨u, rfl⟩ := exists_freeMonoidOfFn_of_length hlen
  obtain ⟨w, hw⟩ := (cyclicShiftWord_bijective (n := n) hd k).2 u
  intro h0
  have hc := congrArg (fun q : NCPoly F n => q.coeff (freeMonoidOfFn w)) h0
  rw [coeff_cyclicShiftNCPoly, hw] at hc
  exact hm hc

private def segMat {F : Type*} [CommRing F] {n d W : Nat} (B : HomogNCABP F n d W)
    (w : Nat → Fin n) (a : Nat) : Nat → Matrix (Fin W) (Fin W) F
  | 0 => 1
  | m + 1 =>
    segMat B w a m * if h : a + m < d then Matrix.of (B.layerWeight ⟨a + m, h⟩ (w (a + m))) else 1

private lemma segMat_split {F : Type*} [CommRing F] {n d W : Nat} (B : HomogNCABP F n d W)
    (w : Nat → Fin n) (a m₁ m₂ : Nat) :
    segMat B w a (m₁ + m₂) = segMat B w a m₁ * segMat B w (a + m₁) m₂ := by
  induction m₂ with
  | zero => simp [segMat]
  | succ m₂ ih =>
    rw [← Nat.add_assoc, segMat, segMat, ih, Matrix.mul_assoc]
    congr 1
    by_cases h1 : a + (m₁ + m₂) < d
    · have h2 : a + m₁ + m₂ < d := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨a + (m₁ + m₂), h1⟩ : Fin d) = ⟨a + m₁ + m₂, h2⟩ :=
        Fin.ext (Nat.add_assoc a m₁ m₂).symm
      rw [hidx]
      exact congrArg (fun s => segMat B w (a + m₁) m₂ *
        Matrix.of (B.layerWeight ⟨a + m₁ + m₂, h2⟩ s))
        (congrArg w (Nat.add_assoc a m₁ m₂).symm)
    · have h2 : ¬ (a + m₁ + m₂ < d) := by omega
      simp [h1, h2]

private lemma segMat_succ_lt {F : Type*} [CommRing F] {n d W : Nat} (B : HomogNCABP F n d W)
    (w : Nat → Fin n) {a t : Nat} (h : a + t < d) :
    segMat B w a (t + 1) = segMat B w a t * Matrix.of (B.layerWeight ⟨a + t, h⟩ (w (a + t))) := by
  rw [segMat]; simp only [h, ↓reduceDIte]

private lemma segMat_zero_succ {F : Type*} [CommRing F] {n d W : Nat} (B : HomogNCABP F n d W)
    (w : Nat → Fin n) {t : Nat} (ht : t < d) :
    segMat B w 0 (t + 1) = segMat B w 0 t * Matrix.of (B.layerWeight ⟨t, ht⟩ (w t)) := by
  have h0 : 0 + t < d := by omega
  rw [segMat_succ_lt B w h0]
  have hi : (⟨0 + t, h0⟩ : Fin d) = ⟨t, ht⟩ := Fin.ext (Nat.zero_add t)
  rw [hi, Nat.zero_add]

private lemma coeff_evalFormal_eq_vecMul_segMat {F : Type*} [CommRing F] {n d W : Nat}
    (B : HomogNCABP F n d W) (w : Nat → Fin n) :
    B.evalFormal.coeff (freeMonoidOfFn fun q : Fin d => w q.val) =
      Matrix.vecMul B.startVec (segMat B w 0 d) ⬝ᵥ B.acceptVec := by
  have hst : ∀ (t : Nat) (ht : t ≤ d) (v : Fin W),
      (B.stateFormal t ht v).coeff (freeMonoidOfFn fun q : Fin t => w q.val) =
        Matrix.vecMul B.startVec (segMat B w 0 t) v := by
    intro t; induction t with
    | zero =>
      intro ht v
      have hw1 : (freeMonoidOfFn fun q : Fin 0 => w q.val) = 1 := by
        simp [freeMonoidOfFn, List.ofFn_zero]
      rw [hw1, HomogNCABP.coeff_stateFormal_zero_one, segMat, Matrix.vecMul_one]
    | succ t ih =>
      intro ht v
      have hsnoc : (fun q : Fin (t + 1) => w q.val) =
          Fin.snoc (fun q : Fin t => w q.val) (w t) := by
        funext q; refine Fin.lastCases ?_ ?_ q <;> simp
      rw [hsnoc, freeMonoidOfFn_snoc,
        HomogNCABP.coeff_stateFormal_mul_of B t ht _ (w t) v,
        segMat_zero_succ B w ht, ← Matrix.vecMul_vecMul]
      simp only [HomogNCABP.stepRow, Matrix.vecMul, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih (Nat.le_of_succ_le ht) u, Matrix.vecMul, dotProduct]
  rw [HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec, dotProduct]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * B.acceptVec v) (hst d le_rfl v)

/-- **Inlined `Lemma 14` (Part 1 — Cyclic Shift of a `HomogNCABP`):**
Computes `cyclicShiftNCPoly d hd k B.evalFormal` in width `W * W` (for all `k : Fin d`). -/
def cyclicShiftABP {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) (k : Fin d) : HomogNCABP F n d (W * W) where
  startVec p :=
    let su := finProdFinEquiv.symm p
    if k.val = 0 then (if su.1.val = 0 then B.startVec su.2 else 0)
    else (if su.1 = su.2 then 1 else 0)
  layerWeight t i p q :=
    let su := finProdFinEquiv.symm p
    let sv := finProdFinEquiv.symm q
    if k.val = 0 then
      if su.1.val = 0 ∧ sv.1.val = 0 then B.layerWeight t i su.2 sv.2 else 0
    else if su.1 = sv.1 then
      if _ : t.val < d - 1 - k.val then
        B.layerWeight ⟨k.val + t.val, by omega⟩ i su.2 sv.2
      else if _ : t.val = d - 1 - k.val then
        ∑ r : Fin W, B.layerWeight ⟨d - 1, by omega⟩ i su.2 r * B.acceptVec r * B.startVec sv.2
      else
        B.layerWeight ⟨t.val - (d - k.val), by omega⟩ i su.2 sv.2
    else 0
  acceptVec p :=
    let su := finProdFinEquiv.symm p
    if k.val = 0 then (if su.1.val = 0 then B.acceptVec su.2 else 0)
    else (if su.1 = su.2 then 1 else 0)

private lemma cyclicShift_startVec {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) (k : Fin d) (s u : Fin W) :
    (cyclicShiftABP hd B k).startVec (finProdFinEquiv (s, u)) =
      if k.val = 0 then (if s.val = 0 then B.startVec u else 0)
      else (if s = u then 1 else 0) := by
  dsimp only [cyclicShiftABP]; rw [finProdFinEquiv.symm_apply_apply]

private lemma cyclicShift_layerWeight {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) (k : Fin d) (t : Fin d) (i : Fin n) (s₁ s₂ u v : Fin W) :
    (cyclicShiftABP hd B k).layerWeight t i (finProdFinEquiv (s₁, u)) (finProdFinEquiv (s₂, v)) =
      if k.val = 0 then
        if s₁.val = 0 ∧ s₂.val = 0 then B.layerWeight t i u v else 0
      else if s₁ = s₂ then
        if _ : t.val < d - 1 - k.val then B.layerWeight ⟨k.val + t.val, by omega⟩ i u v
        else if _ : t.val = d - 1 - k.val then
          ∑ r : Fin W, B.layerWeight ⟨d - 1, by omega⟩ i u r * B.acceptVec r * B.startVec v
        else B.layerWeight ⟨t.val - (d - k.val), by omega⟩ i u v
      else 0 := by
  dsimp only [cyclicShiftABP]; rw [finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

private lemma cyclicShift_acceptVec {F : Type*} [CommRing F] {n d W : Nat} (hd : 0 < d)
    (B : HomogNCABP F n d W) (k : Fin d) (s u : Fin W) :
    (cyclicShiftABP hd B k).acceptVec (finProdFinEquiv (s, u)) =
      if k.val = 0 then (if s.val = 0 then B.acceptVec u else 0)
      else (if s = u then 1 else 0) := by
  dsimp only [cyclicShiftABP]; rw [finProdFinEquiv.symm_apply_apply]

/-- **Cyclic-Shift Soundness (`cyclicShiftABP_evalFormal`):**
`(cyclicShiftABP hd B k).evalFormal = cyclicShiftNCPoly d hd k B.evalFormal`. -/
theorem cyclicShiftABP_evalFormal {F : Type*} [CommRing F] {n d W : Nat}
    (hd : 0 < d) (B : HomogNCABP F n d W) (k : Fin d) :
    (cyclicShiftABP hd B k).evalFormal = cyclicShiftNCPoly d hd k B.evalFormal := by
  let S := cyclicShiftABP hd B k
  apply MonoidAlgebra.coeffEquiv.injective
  ext m
  change S.evalFormal.coeff m = (cyclicShiftNCPoly d hd k B.evalFormal).coeff m
  by_cases hm : m.length = d
  · obtain ⟨wFin, rfl⟩ := exists_freeMonoidOfFn_of_length hm
    by_cases hW0 : W = 0
    · subst hW0
      simp only [HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec]
      rw [coeff_cyclicShiftNCPoly, HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec]
      simp
    · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
      let w0 : Fin W := ⟨0, hWpos⟩
      let w : Nat → Fin n := fun q => if h : q < d then wFin ⟨q, h⟩ else wFin ⟨0, hd⟩
      have hwFin_eq : wFin = fun q : Fin d => w q.val := funext fun q => by simp [w, q.isLt]
      have hLHS := coeff_evalFormal_eq_vecMul_segMat S w
      rw [← hwFin_eq] at hLHS
      have hsh_eq : cyclicShiftWord hd k wFin =
          fun q : Fin d => w ((q.val + (d - k.val)) % d) := funext fun q => by
        simp [cyclicShiftWord, w, Nat.mod_lt _ hd]
      let wSh : Nat → Fin n := fun q => w ((q + (d - k.val)) % d)
      have hRHS : B.evalFormal.coeff (freeMonoidOfFn (cyclicShiftWord hd k wFin)) =
          Matrix.vecMul B.startVec (segMat B wSh 0 d) ⬝ᵥ B.acceptVec := by
        rw [hsh_eq]; exact coeff_evalFormal_eq_vecMul_segMat B wSh
      rw [hLHS, coeff_cyclicShiftNCPoly, hRHS]
      by_cases hk0 : k.val = 0
      · have hwSh_eq : segMat B wSh 0 d = segMat B w 0 d := by
          have hstep : ∀ t ≤ d, segMat B wSh 0 t = segMat B w 0 t := fun t ht => by
            induction t with
            | zero => rfl
            | succ t ih =>
              have ht' : t < d := by omega
              rw [segMat_zero_succ B wSh ht', segMat_zero_succ B w ht',
                ih (Nat.le_of_succ_le ht)]
              exact congrArg (fun a => segMat B w 0 t * Matrix.of (B.layerWeight ⟨t, ht'⟩ a))
                (by simp [wSh, hk0, Nat.mod_eq_of_lt ht'])
          exact hstep d le_rfl
        have hvec : ∀ (t : Nat) (ht : t ≤ d) (s v : Fin W),
            Matrix.vecMul S.startVec (segMat S w 0 t) (finProdFinEquiv (s, v)) =
              if s.val = 0 then Matrix.vecMul B.startVec (segMat B w 0 t) v else 0 := by
          intro t; induction t with
          | zero =>
            intro ht s v
            simp only [segMat, Matrix.vecMul_one]
            rw [cyclicShift_startVec]; simp [hk0]
          | succ t ih =>
            intro ht s v
            have ht0 : t < d := by omega
            rw [segMat_zero_succ S w ht0, segMat_zero_succ B w ht0]
            simp only [← Matrix.vecMul_vecMul]
            rw [Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single w0]
            · simp only [ih (Nat.le_of_succ_le ht), w0, ↓reduceIte]
              by_cases hs : s.val = 0
              · simp only [hs, ↓reduceIte, Matrix.vecMul, dotProduct, Matrix.of_apply]
                refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
                dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, hs]
              · simp only [hs, ↓reduceIte]
                refine Finset.sum_eq_zero fun u _ => ?_
                have hlw0 : S.layerWeight ⟨t, ht0⟩ (w t)
                    (finProdFinEquiv (w0, u)) (finProdFinEquiv (s, v)) = 0 := by
                  dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, hs]
                dsimp only [w0] at hlw0
                simp [hlw0]
            · intro s' _ hs'
              have hs0 : s'.val ≠ 0 := fun h => hs' (Fin.ext h)
              exact Finset.sum_eq_zero fun u _ => by simp [ih (Nat.le_of_succ_le ht) s' u, hs0]
            · intro h; exact absurd (Finset.mem_univ w0) h
        rw [hwSh_eq, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
          Finset.sum_eq_single w0]
        · have hw0_val : w0.val = 0 := rfl
          simp only [hvec d le_rfl w0, hw0_val, ↓reduceIte]
          have hacc : ∀ v, S.acceptVec (finProdFinEquiv (w0, v)) = B.acceptVec v := fun v => by
            dsimp only [S]; rw [cyclicShift_acceptVec]; simp [hk0, w0]
          simp_rw [hacc]; rfl
        · intro s' _ hs'
          have hs0 : s'.val ≠ 0 := fun h => hs' (Fin.ext h)
          exact Finset.sum_eq_zero fun v _ => by simp [hvec d le_rfl s' v, hs0]
        · intro h; exact absurd (Finset.mem_univ w0) h
      · let m₁ := d - k.val
        have hm₁_pos : 1 ≤ m₁ := Nat.sub_pos_of_lt k.isLt
        have hm₁_add : m₁ + k.val = d := Nat.sub_add_cancel k.isLt.le
        have hdm1 : d - 1 - k.val = m₁ - 1 := by omega
        have hwSh_A : ∀ t < m₁, wSh (k.val + t) = w t := fun t ht => by
          dsimp only [wSh]
          have hmod : (k.val + t + (d - k.val)) % d = t := by
            have hsum : k.val + t + (d - k.val) = t + d := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
        have hwSh_B : ∀ t < k.val, wSh t = w (m₁ + t) := fun t ht => by
          dsimp only [wSh]
          have hlt : t + m₁ < d := by omega
          have hsum : t + (d - k.val) = t + m₁ := rfl
          rw [hsum, Nat.mod_eq_of_lt hlt, Nat.add_comm t m₁]
        have hsegA : ∀ (t : Nat) (ht : t ≤ m₁ - 1) (s₁ s₂ u v : Fin W),
            segMat S w 0 t (finProdFinEquiv (s₁, u)) (finProdFinEquiv (s₂, v)) =
              if s₁ = s₂ then segMat B wSh k.val t u v else 0 := by
          intro t; induction t with
          | zero =>
            intro ht s₁ s₂ u v
            simp only [segMat, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
            split_ifs with h1 h2 <;> simp_all
          | succ t ih =>
            intro ht s₁ s₂ u v
            have ht_lt : t < m₁ - 1 := by omega
            have ht_d : t < d := by omega
            have ht_B : k.val + t < d := by omega
            rw [segMat_zero_succ S w ht_d, segMat_succ_lt B wSh ht_B]
            rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single s₁]
            · simp only [ih (Nat.le_of_succ_le ht), ↓reduceIte]
              by_cases hss : s₁ = s₂
              · subst hss
                simp only [↓reduceIte, Matrix.mul_apply, Matrix.of_apply]
                refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_
                have ht_cmp : (⟨t, ht_d⟩ : Fin d).val < d - 1 - k.val := by dsimp; omega
                dsimp only [S]; rw [cyclicShift_layerWeight]
                simp [hk0, ht_cmp, hwSh_A t (by omega)]
              · simp only [hss, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hlw : S.layerWeight ⟨t, ht_d⟩ (w t)
                    (finProdFinEquiv (s₁, r)) (finProdFinEquiv (s₂, v)) = 0 := by
                  dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, hss]
                simp [hlw]
            · intro s' _ hs'
              exact Finset.sum_eq_zero fun r _ => by
                simp [ih (Nat.le_of_succ_le ht) s₁ s' u r, hs'.symm]
            · intro h; exact absurd (Finset.mem_univ s₁) h
        have hsegM1 : ∀ (s₁ s₂ u v : Fin W),
            segMat S w 0 m₁ (finProdFinEquiv (s₁, u)) (finProdFinEquiv (s₂, v)) =
              if s₁ = s₂ then (segMat B wSh k.val m₁ *ᵥ B.acceptVec) u * B.startVec v else 0 := by
          intro s₁ s₂ u v
          have hm1_eq : m₁ = (m₁ - 1) + 1 := (Nat.sub_add_cancel hm₁_pos).symm
          have ht_d : m₁ - 1 < d := by omega
          have ht_B : k.val + (m₁ - 1) < d := by omega
          conv_lhs => rw [hm1_eq, segMat_zero_succ S w ht_d]
          rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
            Finset.sum_eq_single s₁]
          · simp only [hsegA (m₁ - 1) le_rfl s₁, ↓reduceIte]
            by_cases hss : s₁ = s₂
            · subst hss
              simp only [↓reduceIte, Matrix.of_apply]
              have hlw : ∀ q, S.layerWeight ⟨m₁ - 1, ht_d⟩ (w (m₁ - 1))
                  (finProdFinEquiv (s₁, q)) (finProdFinEquiv (s₁, v)) =
                  ∑ r : Fin W, B.layerWeight ⟨d - 1, by omega⟩ (w (m₁ - 1)) q r *
                    B.acceptVec r * B.startVec v := fun q => by
                have heq : m₁ - 1 = d - 1 - k.val := by omega
                dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, heq]
              simp_rw [hlw]
              conv_rhs => rw [hm1_eq, segMat_succ_lt B wSh ht_B]
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
                Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
              have hk_last : (⟨k.val + (m₁ - 1), ht_B⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
                Fin.ext (by dsimp [m₁]; omega)
              rw [hk_last, hwSh_A (m₁ - 1) (by omega), Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              refine Finset.sum_congr rfl fun q _ => by ring
            · simp only [hss, ↓reduceIte]
              refine Finset.sum_eq_zero fun r _ => ?_
              have hlw : S.layerWeight ⟨m₁ - 1, ht_d⟩ (w (m₁ - 1))
                  (finProdFinEquiv (s₁, r)) (finProdFinEquiv (s₂, v)) = 0 := by
                dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, hss]
              simp [hlw]
          · intro s' _ hs'
            exact Finset.sum_eq_zero fun r _ => by simp [hsegA (m₁ - 1) le_rfl s₁ s' u r, hs'.symm]
          · intro h; exact absurd (Finset.mem_univ s₁) h
        have hsegB : ∀ (t : Nat) (ht : t ≤ k.val) (s₁ s₂ u v : Fin W),
            segMat S w m₁ t (finProdFinEquiv (s₁, u)) (finProdFinEquiv (s₂, v)) =
              if s₁ = s₂ then segMat B wSh 0 t u v else 0 := by
          intro t; induction t with
          | zero =>
            intro ht s₁ s₂ u v
            simp only [segMat, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
            split_ifs with h1 h2 <;> simp_all
          | succ t ih =>
            intro ht s₁ s₂ u v
            have ht_d : m₁ + t < d := by omega
            have ht_B : t < d := by omega
            rw [segMat_succ_lt S w ht_d, segMat_zero_succ B wSh ht_B]
            rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
              Finset.sum_eq_single s₁]
            · simp only [ih (Nat.le_of_succ_le ht), ↓reduceIte]
              by_cases hss : s₁ = s₂
              · subst hss
                simp only [↓reduceIte, Matrix.mul_apply, Matrix.of_apply]
                refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_
                have hnot1 : ¬ (m₁ + t < d - 1 - k.val) := by omega
                have hnot2 : m₁ + t ≠ d - 1 - k.val := by omega
                dsimp only [S]; rw [cyclicShift_layerWeight]
                simp only [hk0, ↓reduceIte, hnot1, hnot2, ↓reduceDIte]
                rw [hwSh_B t ht]
                exact congrArg (fun j => B.layerWeight j (w (m₁ + t)) r v) (Fin.ext (by dsimp; omega))
              · simp only [hss, ↓reduceIte]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hlw : S.layerWeight ⟨m₁ + t, ht_d⟩ (w (m₁ + t))
                    (finProdFinEquiv (s₁, r)) (finProdFinEquiv (s₂, v)) = 0 := by
                  dsimp only [S]; rw [cyclicShift_layerWeight]; simp [hk0, hss]
                simp [hlw]
            · intro s' _ hs'
              exact Finset.sum_eq_zero fun r _ => by
                simp [ih (Nat.le_of_succ_le ht) s₁ s' u r, hs'.symm]
            · intro h; exact absurd (Finset.mem_univ s₁) h
        have hd_split : segMat S w 0 d = segMat S w 0 m₁ * segMat S w m₁ k.val := by
          have hsub : ∀ m, m₁ + k.val = m →
              segMat S w 0 m = segMat S w 0 m₁ * segMat S w m₁ k.val := by
            intro m hm; subst hm
            have h := segMat_split S w 0 m₁ k.val
            rwa [Nat.zero_add] at h
          exact hsub d hm₁_add
        have hd_rhs : segMat B wSh 0 d = segMat B wSh 0 k.val * segMat B wSh k.val m₁ := by
          have hsub : ∀ m, k.val + m₁ = m →
              segMat B wSh 0 m = segMat B wSh 0 k.val * segMat B wSh k.val m₁ := by
            intro m hm; subst hm
            have h := segMat_split B wSh 0 k.val m₁
            rwa [Nat.zero_add] at h
          exact hsub d (by rw [Nat.add_comm, hm₁_add])
        rw [hd_split, hd_rhs]
        have hLHS_dot : Matrix.vecMul S.startVec (segMat S w 0 m₁ * segMat S w m₁ k.val) ⬝ᵥ S.acceptVec =
            ∑ x : Fin W, (segMat B wSh k.val m₁ *ᵥ B.acceptVec) x *
              Matrix.vecMul B.startVec (segMat B wSh 0 k.val) x := by
          rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp_rw [Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          have hstart_simp : ∀ s₂ v : Fin W,
              (∑ s₁ : Fin W, ∑ u : Fin W, S.startVec (finProdFinEquiv (s₁, u)) *
                (segMat S w 0 m₁ * segMat S w m₁ k.val)
                  (finProdFinEquiv (s₁, u)) (finProdFinEquiv (s₂, v))) *
                S.acceptVec (finProdFinEquiv (s₂, v)) =
              if s₂ = v then
                (segMat B wSh k.val m₁ *ᵥ B.acceptVec) v *
                  (Matrix.vecMul B.startVec (segMat B wSh 0 k.val) v)
              else 0 := fun s₂ v => by
            have hst : ∀ a b, S.startVec (finProdFinEquiv (a, b)) = if a = b then 1 else 0 :=
              fun a b => by dsimp only [S]; rw [cyclicShift_startVec]; simp [hk0]
            have hacc : ∀ a b, S.acceptVec (finProdFinEquiv (a, b)) = if a = b then 1 else 0 :=
              fun a b => by dsimp only [S]; rw [cyclicShift_acceptVec]; simp [hk0]
            simp_rw [hst, hacc]
            by_cases hsv : s₂ = v
            · subst hsv
              simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single s₂]
              · rw [Finset.sum_eq_single s₂]
                · simp only [↓reduceIte, one_mul, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
                    Fintype.sum_prod_type]
                  rw [Finset.sum_eq_single s₂]
                  · simp only [hsegM1, hsegB k.val le_rfl, ↓reduceIte]
                    simp_rw [mul_assoc, ← Finset.mul_sum]
                    simp [Matrix.vecMul, dotProduct]
                  · intro s' _ hs'
                    exact Finset.sum_eq_zero fun r _ => by simp [hsegM1 s₂ s' s₂ r, hs'.symm]
                  · intro h; exact absurd (Finset.mem_univ s₂) h
                · intro u _ hu; simp [hu.symm]
                · intro h; exact absurd (Finset.mem_univ s₂) h
              · intro s₁ _ hs₁
                refine Finset.sum_eq_zero fun u _ => ?_
                by_cases hsu : s₁ = u
                · subst hsu
                  simp only [↓reduceIte, one_mul, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
                    Fintype.sum_prod_type]
                  refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun r _ => ?_
                  by_cases hss' : s₁ = s'
                  · subst hss'; simp [hsegB k.val le_rfl s₁ s₂ r s₂, hs₁]
                  · simp [hsegM1 s₁ s' s₁ r, hss']
                · simp [hsu]
              · intro h; exact absurd (Finset.mem_univ s₂) h
            · simp [hsv]
          simp_rw [hstart_simp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte, Matrix.vecMul, dotProduct]
          · intro s₂ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
        rw [hLHS_dot, ← Matrix.vecMul_vecMul]
        change _ = (Matrix.vecMul (Matrix.vecMul B.startVec (segMat B wSh 0 k.val))
          (segMat B wSh k.val m₁)) ⬝ᵥ B.acceptVec
        rw [← Matrix.dotProduct_mulVec]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · have hLHS0 : S.evalFormal.coeff m = 0 := S.coeff_evalFormal_eq_zero_of_length_ne m hm
    have hRHS0 : (cyclicShiftNCPoly d hd k B.evalFormal).coeff m = 0 := by
      rw [cyclicShiftNCPoly, coeff_finset_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [coeff_single_apply]
      split_ifs with heq
      · exfalso; exact hm (by rw [← heq, length_freeMonoidOfFn])
      · rfl
    rw [hLHS0, hRHS0]

end CyclicShiftAndLemma14

section SetMultilinearROABP

private def e2W (W : Nat) : Fin W ⊕ Fin W ≃ Fin (2 * W) where
  toFun := Sum.elim (fun u => ⟨u.val, by omega⟩) (fun u => ⟨W + u.val, by omega⟩)
  invFun p := if h : p.val < W then Sum.inl ⟨p.val, h⟩ else Sum.inr ⟨p.val - W, by omega⟩
  left_inv := fun s => by cases s; simp; simp
  right_inv p := by by_cases h : p.val < W <;> [simp [h]; (simp [h, Fin.ext_iff]; omega)]

private def pairVec {R : Type*} [Zero R] {W : Nat} (v1 v2 : Fin W → R) : Fin (2 * W) → R :=
  fun p => if h : p.val < W then v1 ⟨p.val, h⟩ else v2 ⟨p.val - W, by omega⟩

private def topToTop {R : Type*} [Zero R] {W : Nat} (T : Matrix (Fin W) (Fin W) R) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q => if hp : p.val < W then if hq : q.val < W then T ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0 else 0

private def topToBot {R : Type*} [Zero R] {W : Nat} (T : Matrix (Fin W) (Fin W) R) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q =>
    if hp : p.val < W then if hq : ¬ q.val < W then T ⟨p.val, hp⟩ ⟨q.val - W, by omega⟩ else 0 else 0

private def botToTopId {R : Type*} [Zero R] [One R] (W : Nat) :
    Matrix (Fin (2 * W)) (Fin (2 * W)) R :=
  Matrix.of fun p q => if ¬ p.val < W ∧ q.val < W ∧ p.val = W + q.val then 1 else 0

private lemma pairVec_dot_zero {R : Type*} [CommRing R] {W : Nat} (u1 u2 v1 : Fin W → R) :
    pairVec u1 u2 ⬝ᵥ pairVec v1 0 = u1 ⬝ᵥ v1 := by
  rw [dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]; simp [e2W, pairVec, dotProduct]

private lemma pairVec_vecMul_topToTop {R : Type*} [CommRing R] {W : Nat}
    (v1 v2 : Fin W → R) (T : Matrix (Fin W) (Fin W) R) :
    Matrix.vecMul (pairVec v1 v2) (topToTop T) = pairVec (Matrix.vecMul v1 T) 0 := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W <;> simp [e2W, pairVec, topToTop, hq, hW, Matrix.vecMul, dotProduct]

private lemma pairVec_vecMul_topToBot {R : Type*} [CommRing R] {W : Nat}
    (v1 v2 : Fin W → R) (T : Matrix (Fin W) (Fin W) R) :
    Matrix.vecMul (pairVec v1 v2) (topToBot T) = pairVec 0 (Matrix.vecMul v1 T) := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W
  · simp [e2W, pairVec, topToBot, hq, hW]
  · simp [e2W, pairVec, topToBot, hq, hW, Matrix.vecMul, dotProduct, Fin.eta]; split_ifs <;> [rfl; omega]

private lemma pairVec_vecMul_botToTopId {R : Type*} [CommRing R] {W : Nat} (v1 v2 : Fin W → R) :
    Matrix.vecMul (pairVec v1 v2) (botToTopId W) = pairVec v2 0 := by
  have hW : ∀ u : Fin W, ¬ (W + u.val < W) := fun u => by omega
  ext q; rw [Matrix.vecMul, dotProduct, ← (e2W W).sum_comp, Fintype.sum_sum_type]
  by_cases hq : q.val < W
  · simp [e2W, pairVec, botToTopId, hq, hW]
    rw [Finset.sum_eq_zero fun x _ => by split_ifs with h; exact absurd x.isLt (by omega); rfl,
      zero_add, Finset.sum_eq_single ⟨q.val, hq⟩]
    · simp
    · intro b _ hne; split_ifs with hbe; exact absurd (Fin.ext hbe) hne; rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [e2W, pairVec, botToTopId, hq, hW]

private lemma pairVec_add {R : Type*} [Add R] [Zero R] {W : Nat} (u1 u2 v1 v2 : Fin W → R) :
    pairVec u1 u2 + pairVec v1 v2 = pairVec (u1 + v1) (u2 + v2) := by
  ext q; by_cases hq : q.val < W <;> simp [pairVec, hq]

private lemma pairVec_smul {R : Type*} [Semiring R] {W : Nat} (c : R) (v1 v2 : Fin W → R) :
    c • pairVec v1 v2 = pairVec (c • v1) (c • v2) := by
  ext q; by_cases hq : q.val < W <;> simp [pairVec, hq]

private lemma list_finRange_add (a b : Nat) :
    List.finRange (a + b) = (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
  split_ifs with h <;> [simp; (simp [Fin.ext_iff]; omega)]

private lemma list_finRange_split {R : Type} [CommRing R] {w : Nat} (n : Nat) (hn : 0 < n)
    (f : Nat → Matrix (Fin w) (Fin w) R) :
    prodMatList ((List.finRange n).map fun i => f i.val) =
      prodMatList ((List.finRange (n - 1)).map fun s => f s.val) * f (n - 1) := by
  cases n with
  | zero => exact absurd rfl hn.ne
  | succ m => rw [List.finRange_succ_last, List.map_append, prodMatList_append]; simp [prodMatList]; rfl

private lemma fin_sum_split {R : Type*} [AddCommMonoid R] (n : Nat) (hn : 0 < n) (g : Fin n → R) :
    (∑ i : Fin n, g i) =
      (∑ s : Fin (n - 1), g ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le n 1)⟩) +
        g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  cases n with
  | zero => exact absurd rfl hn.ne
  | succ m => exact Fin.sum_univ_castSucc g

private lemma prodMatList_finRange_mul {F : Type} [CommRing F] {w : Nat}
    (n m : Nat) (f : Nat → Matrix (Fin w) (Fin w) F) :
    prodMatList ((List.finRange (m * n)).map fun x => f x.val) = prodMatList ((List.finRange m).map fun j =>
        prodMatList ((List.finRange n).map fun i => f (j.val * n + i.val))) := by
  induction m with
  | zero => rw [Nat.zero_mul]; simp [prodMatList]
  | succ m ih =>
    rw [Nat.succ_mul, list_finRange_add, List.map_append, List.map_map, List.map_map,
      prodMatList_append, List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append]
    simp only [Function.comp_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
    rw [List.map_cons, List.map_nil, prodMatList, prodMatList, Matrix.mul_one, ih]; simp only [Fin.val_last]

private def homogABPLayer {F : Type} [Field F] {n d W : Nat}
    (B : HomogNCABP F n d W) (ℓ : Fin (d * n)) : MatPoly F (2 * W) :=
  let hn : 0 < n := Nat.pos_of_ne_zero fun h => by have hl := ℓ.isLt; simp [h] at hl
  let j : Fin d := ⟨ℓ.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ ℓ.isLt)⟩
  let i : Fin n := ⟨ℓ.val % n, Nat.mod_lt _ hn⟩
  let T : Matrix (Fin W) (Fin W) F := Matrix.of (B.layerWeight j i)
  if ℓ.val % n + 1 < n then [1, topToBot T] else [botToTopId W, topToTop T]

/-- Width-`2 * W`, layer-length-`≤ 2` read-once oblivious branching program over `F` evaluating the
set-multilinearization `SM(B.evalFormal)` in `d * n` commuting variables `x_{j, i}`. -/
def homogABPRoabp {F : Type} [Field F] {n d W : Nat} (B : HomogNCABP F n d W) :
    ROABP F (d * n) (2 * W) where
  order := VarOrder.id (d * n)
  init := pairVec B.startVec 0
  layers := homogABPLayer B
  final := pairVec B.acceptVec 0

/-- Layer-length upper bound `≤ 2` for `homogABPRoabp B`. -/
lemma homogABPRoabp_maxLayerLen {F : Type} [Field F] {n d W : Nat} (B : HomogNCABP F n d W) :
    (homogABPRoabp B).maxLayerLen ≤ 2 := by
  unfold ROABP.maxLayerLen
  have hfold : ∀ (ls : List Nat), (∀ x ∈ ls, x ≤ 2) → ls.foldr max 0 ≤ 2 := by
    intro ls hls; induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_le (hls x List.mem_cons_self) (ih fun y hy => hls y (List.mem_cons_of_mem x hy))
  refine hfold _ fun x hx => ?_
  obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hx
  dsimp only [homogABPRoabp, homogABPLayer]
  split_ifs <;> simp

private noncomputable def abpPrefVec {F S : Type} [CommRing F] [CommRing S] {n d W : Nat}
    (ι : F →+* S) (B : HomogNCABP F n d W) (x : Fin (d * n) → S) (t : Nat) (ht : t ≤ d) :
    Fin W → S :=
  ∑ w : Fin t → Fin n,
    (∏ q : Fin t, x ⟨q.val * n + (w q).val, mulAddFinLt (Nat.lt_of_lt_of_le q.isLt ht) (w q)⟩) •
      fun u => ι ((B.stateFormal t ht u).coeff (freeMonoidOfFn w))

private lemma abpPrefVec_succ {F S : Type} [CommRing F] [CommRing S] {n d W : Nat}
    (ι : F →+* S) (B : HomogNCABP F n d W) (x : Fin (d * n) → S) (j : Nat) (hj : j < d) :
    (∑ i : Fin n, x ⟨j * n + i.val, mulAddFinLt hj i⟩ •
        Matrix.vecMul (abpPrefVec ι B x j hj.le)
          ((Matrix.of (B.layerWeight ⟨j, hj⟩ i)).map ι)) =
      abpPrefVec ι B x (j + 1) hj := by
  let eSucc : (Fin (j + 1) → Fin n) ≃ (Fin j → Fin n) × Fin n :=
    { toFun := fun w' => (fun q => w' q.castSucc, w' (Fin.last j))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun w' => by funext q; refine Fin.lastCases ?_ ?_ q <;> simp [Fin.snoc]
      right_inv := fun p => by ext q <;> simp [Fin.snoc] }
  dsimp only [abpPrefVec]
  simp_rw [Matrix.sum_vecMul, Finset.smul_sum, Matrix.smul_vecMul]
  rw [Finset.sum_comm, ← eSucc.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
  let w' : Fin (j + 1) → Fin n := Fin.snoc w i
  rw [show eSucc.symm (w, i) = w' from rfl, smul_smul,
    mul_comm (x ⟨j * n + i.val, mulAddFinLt hj i⟩)]
  have hprod_eq : (∏ q : Fin j, x ⟨q.val * n + (w q).val,
      mulAddFinLt (Nat.lt_of_lt_of_le q.isLt hj.le) (w q)⟩) * x ⟨j * n + i.val, mulAddFinLt hj i⟩ =
      ∏ q : Fin (j + 1), x ⟨q.val * n + (w' q).val,
        mulAddFinLt (Nat.lt_of_lt_of_le q.isLt hj) (w' q)⟩ := by
    symm; rw [Fin.prod_univ_castSucc]; congr 1
    · refine Finset.prod_congr rfl fun q _ => by simp [w', Fin.snoc_castSucc]
    · simp [w', Fin.snoc_last]
  rw [hprod_eq]
  congr 1
  ext v
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply,
    show w' = Fin.snoc w i from rfl,
    freeMonoidOfFn_snoc, HomogNCABP.coeff_stateFormal_mul_of B j hj (freeMonoidOfFn w) i v,
    HomogNCABP.stepRow, map_sum, map_mul]

/-- Exact universal `evalHom` evaluation of `homogABPRoabp B`:
computes the set-multilinearization `SM(B.evalFormal)` over any `[CommRing S]` (`ι : F →+* S`). -/
theorem homogABPRoabp_evalHom {F S : Type} [Field F] [CommRing S] {n d W : Nat}
    (B : HomogNCABP F n d W) (hn : 0 < n) (ι : F →+* S) (x : Fin (d * n) → S) :
    (homogABPRoabp B).evalHom ι x =
      ∑ w : Fin d → Fin n, ι (B.evalFormal.coeff (freeMonoidOfFn w)) *
        ∏ j : Fin d, x ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩ := by
  let stepMat : Nat → Matrix (Fin (2 * W)) (Fin (2 * W)) S := fun m =>
    if hm : m < d * n then evalMatPoly ι (x ⟨m, hm⟩) (homogABPLayer B ⟨m, hm⟩) else 1
  have hsplit : (homogABPRoabp B).evalLayerList ι x (List.finRange (d * n)) =
      prodMatList ((List.finRange (d * n)).map fun x => stepMat x.val) := by
    unfold ROABP.evalLayerList; dsimp only [homogABPRoabp]
    congr 1; exact List.map_congr_left fun k _ => by dsimp only [stepMat]; simp [k.isLt]; rfl
  have hmap_topToTop : ∀ T : Matrix (Fin W) (Fin W) F,
      (topToTop T).map ι = topToTop (T.map ι) := fun T => by
    ext p q; dsimp only [topToTop, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hmap_topToBot : ∀ T : Matrix (Fin W) (Fin W) F,
      (topToBot T).map ι = topToBot (T.map ι) := fun T => by
    ext p q; dsimp only [topToBot, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hmap_botToTopId : (botToTopId W : Matrix (Fin (2 * W)) (Fin (2 * W)) F).map ι =
      botToTopId W := by
    ext p q; dsimp only [botToTopId, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hblock : ∀ (j : Nat) (hj : j < d) (v : Fin W → S),
      Matrix.vecMul (pairVec v 0) (prodMatList ((List.finRange n).map fun i => stepMat (j * n + i.val))) =
        pairVec (∑ i : Fin n, x ⟨j * n + i.val, mulAddFinLt hj i⟩ •
          Matrix.vecMul v ((Matrix.of (B.layerWeight ⟨j, hj⟩ i)).map ι)) 0 := by
    intro j hj v
    have hdm : ∀ s : Nat, s < n →
        (j * n + s) / n = j ∧ (j * n + s) % n = s := fun s hs =>
      ⟨by rw [Nat.mul_comm j n, Nat.mul_add_div hn, Nat.div_eq_of_lt hs, add_zero],
       by rw [Nat.mul_comm j n, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
    have hpre : ∀ (t : Nat) (ht : t < n),
        Matrix.vecMul (pairVec v 0) (prodMatList ((List.finRange t).map fun s => stepMat (j * n + s.val))) =
          pairVec v (∑ s : Fin t, x ⟨j * n + s.val, mulAddFinLt hj ⟨s.val, s.isLt.trans ht⟩⟩ •
            Matrix.vecMul v ((Matrix.of (B.layerWeight ⟨j, hj⟩ ⟨s.val, s.isLt.trans ht⟩)).map ι)) := by
      intro t; induction t with
      | zero => intro _; simp [prodMatList]
      | succ t ih =>
        intro ht; have ht0 : t < n := Nat.lt_of_succ_lt ht
        rw [List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append,
          ← Matrix.vecMul_vecMul]
        dsimp only [Function.comp_def, Fin.val_castSucc]
        rw [ih ht0, List.map_cons, List.map_nil, prodMatList, prodMatList, Matrix.mul_one]
        simp only [Fin.val_last]
        have hltW := mulAddFinLt hj ⟨t, ht0⟩
        have hmap_one : (1 : Matrix (Fin (2 * W)) (Fin (2 * W)) F).map ι = 1 := by
          ext p q; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
        have hs : stepMat (j * n + t) =
            1 + x ⟨j * n + t, hltW⟩ •
              topToBot ((Matrix.of (B.layerWeight ⟨j, hj⟩ ⟨t, ht0⟩)).map ι) := by
          have hmod_lt : (⟨j * n + t, hltW⟩ : Fin (d * n)).val % n + 1 < n := by
            dsimp; rw [(hdm t ht0).2]; exact ht
          have hj_eq : (⟨(j * n + t) / n,
              Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ hltW)⟩ : Fin d) = ⟨j, hj⟩ :=
            Fin.ext (hdm t ht0).1
          have hi_eq : (⟨(j * n + t) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
              have hl := hltW; simp [h] at hl)⟩ : Fin n) = ⟨t, ht0⟩ :=
            Fin.ext (hdm t ht0).2
          have hT : Matrix.of (B.layerWeight ⟨(j * n + t) / n,
                Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ hltW)⟩
              ⟨(j * n + t) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
                have hl := hltW; simp [h] at hl)⟩) =
              Matrix.of (B.layerWeight ⟨j, hj⟩ ⟨t, ht0⟩) := by
            rw [hj_eq, hi_eq]
          dsimp only [stepMat, homogABPLayer]
          simp only [hltW, ↓reduceDIte, hmod_lt, ↓reduceIte, evalMatPoly_pair,
            hmap_one, hmap_topToBot, hT]
        rw [hs, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, pairVec_vecMul_topToBot,
          pairVec_smul, pairVec_add, smul_zero, add_zero, Fin.sum_univ_castSucc]; rfl
    have hn1lt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have hlast_step : stepMat (j * n + (n - 1)) = botToTopId W +
        x ⟨j * n + (n - 1), mulAddFinLt hj ⟨n - 1, hn1lt⟩⟩ •
          topToTop ((Matrix.of (B.layerWeight ⟨j, hj⟩ ⟨n - 1, hn1lt⟩)).map ι) := by
      have hltW := mulAddFinLt hj ⟨n - 1, hn1lt⟩
      have hmod : ¬ ((⟨j * n + (n - 1), hltW⟩ : Fin (d * n)).val % n + 1 < n) := by
        dsimp; rw [(hdm (n - 1) hn1lt).2]; omega
      have hj_eq : (⟨(j * n + (n - 1)) / n,
          Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ hltW)⟩ : Fin d) = ⟨j, hj⟩ :=
        Fin.ext (hdm (n - 1) hn1lt).1
      have hi_eq : (⟨(j * n + (n - 1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hl := hltW; simp [h] at hl)⟩ : Fin n) = ⟨n - 1, hn1lt⟩ :=
        Fin.ext (hdm (n - 1) hn1lt).2
      have hT : Matrix.of (B.layerWeight ⟨(j * n + (n - 1)) / n,
            Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ hltW)⟩
          ⟨(j * n + (n - 1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
            have hl := hltW; simp [h] at hl)⟩) =
          Matrix.of (B.layerWeight ⟨j, hj⟩ ⟨n - 1, hn1lt⟩) := by
        rw [hj_eq, hi_eq]
      dsimp only [stepMat, homogABPLayer]
      simp only [hltW, ↓reduceDIte, hmod, ↓reduceIte, evalMatPoly_pair,
        hmap_botToTopId, hmap_topToTop, hT]
    rw [list_finRange_split n hn (fun s => stepMat (j * n + s)), ← Matrix.vecMul_vecMul,
      hpre (n - 1) hn1lt, hlast_step, Matrix.vecMul_add, Matrix.vecMul_smul,
      pairVec_vecMul_botToTopId, pairVec_vecMul_topToTop, pairVec_smul, pairVec_add,
      smul_zero, add_zero]
    congr 1
    exact (fin_sum_split n hn fun i =>
      x ⟨j * n + i.val, mulAddFinLt hj i⟩ •
        Matrix.vecMul v ((Matrix.of (B.layerWeight ⟨j, hj⟩ i)).map ι)).symm
  have hblocks : ∀ (m : Nat) (hm : m ≤ d),
      Matrix.vecMul (pairVec (fun u => ι (B.startVec u)) 0)
        (prodMatList ((List.finRange m).map fun j =>
          prodMatList ((List.finRange n).map fun i => stepMat (j.val * n + i.val)))) =
        pairVec (abpPrefVec ι B x m hm) 0 := by
    intro m; induction m with
    | zero =>
      intro _; simp only [List.finRange_zero, List.map_nil, prodMatList, Matrix.vecMul_one,
        abpPrefVec, Fintype.sum_unique, Fin.prod_univ_zero, one_smul]
      have hfun0 : ∀ f : Fin 0 → Fin n, freeMonoidOfFn f = 1 := fun f => by
        simp [freeMonoidOfFn, List.ofFn_zero]
      congr 1; funext u
      rw [hfun0, HomogNCABP.coeff_stateFormal_zero_one]
    | succ m ih =>
      intro hm
      rw [List.finRange_succ_last, List.map_append, List.map_map, prodMatList_append,
        ← Matrix.vecMul_vecMul]
      dsimp only [Function.comp_def, Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hm), List.map_cons, List.map_nil, prodMatList, prodMatList,
        Matrix.mul_one]
      dsimp only [Fin.val_last]
      rw [hblock m hm (abpPrefVec ι B x m (Nat.le_of_succ_le hm)), abpPrefVec_succ ι B x m hm]
  rw [ROABP.evalHom, hsplit, prodMatList_finRange_mul]
  have hinit : (fun p => ι ((homogABPRoabp B).init p)) = pairVec (fun u => ι (B.startVec u)) 0 := by
    ext p; dsimp only [homogABPRoabp, pairVec]; split_ifs <;> simp
  have hfin : (fun q => ι ((homogABPRoabp B).final q)) = pairVec (fun u => ι (B.acceptVec u)) 0 := by
    ext q; dsimp only [homogABPRoabp, pairVec]; split_ifs <;> simp
  rw [hinit, hfin, hblocks d le_rfl, pairVec_dot_zero, abpPrefVec]
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [HomogNCABP.coeff_evalFormal, HomogNCABP.dotVec, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private noncomputable def roabpFinProdAuxWithOrder {F : Type} [Field F] (N w₀ : Nat) :
    (m : Nat) → (B : Fin m → ROABP F N w₀) → (∀ k, (B k).order = VarOrder.id N) →
      { R : ROABP F N (w₀ ^ m) // R.order = VarOrder.id N }
  | 0, _, _ => ⟨ROABP.const F (VarOrder.id N) 1, rfl⟩
  | m + 1, B, hord =>
    let prev := roabpFinProdAuxWithOrder N w₀ m (fun j => B j.castSucc) (fun j => hord j.castSucc)
    ⟨prev.1.mul (B (Fin.last m)) (prev.2.trans (hord (Fin.last m)).symm), prev.2⟩

private noncomputable def roabpFinProdAux {F : Type} [Field F] (N w₀ : Nat)
    (m : Nat) (B : Fin m → ROABP F N w₀) (hord : ∀ k, (B k).order = VarOrder.id N) :
    ROABP F N (w₀ ^ m) :=
  (roabpFinProdAuxWithOrder N w₀ m B hord).1

private lemma roabpFinProdAux_evalHom {F S : Type} [Field F] [CommRing S] (N w₀ : Nat) :
    ∀ (m : Nat) (B : Fin m → ROABP F N w₀) (hord : ∀ k, (B k).order = VarOrder.id N)
      (ι : F →+* S) (x : Fin N → S),
      (roabpFinProdAux N w₀ m B hord).evalHom ι x = ∏ k : Fin m, (B k).evalHom ι x
  | 0, _, _, ι, x => by simp [roabpFinProdAux, roabpFinProdAuxWithOrder]
  | m + 1, B, hord, ι, x => by
    have hmul := ROABP.evalHom_mul
      (roabpFinProdAuxWithOrder N w₀ m (fun j => B j.castSucc) (fun j => hord j.castSucc)).1
      (B (Fin.last m))
      ((roabpFinProdAuxWithOrder N w₀ m (fun j => B j.castSucc)
        (fun j => hord j.castSucc)).2.trans (hord (Fin.last m)).symm)
      ι x
    have ih := roabpFinProdAux_evalHom N w₀ m (fun j => B j.castSucc) (fun j => hord j.castSucc) ι x
    dsimp only [roabpFinProdAux] at ih ⊢
    dsimp only [roabpFinProdAuxWithOrder]
    refine hmul.trans ?_
    rw [ih, Fin.prod_univ_castSucc]

private lemma roabpFinProdAux_maxLayerLen {F : Type} [Field F] (N w₀ : Nat) :
    ∀ (m : Nat) (B : Fin m → ROABP F N w₀) (hord : ∀ k, (B k).order = VarOrder.id N),
      (∀ k, (B k).maxLayerLen ≤ 2) →
      (roabpFinProdAux N w₀ m B hord).maxLayerLen ≤ 2 * m + 1
  | 0, _, _, _ => by
    unfold roabpFinProdAux roabpFinProdAuxWithOrder ROABP.maxLayerLen ROABP.const
    have hfold : ∀ (ls : List Nat), (∀ x ∈ ls, x ≤ 1) → ls.foldr max 0 ≤ 1 := by
      intro ls hls; induction ls with
      | nil => simp
      | cons a xs ih =>
        exact max_le (hls a List.mem_cons_self) (ih fun y hy => hls y (List.mem_cons_of_mem a hy))
    exact hfold _ fun x hx => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; simp
  | m + 1, B, hord, hlen => by
    dsimp only [roabpFinProdAux, roabpFinProdAuxWithOrder]
    refine le_trans (ROABP.maxLayerLen_mul_le _ _ _) ?_
    have ih := roabpFinProdAux_maxLayerLen N w₀ m (fun j => B j.castSucc)
      (fun j => hord j.castSucc) (fun j => hlen j.castSucc)
    dsimp only [roabpFinProdAux] at ih
    have hl := hlen (Fin.last m)
    omega

private def wordPathInd (F : Type*) [Zero F] [One F] {n d : Nat}
    (w₀ : Fin d → Fin n) (idx : Fin (d * n)) : F :=
  if ∃ j : Fin d, idx.val = j.val * n + (w₀ j).val then 1 else 0

private lemma sum_wordPathInd_mul_eq {F : Type*} [Field F] {n d : Nat}
    (w₀ : Fin d → Fin n) (g : (Fin d → Fin n) → F) :
    (∑ u : Fin d → Fin n, g u * ∏ j : Fin d,
        wordPathInd F w₀ ⟨j.val * n + (u j).val, mulAddFinLt j.isLt (u j)⟩) = g w₀ := by
  have h1 : ∀ j : Fin d, wordPathInd F w₀ ⟨j.val * n + (w₀ j).val,
      mulAddFinLt j.isLt (w₀ j)⟩ = 1 := fun j => by
    dsimp only [wordPathInd]; split_ifs with h; rfl; exact absurd ⟨j, rfl⟩ h
  have h0 : ∀ (j : Fin d) (c : Fin n), c ≠ w₀ j →
      wordPathInd F w₀ ⟨j.val * n + c.val, mulAddFinLt j.isLt c⟩ = 0 := fun j c hc => by
    dsimp only [wordPathInd]; split_ifs with h
    · exfalso; obtain ⟨j', hj'⟩ := h; have hn0 : 0 < n := Fin.pos c
      rw [Nat.mul_comm j.val n, Nat.mul_comm j'.val n] at hj'
      have hq : j.val = j'.val := by
        have hd := congrArg (· / n) hj'
        rwa [Nat.mul_add_div hn0, Nat.mul_add_div hn0, Nat.div_eq_of_lt c.isLt,
          Nat.div_eq_of_lt (w₀ j').isLt, add_zero, add_zero] at hd
      have hr : c.val = (w₀ j').val := by
        have hm := congrArg (· % n) hj'
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt,
          Nat.mod_eq_of_lt (w₀ j').isLt] at hm
      have hjeq : j = j' := Fin.ext hq; subst hjeq; exact hc (Fin.ext hr)
    · rfl
  rw [Finset.sum_eq_single w₀]
  · rw [Finset.prod_eq_one fun j _ => h1 j, mul_one]
  · intro u _ hne
    obtain ⟨j, hj⟩ : ∃ j : Fin d, u j ≠ w₀ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (h0 j (u j) hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ w₀) h

/-- Exact `ROABP` width required by `Theorem 2` for an input `LayeredNCABP F n L W`
at degree `d`. -/
def thm2RoabpWidth (W L d : Nat) : Nat :=
  (2 * (((L + 1) * W) ^ 2)) ^ d

/-- Order-oblivious GG '20 ROABP hitting set for `Theorem 2`, depending solely on
`(n, L, W, d, BasePts)`. -/
def thm2HittingSet {F : Type} [Field F] [DecidableEq F]
    (n L W d : Nat) (BasePts : Finset F) : Finset (Fin (d * n) → F) :=
  ggRoabpHittingSet (d * n) (thm2RoabpWidth W L d) (2 * d) BasePts

private lemma gg20_roabp_hitting_set_spec_eq {F : Type} [Field F] [DecidableEq F]
    {m W₁ W₂ D : Nat} (hW : W₁ = W₂) (EvalPts : Finset F) (hEval : ggMaxDeg m W₂ D < EvalPts.card)
    (B : ROABP F m W₁) (hdeg : B.maxLayerLen ≤ D + 1) (hnz : B.toMvPoly ≠ 0) :
    ∃ a ∈ ggRoabpHittingSet m W₂ D EvalPts, MvPolynomial.eval a B.toMvPoly ≠ 0 := by
  subst hW; exact gg20_roabp_hitting_set_spec EvalPts hEval B hdeg hnz

/-- Order-oblivious ROABP hitting-set evaluation witness for all cyclic shifts of `A.homogSliceABP d`. -/
lemma thm2_roabp_hitting {F : Type} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (hd : 0 < d) (hn : 0 < n)
    (hnz : homogComp d A.evalFormal ≠ 0) (BasePts : Finset F)
    (hPts : ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) < BasePts.card) :
    ∃ a ∈ thm2HittingSet n L W d BasePts,
      ∏ k : Fin d, (homogABPRoabp (cyclicShiftABP hd (A.homogSliceABP d) k)).eval a ≠ 0 := by
  let H := A.homogSliceABP d
  let Bs : Fin d → ROABP F (d * n) (2 * (((L + 1) * W) * ((L + 1) * W))) :=
    fun k => homogABPRoabp (cyclicShiftABP hd H k)
  let Bprod := roabpFinProdAux (d * n) (2 * (((L + 1) * W) * ((L + 1) * W))) d Bs (fun _ => rfl)
  have hB_nz : Bprod.toMvPoly ≠ 0 := by
    have hmv : Bprod.toMvPoly = ∏ k : Fin d, (Bs k).toMvPoly :=
      roabpFinProdAux_evalHom (d * n) _ d Bs _ MvPolynomial.C MvPolynomial.X
    rw [hmv, Finset.prod_ne_zero_iff]
    intro k _
    have hH_hom : homogComp d H.evalFormal = H.evalFormal := by
      apply MonoidAlgebra.coeffEquiv.injective; ext m
      change (homogComp d H.evalFormal).coeff m = H.evalFormal.coeff m
      rw [coeff_homogComp]
      split_ifs with hm; rfl
      exact (H.coeff_evalFormal_eq_zero_of_length_ne m hm).symm
    have hH_nz : H.evalFormal ≠ 0 := by
      rw [A.homogSliceABP_evalFormal d]; exact hnz
    have hsh_nz : (cyclicShiftABP hd H k).evalFormal ≠ 0 := by
      rw [cyclicShiftABP_evalFormal]; exact cyclicShiftNCPoly_ne_zero d hd k hH_hom hH_nz
    have hex : ∃ m : NCMonomial n, (cyclicShiftABP hd H k).evalFormal.coeff m ≠ 0 := by
      by_contra hall; push Not at hall; apply hsh_nz
      apply MonoidAlgebra.coeffEquiv.injective; ext m; exact hall m
    obtain ⟨m, hm⟩ := hex
    have hlen : m.length = d := by
      by_contra hne
      exact hm ((cyclicShiftABP hd H k).coeff_evalFormal_eq_zero_of_length_ne m hne)
    obtain ⟨w₀, rfl⟩ := exists_freeMonoidOfFn_of_length hlen
    intro h0
    have hev0 : (Bs k).eval (wordPathInd F w₀) = 0 := by
      rw [← (Bs k).eval_toMvPoly (wordPathInd F w₀), h0, map_zero]
    dsimp only [Bs] at hev0
    rw [ROABP.eval, homogABPRoabp_evalHom _ hn] at hev0
    simp only [RingHom.id_apply] at hev0
    rw [sum_wordPathInd_mul_eq w₀ (fun u => (cyclicShiftABP hd H k).evalFormal.coeff (freeMonoidOfFn u))]
      at hev0
    exact hm hev0
  have hdeg : Bprod.maxLayerLen ≤ 2 * d + 1 :=
    roabpFinProdAux_maxLayerLen (d * n) _ d Bs (fun _ => rfl) fun k => homogABPRoabp_maxLayerLen _
  have hwidth : (2 * (((L + 1) * W) * ((L + 1) * W))) ^ d = thm2RoabpWidth W L d := by
    dsimp only [thm2RoabpWidth]; rw [Nat.pow_two]
  obtain ⟨a, ha_mem, ha_nz⟩ := gg20_roabp_hitting_set_spec_eq hwidth BasePts hPts Bprod hdeg hB_nz
  refine ⟨a, ha_mem, ?_⟩
  have hEv : Bprod.eval a = ∏ k : Fin d, (Bs k).eval a :=
    roabpFinProdAux_evalHom (d * n) _ d Bs (fun _ => rfl) (RingHom.id F) a
  exact hEv ▸ (Bprod.eval_toMvPoly a ▸ ha_nz)

end SetMultilinearROABP

section BlockCyclicDeterminant

/-- **`Eq. (1)` Block-Cyclic Substitution Matrix (`cycleDiagMat`):**
Given `a : Fin (d * n) → R`, `(cycleDiagMat a i) u v` places `a (u, i)` at `v = (u + 1) mod d`. -/
def cycleDiagMat {R : Type*} [Zero R] {n d : Nat}
    (a : Fin (d * n) → R) (i : Fin n) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun u v =>
    if v.val = (u.val + 1) % d then a ⟨u.val * n + i.val, mulAddFinLt u.isLt i⟩ else 0

private lemma lift_cycleDiagMat_prefix {R : Type*} [CommRing R] {n d : Nat} (hd : 0 < d)
    (a : Fin (d * n) → R) (u : Fin d → Fin n) :
    ∀ (t : Nat) (ht : t ≤ d) (r s : Fin d),
      (FreeMonoid.lift (cycleDiagMat a)
        (freeMonoidOfFn fun j : Fin t => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩)) r s =
        if s.val = (r.val + t) % d then
          ∏ j : Fin t, a ⟨((r.val + j.val) % d) * n +
              (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩).val,
            mulAddFinLt (Nat.mod_lt _ hd) (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩)⟩
        else 0 := by
  intro t; induction t with
  | zero =>
    intro ht r s
    have hw1 : (freeMonoidOfFn fun j : Fin 0 =>
        u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) = 1 := by
      simp [freeMonoidOfFn, List.ofFn_zero]
    rw [hw1, map_one, Matrix.one_apply, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm)
      simp [hrs, hne]
  | succ t ih =>
    intro ht r s
    let uPref : Fin t → Fin n :=
      fun j => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le ht)⟩
    let iLast : Fin n := u ⟨t, ht⟩
    have hsnoc : (fun j : Fin (t + 1) => u ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) =
        Fin.snoc uPref iLast := by
      funext j; refine Fin.lastCases ?_ ?_ j <;> simp [uPref, iLast]
    rw [hsnoc, freeMonoidOfFn_snoc, map_mul, FreeMonoid.lift_eval_of, Matrix.mul_apply]
    let q₀ : Fin d := ⟨(r.val + t) % d, Nat.mod_lt _ hd⟩
    rw [Finset.sum_eq_single q₀]
    · rw [ih (Nat.le_of_succ_le ht) r q₀]
      simp only [q₀, ↓reduceIte]
      dsimp only [cycleDiagMat, Matrix.of_apply]
      have hmod : ((r.val + t) % d + 1) % d = (r.val + (t + 1)) % d := by
        rw [Nat.mod_add_mod, ← Nat.add_assoc]
      rw [hmod]
      by_cases hs : s.val = (r.val + (t + 1)) % d
      · simp only [hs, ↓reduceIte, Fin.prod_univ_castSucc]
        congr 1
      · simp [hs]
    · intro q _ hne
      have hq_ne : q.val ≠ (r.val + t) % d := fun h => hne (Fin.ext h)
      rw [ih (Nat.le_of_succ_le ht) r q]
      simp only [hq_ne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ q₀) h

/-- **`Eq. (1)` Diagonal Evaluation and Determinant Factorization (`det_evalNCPolyAlg_cycleDiagMat`):**
For any degree-`d` homogeneous `B : HomogNCABP F n d W`, evaluating `B.evalFormal` on
`cycleDiagMat a` produces a diagonal `d × d` matrix whose determinant equals
`∏ k : Fin d, (homogABPRoabp (cyclicShiftABP hd B k)).evalHom (algebraMap F R) a`. -/
theorem det_evalNCPolyAlg_cycleDiagMat {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {n d W : Nat} (hd : 0 < d) (hn : 0 < n) (B : HomogNCABP F n d W) (a : Fin (d * n) → R) :
    (evalNCPolyAlg (cycleDiagMat a) B.evalFormal).det =
      ∏ k : Fin d, (homogABPRoabp (cyclicShiftABP hd B k)).evalHom (algebraMap F R) a := by
  have hmat_entry : ∀ r s : Fin d,
      (evalNCPolyAlg (cycleDiagMat a) B.evalFormal) r s =
        if r = s then
          (homogABPRoabp (cyclicShiftABP hd B (shiftIdx r))).evalHom (algebraMap F R) a
        else 0 := by
    intro r s
    rw [evalNCPolyAlg_eq_sum_support]; simp only [Matrix.sum_apply]
    have hsup : ∀ m ∈ B.evalFormal.coeff.support, m.length = d := fun m hm => by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hm (B.coeff_evalFormal_eq_zero_of_length_ne m hne)
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have h1 : ∀ m ∈ B.evalFormal.coeff.support,
          (algebraMap F (Matrix (Fin d) (Fin d) R) (B.evalFormal.coeff m) *
            FreeMonoid.lift (cycleDiagMat a) m) r r =
          algebraMap F R (B.evalFormal.coeff m) *
            (FreeMonoid.lift (cycleDiagMat a) m) r r := fun m _ => by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_apply,
          Algebra.smul_def]
      rw [Finset.sum_congr rfl h1]
      have hsub : B.evalFormal.coeff.support ⊆
          Finset.univ.image (freeMonoidOfFn (n := n) (d := d)) := fun m hm =>
        let ⟨u, hu⟩ := exists_freeMonoidOfFn_of_length (hsup m hm)
        Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩
      have hsum_img : (∑ m ∈ B.evalFormal.coeff.support, algebraMap F R (B.evalFormal.coeff m) *
            (FreeMonoid.lift (cycleDiagMat a) m) r r) =
          ∑ u : Fin d → Fin n, algebraMap F R (B.evalFormal.coeff (freeMonoidOfFn u)) *
            (FreeMonoid.lift (cycleDiagMat a) (freeMonoidOfFn u)) r r := by
        rw [Finset.sum_subset hsub]
        · exact Finset.sum_image fun _ _ _ _ h => freeMonoidOfFn_injective h
        · intro m _ hm_not
          have hc0 : B.evalFormal.coeff m = 0 := Finsupp.notMem_support_iff.mp hm_not
          simp [hc0]
      rw [hsum_img, homogABPRoabp_evalHom _ hn]
      refine (Fintype.sum_bijective (cyclicShiftWord hd (shiftIdx r))
        (cyclicShiftWord_bijective (n := n) hd (shiftIdx r)) _ _ fun v => ?_).symm
      rw [cyclicShiftABP_evalFormal, coeff_cyclicShiftNCPoly]
      congr 1
      have hlift := lift_cycleDiagMat_prefix hd a (cyclicShiftWord hd (shiftIdx r) v) d le_rfl r r
      have hrmod : (r.val + d) % d = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      simp only [hlift, hrmod, ↓reduceIte]
      let fRot : Fin d → Fin d := fun j => ⟨(r.val + j.val) % d, Nat.mod_lt _ hd⟩
      have hfRot_bij : Function.Bijective fRot := by
        refine Function.bijective_iff_has_inverse.mpr
          ⟨fun q => ⟨(q.val + (d - r.val)) % d, Nat.mod_lt _ hd⟩, ?_, ?_⟩
        · intro j; ext; dsimp only [fRot]
          have hsum : (r.val + j.val + (d - r.val)) % d = j.val := by
            rw [Nat.add_right_comm, Nat.add_sub_of_le r.isLt.le, Nat.add_mod_left,
              Nat.mod_eq_of_lt j.isLt]
          rw [Nat.mod_add_mod, hsum]
        · intro q; ext; dsimp only [fRot]
          rw [Nat.add_comm r.val, Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel r.isLt.le,
            Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      symm
      refine Fintype.prod_bijective fRot hfRot_bij _ _ fun j => ?_
      congr 1
      ext
      dsimp only [fRot, cyclicShiftWord, shiftIdx]
      congr 1
      refine congrArg (fun x : Fin d => (v x).val) (Fin.ext ?_)
      rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
      · have hr_eq : r = ⟨0, hd⟩ := Fin.ext hr0.symm
        subst hr_eq; simp [Nat.mod_eq_of_lt j.isLt]
      · have hlt : d - r.val < d := Nat.sub_lt hd hrpos
        dsimp; rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self r.isLt.le, Nat.add_comm j.val r.val]
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨u, rfl⟩ := exists_freeMonoidOfFn_of_length (hsup m hm)
      have hl : (FreeMonoid.lift (cycleDiagMat a) (freeMonoidOfFn u)) r s = 0 := by
        have hl0 := lift_cycleDiagMat_prefix hd a u d le_rfl r s
        have hr_mod : (r.val + d) % d = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        have hne : s.val ≠ r.val := fun h => hrs (Fin.ext h.symm)
        simpa [hr_mod, hne] using hl0
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_apply, hl, smul_zero]
  have hdiag : evalNCPolyAlg (cycleDiagMat a) B.evalFormal =
      Matrix.diagonal fun r : Fin d =>
        (homogABPRoabp (cyclicShiftABP hd B (shiftIdx r))).evalHom (algebraMap F R) a := by
    ext r s; rw [hmat_entry r s, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal]
  exact Fintype.prod_bijective shiftIdx shiftIdx_bijective _ _ fun _ => rfl

end BlockCyclicDeterminant

section LagrangeCurveAndTheoremTwo

private lemma exists_nonroot_of_natDegree_lt {F : Type*} [Field F] [DecidableEq F]
    (P : Polynomial F) (hP : P ≠ 0) (S : Finset F) (hS : P.natDegree < S.card) :
    ∃ x ∈ S, P.eval x ≠ 0 := by
  by_contra hall; push Not at hall
  have hsub : S.val ⊆ P.roots := fun x hx => (Polynomial.mem_roots hP).mpr (hall x hx)
  exact absurd (Polynomial.card_le_degree_of_subset_roots hsub) (not_le_of_gt hS)

private lemma poly_natDegree_sum_le {F ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → Polynomial F) (D : Nat) (hf : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma poly_prod_natDegree_le_and_coeff_eq {F ι : Type*} [CommRing F]
    (s : Finset ι) (f : ι → Polynomial F) (D : ι → Nat) (hf : ∀ i ∈ s, (f i).natDegree ≤ D i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, D i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, D i) = ∏ i ∈ s, (f i).coeff (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih_deg, ih_coeff⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨Polynomial.natDegree_mul_le_of_le (hf a (Finset.mem_insert_self a s)) ih_deg, ?_⟩
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (D a, ∑ i ∈ s, D i)]
    · rw [ih_coeff]
    · intro pq hpq hne
      have hsum : pq.1 + pq.2 = D a + ∑ i ∈ s, D i := Finset.mem_antidiagonal.mp hpq
      by_cases h1 : D a < pq.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hf a (Finset.mem_insert_self a s)) h1), zero_mul]
      · have h2 : ∑ i ∈ s, D i < pq.2 := by
          by_contra hle; apply hne; ext <;> dsimp only <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih_deg h2), mul_zero]
    · intro h; exact absurd (by simp) h

/-- Univariate Lagrange interpolant through `(pts i, vals i)` for `i : Fin m`, having
`natDegree ≤ m - 1`. -/
noncomputable def lagrangePoly {F : Type*} [Field F] {m : Nat}
    (pts vals : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (vals i) * ∏ j ∈ Finset.univ.erase i,
    Polynomial.C ((pts i - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j))

/-- Lagrange interpolant `lagrangePoly pts vals` matches `vals k` at every `pts k`. -/
lemma eval_lagrangePoly_eq {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (pts vals : Fin m → F) (hinj : Function.Injective pts) (k : Fin m) :
    (lagrangePoly pts vals).eval (pts k) = vals k := by
  rw [lagrangePoly, Polynomial.eval_finsetSum, Finset.sum_eq_single k]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have h1 : (∏ j ∈ Finset.univ.erase k,
        (Polynomial.C ((pts k - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j))).eval (pts k)) =
        1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : pts k - pts j ≠ 0 := sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hinj h).symm)
      simp [hne]
    rw [h1, mul_one]
  · intro i _ hne
    rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩), mul_zero]
    simp
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Degree upper bound `≤ m - 1` for the Lagrange interpolant `lagrangePoly pts vals`. -/
lemma natDegree_lagrangePoly_le {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (pts vals : Fin m → F) : (lagrangePoly pts vals).natDegree ≤ m - 1 := by
  refine poly_natDegree_sum_le _ _ (m - 1) fun i _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hprod := (poly_prod_natDegree_le_and_coeff_eq (Finset.univ.erase i)
    (fun j => Polynomial.C ((pts i - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j)))
    (fun _ => 1) fun j _ => le_trans (Polynomial.natDegree_C_mul_le _ _)
      (Polynomial.natDegree_X_sub_C_le _)).1
  refine le_trans hprod ?_
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, le_rfl]

private lemma natDegree_homogABPRoabp_evalHom_le {F : Type} [Field F] {n d W : Nat}
    (B : HomogNCABP F n d W) (hn : 0 < n) (L : Fin (d * n) → Polynomial F) (maxDeg : Nat)
    (hL : ∀ idx, (L idx).natDegree ≤ maxDeg) :
    ((homogABPRoabp B).evalHom Polynomial.C L).natDegree ≤ d * maxDeg := by
  rw [homogABPRoabp_evalHom B hn Polynomial.C L]
  refine poly_natDegree_sum_le _ _ (d * maxDeg) fun w _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hprod := (poly_prod_natDegree_le_and_coeff_eq (Finset.univ : Finset (Fin d))
    (fun j => L ⟨j.val * n + (w j).val, mulAddFinLt j.isLt (w j)⟩)
    (fun _ => maxDeg) fun j _ => hL _).1
  simpa using hprod

private lemma lift_scaleX_eq {F : Type*} [Field F] {d n : Nat}
    (M : Fin n → Matrix (Fin d) (Fin d) F) (w : NCMonomial n) :
    FreeMonoid.lift (fun i : Fin n =>
        (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) w =
      ((Polynomial.X : Polynomial F) ^ w.length) • (FreeMonoid.lift M w).map Polynomial.C := by
  have hlist : ∀ l : List (Fin n),
      FreeMonoid.lift (fun i : Fin n =>
          (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) (FreeMonoid.ofList l) =
        ((Polynomial.X : Polynomial F) ^ (FreeMonoid.ofList l).length) •
          (FreeMonoid.lift M (FreeMonoid.ofList l)).map Polynomial.C := by
    intro l; induction l with
    | nil =>
      have hnil : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
      simp [hnil]
    | cons x xs ih =>
      have heq : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
      have hlen : (FreeMonoid.of x * FreeMonoid.ofList xs).length =
          (FreeMonoid.ofList xs).length + 1 := by simp [Nat.add_comm]
      rw [heq, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih, hlen,
        pow_succ', Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mul_comm (Polynomial.X : Polynomial F)]
  have hw := hlist w.toList
  rwa [FreeMonoid.ofList_toList] at hw

/-- **Degree-`d^2` Homogeneous Scaling Leading-Coefficient Lemma:**
For any `p : NCPoly F n` of word length `≤ d` and `M : Fin n → Matrix (Fin d) (Fin d) F`,
`Q(t) = det(p(t • M))` has `natDegree ≤ d ^ 2` and `coeff (d ^ 2) = det(homogComp d p(M))`. -/
theorem det_evalNCPolyAlg_scale_natDegree_and_coeff {F : Type*} [Field F] {n d : Nat}
    (p : NCPoly F n) (hp : ∀ w : NCMonomial n, d < w.length → p.coeff w = 0)
    (M : Fin n → Matrix (Fin d) (Fin d) F) :
    let Q := (evalNCPolyAlg (A := Matrix (Fin d) (Fin d) (Polynomial F))
      (fun i => (Polynomial.X : Polynomial F) • (M i).map Polynomial.C) p).det
    Q.natDegree ≤ d ^ 2 ∧ Q.coeff (d ^ 2) = (evalNCPolyAlg M (homogComp d p)).det := by
  intro Q
  let M_X : Fin n → Matrix (Fin d) (Fin d) (Polynomial F) :=
    fun i => (Polynomial.X : Polynomial F) • (M i).map Polynomial.C
  let P : Matrix (Fin d) (Fin d) (Polynomial F) := evalNCPolyAlg M_X p
  have hP_entry : ∀ r s : Fin d,
      (P r s).natDegree ≤ d ∧ (P r s).coeff d = (evalNCPolyAlg M (homogComp d p)) r s := by
    intro r s
    dsimp only [P]
    rw [evalNCPolyAlg_eq_sum_support M_X p]; simp only [Matrix.sum_apply]
    have hterm : ∀ w ∈ p.coeff.support,
        (algebraMap F (Matrix (Fin d) (Fin d) (Polynomial F)) (p.coeff w) *
            FreeMonoid.lift M_X w) r s =
          Polynomial.C (p.coeff w * (FreeMonoid.lift M w) r s) * Polynomial.X ^ w.length :=
      fun w _ => by
        rw [show FreeMonoid.lift M_X w =
            ((Polynomial.X : Polynomial F) ^ w.length) • (FreeMonoid.lift M w).map Polynomial.C
            from lift_scaleX_eq M w,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
          Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
          Polynomial.smul_eq_C_mul, smul_eq_mul, Polynomial.C_mul]
        ring
    rw [Finset.sum_congr rfl hterm]
    refine ⟨poly_natDegree_sum_le _ _ d fun w hw => ?_, ?_⟩
    · have hwle : w.length ≤ d := not_lt.mp (fun hgt =>
        Finsupp.mem_support_iff.mp hw (hp w hgt))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans (Polynomial.natDegree_X_pow_le _) hwle)
    · rw [Polynomial.finsetSum_coeff, evalNCPolyAlg_eq_sum_support]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      simp only [Matrix.sum_apply]
      have hsup_hom : (homogComp d p).coeff.support ⊆ p.coeff.support := fun w hw => by
        by_contra hnot
        have h0 : (homogComp d p).coeff w = 0 := by
          rw [coeff_homogComp]; split_ifs with hlen
          · exact Finsupp.notMem_support_iff.mp hnot
          · rfl
        exact Finsupp.mem_support_iff.mp hw h0
      rw [← Finset.sum_subset hsup_hom]
      · refine Finset.sum_congr rfl fun w hw => ?_
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_apply,
          smul_eq_mul, coeff_homogComp]
        by_cases hlen : w.length = d
        · simp [hlen]
        · have hne : d ≠ w.length := fun h => hlen h.symm
          simp [hlen, hne]
      · intro w hw hnot
        have h0 : (homogComp d p).coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
        rw [coeff_homogComp] at h0
        by_cases hlen : d = w.length
        · have hlen' : w.length = d := hlen.symm
          simp only [hlen', ↓reduceIte] at h0
          simp [hlen, h0]
        · simp [hlen]
  dsimp only [Q]
  rw [Matrix.det_apply', Matrix.det_apply']
  have hsum : ∀ σ : Equiv.Perm (Fin d),
      (↑(Equiv.Perm.sign σ) * ∏ r : Fin d, P (σ r) r).natDegree ≤ d ^ 2 ∧
      (↑(Equiv.Perm.sign σ) * ∏ r : Fin d, P (σ r) r).coeff (d ^ 2) =
        ↑(Equiv.Perm.sign σ) * ∏ r : Fin d, (evalNCPolyAlg M (homogComp d p)) (σ r) r := by
    intro σ
    obtain ⟨hdeg_p, hcoeff_p⟩ := poly_prod_natDegree_le_and_coeff_eq
      (Finset.univ : Finset (Fin d)) (fun r => P (σ r) r) (fun _ => d) fun r _ => (hP_entry (σ r) r).1
    have hsum_d : (∑ _ : Fin d, d) = d ^ 2 := by simp [Nat.pow_two]
    rw [hsum_d] at hdeg_p hcoeff_p
    have hcast : (↑(Equiv.Perm.sign σ) : Polynomial F) = Polynomial.C (↑(Equiv.Perm.sign σ) : F) :=
      by simp
    refine ⟨?_, ?_⟩
    · rw [hcast]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg_p
    · rw [hcast, Polynomial.coeff_C_mul, hcoeff_p]
      congr 1
      exact Finset.prod_congr rfl fun r _ => (hP_entry (σ r) r).2
  refine ⟨poly_natDegree_sum_le _ _ (d ^ 2) fun σ _ => (hsum σ).1, ?_⟩
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun σ _ => (hsum σ).2

private lemma eval_det_evalRingHom_eq {F : Type*} [Field F] {n d : Nat}
    (p : NCPoly F n) (M_P : Fin n → Matrix (Fin d) (Fin d) (Polynomial F))
    (M_F : Fin n → Matrix (Fin d) (Fin d) F) (z : F)
    (hM : ∀ i a b, (M_P i a b).eval z = M_F i a b) :
    (evalNCPolyAlg M_P p).det.eval z = (evalNCPolyAlg M_F p).det := by
  let φ : Polynomial F →+* F := Polynomial.evalRingHom z
  let Ψ : Matrix (Fin d) (Fin d) (Polynomial F) →ₐ[F] Matrix (Fin d) (Fin d) F :=
    { toRingHom := φ.mapMatrix
      commutes' := fun c => by
        ext a b
        change φ ((algebraMap F (Matrix (Fin d) (Fin d) (Polynomial F)) c) a b) =
          (algebraMap F (Matrix (Fin d) (Fin d) F) c) a b
        have hlhs : (algebraMap F (Matrix (Fin d) (Fin d) (Polynomial F)) c) a b =
            if a = b then Polynomial.C c else 0 := by
          by_cases hab : a = b <;>
            simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
              Polynomial.smul_eq_C_mul, hab]
        have hrhs : (algebraMap F (Matrix (Fin d) (Fin d) F) c) a b =
            if a = b then c else 0 := by
          by_cases hab : a = b <;>
            simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, hab]
        rw [hlhs, hrhs]; split_ifs <;> simp [φ] }
  change φ _ = _
  rw [RingHom.map_det φ (evalNCPolyAlg M_P p)]
  change (Ψ (evalNCPolyAlg M_P p)).det = _
  have heq : (fun i => Ψ (M_P i)) = M_F := by
    funext i; ext a b; exact hM i a b
  have hhom : Ψ (evalNCPolyAlg M_P p) = evalNCPolyAlg M_F p := by
    rw [← heq]
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [ihx, ihy]
    | single m c =>
      simp only [evalNCPolyAlg, MonoidAlgebra.lift_single, Algebra.smul_def, map_mul,
        AlgHom.commutes]
      congr 1
      rw [← FreeMonoid.ofList_toList m, FreeMonoid.lift_ofList, FreeMonoid.lift_ofList,
        map_list_prod, List.map_map]
      rfl
  exact congrArg Matrix.det hhom

/-- Explicit Lagrange interpolation curve through an arbitrary finite set `H` of vectors
`Fin (d * n) → F` evaluated at distinct `H.card` points of `CurvePts`. -/
noncomputable def lagrangeCurveThrough {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (H : Finset (Fin m → F)) (CurvePts : Finset F) (hH : H.card ≤ CurvePts.card)
    (idx : Fin m) : Polynomial F :=
  let k := H.card
  let pts : Fin k → F := fun r =>
    CurvePts.toList[r.val]'(CurvePts.length_toList.symm ▸ Nat.lt_of_lt_of_le r.isLt hH)
  let vals : Fin k → F := fun r =>
    (H.toList[r.val]'(H.length_toList.symm ▸ r.isLt)) idx
  lagrangePoly pts vals

private lemma lagrangeCurveThrough_natDegree_le {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (H : Finset (Fin m → F)) (CurvePts : Finset F) (hH : H.card ≤ CurvePts.card)
    (idx : Fin m) : (lagrangeCurveThrough H CurvePts hH idx).natDegree ≤ H.card - 1 :=
  natDegree_lagrangePoly_le _ _

private lemma lagrangeCurveThrough_eval_mem {F : Type*} [Field F] [DecidableEq F] {m : Nat}
    (H : Finset (Fin m → F)) (CurvePts : Finset F) (hH : H.card ≤ CurvePts.card)
    {a : Fin m → F} (ha : a ∈ H) :
    ∃ z ∈ CurvePts, (fun idx => (lagrangeCurveThrough H CurvePts hH idx).eval z) = a := by
  have ha_list : a ∈ H.toList := Finset.mem_toList.mpr ha
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_iff_getElem.mp ha_list
  let r : Fin H.card := ⟨r₀, H.length_toList ▸ hr₀⟩
  let pts : Fin H.card → F := fun q =>
    CurvePts.toList[q.val]'(CurvePts.length_toList.symm ▸ Nat.lt_of_lt_of_le q.isLt hH)
  have hpts_inj : Function.Injective pts := fun r₁ r₂ heq =>
    Fin.ext ((CurvePts.nodup_toList.getElem_inj_iff).mp heq)
  refine ⟨pts r, Finset.mem_toList.mp (List.getElem_mem _), ?_⟩
  funext idx
  dsimp only [lagrangeCurveThrough]
  rw [eval_lagrangePoly_eq pts _ hpts_inj r]
  exact congrFun hr₀_eq idx

/-- **Deterministic Black-Box Invertible-Image Construction (`Theorem 2`, `acdm20_thm2_invertible_image`):**
For any `A : LayeredNCABP F n L W`, exact degree `1 ≤ d`, `A.evalFormal` of degree `≤ d` with
`homogComp d A.evalFormal ≠ 0`, and field subsets `BasePts`, `CurvePts : Finset F` satisfying:
- `ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) < BasePts.card`
- `|H| ≤ CurvePts.card`
- `d ^ 2 * (|H| - 1) + 1 ≤ CurvePts.card`
- `d ^ 2 + 1 ≤ CurvePts.card` (where `H = thm2HittingSet n L W d BasePts`),
there exists `(z₀, t₀) ∈ CurvePts ×ˢ CurvePts` whose `d × d` matrix evaluation along
`lagrangeCurveThrough H CurvePts hH_le` yields `IsUnit (evalNCPolyAlg M A.evalFormal)`. -/
theorem acdm20_thm2_invertible_image {F : Type} [Field F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (hd : 0 < d)
    (hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
    (hnz : homogComp d A.evalFormal ≠ 0) (BasePts CurvePts : Finset F)
    (hRoabp : ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) < BasePts.card)
    (hH_le : (thm2HittingSet n L W d BasePts).card ≤ CurvePts.card)
    (hZ_le : d ^ 2 * ((thm2HittingSet n L W d BasePts).card - 1) + 1 ≤ CurvePts.card)
    (hT_le : d ^ 2 + 1 ≤ CurvePts.card) :
    let H := thm2HittingSet n L W d BasePts
    let L_curve := lagrangeCurveThrough H CurvePts hH_le
    ∃ z₀ ∈ CurvePts, ∃ t₀ ∈ CurvePts,
      let M : Fin n → Matrix (Fin d) (Fin d) F :=
        fun i => t₀ • cycleDiagMat (fun idx => (L_curve idx).eval z₀) i
      IsUnit (evalNCPolyAlg M A.evalFormal) := by
  intro H L_curve
  have hn : 0 < n := by
    by_contra hn0; have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    apply hnz
    apply MonoidAlgebra.coeffEquiv.injective; ext m
    change (homogComp d A.evalFormal).coeff m = 0
    rw [coeff_homogComp]
    split_ifs with hm
    · obtain ⟨w, _⟩ := exists_freeMonoidOfFn_of_length hm
      exact Fin.elim0 (hn_eq ▸ w ⟨0, hd⟩)
    · rfl
  obtain ⟨a, ha_mem, ha_nz⟩ := thm2_roabp_hitting A d hd hn hnz BasePts hRoabp
  obtain ⟨z_hit, _, hz_hit⟩ := lagrangeCurveThrough_eval_mem H CurvePts hH_le ha_mem
  let P_det : Polynomial F :=
    (evalNCPolyAlg (cycleDiagMat L_curve) (A.homogSliceABP d).evalFormal).det
  have hP_factor : P_det =
      ∏ k : Fin d, (homogABPRoabp (cyclicShiftABP hd (A.homogSliceABP d) k)).evalHom
        Polynomial.C L_curve :=
    det_evalNCPolyAlg_cycleDiagMat hd hn (A.homogSliceABP d) L_curve
  have hP_deg : P_det.natDegree ≤ d ^ 2 * (H.card - 1) := by
    rw [hP_factor]
    have hfac := (poly_prod_natDegree_le_and_coeff_eq (Finset.univ : Finset (Fin d))
      (fun k => (homogABPRoabp (cyclicShiftABP hd (A.homogSliceABP d) k)).evalHom
        Polynomial.C L_curve)
      (fun _ => d * (H.card - 1)) fun k _ =>
        natDegree_homogABPRoabp_evalHom_le (cyclicShiftABP hd (A.homogSliceABP d) k)
          hn L_curve (H.card - 1) fun idx => lagrangeCurveThrough_natDegree_le H CurvePts hH_le idx).1
    refine le_trans hfac ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, Nat.pow_two]
  have hP_eval_hit : P_det.eval z_hit ≠ 0 := by
    dsimp only [P_det]
    rw [eval_det_evalRingHom_eq (A.homogSliceABP d).evalFormal (cycleDiagMat L_curve)
      (cycleDiagMat fun idx => (L_curve idx).eval z_hit) z_hit fun i a b => by
        dsimp only [cycleDiagMat, Matrix.of_apply]; split_ifs <;> simp]
    rw [show (fun idx => (L_curve idx).eval z_hit) = a from hz_hit,
      det_evalNCPolyAlg_cycleDiagMat hd hn (A.homogSliceABP d) a]
    exact ha_nz
  have hP_nz : P_det ≠ 0 := fun h0 => hP_eval_hit (by simp [h0])
  obtain ⟨z₀, hz₀_mem, hz₀_nz⟩ := exists_nonroot_of_natDegree_lt P_det hP_nz CurvePts
    (lt_of_le_of_lt hP_deg hZ_le)
  let M₀ : Fin n → Matrix (Fin d) (Fin d) F :=
    cycleDiagMat fun idx => (L_curve idx).eval z₀
  have hM₀_det : (evalNCPolyAlg M₀ (homogComp d A.evalFormal)).det ≠ 0 := by
    rw [← A.homogSliceABP_evalFormal d,
      ← eval_det_evalRingHom_eq (A.homogSliceABP d).evalFormal (cycleDiagMat L_curve) M₀ z₀
        fun i a b => by dsimp only [M₀, cycleDiagMat, Matrix.of_apply]; split_ifs <;> simp]
    exact hz₀_nz
  obtain ⟨hQ_deg, hQ_coeff⟩ := det_evalNCPolyAlg_scale_natDegree_and_coeff A.evalFormal hdeg M₀
  let Q := (evalNCPolyAlg (A := Matrix (Fin d) (Fin d) (Polynomial F))
    (fun i => (Polynomial.X : Polynomial F) • (M₀ i).map Polynomial.C) A.evalFormal).det
  have hQ_nz : Q ≠ 0 := fun h0 => hM₀_det (by
    dsimp only [Q] at h0; rw [← hQ_coeff, h0, Polynomial.coeff_zero])
  obtain ⟨t₀, ht₀_mem, ht₀_nz⟩ := exists_nonroot_of_natDegree_lt Q hQ_nz CurvePts
    (lt_of_le_of_lt hQ_deg hT_le)
  refine ⟨z₀, hz₀_mem, t₀, ht₀_mem, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ne.isUnit ?_
  rw [← eval_det_evalRingHom_eq A.evalFormal
    (fun i => (Polynomial.X : Polynomial F) • (M₀ i).map Polynomial.C)
    (fun i => t₀ • M₀ i) t₀ fun i a b => by simp; exact mul_comm _ _]
  exact ht₀_nz

/-- **Finite-Field Specialization of `Theorem 2` (`acdm20_thm2_finite_field`):**
Specializes `BasePts := Finset.univ` and `CurvePts := Finset.univ` over `[Fintype F]` under
`|F| ≥ max(|H|, d ^ 2 + 1, ggMaxDeg + 1, d ^ 2 * (|H| - 1) + 1)`. -/
theorem acdm20_thm2_finite_field {F : Type} [Field F] [Fintype F] [DecidableEq F] {n L W : Nat}
    (A : LayeredNCABP F n L W) (d : Nat) (hd : 0 < d)
    (hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
    (hnz : homogComp d A.evalFormal ≠ 0)
    (hCard :
      let H := thm2HittingSet n L W d (Finset.univ : Finset F)
      max H.card (max (d ^ 2 + 1)
        (max (ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) + 1)
          (d ^ 2 * (H.card - 1) + 1))) ≤ Fintype.card F) :
    ∃ M : Fin n → Matrix (Fin d) (Fin d) F, IsUnit (evalNCPolyAlg M A.evalFormal) := by
  have h1 : (thm2HittingSet n L W d (Finset.univ : Finset F)).card ≤
      (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; exact le_trans (le_max_left _ _) hCard
  have h2 : d ^ 2 + 1 ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hCard)
  have h3 : ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) <
      (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_succ_le (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hCard)))
  have h4 : d ^ 2 * ((thm2HittingSet n L W d (Finset.univ : Finset F)).card - 1) + 1 ≤
      (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hCard))
  obtain ⟨z₀, _, t₀, _, hunit⟩ := acdm20_thm2_invertible_image A d hd hdeg hnz
    (Finset.univ : Finset F) (Finset.univ : Finset F) h3 h1 h4 h2
  exact ⟨_, hunit⟩

/-- **Degree-`0` Corollary (`acdm20_thm2_deg_zero`):**
When `A.evalFormal` has degree `0` and is nonzero (`homogComp 0 A.evalFormal ≠ 0`),
evaluating `A.evalFormal` at `0 : Fin n → Matrix (Fin 1) (Fin 1) F` is invertible. -/
theorem acdm20_thm2_deg_zero {F : Type*} [Field F] {n : Nat} (p : NCPoly F n)
    (hdeg : ∀ w : NCMonomial n, 0 < w.length → p.coeff w = 0) (hp : p ≠ 0) :
    IsUnit (evalNCPolyAlg (fun _ : Fin n => (0 : Matrix (Fin 1) (Fin 1) F)) p) := by
  have hc0 : p.coeff 1 ≠ 0 := by
    intro h0; apply hp; apply MonoidAlgebra.coeffEquiv.injective; ext w
    rcases Nat.eq_zero_or_pos w.length with hw0 | hwpos
    · have hw1 : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero hw0)
      subst hw1; exact h0
    · exact hdeg w hwpos
  have hev : evalNCPolyAlg (fun _ : Fin n => (0 : Matrix (Fin 1) (Fin 1) F)) p =
      algebraMap F (Matrix (Fin 1) (Fin 1) F) (p.coeff 1) := by
    rw [evalNCPolyAlg_eq_sum_support]
    have hsub : p.coeff.support ⊆ {(1 : NCMonomial n)} := fun w hw => by
      rw [Finset.mem_singleton]
      by_contra hne
      have hlen : 0 < w.length := Nat.pos_of_ne_zero fun h0 =>
        hne (FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero h0))
      exact Finsupp.mem_support_iff.mp hw (hdeg w hlen)
    rw [Finset.sum_subset hsub]
    · simp
    · intro w _ hnot
      have hw0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hw0]
  rw [hev]
  exact RingHom.isUnit_map _ (Ne.isUnit hc0)

end LagrangeCurveAndTheoremTwo

end PNP.ACDM20InvertibleImageTheorem
